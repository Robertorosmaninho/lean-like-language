# Copyright 2026 Roberto Rosmaninho
# SPDX-License-Identifier: Apache-2.0
"""Makes the .olean fixtures of tests/olean from those Lean 4.37.1 writes (see Small.lean here).

  python3 make.py nogmp IN OUT       big numbers in Lean's own encoding instead of GMP's, as a Lean built
                                     without GMP writes them (flags bit 0 clear)
  python3 make.py rename IN OUT NAME the library of the closures in the trailer renamed to NAME
"""
import struct
import sys

HEADER, START = 88, 96


def u(fmt, b, at):
    return struct.unpack_from(fmt, b, at)[0]


def up8(n):
    return (n + 7) // 8 * 8


def frame(b):
    if b[:5] != b"olean" or b[5] != 4:
        sys.exit("expected a version 4 .olean (Lean 4.37)")
    end = START + u("<Q", b, HEADER)
    return u("<Q", b, 80), end


def nogmp(b):
    base, end = frame(b)
    if b[6] != 1:
        sys.exit("big numbers are not GMP's")
    data = START + 8  # the first word is the root
    objs, at = [], data
    while at < end:  # the objects, in order, as Lean's region reader walks them
        tag, other = b[at + 7], b[at + 6]
        if tag <= 243:
            size, ptrs = u("<H", b, at + 4), [8 + 8 * i for i in range(other)]
        elif tag == 245:
            n = u("<H", b, at + 18)
            size, ptrs = 24 + 8 * n, [24 + 8 * i for i in range(n)]
        elif tag == 246:
            size, ptrs = 24 + 8 * u("<Q", b, at + 16), [24 + 8 * i for i in range(u("<Q", b, at + 8))]
        elif tag == 248:
            size, ptrs = 24 + other * u("<Q", b, at + 16), []
        elif tag == 249:
            size, ptrs = 32 + u("<Q", b, at + 16), []
        elif tag == 250:
            size, ptrs = 24 + 8 * abs(u("<i", b, at + 12)), []
        else:
            sys.exit("object kind %d" % tag)
        objs.append((at, up8(size), ptrs))
        at += up8(size)
    out, where = bytearray(), {}
    for at, size, ptrs in objs:  # new layouts, and where each object goes
        where[at] = START + 8 + len(out)
        if b[at + 7] == 250:
            n = u("<i", b, at + 12)
            limbs = b[at + 24 : at + 24 + 8 * abs(n)]
            digits = [u("<I", limbs, i) for i in range(0, len(limbs), 4)]
            while len(digits) > 1 and digits[-1] == 0:
                digits.pop()
            sz = 32 + 4 * len(digits)
            o = bytearray(up8(sz))
            o[0:8] = b[at : at + 8]
            o[4:6] = struct.pack("<H", sz)
            o[8] = 1 if n < 0 else 0
            struct.pack_into("<Q", o, 16, len(digits))
            struct.pack_into("<Q", o, 24, base + where[at] + 32)
            for i, d in enumerate(digits):
                struct.pack_into("<I", o, 32 + 4 * i, d)
        else:
            o = bytearray(b[at : at + size])
        out += o
    addr = {base + at: base + w for at, w in where.items()}

    def fix(p):
        return p if p & 1 or p == 0 else addr[p]

    for (at, size, ptrs) in objs:
        w = where[at] - START - 8
        for f in ptrs:
            struct.pack_into("<Q", out, w + f, fix(u("<Q", out, w + f)))
    root = struct.pack("<Q", fix(u("<Q", b, START)))
    body = root + bytes(out)
    head = bytearray(b[:START])
    head[6] = 0
    struct.pack_into("<Q", head, HEADER, len(body))
    return bytes(head) + body + b[end:]


def rename(b, name):
    _, end = frame(b)
    n = u("<I", b, end)
    at = end + 4 + 8 * n
    if u("<I", b, at) != 1:
        sys.exit("expected one library")
    return b[:at] + struct.pack("<IQI", 1, u("<Q", b, at + 4), len(name)) + name


if __name__ == "__main__":
    cmd, src, dst = sys.argv[1:4]
    b = open(src, "rb").read()
    r = nogmp(b) if cmd == "nogmp" else rename(b, sys.argv[4].encode())
    open(dst, "wb").write(r)
