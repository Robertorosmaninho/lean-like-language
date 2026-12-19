# lean-like-language (`lll`)

Um subconjunto do Lean 4, escrito em [Rattle](https://github.com/anthropics/rattle). O Rattle prova o próprio `lll`
seguro (sem erro de memória e sem comportamento indefinido) quando o compila.

O objetivo é aceitar os mesmos arquivos `.lean` do subconjunto e fazer o mesmo trabalho que o Lean faz neles
(elaborar, checar tipos, terminação e provas, compilar e executar), para que a comparação de desempenho seja justa.

## Uso

```sh
lll check ARQUIVO.lean [--no-proofs]   # elabora, checa e prova os teoremas
lll run ARQUIVO.lean                   # elabora, checa e executa `main`
```

## Compilar

Precisa de Linux x86-64 e de um `rattle` compilado em `../rattle` (veja o README do Rattle).

```sh
bazel build //:lll          # com provas e O3
```

## Testes

`tests/Example.lean` precisa passar e imprimir o mesmo que o Lean. Cada arquivo em `tests/neg/` precisa ser recusado.
