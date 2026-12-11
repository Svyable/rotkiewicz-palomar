# Formal Conjectures tag for Rotkiewicz's theorem

Once a Palomar entry exists, replace the attribute line above
`rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne` in
`FormalConjectures/Wikipedia/Mersenne.lean`:

```lean
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://github.com/Svyable/rotkiewicz-palomar/blob/<COMMIT>/RotkiewiczPalomar/Main.lean#L77"]
```

Fill `<COMMIT>` with the pushed SHA-1 commit. If the repository
name differs, change it. With a Palomar link the `formal_proof_palomar` linter is satisfied; without
one, add `set_option linter.style.formal_proof_palomar false in` above the docstring.
