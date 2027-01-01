# Rotkiewicz's theorem on squarefree Mersenne numbers

[![Verify Lean proof](https://github.com/Svyable/rotkiewicz-palomar/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Svyable/rotkiewicz-palomar/actions/workflows/verify.yml)

A Lean 4 proof of a 1965 theorem of Rotkiewicz: if infinitely many Mersenne numbers
$2^n - 1$ are squarefree, then infinitely many primes are not Wieferich primes.

A prime $p$ is a *Wieferich prime* when $p^2$ divides $2^{p-1} - 1$.

```lean
theorem Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite
```

The statement is copied verbatim from
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/257e56652a37ca1bc24f201bb6eb248e558ab8c3/FormalConjectures/Wikipedia/Mersenne.lean),
where at that commit it was marked solved but had no Lean proof.

**Still open:** whether infinitely many Mersenne numbers are squarefree, and whether infinitely
many primes are non-Wieferich. This theorem only says that the first implies the second.

## The proof

Suppose only finitely many primes are non-Wieferich, and let $P$ be their product.

1. If an odd Wieferich prime $p$ divides $2^n - 1$, then lifting the exponent shows that $p^2$
   divides it too (`sq_dvd_of_wieferich`).
2. So every prime factor of a squarefree $2^n - 1$ is non-Wieferich, and $2^n - 1$ divides $P$
   (`mersenne_dvd_prod`).
3. Then $n < 2^n \le P + 1$, so only finitely many $n$ are possible.

The whole argument is about 100 lines in
[RotkiewiczPalomar/Main.lean](RotkiewiczPalomar/Main.lean).

## Check it

With [elan](https://github.com/leanprover/elan) installed:

```bash
git clone https://github.com/Svyable/rotkiewicz-palomar
cd rotkiewicz-palomar
lake exe cache get
lake build
```

The toolchain and Mathlib are pinned to v4.35.0-rc2. The proof has no `sorry` and uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`. CI rebuilds it and checks both.
`Challenge.lean` contains one intentional `sorry`: it is the statement to be proved, which the
comparator matches against `Solution.lean`. [NOTES.md](NOTES.md) records the independent kernel checks.

## Credits

The mathematics is A. Rotkiewicz's (*Mat. Vesnik* 2 (17), 1965, 78–80). No novelty is claimed for
it. The Formal Conjectures authors wrote the statement and definitions. The Lean proof was written
with Claude Code, directed by Sven Hardy Benson, and has not had an independent human review.

To cite this formalization, see [CITATION.cff](CITATION.cff). Licensed under [Apache-2.0](LICENSE).
