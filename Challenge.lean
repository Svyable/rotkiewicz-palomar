module

public import Mathlib.NumberTheory.LucasLehmer

/-!
# Rotkiewicz's theorem on squarefree Mersenne numbers: the statement

The theorem statement and its docstring are copied verbatim from Formal Conjectures,
`FormalConjectures/Wikipedia/Mersenne.lean`, theorem
`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne` (commit 257e566, where it is
tagged `research solved` and left as `sorry`). The definitions `IsWieferichPrimeBase` and
`IsWieferichPrime` are copied verbatim from Formal Conjectures,
`FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean` (Apache-2.0, The Formal Conjectures
Authors). `mersenne` is Mathlib's.
-/

@[expose] public section

/--
**Wieferich prime to base `a`**
A prime $p$ is a Wieferich prime to base $a$ if $p^2 \mid a^{p-1} - 1$, i.e. if
$a^{p-1} \equiv 1 \pmod{p^2}$.

The subtraction is truncated, so, as with `Nat.ProbablePrime`, every prime is a Wieferich prime to
base $0$. For `a ≠ 0` the definition agrees with the congruence, see
`isWieferichPrimeBase_iff_pow_modEq`.
-/
@[mk_iff]
structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1

/--
**Wieferich prime**
A Wieferich prime is a prime $p$ with $2^{p-1} \equiv 1 \pmod{p^2}$, i.e. a Wieferich prime to
base $2$.
-/
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p

namespace Mersenne

/--
Rotkiewicz's theorem (1965): if infinitely many values $M_n = 2^n - 1$ are squarefree, then
infinitely many primes fail `IsWieferichPrime`. Allowing $n$ to range over all natural numbers
rather than only primes gives the stronger form of this implication.
-/
theorem rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne :
    {n : ℕ | Squarefree (mersenne n)}.Infinite →
      {p : ℕ | p.Prime ∧ ¬ IsWieferichPrime p}.Infinite := by
  sorry

end Mersenne
