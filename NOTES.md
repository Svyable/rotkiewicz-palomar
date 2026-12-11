# Rotkiewicz's theorem: what this repository proves

**Proved (no sorry, axioms propext, Classical.choice, Quot.sound):**
`Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne`. If `{n | Squarefree (mersenne n)}`
is infinite, then `{p | p.Prime ∧ ¬ IsWieferichPrime p}` is infinite. The statement and its
docstring are copied verbatim from Formal Conjectures (`FormalConjectures/Wikipedia/Mersenne.lean`,
commit 257e56652a37ca1bc24f201bb6eb248e558ab8c3), where the theorem is tagged `research solved` and
left as `sorry`. `IsWieferichPrimeBase` and `IsWieferichPrime` are copied verbatim from
`FormalConjecturesForMathlib/NumberTheory/WieferichPrime.lean`; `mersenne` is Mathlib's.

The mathematics is Rotkiewicz's (Mat. Vesnik 2 (17) (1965), 78–80); no novelty is claimed for it.
Only the Lean proof is new. A Palomar search on Dec 11 2026 ("rotkiewicz", "Mersenne") found no
existing entry for this statement.

**What it does not prove:** that infinitely many Mersenne numbers are squarefree, or that infinitely
many primes are non-Wieferich. Both are open.

**Proof:** suppose only a finite set `S` of primes is non-Wieferich. If `p` is an odd Wieferich
prime dividing `2^n - 1`, lifting the exponent gives `p^2 ∣ 2^n - 1`. So every prime factor of a
squarefree `2^n - 1` lies in `S` (2 never divides it), hence `2^n - 1` divides the product of `S`,
and `n` is bounded.

## Files
- `Challenge.lean`: the statement with sorry, and the two definitions copied verbatim from Formal
  Conjectures.
- `Solution.lean` → `RotkiewiczPalomar/{Defs,Main}.lean`: the proof.
- `comparator.json`: comparator configuration.
- `fc-snippet/rotkiewicz.md`: the Formal Conjectures tag line to add once a Palomar entry exists.
- `formalization.yaml`: Palomar metadata.

## Verification (Dec 11 2026, Lean v4.35.0-rc2, Mathlib v4.35.0-rc2)
- `lake build`: succeeds; the only `sorry` is the one in `Challenge.lean`.
- `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
- `lake comparator --paranoid` with this `comparator.json`: "Your solution is okay!", accepted by
  nanoda, Lean paranoid, lean4lean, con-leche, con-ron and the Lean default kernel.
  `definition_names` is empty because the two copied definitions are a structure and an abbreviation,
  which the comparator does not take as definition holes; they are checked as part of the statement.
