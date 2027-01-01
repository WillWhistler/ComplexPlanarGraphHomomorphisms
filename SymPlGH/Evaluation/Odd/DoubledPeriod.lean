module

public import SymPlGH.Evaluation.Odd.Outer
public import SymPlGH.Problem.RouteSDyadicEntrance

/-!
# The odd record at the doubled tag period (Theorem 41.3)

Section 41 (with `m = h_2 = 2^t` the entry and field exponent, the doubled tag period `h = 2m` is used, the grade
test being kept modulo `m`), the cyclic palette at an even period `h` with the coupons at the legal residues and
its tags, and Section 44 (the tag period is `h = 2h_2`).

A cyclic presentation `C` at entry period `2^s` is read at entry period `2^(s+1)` with the same frame, field and
normalization and the tag period doubled (`doubledPresentation`). When the framed orders divide `2^s`, the grade test
of the local palette is the same at the two periods (`localPalette_doubled`), so the raw type, the tag-one words and
the value pass between the two presentations:

* `ResiduePalette.phaseLoosened_congr`: loosening at two periods with the same gcds gives the same palette;
* `localPalette_doubled`: the local palettes at `2^s` and `2^(s+1)` coincide when the framed orders divide `2^s`;
* `hasFiniteRawType_doubled`, `hasLocalTagOneWord_doubled`: the finite raw type and the tag-one words pass to the
  doubled presentation;
* `valueInFP_of_doubled`: **the cyclic value at `2^s` from the cyclic value at the doubled period**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted

/-- **Loosening at two periods with the same gcds gives the same palette.** -/
theorem _root_.SymPlGH.TwoSorted.ResiduePalette.phaseLoosened_congr {l r : ℕ} {P : Presentation l r}
    (R : ResiduePalette P) {a b : ℕ} (hl : R.leftOrder.gcd a = R.leftOrder.gcd b)
    (hr : R.rightOrder.gcd a = R.rightOrder.gcd b) : R.phaseLoosened a = R.phaseLoosened b := by
  unfold ResiduePalette.phaseLoosened
  congr 1 <;> (funext mark; first | rw [hl] | rw [hr])

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {s : ℕ}

/-- **The presentation read at the doubled entry period**: the same frame, field and normalization at entry period
`2^(s+1)`, with the tag period doubled. -/
def doubledPresentation (C : FramedCyclicPresentation D (2 ^ s)) : FramedCyclicPresentation D (2 ^ (s + 1)) where
  entryPositive := by positivity
  entryPeriodic i j := by rw [pow_succ, pow_mul, C.entryPeriodic, one_pow]
  tagPeriod := 2 * C.tagPeriod
  two_le := by have := C.two_le; omega
  even := even_two_mul _
  entryDivides := by rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul_left 2 C.entryDivides
  leftDivides := C.leftDivides.trans (dvd_mul_left _ _)
  rightDivides := C.rightDivides.trans (dvd_mul_left _ _)
  leftRoots mark x := (C.leftRoots mark x).imp_right fun h => by rw [pow_mul', h, one_pow]
  rightRoots mark y := (C.rightRoots mark y).imp_right fun h => by rw [pow_mul', h, one_pow]
  field := C.field
  embed := C.embed
  preserve := C.preserve
  root := C.root
  rootNonzero := C.rootNonzero
  readRoot := C.readRoot
  unitary := C.unitary

/-- **The local palettes at `2^s` and `2^(s+1)` coincide when the framed orders divide `2^s`**: the grade test runs
modulo the framed orders at both periods. -/
theorem localPalette_doubled (hfo : D.leftFramedOrder ∣ 2 ^ s ∧ D.rightFramedOrder ∣ 2 ^ s) :
    FramedCyclicPresentation.localPalette D (2 ^ s) = FramedCyclicPresentation.localPalette D (2 ^ (s + 1)) := by
  have two : 2 ^ s ∣ 2 ^ (s + 1) := pow_dvd_pow 2 (Nat.le_succ s)
  refine D.residuePalette.phaseLoosened_congr ?_ ?_
  · change D.leftFramedOrder.gcd (2 ^ s) = D.leftFramedOrder.gcd (2 ^ (s + 1))
    rw [Nat.gcd_eq_left hfo.1, Nat.gcd_eq_left (hfo.1.trans two)]
  · change D.rightFramedOrder.gcd (2 ^ s) = D.rightFramedOrder.gcd (2 ^ (s + 1))
    rw [Nat.gcd_eq_left hfo.2, Nat.gcd_eq_left (hfo.2.trans two)]

/-- **The finite raw type passes to the doubled presentation.** -/
theorem hasFiniteRawType_doubled (C : FramedCyclicPresentation D (2 ^ s))
    (hfo : D.leftFramedOrder ∣ 2 ^ s ∧ D.rightFramedOrder ∣ 2 ^ s) (finite : C.HasFiniteRawType) :
    (doubledPresentation C).HasFiniteRawType := by
  have h := C.finiteRawType_iff_local.mp finite
  rw [localPalette_doubled hfo] at h
  exact (doubledPresentation C).finiteRawType_iff_local.mpr h

/-- **The tag-one words pass to the doubled period.** -/
theorem hasLocalTagOneWord_doubled (hfo : D.leftFramedOrder ∣ 2 ^ s ∧ D.rightFramedOrder ∣ 2 ^ s)
    (tagOne : TwinPhaseCompletionData.HasLocalTagOneWord (FramedCyclicPresentation.localPalette D (2 ^ s))) :
    TwinPhaseCompletionData.HasLocalTagOneWord (FramedCyclicPresentation.localPalette D (2 ^ (s + 1))) := by
  rw [← localPalette_doubled hfo]
  exact tagOne

/-- **The cyclic value at `2^s` from the cyclic value at the doubled period** (for Theorem 15.1):
the cyclic query of `C`
reads at the local palette at `2^s`, which is the local palette at `2^(s+1)`, and every local query is a cyclic query
of the doubled presentation. -/
theorem valueInFP_of_doubled (C : FramedCyclicPresentation D (2 ^ s))
    (hfo : D.leftFramedOrder ∣ 2 ^ s ∧ D.rightFramedOrder ∣ 2 ^ s) (value : (doubledPresentation C).ValueInFP) :
    C.ValueInFP := by
  obtain ⟨back⟩ := (doubledPresentation C).exists_fromLocalFiniteQuery
  have local2 := back.fp_of_targetFP value
  rw [← localPalette_doubled hfo] at local2
  exact C.toLocalFiniteQuery.fp_of_targetFP local2

end SymPlGH.Evaluation.Odd
