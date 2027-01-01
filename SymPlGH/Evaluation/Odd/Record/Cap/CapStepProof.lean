module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cap step

Lemmas 13.27 and 15.24 and Theorem 15.20.

The facts used by the cap step: the costate density of `(1_l ⊗ κ ⊗ 1_r) ; rest` is the state density of its
adjoint `(1_l ⊗ κ^* ⊗ 1_r) ∘ (rest)^*`, the insertion of `κ^*`, twisted by `g⁻¹`, into the cup state of `rest`
(`oadj_midOp`); the keys of the cap of the step (`capInputKeys_cap`) and the positions of the moved caps
(`capMoveTw_positions`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The value at the unit of the middle operation is the grown value at the unit of the map. -/
theorem atUnit_midOp (l r : List (Fin R.letters)) {u v : List (Fin R.letters)} (X : R.OMap u v) :
    atUnit (R.regAlgebra laws) (midOp laws l X r) = R.growOp laws l r (atUnit (R.regAlgebra laws) X) := by
  rw [midOp, atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid, R.loopMap_one, Matrix.mul_one,
    atUnit_otensor, R.tensorConj_eq_loop laws, atUnit_oid, R.extendRight_one, Matrix.one_mul]
  rfl

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.input k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

/-- A sum over a flattened list of positions is the sum of the sums over the parts. -/
theorem sum_map_flatMap {X : Type} (xs : List X) (pos : X → List ℕ) (f : ℕ → ZMod 2) :
    ((xs.flatMap pos).map f).sum = (xs.map fun x => ((pos x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- A nonzero block product has nonzero factors. -/
theorem blkProd_factor_ne_zero (P : ℕ → ℕ → ZMod 2) (bl : List ((List ℕ → ℂ) × List ℕ)) (idx : List ℕ)
    (h : blkProd P bl idx ≠ 0) : ∀ B ∈ bl, B.1 (B.2.map fun q => idx.getD q 0) ≠ 0 := by
  intro B hB h0
  unfold blkProd at h
  apply h
  rw [List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨B, hB, h0⟩), mul_zero]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
