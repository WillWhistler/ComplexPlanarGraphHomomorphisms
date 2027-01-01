module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Evaluation.Odd.Codes.FrobFramePassage
public import SymPlGH.Even.Direct.LetterCoordinates

/-!
# A resolution of the regular frame with algebraic coordinates

Lemma 15.23 (the entries of the datum lie in a number field), Section 13.

When the codes and the crossings of a family of Frobenius codes have algebraic entries, so does the projection of its
regular frame, and orthonormal coordinates of its range can be chosen with algebraic entries
(`Coords.exists_frameResolution_algebraic`, from `exists_algebraicRangeChart`). On a resolution with algebraic
coordinates the resolved frame has algebraic entries (`FrameResolution.toSlotFrame_algebraic`), and so have the
passages of the regular frame through carriers with algebraic passages (`FrameResolution.carrierLetters_algebraic`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}

namespace Coords

variable (C : F.Coords)

/-- **A resolution of the regular frame with algebraic coordinates** (Section 13 and Lemma 15.23):
for codes and crossings
with algebraic entries. -/
theorem exists_frameResolution_algebraic (hF : F.Algebraic) :
    ∃ k, ∃ R : C.FrameResolution k, ∀ a i, IsAlgebraic ℚ (R.ι a i) := by
  obtain ⟨k₀, ι₀, iso₀, range₀⟩ := hermitianProjection_coordinates C.frameCode.P C.frameCode.idem C.frameCode.adj
  obtain ⟨S, _, _, J, isoJ, rangeJ, algJ⟩ :=
    SymPlGH.Record.Direct.exists_algebraicRangeChart ι₀ iso₀ (by rw [range₀]; exact C.frameCode_P_algebraic hF)
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, ⟨J.submatrix id e.symm, ?_, ?_⟩, fun a i => algJ a (e.symm i)⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, isoJ, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.symm.bijective, submatrix_id_id, rangeJ, range₀]

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- **The resolved frame of a resolution with algebraic coordinates has algebraic entries** (for
Lemma 15.17): the product,
the unit and the slot action, compressions of the full product, the full unit and the slot exchanges. -/
theorem toSlotFrame_algebraic (hF : F.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i)) :
    R.toSlotFrame.Algebraic where
  mul i p := by
    show IsAlgebraic ℚ (C.compMul R.ι i p)
    rw [R.compMul_eq_fullMul]
    exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hι)
      (C.fullMul_algebraic hF)) (SymPlGH.AlgEntries.kronecker hι hι) i p
  unit i := by
    show IsAlgebraic ℚ (C.compUnit R.ι i ())
    rw [R.compUnit_eq_fullUnit]
    exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hι) (C.fullUnit_algebraic hF) i ()
  α g i j := by
    rw [R.toSlotFrame_α, R.α_eq]
    exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose hι)
      (C.exchMat_algebraic hF _)) hι i j

/-- **The passage of the regular frame through a carrier with algebraic passages has algebraic entries**, in
algebraic coordinates. -/
theorem carrierPass_algebraic {Y : Type} [Fintype Y] [DecidableEq Y] (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i))
    (V : F.Carrier Y) (hV : V.Algebraic) : ∀ p q, IsAlgebraic ℚ (R.carrierPass V p q) :=
  SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul
    (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one (SymPlGH.AlgEntries.conjTranspose hι))
    (V.cable_algebraic hV C.frameWord)) (SymPlGH.AlgEntries.kronecker hι SymPlGH.AlgEntries.one)

/-- **The letters of carriers with algebraic passages have algebraic passages** (Section 15), in
algebraic coordinates. -/
theorem carrierLetters_algebraic (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i)) {letters : ℕ} {dim : Fin letters → ℕ}
    (Vs : ∀ a, F.Carrier (Fin (dim a))) (hV : ∀ a, (Vs a).Algebraic) : (R.carrierLetters Vs).Algebraic :=
  fun a => R.carrierPass_algebraic hι (Vs a) (hV a)

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
