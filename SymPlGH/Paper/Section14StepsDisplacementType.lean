module

public import SymPlGH.Paper.Section14StepsWireTypes
public import SymPlGH.Paper.Section14StepsOtherPassage
public import SymPlGH.Paper.Section14StepsOwnColour
public import SymPlGH.Paper.Section14StepsChannelBridgeVector

/-!
# A displacement wire as a wire type (Section 14.6, Lemma 14.17)

Let `𝕄` be a displacement wire of the left side such that, for odd `u, u'`, the array `κ` of the right colour
formed with the exponents `u, u'` carries `𝕄` into itself. Then:

* `passageArray_pass` : the passage of the own colour through `𝕄` is an array of orthogonal projections with
  sum `I` in every row and column;
* `passageArray_compression` : so is the passage of the right colour, the compressions of `κ` to `𝕄`;
* `dispType` : `𝕄` with these two passages is a wire type, passed by both colours (W2) (`dispType_isPassed`)
  and running from `u` to `u'` (`dispType_runsFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
variable (M : DisplacementWire A)

theorem passageArray_pass : PassageArray (StepsDisplacement.pass M) := by
  have hb := SymPlGH.Paper.StepsOwnColour.passM_blocks M
  exact ⟨fun z x => hb.hermitian z x, fun z x x' => hb.rowProduct z x x', fun z z' x => hb.columnProduct x z z',
    hb.rowSum, hb.columnSum⟩

variable {C : Matrix ι ι ℂ} {u u' : ℤ}

theorem sum_kap_row (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) (yh : ι) (X : Matrix ι ι ℂ) :
    ∑ y, kap C u u' yh y X = X := by
  simp only [kap]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Pp_sum_row hu hu, Matrix.one_mul]
  rw [Pp_sum_col hu' hu', Matrix.mul_one]

theorem sum_kap_col (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard) (y : ι) (X : Matrix ι ι ℂ) :
    ∑ yh, kap C u u' yh y X = X := by
  simp only [kap]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Pp_sum_row hu' hu', Matrix.mul_one]
  rw [← Finset.sum_mul, Pp_sum_col hu hu, Matrix.one_mul]

theorem compression_apply (yh y : ι) (g' g : Fin r) :
    compression M C u u' yh y g' g = tf (basis M g') (kap C u u' yh y (basis M g)) := rfl

theorem passageArray_compression [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    PassageArray (compression M C u u') := by
  have herm : ∀ yh y, (compression M C u u' yh y)ᴴ = compression M C u u' yh y := fun yh y => by
    ext g' g
    simp only [conjTranspose_apply, compression_apply]
    rw [kap_selfAdjoint, show star (tf (kap C u u' yh y (basis M g)) (basis M g')) =
      conj (tf (kap C u u' yh y (basis M g)) (basis M g')) from rfl, ← tf_conj]
  have col : ∀ yh y g, kap C u u' yh y (basis M g) = elt M (fun g' => compression M C u u' yh y g' g) :=
    fun yh y g => elt_of_mem M (hmem yh y g)
  have idem : ∀ yh y, compression M C u u' yh y * compression M C u u' yh y = compression M C u u' yh y :=
    fun yh y => by
    ext g'' g
    have e := congrArg (tf (basis M g'')) (kap_idem hu hu' yh y (basis M g))
    rw [col yh y g, exists_compression M hmem, tf_basis_elt, tf_basis_elt] at e
    simpa [Matrix.mul_apply, mulVec, dotProduct] using e
  have rowSum : ∀ yh, ∑ y, compression M C u u' yh y = 1 := fun yh => by
    ext g' g
    simp only [Matrix.sum_apply, compression_apply, Matrix.one_apply]
    rw [show (∑ y, tf (basis M g') (kap C u u' yh y (basis M g))) =
      tf (basis M g') (∑ y, kap C u u' yh y (basis M g)) by
        simp [tf, Matrix.mul_sum, trace_sum], sum_kap_row hu hu', tf_basis]
  have colSum : ∀ y, ∑ yh, compression M C u u' yh y = 1 := fun y => by
    ext g' g
    simp only [Matrix.sum_apply, compression_apply, Matrix.one_apply]
    rw [show (∑ yh, tf (basis M g') (kap C u u' yh y (basis M g))) =
      tf (basis M g') (∑ yh, kap C u u' yh y (basis M g)) by
        simp [tf, Matrix.mul_sum, trace_sum], sum_kap_col hu hu', tf_basis]
  refine ⟨herm, fun yh y y' => ?_, fun yh yh' y => ?_, rowSum, colSum⟩
  · by_cases h : y = y'
    · subst h; rw [idem, if_pos rfl]
    · rw [if_neg h]
      exact SymPlGH.Paper.StepsChannelBridge.blocks_orth (compression M C u u' yh) (herm yh) (idem yh)
        (rowSum yh) h
  · by_cases h : yh = yh'
    · subst h; rw [idem, if_pos rfl]
    · rw [if_neg h]
      exact SymPlGH.Paper.StepsChannelBridge.blocks_orth (fun i => compression M C u u' i y) (fun i => herm i y)
        (fun i => idem i y) (colSum y) h

variable (C u u')

/-- **A displacement wire of the left side as a wire type**: the own colour passes it by `P_{zx}[𝕄]`, the right
colour by the compressions of `κ` formed with the exponents `u, u'`. -/
def dispType : WireType ι where
  X := Fin r
  L := StepsDisplacement.pass M
  R := compression M C u u'

variable {C u u'}

theorem dispType_isPassed [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    (dispType M C u u').IsPassed :=
  ⟨passageArray_pass M, passageArray_compression M hu hu' hmem⟩

theorem dispType_runsFrom [Nonempty ι] (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (hmem : ∀ yh y g, kap C u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    RunsFrom C (dispType M C u u').L (dispType M C u u').R u u' :=
  runsFrom_of_mem M hu hu' hmem

end SymPlGH.Paper.StepsWireSystem
