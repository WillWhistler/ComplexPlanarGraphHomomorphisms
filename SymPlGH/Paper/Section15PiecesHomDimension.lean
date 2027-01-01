module

public import SymPlGH.Paper.Section15PiecesHomTrace
public import SymPlGH.Paper.Section15PiecesHomRange
public import SymPlGH.Paper.Section15PiecesCentralSeparation

/-!
# The Hom count and vanishing for complementary cuts
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- The partial trace of the source computes the dimension of the Hom space.
A chart inside the two-sided corner attaining that count therefore fills the
whole Hom space from `G` to `E`. -/
theorem rightHomProj_eq_chart (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (G E : Matrix (Y × Λ) (Y × Λ) ℂ) (hG : G * G = G) (hE : E * E = E)
    (hgc : RightLinearBlocks A G) (hec : RightLinearBlocks A E) (hEG : E * G = E)
    (sp : Λ → ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (j,a) (j,b) = d * leftMulR A sp a b)
    (hs : E * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A sp) = E)
    (J : Submodule ℂ (Matrix (Y × Λ) (Y × Λ) ℂ))
    (hj : ∀ T ∈ J, RightLinearBlocks A T ∧ E * T = T ∧ T * E = T)
    (hdim : (Module.finrank ℂ J : ℂ) = d * E.trace) :
    LinearMap.range (rightHomProj A G E) = J := by
  obtain ⟨hid, hr⟩ := rightHomProj_range A hA hmu G E hG hE hgc hec
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro T hT
    obtain ⟨ht, hl, ht'⟩ := hj T hT
    refine (hr T).mpr ⟨ht, hl, ?_⟩
    calc T * G = T * E * G := congrArg (· * G) ht'.symm
         _ = T := by rw [Matrix.mul_assoc, hEG, ht']
  · have htr := trace_rightHomProj A hmu G E sp d hptr hs
    rw [((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hid).trace] at htr
    exact_mod_cast hdim.trans htr.symm

/-- At equality in the dimension count, there is no right-linear map between
the two complementary cuts. -/
theorem rightHom_vanish_of_count (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hRAdj : ∀ x, ∃ y, (rightMulR A x)ᴴ = rightMulR A y)
    (G E : Matrix (Y × Λ) (Y × Λ) ℂ) (hG : G * G = G) (hE : E * E = E)
    (hg : Gᴴ = G) (he : Eᴴ = E)
    (hgc : RightLinearBlocks A G) (hec : RightLinearBlocks A E) (hEG : E * G = E)
    (sp : Λ → ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, G (j,a) (j,b) = d * leftMulR A sp a b)
    (hs : E * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A sp) = E)
    (J : Submodule ℂ (Matrix (Y × Λ) (Y × Λ) ℂ))
    (hj : ∀ T ∈ J, RightLinearBlocks A T ∧ E * T = T ∧ T * E = T)
    (hdim : (Module.finrank ℂ J : ℂ) = d * E.trace)
    (T : Matrix (Y × Λ) (Y × Λ) ℂ) (ht : RightLinearBlocks A T) :
    (G-E) * T * E = 0 := by
  have ht' : RightLinearBlocks A Tᴴ := by
    intro z
    obtain ⟨y, hy⟩ := hRAdj z
    apply Matrix.conjTranspose_injective
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hy]
    exact (ht y).symm
  have hGE : G * E = E := by
    simpa only [Matrix.conjTranspose_mul, hg, he] using congrArg Matrix.conjTranspose hEG
  have hh : E * Tᴴ * G ∈ J := by
    rw [← rightHomProj_eq_chart A hA hmu G E hG hE hgc hec hEG sp d hptr hs J hj hdim]
    refine ((rightHomProj_range A hA hmu G E hG hE hgc hec).2 _).mpr
      ⟨(hec.mul ht').mul hgc, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE]
    · rw [Matrix.mul_assoc _ G G, hG]
  have hh' := (hj _ hh).2.2
  rw [Matrix.mul_assoc _ G E, hGE] at hh'
  apply Matrix.conjTranspose_injective
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, hg, he,
    ← Matrix.mul_assoc, Matrix.mul_sub, hh', sub_self, Matrix.conjTranspose_zero]

end SymPlGH.Paper.Section15Steps

