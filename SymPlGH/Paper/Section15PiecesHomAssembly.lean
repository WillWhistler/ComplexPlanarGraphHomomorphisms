module

public import SymPlGH.Paper.Section15PiecesPassEquiv
public import SymPlGH.Paper.Section15PiecesHomDimension

/-!
# Counting and transporting a cut of a numbered piece
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Codes (FrobCodeFamily)
open scoped Matrix Kronecker

variable {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]

/-- The two conclusions of the count in the original, unpassed coordinates. -/
theorem regular_cut_and_onto (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (hAdj : ∀ x, (leftMulR A x)ᴴ = leftMulR A (regAlgStar A x))
    (hRAdj : ∀ x, ∃ y, (rightMulR A x)ᴴ = rightMulR A y)
    (P : RefPassage Λ Y ℂ) (hU : P.cinv = P.cᴴ)
    (ρ : (Λ → ℂ) → Matrix (Λ × Y) (Λ × Y) ℂ)
    (hρ : ∀ z, ρ z = SymPlGH.Evaluation.Odd.Record.passRightAct A P z)
    (G E : Matrix (Λ × Y) (Λ × Y) ℂ)
    (hG : G * G = G) (hE : E * E = E) (hg : Gᴴ = G) (he : Eᴴ = E)
    (hgc : ∀ z, G * ρ z = ρ z * G) (hec : ∀ z, E * ρ z = ρ z * E)
    (hEG : E * G = E) (sp : Λ → ℂ) (d : ℂ)
    (hptr : ∀ a b, ∑ j, passMatrix P G (j,a) (j,b) = d * leftMulR A sp a b)
    (hs : G * ρ sp = G)
    (J : Submodule ℂ (Matrix (Λ × Y) (Λ × Y) ℂ))
    (hj : ∀ T ∈ J, E * T = T ∧ T * E = T ∧ ∀ z, T * ρ z = ρ z * T)
    (hdim : (Module.finrank ℂ J : ℂ) = d * E.trace) :
    (∃ r, RegAlgCentral A r ∧ regAlgProd A r r = r ∧ regAlgStar A r = r ∧ G * ρ r = E) ∧
    (∀ T, T ∈ J ↔ E * T = T ∧ T * E = T ∧ ∀ z, T * ρ z = ρ z * T) := by
  have hc (T : Matrix (Λ × Y) (Λ × Y) ℂ) (ht : ∀ z, T * ρ z = ρ z * T) :
      RightLinearBlocks A (passMatrix P T) := by
    apply (passMatrix_rightLinear A P T).mpr
    intro z
    rw [← hρ, ht]
  have hG' : passMatrix P G * passMatrix P G = passMatrix P G := by rw [← passMatrix_mul, hG]
  have hE' : passMatrix P E * passMatrix P E = passMatrix P E := by rw [← passMatrix_mul, hE]
  have hEG' : passMatrix P E * passMatrix P G = passMatrix P E := by rw [← passMatrix_mul, hEG]
  have hs' : passMatrix P E * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulR A sp) = passMatrix P E := by
    have h : E * ρ sp = E := calc
      E * ρ sp = E * G * ρ sp := congrArg (· * ρ sp) hEG.symm
      _ = E := by rw [Matrix.mul_assoc, hs, hEG]
    rw [← passMatrix_act A P, ← hρ, ← passMatrix_mul, h]
  let K := J.map (passMatrix P).toLinearMap
  have hj' : ∀ T ∈ K, RightLinearBlocks A T ∧ passMatrix P E * T = T ∧ T * passMatrix P E = T := by
    rintro _ ⟨T, ht, rfl⟩
    obtain ⟨hl, hr, hT⟩ := hj T ht
    change RightLinearBlocks A (passMatrix P T) ∧ passMatrix P E * passMatrix P T = passMatrix P T ∧
      passMatrix P T * passMatrix P E = passMatrix P T
    rw [← passMatrix_mul, ← passMatrix_mul, hl, hr]
    exact ⟨hc T hT, rfl, rfl⟩
  have hd' : (Module.finrank ℂ K : ℂ) = d * (passMatrix P E).trace := by
    unfold K
    rw [LinearEquiv.finrank_map_eq, passMatrix_trace, hdim]
  constructor
  · apply exists_regular_cut A hA hmu hAdj hRAdj P hU ρ hρ G E he hec
    intro T ht
    have hm := rightHom_vanish_of_count A hA hmu hRAdj _ _ hG' hE'
      (by rw [← passMatrix_adj P hU, hg]) (by rw [← passMatrix_adj P hU, he])
      (hc G hgc) (hc E hec) hEG' sp d hptr hs' K hj' hd' _ (hc T ht)
    apply (passMatrix P).injective
    rw [passMatrix_mul, passMatrix_mul, map_sub, map_zero, hm]
  · intro T
    refine ⟨hj T, ?_⟩
    rintro ⟨hl, hr, hT⟩
    have htG : T * G = T := calc
      T * G = T * E * G := congrArg (· * G) hr.symm
      _ = T := by rw [Matrix.mul_assoc, hEG, hr]
    have hm : passMatrix P T ∈ K := by
      rw [← rightHomProj_eq_chart A hA hmu _ _ hG' hE' (hc G hgc) (hc E hec) hEG'
        sp d hptr hs' K hj' hd']
      apply ((rightHomProj_range A hA hmu _ _ hG' hE' (hc G hgc) (hc E hec)).2 _).mpr
      rw [← passMatrix_mul, ← passMatrix_mul, hl, htG]
      exact ⟨hc T hT, rfl, rfl⟩
    obtain ⟨U, hu, heq⟩ := hm
    rwa [← (passMatrix P).injective (show passMatrix P U = passMatrix P T from heq)]

end SymPlGH.Paper.Section15Steps

