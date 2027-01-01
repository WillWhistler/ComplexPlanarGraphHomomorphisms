module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts

/-!
# The entries of the sector-blind matrix parts are images of field elements

Lemma 17.27 (type Q).

Every entry of the sector-blind matrix part of an atom is the entry of the matrix part of the bit split at its twist
(`ofBlocks_M₀_eq_blind`), so it is the image of a field element when the matrix parts of the bit split are
(`blindM_mem_range`): the hypothesis `hincl` of the letters read off the roles, from the hypothesis `hcov` of the
tables of the matrix parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  {K : KronCoords n J₀} {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ}
  {C : QCoordsK K}
  {Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ}
  {τOf : ∀ k (_ _ : J₀), WordIdx C.dim₀ (out k) → WordIdx C.dim₀ (inp k) → Fin 2}

/-- **The entries of the sector-blind matrix part are images of field elements** when the matrix parts of the bit
split are. -/
theorem blindM_mem_range {F : Type} [Ring F] (κ : F →+* ℂ) (h : BitBlocks K Ψk C Bt τOf)
    (hcov : ∀ k (a c : J₀) τ j i, (QSplitK.ofBlocks h).M₀ k a c τ j i ∈ κ.range) (k : A) (a c : J₀)
    (j : WordIdx C.dim₀ (out k)) (i : WordIdx C.dim₀ (inp k)) :
    ∃ c' : F, κ c' = blindM Ψk Bt τOf k a c j i := by
  have e := hcov k a c (τOf k a c j i) j i
  rw [ofBlocks_M₀_eq_blind Bt τOf h k a c _ j i, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at e
  exact e

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
