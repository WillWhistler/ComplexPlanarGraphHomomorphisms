module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords

/-!
# The fibre blocks of a family in Kronecker coordinates from its entries at fitting tuples

See Lemma 17.27.

A fibre block of a family of a labelled fibre in Kronecker coordinates vanishes when the Kronecker form of the family
at the end labels of the input path vanishes on the coordinate tuples fitting the two paths (`fibreBlkK_kronFam_zero`):
the form in which the laws of the guarded roles state that the tag blocks vanish off the law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Odd.Record
open Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **A fibre block vanishes** when the Kronecker form at the end labels of the input path vanishes on the tuples
fitting the two paths. -/
theorem fibreBlkK_kronFam_zero (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (h : ∀ o i, LabelsFit Φ σ (out k) q o → LabelsFit Φ σ (inp k) p i →
      (kronAt Φ σ (out k) (p 0) (p (Fin.last _)) * Ψ k (p 0) (p (Fin.last _)) *
        (kronAt Φ σ (inp k) (p 0) (p (Fin.last _)))ᴴ) o i = 0) :
    fibreBlkK (fullCoords Φ σ) (kronFam Φ σ Ψ) k p q = 0 := by
  classical
  rw [fibreBlkK_full]
  ext o i
  unfold fibreBlkΨ
  by_cases hf : LabelsFit Φ σ (out k) q o ∧ LabelsFit Φ σ (inp k) p i
  · simp only [hf, and_self, ↓reduceIte, Matrix.zero_apply]
    exact h o i hf.1 hf.2
  · simp only [hf, ↓reduceIte, Matrix.zero_apply]

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
