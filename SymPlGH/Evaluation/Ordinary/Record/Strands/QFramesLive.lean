module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QAtomsLive

@[expose] public section

attribute [local simp] Function.swap

/-!
# Labelled frames of a type Q record with bit coordinates on the live coordinates

See Lemma 17.27.

The bit split of the restriction of a family to the live coordinates has an adjoint (`QSplitK.adjoint`), the bit split
of the restriction of the adjoint family (`QSplitK.liveAdjoint`). For the atoms whose families vanish off the tuples of
live letters, with tables of matrix parts in the range of the frames of the matrix parts, the padded atoms of type Q
have labelled frames with reflections in the graded frames of type Q of the whole fibre (`QTuplesF.atomFramesF`, from
`rel_padded_live`). The pure cups of type Q have their form in these frames when the fibre cups match the coordinates
with inverse grades and reversed tuples (`QTuplesF.pureCupFormF`), and with the atoms they have labelled frames with
reflections (`QTuplesF.capFramesF`); the graded frames are partial isometries onto their supports
(`QTuplesF.letter_proj_f`), and the supports are dual on the reversed wire when the coordinates of every letter have
partners on its dual (`QTuplesF.spF_dual`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

namespace LabelProp

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {Kc : KronCoords n J₀}
  {A : Type} {inp out : A → List (Fin n)}
  {Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx Kc.dim (out k)) (WordIdx Kc.dim (inp k)) ℂ} {C : QCoordsK Kc}

/-- **The bit split of the adjoint family**, with the conjugate transposed parts. -/
def QSplitK.adjoint (S : QSplitK Kc Ψk C) :
    QSplitK Kc (inp := out) (out := inp) (fun k a c => (Ψk k a c)ᴴ) C where
  M₀ k a c τ := (S.M₀ k a c τ)ᴴ
  Bt k a c τ := (S.Bt k a c τ)ᴴ
  hpair k a c := by
    rw [S.hpair, conjTranspose_sum]
    simp only [krW_conjTranspose]

/-- The restricted matrix part of the adjoint family at the interchanged paths is the conjugate transpose. -/
theorem QSplitK.adjoint_blk₀ (S : QSplitK Kc Ψk C) (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (h : EndsAgree p q) (τ : Fin 2) : S.adjoint.blk₀ k q p τ = (S.blk₀ k p q τ)ᴴ := by
  classical
  ext j i
  simp only [QSplitK.blk₀, QSplitK.adjoint, conjTranspose_apply, h.1, h.2]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · simp

section Live

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The Kronecker form of the adjoint family is the adjoint.** -/
theorem kronFam_adjoint (k : A) (a c : J₀) :
    kronFam Φ σ (inp := out) (out := inp) (fun k a c => (Ψ k a c)ᴴ) k a c = (kronFam Φ σ Ψ k a c)ᴴ := by
  simp only [kronFam, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

variable {Φ σ Ψ} (live : ∀ x, Fin (pdim Φ σ x) → Prop) [∀ x, DecidablePred (live x)]

/-- The restriction of the adjoint family to the live coordinates is the adjoint of the restriction. -/
theorem liveFam_kronFam_adjoint (k : A) (a c : J₀) :
    liveFam (fullCoords Φ σ) live (kronFam Φ σ (inp := out) (out := inp) (fun k a c => (Ψ k a c)ᴴ)) k a c =
      (liveFam (fullCoords Φ σ) live (kronFam Φ σ Ψ) k a c)ᴴ := by
  ext j i
  simp only [liveFam, kronFam_adjoint, conjTranspose_apply]

variable {C : QCoordsK (liveCoords (fullCoords Φ σ) live)}

include live in
/-- A family vanishing off the tuples of live letters has an adjoint vanishing off them. -/
theorem kronFam_adjoint_vanish
    (h : ∀ k a c j i, (¬ AllLive (fullCoords Φ σ) live (out k) j ∨ ¬ AllLive (fullCoords Φ σ) live (inp k) i) →
      kronFam Φ σ Ψ k a c j i = 0) :
    ∀ k a c j i, (¬ AllLive (fullCoords Φ σ) live (inp k) j ∨ ¬ AllLive (fullCoords Φ σ) live (out k) i) →
      kronFam Φ σ (inp := out) (out := inp) (fun k a c => (Ψ k a c)ᴴ) k a c j i = 0 := by
  intro k a c j i hji
  rw [kronFam_adjoint, conjTranspose_apply, h k a c i j hji.symm, star_zero]

end Live

end LabelProp

end SymPlGH.Evaluation.Ordinary.TypedRecord
