module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitGenLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs

/-!
# The port laws with a twisted generator between projectors

See Lemma 17.27.

An operator by position is a multiple of another when the two families agree off one position of the word and are
multiples there (`posOp_smul_at`). So a letter operator at one position passes a projector by position up to a scalar
when it does at the letter of that position (`posOp_single_mul_posOp`). A port law of a matrix with a twisted
generator at one port passes to the matrix between two projectors by position as the law with the untwisted generator
and the scalar of the twist, when the twisted generator is a multiple of the untwisted one on the range of the
projector at that port and the projector at the other port commutes with the generators (`gHolds_twist_out`,
`gHolds_twist_in`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Kronecker

section PosOp

variable {n : ℕ} {dim : Fin n → ℕ}

end PosOp

section Twist

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀}
  {G : Bool → ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ} {Z : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ}

/-- **A commuting port law with a twisted generator at the output passes between projectors** as the law with the
untwisted generator and the scalar of the twist: the matrix is `Ko * Y₀`, the twisted generator `Gt` at the output port
is a multiple of the untwisted one on the range of the output projector after `Ko` (`hFo`), and the input projector
commutes with the generators and the parity (`hFi`). -/
theorem gHolds_twist_out {wo wi : List (Fin n)} {X : Type} [Fintype X] (Ko : Matrix (WordIdx K.dim wo) X ℂ)
    (Y₀ : Matrix X (WordIdx K.dim wi) ℂ) (Fo Fi : PosFam K.dim) (Gt : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)
    (P Q : Bool) (e e' : Fin 4) (z : Bool) (m m' : ℕ)
    (hY : posOp wo (PosFam.single m Gt) * (Ko * Y₀) =
      iPow e • (Ko * Y₀ * posOp wi (PosFam.single m' (G Q)) * (if z then posOp wi (PosFam.single m' Z) else 1)))
    (hFo : posOp wo (PosFam.single m (G P)) * posOp wo Fo * Ko =
      iPow e' • (posOp wo Fo * posOp wo (PosFam.single m Gt) * Ko))
    (hFi : GGenComm K G Z Fi) :
    GHolds K G Z (posOp wo Fo * (Ko * Y₀) * posOp wi Fi) (.comm P Q (e' + e) z m m') := by
  have h1 := posOp_single_gComm hFi wi m' Q
  have h2 := zSingle_gComm hFi wi z m'
  show posOp wo (PosFam.single m (G P)) * (posOp wo Fo * (Ko * Y₀) * posOp wi Fi) =
    iPow (e' + e) • (posOp wo Fo * (Ko * Y₀) * posOp wi Fi * posOp wi (PosFam.single m' (G Q)) *
      (if z then posOp wi (PosFam.single m' Z) else 1))
  have e1 : posOp wo (PosFam.single m (G P)) * (posOp wo Fo * (Ko * Y₀) * posOp wi Fi) =
      posOp wo (PosFam.single m (G P)) * posOp wo Fo * Ko * Y₀ * posOp wi Fi := by
    simp only [Matrix.mul_assoc]
  rw [e1, hFo, Matrix.smul_mul, Matrix.smul_mul]
  have e2 : posOp wo Fo * posOp wo (PosFam.single m Gt) * Ko * Y₀ * posOp wi Fi =
      posOp wo Fo * (posOp wo (PosFam.single m Gt) * (Ko * Y₀)) * posOp wi Fi := by
    simp only [Matrix.mul_assoc]
  rw [e2, hY, iPow_add, mul_smul]
  congr 1
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [h2, ← Matrix.mul_assoc (posOp wi (PosFam.single m' (G Q))), h1, Matrix.mul_assoc]

/-- **A port law at the input with a twisted generator passes between projectors** as the law with the untwisted
generator and the scalar of the twist: the matrix is `Y₀ * Kiᴴ`, the first generator commutes with the input projector
(`hFi`), and the twisted second one `Gt` is a multiple of the untwisted one on the range of the input projector before
`Kiᴴ` (`hFi'`). -/
theorem gHolds_twist_in {wo wi : List (Fin n)} {X : Type} [Fintype X] (Y₀ : Matrix (WordIdx K.dim wo) X ℂ)
    (Ki : Matrix (WordIdx K.dim wi) X ℂ) (Fo Fi : PosFam K.dim) (Gt : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)
    (P Q : Bool) (e e' : Fin 4) (m m' : ℕ)
    (hY : Y₀ * Kiᴴ * posOp wi (PosFam.single m (G P)) = iPow e • (Y₀ * Kiᴴ * posOp wi (PosFam.single m' Gt)))
    (hFi' : Kiᴴ * posOp wi (PosFam.single m' Gt) * posOp wi Fi =
      iPow e' • (Kiᴴ * posOp wi Fi * posOp wi (PosFam.single m' (G Q))))
    (hFi : GGenComm K G Z Fi) :
    GHolds K G Z (posOp wo Fo * (Y₀ * Kiᴴ) * posOp wi Fi) (.inn P Q (e' + e) m m') := by
  have h1 := posOp_single_gComm hFi wi m P
  show posOp wo Fo * (Y₀ * Kiᴴ) * posOp wi Fi * posOp wi (PosFam.single m (G P)) =
    iPow (e' + e) • (posOp wo Fo * (Y₀ * Kiᴴ) * posOp wi Fi * posOp wi (PosFam.single m' (G Q)))
  have e1 : posOp wo Fo * (Y₀ * Kiᴴ) * posOp wi Fi * posOp wi (PosFam.single m (G P)) =
      posOp wo Fo * (Y₀ * Kiᴴ * posOp wi (PosFam.single m (G P))) * posOp wi Fi := by
    rw [Matrix.mul_assoc _ (posOp wi Fi), ← h1]
    simp only [Matrix.mul_assoc]
  rw [e1, hY, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : posOp wo Fo * (Y₀ * Kiᴴ * posOp wi (PosFam.single m' Gt)) * posOp wi Fi =
      posOp wo Fo * Y₀ * (Kiᴴ * posOp wi (PosFam.single m' Gt) * posOp wi Fi) := by
    simp only [Matrix.mul_assoc]
  rw [e2, hFi', iPow_add, mul_smul]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [smul_comm]

end Twist

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
