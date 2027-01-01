module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitConfig
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitLiveLaws

/-!
# The port laws with letter operators on the fibre and between projectors

See Lemma 17.27.

The port laws with letter operators `G` for the generators and `Z` for the parity (`GHolds`) pass to a matrix between
operators by position commuting with `G` and `Z` at every position (`GGenComm`, `gHolds_between`). A port law of a
fibre map with the letter operators read through the letter columns (`GSHolds`) is a port law of its Kronecker form
when the letter operators keep the labels (`gHolds_of_gsHolds`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

section Generic

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀)
  (G : Bool → ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ) (Z : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)

/-- **A letter operator commuting with the letter operators of the generators and the parity.** -/
def GLetterComm (M : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ) : Prop :=
  ∀ x, (∀ P : Bool, M x * G P x = G P x * M x) ∧ M x * Z x = Z x * M x

/-- **A family by position commuting with the letter operators** at every position and letter. -/
def GGenComm (F : PosFam K.dim) : Prop := ∀ k, GLetterComm K G Z (F k)

variable {K G Z}

/-- A position operator concentrated at one position commutes with the generator. -/
theorem posOp_single_gComm {F : PosFam K.dim} (hF : GGenComm K G Z F) (w : List (Fin n)) (m : ℕ) (P : Bool) :
    posOp w (PosFam.single m (G P)) * posOp w F = posOp w F * posOp w (PosFam.single m (G P)) :=
  posOp_single_comm' _ (fun k x => (hF k x).1 P) w m

/-- The selected single position operator commutes with the generator. -/
theorem zSingle_gComm {F : PosFam K.dim} (hF : GGenComm K G Z F) (w : List (Fin n)) (z : Bool) (m : ℕ) :
    (if z then posOp w (PosFam.single m Z) else 1) * posOp w F =
      posOp w F * (if z then posOp w (PosFam.single m Z) else 1) := by
  cases z
  · simp
  · exact posOp_single_comm' _ (fun k x => (hF k x).2) w m

/-- **The port laws with letter operators pass to a matrix between operators commuting with them.** -/
theorem gHolds_between {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ)
    {Go Gi : PosFam K.dim} (hGo : GGenComm K G Z Go) (hGi : GGenComm K G Z Gi) (r : QRel)
    (h : GHolds K G Z X r) : GHolds K G Z (posOp wo Go * X * posOp wi Gi) r := by
  cases r with
  | comm P Q e z m m' =>
    have h' : posOp wo (PosFam.single m (G P)) * X =
        iPow e • (X * posOp wi (PosFam.single m' (G Q)) * (if z then posOp wi (PosFam.single m' Z) else 1)) := h
    show _ * (posOp wo Go * X * posOp wi Gi) = iPow e • ((posOp wo Go * X * posOp wi Gi) * _ * _)
    rw [mul_between (posOp_single_gComm hGo wo m P), h',
      between_mul (posOp_single_gComm hGi wi m' Q).symm, between_mul (zSingle_gComm hGi wi z m').symm]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  | out P Q e m m' =>
    have h' : posOp wo (PosFam.single m (G P)) * X = iPow e • (posOp wo (PosFam.single m' (G Q)) * X) := h
    show _ * (posOp wo Go * X * posOp wi Gi) = iPow e • (_ * (posOp wo Go * X * posOp wi Gi))
    rw [mul_between (posOp_single_gComm hGo wo m P), mul_between (posOp_single_gComm hGo wo m' Q), h']
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  | inn P Q e m m' =>
    have h' : X * posOp wi (PosFam.single m (G P)) = iPow e • (X * posOp wi (PosFam.single m' (G Q))) := h
    show (posOp wo Go * X * posOp wi Gi) * _ = iPow e • ((posOp wo Go * X * posOp wi Gi) * _)
    rw [between_mul (posOp_single_gComm hGi wi m P).symm, between_mul (posOp_single_gComm hGi wi m' Q).symm, h']
    simp only [Matrix.mul_smul, Matrix.smul_mul]

end Generic

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  (G : Bool → ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
  (Z : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)

/-- The parity at the input port of a port law with letter operators, read through the letter columns. -/
def zShapeG (wi : List (Fin n)) (z : Bool) (m' : ℕ) (a c : J₀) :
    Matrix (Φ.Idx (ofList σ wi) a c) (Φ.Idx (ofList σ wi) a c) ℂ :=
  if z then shapeAt Φ σ (colBlocks Φ σ Z) wi m' a c else 1

/-- **A port law of a fibre map with letter operators** read through the letter columns. -/
def GSHolds {wo wi : List (Fin n)} {a c : J₀} (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) :
    QRel → Prop
  | .comm P Q e z m m' => shapeAt Φ σ (colBlocks Φ σ (G P)) wo m a c * Ψ =
      iPow e • (Ψ * shapeAt Φ σ (colBlocks Φ σ (G Q)) wi m' a c * zShapeG Φ σ Z wi z m' a c)
  | .out P Q e m m' => shapeAt Φ σ (colBlocks Φ σ (G P)) wo m a c * Ψ =
      iPow e • (shapeAt Φ σ (colBlocks Φ σ (G Q)) wo m' a c * Ψ)
  | .inn P Q e m m' => Ψ * shapeAt Φ σ (colBlocks Φ σ (G P)) wi m a c =
      iPow e • (Ψ * shapeAt Φ σ (colBlocks Φ σ (G Q)) wi m' a c)

variable {Φ σ G Z}

/-- The Kronecker embedding times a label-preserving family at one position. -/
theorem kron_mul_zSingle (hZ : ∀ x s s', Z x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    {wo wi : List (Fin n)} (z : Bool) (m' : ℕ) (a c : J₀)
    (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) :
    kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ * (if z then posOp wi (PosFam.single m' Z) else 1) =
      kronAt Φ σ wo a c * (Ψ * zShapeG Φ σ Z wi z m' a c) * (kronAt Φ σ wi a c)ᴴ := by
  cases z
  · simp [zShapeG]
  · simp only [zShapeG, ↓reduceIte]
    exact kron_mul_posOp Z hZ m' a c Ψ

/-- **A port law of a fibre map with letter operators keeping the labels is a port law of its Kronecker form.** -/
theorem gHolds_of_gsHolds (hG : ∀ P x s s', G P x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hZ : ∀ x s s', Z x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') {wo wi : List (Fin n)} {a c : J₀}
    (Ψ : Matrix (Φ.Idx (ofList σ wo) a c) (Φ.Idx (ofList σ wi) a c) ℂ) (r : QRel) (h : GSHolds Φ σ G Z Ψ r) :
    GHolds (fullCoords Φ σ) G Z (kronAt Φ σ wo a c * Ψ * (kronAt Φ σ wi a c)ᴴ) r := by
  cases r with
  | comm P Q e z m m' =>
    show _ = iPow e • (_ * _ * _)
    rw [posOp_mul_kron _ (hG P), kron_mul_posOp _ (hG Q), kron_mul_zSingle hZ, h]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  | out P Q e m m' =>
    show _ = iPow e • _
    rw [posOp_mul_kron _ (hG P), posOp_mul_kron _ (hG Q), h]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  | inn P Q e m m' =>
    show _ = iPow e • _
    rw [kron_mul_posOp _ (hG P), kron_mul_posOp _ (hG Q), h]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

end Fibre

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
