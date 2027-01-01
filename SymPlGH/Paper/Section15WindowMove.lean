module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut
public import SymPlGH.Evaluation.Odd.Record.TermSlotMove
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwist
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceProjReaders

/-!
# The window operators of moved labellings

A slot permutation `g` acts on the reference by the algebra automorphism `α_g`; the passages
intertwine it, and the caps act as the identity on the reference. Moving the labels of a record
expression by `g` (the slot labels conjugated, the reader slots moved) moves its term by `α_g`
(`RecordDatum.termOf_movedLabels`). Here the same is carried to the window operators before the
caps: the window operator at the cut `α_g z` of a labelling is the twist by `α_g` of the window
operator at `z` of the labelling moved by `g⁻¹` (`spineWin_slot`), so the traces of products of
window operators at moved cuts are those at the cuts for the moved labellings
(`trace_spineWin_slot`). This is how the second test of Lemma 15.23 at a pair of cuts under one
slot translate of the corner is carried to a pair of cuts under the corner.

* `sandwich_kron_slot`, `slotTwist_sandwich`: placing between identities commutes with `α_g`;
* `cutMat_slot`: `L_{α_g z} = α_g L_z α_g⁻¹` on the unit word;
* `kernYAt_slot`, `layerWin_slot`: the bent prefix and the window operator of a node twist;
* `spinePrefixLabels_moved`, `termX_moved`: the labels and the value of a prefix move;
* `spineWin_slot`, `trace_spineWin_slot`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **`α_g` placed between identities** is `α_g` on the whole word: the passage of `l` intertwines
`α_g`. -/
theorem sandwich_kron_slot (g : R.Perms) (l r u : List (Fin R.letters)) :
    R.sandwich laws l r (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      R.slotAction g ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (l ++ (u ++ r))) (WordIdx R.letterDim (l ++ (u ++ r))) L.K) := by
  unfold sandwich
  rw [extendRight_kronOne, kronOne_submatrix, loopMap_kronOne _ _ (R.slotComm_word laws g l), kronOne_submatrix]

/-- **Placing between identities commutes with the slot twist.** -/
theorem slotTwist_sandwich (g : R.Perms) (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.sandwich laws l r (slotTwist g X) = slotTwist g (R.sandwich laws l r X) := by
  unfold slotTwist
  rw [← sandwich_kron_slot laws g l r v, ← sandwich_kron_slot laws g⁻¹ l r u, sandwich_mul, sandwich_mul]

include laws in
/-- **`L_{α_g z} = α_g L_z α_g⁻¹`** on the unit word. -/
theorem cutMat_slot (g : R.Perms) (z : R.Reg → L.K) :
    R.cutMat (R.slotAction g *ᵥ z) = slotTwist g (R.cutMat z) := by
  unfold slotTwist
  rw [cutMat_eq_kron, cutMat_eq_kron, kron_one_mul_kron_one, kron_one_mul_kron_one, slotAction_conj_leftMul laws]

include laws in
/-- The twist by `α_g` undoes the twist by `α_g⁻¹`. -/
theorem slotTwist_slotTwist_inv (g : R.Perms) {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y]
    [DecidableEq Y] (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : slotTwist g (slotTwist g⁻¹ X) = X := by
  unfold slotTwist
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)), kron_one_mul_kron_one,
    R.slotAction_mul_inv laws, Matrix.one_kronecker_one, Matrix.one_mul, inv_inv, kron_one_mul_kron_one,
    R.slotAction_mul_inv laws, Matrix.one_kronecker_one, Matrix.mul_one]

include laws in
/-- The trace of a twisted square matrix is its trace. -/
theorem trace_slotTwist (g : R.Perms) {V : Type} [Fintype V] [DecidableEq V] (X : Matrix (R.Reg × V) (R.Reg × V) L.K) :
    Matrix.trace (slotTwist g X) = Matrix.trace X := by
  unfold slotTwist
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, kron_one_mul_kron_one, R.slotAction_inv_mul laws,
    Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The caps around a layer are kept by the slot twist.** -/
theorem capsAround_slotTwist (g : R.Perms) (l u r : List (Fin R.letters)) {V : Type} [Fintype V] [DecidableEq V]
    (X : Matrix (R.Reg × WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r))) (R.Reg × V) L.K) :
    R.capsAround l u r * slotTwist g X = slotTwist g (R.capsAround l u r * X) := by
  unfold slotTwist
  simp only [← Matrix.mul_assoc]
  rw [capsAround_mul_kron]

/-- **The bent prefix of a cap layer twists**: at the cut `α_g z`, the bent prefix of the twisted
map is the twist of the bent prefix at `z`. -/
theorem kernYAt_slot (g : R.Perms) (z : R.Reg → L.K) (l u r : List (Fin R.letters))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.kernYAt laws (R.slotAction g *ᵥ z) l u r (slotTwist g A) = slotTwist g (R.kernYAt laws z l u r A) := by
  unfold kernYAt
  rw [cutMat_slot laws, ← slotTwist_mul laws, slotTwist_sandwich laws, capsAround_slotTwist]

/-- **The window operator of a node twists.** -/
theorem layerWin_slot (g : R.Perms) (z : R.Reg → L.K) :
    ∀ {u v : List (Fin R.letters)} (m : Expr R.signature u v)
      (A : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K),
      R.layerWin laws (R.slotAction g *ᵥ z) m (slotTwist g A) = slotTwist g (R.layerWin laws z m A)
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), A => by
    simp only [layerWin]
    rw [kernYAt_slot laws, ← slotTwist_adj laws, ← slotTwist_mul laws]
    rfl
  | _, _, .coupon _, A => by simp [layerWin, slotTwist]
  | _, _, .id _, A => by simp [layerWin, slotTwist]
  | _, _, .read _, A => by simp [layerWin, slotTwist]
  | _, _, .comp _ _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.coupon _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.id _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.read _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.comp _ _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.coupon _) _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.read _) _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.comp _ _) _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.tensor _ _) _) _, A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.id _) _) (.coupon _), A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.id _) _) (.read _), A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.id _) _) (.comp _ _), A => by simp [layerWin, slotTwist]
  | _, _, .tensor (.tensor (.id _) _) (.tensor _ _), A => by simp [layerWin, slotTwist]

/-- **The labels of a prefix of moved labels are the moved labels of the prefix.** -/
theorem spinePrefixLabels_moved (x : R.Perms) :
    ∀ {u v : List (Fin R.letters)} (c : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ),
      R.spinePrefixLabels c (VerificationInput.movedLabels x c ℓ) j =
        VerificationInput.movedLabels x (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j)
  | _, _, .comp _ rest, ℓ, j + 1 => by
    show (_, _, R.spinePrefixLabels rest (VerificationInput.movedLabels x rest ℓ.2.2) j) = _
    rw [spinePrefixLabels_moved x rest ℓ.2.2 j]
    rfl
  | _, _, .comp _ _, _, 0 => rfl
  | _, _, .coupon _, _, 0 => rfl
  | _, _, .coupon _, _, _ + 1 => rfl
  | _, _, .id _, _, 0 => rfl
  | _, _, .id _, _, _ + 1 => rfl
  | _, _, .read _, _, 0 => rfl
  | _, _, .read _, _, _ + 1 => rfl
  | _, _, .tensor _ _, _, 0 => rfl
  | _, _, .tensor _ _, _, _ + 1 => rfl

/-- **The value at the unit of the term of moved labels is the moved value.** -/
theorem termX_moved (x : R.Perms) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.termX laws e (VerificationInput.movedLabels x e ℓ) = slotTwist x (R.termX laws e ℓ) := by
  show atUnit (R.regAlgebra laws) (RecordDatum.termOf R laws e (VerificationInput.movedLabels x e ℓ)) = _
  rw [R.termOf_movedLabels laws, atUnit_moveRef]
  rfl

/-- **The window operator at a moved cut**: before the `n`-th node of a record expression, the
window operator at `α_g z` is the twist by `α_g` of the window operator at `z` of the labelling
moved by `g⁻¹`. -/
theorem spineWin_slot (g : R.Perms) (z : R.Reg → L.K) (e : Expr R.signature [] [])
    (ℓ : Expr.Labels R.Perms R.readerCount e) (n : ℕ) :
    R.spineWin laws (R.slotAction g *ᵥ z) e ℓ n =
      slotTwist g (R.spineWin laws z e (VerificationInput.movedLabels g⁻¹ e ℓ) n) := by
  unfold spineWin
  rw [spinePrefixLabels_moved, termX_moved, ← layerWin_slot laws, slotTwist_slotTwist_inv laws]

/-- **The pairing of window operators at moved cuts**: the trace of the product of the window
operators of two labellings at `α_g z` and `α_g z'` is the trace for the labellings moved by `g⁻¹`
at `z` and `z'`. -/
theorem trace_spineWin_slot (g : R.Perms) (z z' : R.Reg → L.K) (e : Expr R.signature [] [])
    (ℓ ℓ' : Expr.Labels R.Perms R.readerCount e) (n : ℕ) :
    Matrix.trace (R.spineWin laws (R.slotAction g *ᵥ z) e ℓ n * R.spineWin laws (R.slotAction g *ᵥ z') e ℓ' n) =
      Matrix.trace (R.spineWin laws z e (VerificationInput.movedLabels g⁻¹ e ℓ) n *
        R.spineWin laws z' e (VerificationInput.movedLabels g⁻¹ e ℓ') n) := by
  rw [spineWin_slot laws, spineWin_slot laws, ← slotTwist_mul laws, trace_slotTwist laws]

end SymPlGH.Paper.SupportTest
