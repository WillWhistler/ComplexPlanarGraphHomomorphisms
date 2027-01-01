module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLink
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitSplit

/-!
# The bit split of the fibre blocks of a type Q record

See Lemmas 17.19 and 17.27. At a record of type Q every coordinate of a letter is a pair of a
matrix-index coordinate and a bit
(`QSplit.sp`), and the labels of a coordinate are those of its matrix part (`QSplit.hlab`). When the fibre of every
atom at a pair of outer labels, in Kronecker coordinates, is a sum over the twist of Kronecker products of a matrix
part and a bit part (`QSplit.hpair`), so is its fibre block at every pair of label paths, the matrix part restricted
to the coordinates fitting the paths (`QSplit.fibreBlk_eq`).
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

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)} (gen : ∀ a, F.homSpan (ofList σ (inp a)) (ofList σ (out a)))

/-- **The bit split of the fibre of a type Q record** (Lemma 17.27, Clifford summands): the coordinates of every
letter are pairs of a matrix part and a bit (`sp`), the labels of a coordinate are those of its matrix part (`hlab`),
and the fibre of every atom at a pair of outer labels in Kronecker coordinates is a sum over the twist of Kronecker
products of a matrix part `M₀` and a bit part `Bt` (`hpair`). -/
structure QSplit where
  /-- The number of matrix-part coordinates of a letter. -/
  dim₀ : Fin n → ℕ
  /-- The number of bits of a letter: two at a letter of type Q, one otherwise. -/
  μx : Fin n → ℕ
  /-- The split of the coordinates of a letter. -/
  sp : ∀ x, Fin (pdim Φ σ x) ≃ Fin (dim₀ x) × Fin (μx x)
  /-- The labels of a matrix-part coordinate. -/
  lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀
  hlab : ∀ x t, coordLabels Φ σ x t = lab₀ x (sp x t).1
  /-- The matrix part of an atom at a pair of outer labels and a twist. -/
  M₀ : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx dim₀ (out k)) (WordIdx dim₀ (inp k)) ℂ
  /-- The bit part of an atom at a pair of outer labels and a twist. -/
  Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx μx (out k)) (WordIdx μx (inp k)) ℂ
  hpair : ∀ k (a c : J₀), kronAt Φ σ (out k) a c * Φ.map (gen k) a c * (kronAt Φ σ (inp k) a c)ᴴ =
    ∑ τ, krW sp (M₀ k a c τ) (Bt k a c τ)

namespace QSplit

variable {Φ σ gen} (Q : QSplit Φ σ gen)

/-- **A label path fits a matrix-part tuple**: every letter sits at the consecutive labels of the path. -/
def Fits₀ : ∀ w : List (Fin n), Path J₀ w → WordIdx Q.dim₀ w → Prop
  | [], _, _ => True
  | x :: w, p, s => Q.lab₀ x s.1 = (p 0, p (Fin.succ 0)) ∧ Fits₀ w (fun i => p i.succ) s.2

open Classical in
/-- The matrix part of an atom restricted to the coordinates fitting two label paths. -/
def blk₀ (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx Q.dim₀ (out k)) (WordIdx Q.dim₀ (inp k)) ℂ :=
  fun j i => if Q.Fits₀ _ q j ∧ Q.Fits₀ _ p i then Q.M₀ k (p 0) (p (Fin.last _)) τ j i else 0

end QSplit

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
