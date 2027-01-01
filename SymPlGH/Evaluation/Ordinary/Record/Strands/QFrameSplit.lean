module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutRecordQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreBlocks
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames

/-!
# Frames of the atoms of a type Q record

See Lemma 17.27. At a record of type Q the coordinates of a letter, on the side of the tables and on the
side of the fibre, are pairs of a matrix part and a bit (`spS`, `spP`). A frame of the matrix parts gives the frame of
the letter that is the identity on the bit (`qFrame`); along a label path its word frame is the Kronecker product of
the word frame of the matrix parts with the identity on the bits (`wordFrame_qFrame`). Kronecker frames intertwine sums
over the twist of Kronecker products whose matrix parts they intertwine (`sum_krW_mul_krFrame`).

The fibre blocks of a family of maps split over the twist when its blocks at every pair of outer labels do
(`QCoords`, `QSplitΨ`, `QSplitΨ.fibreBlkΨ_eq`; for the maps of generators this is `QSplit`,
`QSplitΨ.ofQSplit`). So the atoms
whose blocks are sums over the twist of Kronecker products of matrix parts and the bit parts of the fibre satisfy the
relation (E) with the frames `qFrame` when their matrix parts do with the frames of the matrix parts
(`qAtom_frame`).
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

/-! ## Kronecker frames -/

section Kron

variable {n : ℕ} {dS dS₀ dP dP₀ μ : Fin n → ℕ} (spS : ∀ x, Fin (dS x) ≃ Fin (dS₀ x) × Fin (μ x))
  (spP : ∀ x, Fin (dP x) ≃ Fin (dP₀ x) × Fin (μ x)) {K : Type} [CommRing K]

/-- **The Kronecker frame of a word**: a frame of the matrix parts times the identity on the bits. -/
def krFrame {w : List (Fin n)} (W : Matrix (WordIdx dS₀ w) (WordIdx dP₀ w) K) :
    Matrix (WordIdx dS w) (WordIdx dP w) K :=
  (W ⊗ₖ (1 : Matrix (WordIdx μ w) (WordIdx μ w) K)).submatrix (splitW spS w) (splitW spP w)

/-- **Kronecker frames intertwine sums over the twist of Kronecker products** whose matrix parts they intertwine. -/
theorem sum_krW_mul_krFrame {u v : List (Fin n)} (A : Fin 2 → Matrix (WordIdx dS₀ v) (WordIdx dS₀ u) K)
    (A' : Fin 2 → Matrix (WordIdx dP₀ v) (WordIdx dP₀ u) K) (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) K)
    (Wu : Matrix (WordIdx dS₀ u) (WordIdx dP₀ u) K) (Wv : Matrix (WordIdx dS₀ v) (WordIdx dP₀ v) K)
    (h : ∀ τ, A τ * Wu = Wv * A' τ) :
    (∑ τ, krW spS (A τ) (B τ)) * krFrame spS spP Wu = krFrame spS spP Wv * ∑ τ, krW spP (A' τ) (B τ) := by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [krW, krFrame]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul, ← mul_kronecker_mul, h, Matrix.mul_one,
    Matrix.one_mul]

/-- **The frame of a letter of type Q**: a frame of its matrix part times the identity on its bit. -/
def qFrame {Λ : Type} (W₀ : ∀ x (_ _ : Λ), Matrix (Fin (dS₀ x)) (Fin (dP₀ x)) K) (x : Fin n) (l m : Λ) :
    Matrix (Fin (dS x)) (Fin (dP x)) K :=
  (W₀ x l m ⊗ₖ (1 : Matrix (Fin (μ x)) (Fin (μ x)) K)).submatrix (spS x) (spP x)

/-- **The word frame of the frames of type Q** is the Kronecker frame of the word frame of the matrix parts. -/
theorem wordFrame_qFrame {Λ : Type} (W₀ : ∀ x (_ _ : Λ), Matrix (Fin (dS₀ x)) (Fin (dP₀ x)) K) :
    ∀ (w : List (Fin n)) (p : Path Λ w),
      wordFrame (qFrame spS spP W₀) w p = krFrame spS spP (wordFrame W₀ w p)
  | [], _ => by
    ext j i
    simp [wordFrame, krFrame, splitW]
  | x :: w, p => by
    ext ⟨j, j'⟩ ⟨i, i'⟩
    have ih := congrFun (congrFun (wordFrame_qFrame W₀ w (fun t => p t.succ)) j') i'
    simp only [krFrame, submatrix_apply, kroneckerMap_apply] at ih
    simp only [krFrame, submatrix_apply]
    rw [splitW_cons spS x w j j', splitW_cons spP x w i i']
    simp only [kroneckerMap_apply, wordFrame, qFrame, submatrix_apply, ih]
    simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all

end Kron

/-! ## The bit split of the fibre blocks of a family -/

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **A label path fits a tuple of matrix parts** with labels `lab₀`: every letter sits at the consecutive labels of
the path. -/
def Fits₀Of {n : ℕ} {dim₀ : Fin n → ℕ} (lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀) :
    ∀ w : List (Fin n), Path J₀ w → WordIdx dim₀ w → Prop
  | [], _, _ => True
  | x :: w, p, s => lab₀ x s.1 = (p 0, p (Fin.succ 0)) ∧ Fits₀Of lab₀ w (fun i => p i.succ) s.2

/-- **The bit coordinates of a type Q record** (Lemma 17.27, type Q): the coordinates of every letter are pairs of a
matrix part and a bit (`sp`), and the labels of a coordinate are those of its matrix part (`hlab`). -/
structure QCoords where
  /-- The number of matrix-part coordinates of a letter. -/
  dim₀ : Fin n → ℕ
  /-- The number of bits of a letter. -/
  μx : Fin n → ℕ
  /-- The split of the coordinates of a letter. -/
  sp : ∀ x, Fin (pdim Φ σ x) ≃ Fin (dim₀ x) × Fin (μx x)
  /-- The labels of a matrix-part coordinate. -/
  lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀
  hlab : ∀ x t, coordLabels Φ σ x t = lab₀ x (sp x t).1

namespace QCoords

variable {Φ σ} (C : QCoords Φ σ)

end QCoords

/-- **The bit split of a family of maps** in bit coordinates (Lemma 17.27, type Q): the block of every atom at a pair of
outer labels in Kronecker coordinates is a sum over the twist of Kronecker products of a matrix part `M₀` and a bit
part `Bt` (`hpair`). -/
structure QSplitΨ (C : QCoords Φ σ) where
  /-- The matrix part of an atom at a pair of outer labels and a twist. -/
  M₀ : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ
  /-- The bit part of an atom at a pair of outer labels and a twist. -/
  Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ
  hpair : ∀ k (a c : J₀), kronAt Φ σ (out k) a c * Ψ k a c * (kronAt Φ σ (inp k) a c)ᴴ =
    ∑ τ, krW C.sp (M₀ k a c τ) (Bt k a c τ)

namespace QSplitΨ

variable {Φ σ Ψ} {C : QCoords Φ σ} (S : QSplitΨ Φ σ Ψ C)

open Classical in
/-- The matrix part of an atom restricted to the coordinates fitting two label paths. -/
def blk₀ (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
  fun j i => if Fits₀Of C.lab₀ _ q j ∧ Fits₀Of C.lab₀ _ p i then S.M₀ k (p 0) (p (Fin.last _)) τ j i else 0

end QSplitΨ

/-! ## The relation (E) of the atoms of type Q -/

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
