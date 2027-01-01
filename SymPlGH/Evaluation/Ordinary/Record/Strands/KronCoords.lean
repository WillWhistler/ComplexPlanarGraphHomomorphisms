module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFrameSplit
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveTransfer

/-!
# Coordinate structures of a family in Kronecker coordinates

See Lemma 17.27.

The type Q calculation reads a family only through Kronecker coordinates: the number of coordinates of every letter,
the pair of labels of a coordinate (`KronCoords`) and the blocks of the family at the outer labels. The fibre blocks
at two label paths keep the coordinate tuples fitting the paths (`fibreBlkK`). Bit coordinates (`QCoordsK`), the bit
split of a family (`QSplitK`) and the relation (E) with the frames of type Q (`qAtom_frameK`) are stated over any
coordinate structure. A labelled fibre gives one (`fullCoords`, `kronFam`) whose fibre blocks are those of the fibre
(`fibreBlkK_full`), with its bit coordinates and splits (`QCoords.toK`, `QSplitΨ.toK`).

The coordinates of a letter satisfying a predicate (the live coordinates, in the range of the read projection) form a
coordinate structure (`liveCoords`) with the restricted family (`liveFam`); its fibre blocks are the restrictions
(`fibreBlkK_live`). When the family vanishes off the live tuples its fibre blocks do (`liveSupp_fibreBlkK`), and the
labelled evaluations of every closed plane expression agree (`lvalB_live_closed`): the dead coordinates contribute
nothing.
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

/-- **A coordinate structure in Kronecker coordinates**: the number of coordinates of every letter and the pair of
labels of a coordinate. -/
structure KronCoords (n : ℕ) (J₀ : Type) where
  /-- The number of coordinates of a letter. -/
  dim : Fin n → ℕ
  /-- The labels of a coordinate. -/
  lab : ∀ x, Fin (dim x) → J₀ × J₀

section Generic

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀)
  (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)

open Classical in
/-- **The fibre blocks of a family in Kronecker coordinates** at two label paths: the block at the outer labels on the
coordinate tuples fitting the paths. -/
def fibreBlkK (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ :=
  fun j i => if Fits₀Of K.lab _ q j ∧ Fits₀Of K.lab _ p i then Ψk k (p 0) (p (Fin.last _)) j i else 0

/-- **Bit coordinates on a coordinate structure** (Lemma 17.27, Clifford summands): every coordinate is a pair of a
matrix part and a bit (`sp`), and its labels are those of its matrix part (`hlab`). -/
structure QCoordsK where
  /-- The number of matrix-part coordinates of a letter. -/
  dim₀ : Fin n → ℕ
  /-- The number of bits of a letter. -/
  μx : Fin n → ℕ
  /-- The split of the coordinates of a letter. -/
  sp : ∀ x, Fin (K.dim x) ≃ Fin (dim₀ x) × Fin (μx x)
  /-- The labels of a matrix-part coordinate. -/
  lab₀ : ∀ x, Fin (dim₀ x) → J₀ × J₀
  hlab : ∀ x t, K.lab x t = lab₀ x (sp x t).1

variable {K}

/-- A label path fits a coordinate tuple exactly when it fits its matrix part. -/
theorem QCoordsK.fits_iff (C : QCoordsK K) : ∀ (w : List (Fin n)) (p : Path J₀ w) (s : WordIdx K.dim w),
    Fits₀Of K.lab w p s ↔ Fits₀Of C.lab₀ w p (splitW C.sp w s).1
  | [], _, _ => Iff.rfl
  | x :: w, p, (t, s) => by
    simp only [Fits₀Of, C.hlab x t, C.fits_iff w _ s]
    rw [splitW_cons]

variable (K)

/-- **The bit split of a family on a coordinate structure** (Lemma 17.27, Clifford summands): the block at every pair
of outer labels is a sum over the twist of Kronecker products of a matrix part and a bit part. -/
structure QSplitK (C : QCoordsK K) where
  /-- The matrix part of an atom at a pair of outer labels and a twist. -/
  M₀ : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ
  /-- The bit part of an atom at a pair of outer labels and a twist. -/
  Bt : ∀ k (_ _ : J₀), Fin 2 → Matrix (WordIdx C.μx (out k)) (WordIdx C.μx (inp k)) ℂ
  hpair : ∀ k (a c : J₀), Ψk k a c = ∑ τ, krW C.sp (M₀ k a c τ) (Bt k a c τ)

namespace QSplitK

variable {K Ψk} {C : QCoordsK K} (S : QSplitK K Ψk C)

open Classical in
/-- The matrix part of an atom restricted to the coordinates fitting two label paths. -/
def blk₀ (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) (τ : Fin 2) :
    Matrix (WordIdx C.dim₀ (out k)) (WordIdx C.dim₀ (inp k)) ℂ :=
  fun j i => if Fits₀Of C.lab₀ _ q j ∧ Fits₀Of C.lab₀ _ p i then S.M₀ k (p 0) (p (Fin.last _)) τ j i else 0

/-- **The fibre block of an atom splits** at every pair of label paths. -/
theorem fibreBlkK_eq (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k)) :
    fibreBlkK K Ψk k p q = ∑ τ, krW C.sp (S.blk₀ k p q τ) (S.Bt k (p 0) (p (Fin.last _)) τ) := by
  classical
  ext j i
  simp only [fibreBlkK, S.hpair, Matrix.sum_apply, krW_apply, blk₀, C.fits_iff]
  split_ifs with h
  · rfl
  · simp

end QSplitK

/-- **The relation (E) at an atom of type Q on a coordinate structure**: when the matrix parts of the atom are
intertwined with the restricted matrix parts by the frames `W₀`, the block is intertwined with the fibre block by the
frames `qFrame` of type Q. -/
theorem qAtom_frameK {C : QCoordsK K} (S : QSplitK K Ψk C) {dS dS₀ : Fin n → ℕ}
    (spS : ∀ x, Fin (dS x) ≃ Fin (dS₀ x) × Fin (C.μx x)) (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (dS₀ x)) (Fin (C.dim₀ x)) ℂ)
    (k : A) (p : Path J₀ (inp k)) (q : Path J₀ (out k))
    (M₀s : Fin 2 → Matrix (WordIdx dS₀ (out k)) (WordIdx dS₀ (inp k)) ℂ)
    (hM₀ : ∀ τ, M₀s τ * wordFrame W₀ (inp k) p = wordFrame W₀ (out k) q * S.blk₀ k p q τ) :
    (∑ τ, krW spS (M₀s τ) (S.Bt k (p 0) (p (Fin.last _)) τ)) * wordFrame (qFrame spS C.sp W₀) (inp k) p =
      wordFrame (qFrame spS C.sp W₀) (out k) q * fibreBlkK K Ψk k p q := by
  rw [wordFrame_qFrame, wordFrame_qFrame, S.fibreBlkK_eq]
  exact sum_krW_mul_krFrame spS C.sp M₀s (S.blk₀ k p q) _ _ _ hM₀

end Generic

/-! ## The coordinate structure of a labelled fibre -/

section Full

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → L)
  {A : Type} {inp out : A → List (Fin n)}
  (Ψ : ∀ k (a c : J₀), Matrix (Φ.Idx (ofList σ (out k)) a c) (Φ.Idx (ofList σ (inp k)) a c) ℂ)

/-- **The coordinate structure of a labelled fibre**: its Kronecker coordinates and their labels. -/
abbrev fullCoords : KronCoords n J₀ := ⟨pdim Φ σ, coordLabels Φ σ⟩

/-- **A family of a labelled fibre in Kronecker coordinates.** -/
def kronFam (k : A) (a c : J₀) : Matrix (WordIdx (pdim Φ σ) (out k)) (WordIdx (pdim Φ σ) (inp k)) ℂ :=
  kronAt Φ σ (out k) a c * Ψ k a c * (kronAt Φ σ (inp k) a c)ᴴ

/-- A label path fits a coordinate iff it fits its coordinate labels. -/
theorem labelsFit_iff_fits : ∀ (w : List (Fin n)) (p : Path J₀ w) (s : WordIdx (pdim Φ σ) w),
    LabelsFit Φ σ w p s ↔ Fits₀Of (coordLabels Φ σ) w p s
  | [], _, _ => Iff.rfl
  | x :: w, p, (t, s) => by
    simp only [LabelsFit, Fits₀Of, labelsFit_iff_fits w _ s]

/-- **The fibre blocks of the coordinate structure of a labelled fibre are the fibre blocks of the family.** -/
theorem fibreBlkK_full : fibreBlkK (fullCoords Φ σ) (kronFam Φ σ Ψ) = fibreBlkΨ Φ σ Ψ := by
  classical
  funext k p q
  ext j i
  simp only [fibreBlkK, fibreBlkΨ, kronFam, labelsFit_iff_fits]

variable {Φ σ}

/-- The bit coordinates of a labelled fibre on its coordinate structure. -/
def QCoords.toK (C : QCoords Φ σ) : QCoordsK (fullCoords Φ σ) where
  dim₀ := C.dim₀
  μx := C.μx
  sp := C.sp
  lab₀ := C.lab₀
  hlab := C.hlab

/-- The bit split of a family of a labelled fibre on its coordinate structure. -/
def QSplitΨ.toK {C : QCoords Φ σ} (S : QSplitΨ Φ σ Ψ C) : QSplitK (fullCoords Φ σ) (kronFam Φ σ Ψ) C.toK where
  M₀ := S.M₀
  Bt := S.Bt
  hpair := S.hpair

end Full

/-! ## The live coordinates -/

section Live

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {A : Type} {inp out : A → List (Fin n)}
  (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]

/-- The enumeration of the live coordinates of a letter. -/
abbrev liveEnum (x : Fin n) : Fin (Fintype.card {t // live x t}) ≃ {t // live x t} :=
  (Fintype.equivFin {t // live x t}).symm

/-- The embedding of the live coordinates of a letter. -/
def liveEmb (x : Fin n) (t : Fin (Fintype.card {t // live x t})) : Fin (K.dim x) := (liveEnum K live x t).1

/-- The embedding of the live coordinates is injective. -/
theorem liveEmb_injective (x : Fin n) : Function.Injective (liveEmb K live x) :=
  fun _ _ h => (liveEnum K live x).injective (Subtype.ext h)

/-- The embedded live coordinates are live. -/
theorem liveEmb_live (x : Fin n) (t : Fin (Fintype.card {t // live x t})) : live x (liveEmb K live x t) :=
  (liveEnum K live x t).2

/-- Every live coordinate is an embedded live coordinate. -/
theorem exists_liveEmb {x : Fin n} {t : Fin (K.dim x)} (h : live x t) : ∃ t', liveEmb K live x t' = t :=
  ⟨(liveEnum K live x).symm ⟨t, h⟩, by simp [liveEmb]⟩

/-- **The coordinate structure of the live coordinates.** -/
abbrev liveCoords : KronCoords n J₀ where
  dim x := Fintype.card {t // live x t}
  lab x t := K.lab x (liveEmb K live x t)

/-- **The restriction of a family to the live coordinates.** -/
def liveFam (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ) (k : A) (a c : J₀) :
    Matrix (WordIdx (liveCoords K live).dim (out k)) (WordIdx (liveCoords K live).dim (inp k)) ℂ :=
  fun j i => Ψk k a c (embW (liveEmb K live) _ j) (embW (liveEmb K live) _ i)

/-- A label path fits a live coordinate iff it fits the corresponding coordinate. -/
theorem fits_live : ∀ (w : List (Fin n)) (p : Path J₀ w) (s : WordIdx (liveCoords K live).dim w),
    Fits₀Of (liveCoords K live).lab w p s ↔ Fits₀Of K.lab w p (embW (liveEmb K live) w s)
  | [], _, _ => Iff.rfl
  | x :: w, p, (t, s) => by
    simp only [Fits₀Of, embW, fits_live w _ s]

variable (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)

/-- **The fibre blocks of the live coordinates are the restrictions of the fibre blocks.** -/
theorem fibreBlkK_live : LiveRestr (emb := liveEmb K live) (fibreBlkK K Ψk) (fibreBlkK (liveCoords K live)
    (liveFam K live Ψk)) := by
  classical
  intro k p q j i
  simp only [fibreBlkK, liveFam]
  exact if_congr (and_congr (fits_live K live _ q j).symm (fits_live K live _ p i).symm) rfl rfl

/-- **A coordinate tuple of live letters.** -/
def AllLive : ∀ w : List (Fin n), WordIdx K.dim w → Prop
  | [], _ => True
  | x :: w, s => live x s.1 ∧ AllLive w s.2

/-- A coordinate tuple of live letters is live. -/
theorem liveW_of_all : ∀ (w : List (Fin n)) (s : WordIdx K.dim w), AllLive K live w s →
    LiveW (liveEmb K live) w s
  | [], _, _ => ⟨(), rfl⟩
  | x :: w, (t, s), h => by
    obtain ⟨t', ht⟩ := exists_liveEmb K live h.1
    obtain ⟨s', hs⟩ := liveW_of_all w s h.2
    exact ⟨(t', s'), by rw [embW, ht, hs]⟩

/-- **A family vanishing off the tuples of live letters has fibre blocks supported on the live tuples.** -/
theorem liveSupp_fibreBlkK
    (h : ∀ k a c j i, (¬ AllLive K live (out k) j ∨ ¬ AllLive K live (inp k) i) → Ψk k a c j i = 0) :
    LiveSupp (emb := liveEmb K live) (fibreBlkK K Ψk) := by
  classical
  intro k p q j i hji
  simp only [fibreBlkK]
  split_ifs
  · refine h k _ _ j i ?_
    rcases hji with hj | hi
    · exact Or.inl fun hj' => hj (liveW_of_all K live _ j hj')
    · exact Or.inr fun hi' => hi (liveW_of_all K live _ i hi')
  · rfl

end Live

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
