module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFibreTuples
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LiveFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Graded frames of type Q with bit coordinates on the live coordinates

See Lemma 17.27.

The bit coordinates of a type Q record live on the live coordinates of the fibre (`QCoordsK` on `liveCoords`). The
matrix parts of the live coordinates carry grades and index tuples (`gr₀`, `tup₀`); every coordinate of the fibre, live
or not, carries a grade and an index tuple of type Q (`grF`, `tupF`), which on the live coordinates are those of the
matrix part with the bit on every strand (`hgr`, `htup`), and which determine the coordinate at its labels (`inj`,
`det`): the data `QTuplesF`. Every coordinate goes to its tuple: graded frames on the whole fibre
(`QTuplesF.frames`, an instance of `tupleFramesOn`), with support `QTuplesF.SpF`. On the live coordinates these frames
are the frames of the padded atoms of type Q read on the live coordinates (`QTuplesF.grFrame_live`); the matrix parts
are determined by their labels, grades and tuples (`QTuplesF.inj₀`), so their frames are isometries
(`QTuplesF.W₀_conj_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Tuples

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]

open scoped Ribbon.Notation.K₀_2

/-- The bit of a bit coordinate as a bit of a strand. -/
def qBit {μ : ℕ} (hμ : μ ≤ 2) (b : Fin μ) : Fin 2 := ⟨b.val, by have := b.isLt; omega⟩

/-- **The grades and index tuples of type Q on the live coordinates** (Lemma 17.27 Q): grades and index tuples
of the matrix parts of the live coordinates, and a grade and an index tuple of type Q of every coordinate of the fibre,
which on a live coordinate are those of its matrix part with its bit on every strand, and which with the labels
determine the coordinate; a grade at a left label determines the right label. -/
structure QTuplesF (C : QCoordsK (liveCoords K₀ live)) (G : Type) (k : ℕ) (s : Fin n → ℕ) where
  /-- The grade of a matrix part. -/
  gr₀ : ∀ x, Fin (C.dim₀ x) → G
  /-- The index tuple of a matrix part. -/
  tup₀ : ∀ x, Fin (C.dim₀ x) → Fin (s x) → Fin k
  /-- The grade of a coordinate of the fibre. -/
  grF : ∀ x, Fin (pdim Φ (someL σ') x) → G
  /-- The index tuple of type Q of a coordinate of the fibre. -/
  tupF : ∀ x, Fin (pdim Φ (someL σ') x) → Fin (s x) → Fin (k * 2)
  pos : ∀ x, 0 < s x
  hμ : ∀ x, C.μx x ≤ 2
  hμpos : ∀ x, 0 < C.μx x
  hgr : ∀ x t, grF x (liveEmb K₀ live x t) = gr₀ x (C.sp x t).1
  htup : ∀ x t, tupF x (liveEmb K₀ live x t) =
    fun j => finProdFinEquiv (tup₀ x (C.sp x t).1 j, qBit (hμ x) (C.sp x t).2)
  inj : ∀ x t t', coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' → grF x t = grF x t' →
    tupF x t = tupF x t' → t = t'
  det : ∀ x t t', (coordLabels Φ (someL σ') x t).1 = (coordLabels Φ (someL σ') x t').1 → grF x t = grF x t' →
    (coordLabels Φ (someL σ') x t).2 = (coordLabels Φ (someL σ') x t').2

namespace QTuplesF

variable {C : QCoordsK (liveCoords K₀ live)} {G : Type} [_root_.Group G] {k : ℕ} {s : Fin n → ℕ} (Q : QTuplesF C G k s)

variable (C) in
/-- The live coordinate of a matrix part with a bit. -/
def liveAt (x : Fin n) (i : Fin (C.dim₀ x)) (b : Fin (C.μx x)) : Fin (pdim Φ (someL σ') x) :=
  liveEmb K₀ live x ((C.sp x).symm (i, b))

omit Q in
/-- Splitting the live coordinate built from `(i, b)` recovers `(i, b)`. -/
theorem liveAt_sp (x : Fin n) (i : Fin (C.dim₀ x)) (b : Fin (C.μx x)) :
    C.sp x ((C.sp x).symm (i, b)) = (i, b) := Equiv.apply_symm_apply _ _

variable (C) in
omit Q in
/-- The labels of the live coordinate built from `i` and `b` are the labels `C.lab₀ x i` of `i`. -/
theorem labels_liveAt (x : Fin n) (i : Fin (C.dim₀ x)) (b : Fin (C.μx x)) :
    coordLabels Φ (someL σ') x (liveAt C x i b) = C.lab₀ x i := by
  have h := C.hlab x ((C.sp x).symm (i, b))
  rw [liveAt_sp] at h
  exact h

/-- The grade of the live coordinate built from `i` and `b` is the grade `Q.gr₀ x i` of `i`. -/
theorem grF_liveAt (x : Fin n) (i : Fin (C.dim₀ x)) (b : Fin (C.μx x)) : Q.grF x (liveAt C x i b) = Q.gr₀ x i := by
  unfold liveAt
  rw [Q.hgr, liveAt_sp]

/-- The tuple of the live coordinate built from `i` and `b` pairs the tuple of `i` with the bit of
    `b`. -/
theorem tupF_liveAt (x : Fin n) (i : Fin (C.dim₀ x)) (b : Fin (C.μx x)) :
    Q.tupF x (liveAt C x i b) = fun j => finProdFinEquiv (Q.tup₀ x i j, qBit (Q.hμ x) b) := by
  unfold liveAt
  rw [Q.htup, liveAt_sp]

/-- The bit zero of a letter. -/
def b₀ (x : Fin n) : Fin (C.μx x) := ⟨0, Q.hμpos x⟩

/-- **A matrix part is determined by its labels, grade and tuple.** -/
theorem inj₀ (x : Fin n) (i j : Fin (C.dim₀ x)) (hl : C.lab₀ x i = C.lab₀ x j) (hg : Q.gr₀ x i = Q.gr₀ x j)
    (ht : Q.tup₀ x i = Q.tup₀ x j) : i = j := by
  have e := Q.inj x (liveAt C x i (Q.b₀ x)) (liveAt C x j (Q.b₀ x))
    (by rw [labels_liveAt C, labels_liveAt C, hl]) (by rw [Q.grF_liveAt, Q.grF_liveAt, hg])
    (by rw [Q.tupF_liveAt, Q.tupF_liveAt, ht])
  have e3 := congrArg (C.sp x) (liveEmb_injective K₀ live x e)
  rw [liveAt_sp, liveAt_sp] at e3
  exact (Prod.mk.inj e3).1

/-- The grade of a coordinate of the fibre at its labels. -/
def grQ (x : Fin n) (l l' : J₀) (i : Φ.Idx (.letter (someL σ' x)) l l') : G :=
  Q.grF x (totEquiv Φ (someL σ') x ⟨(l, l'), i⟩)

/-- The index tuple of type Q of a coordinate of the fibre at its labels. -/
def tupQ (x : Fin n) (l l' : J₀) (i : Φ.Idx (.letter (someL σ' x)) l l') : Fin (s x) → Fin (k * 2) :=
  Q.tupF x (totEquiv Φ (someL σ') x ⟨(l, l'), i⟩)

/-- Indices with the same grade and tuple are equal. -/
theorem injQ : ∀ x (l l' : J₀) (i j : Φ.Idx (.letter (someL σ' x)) l l'), Q.grQ x l l' i = Q.grQ x l l' j →
    Q.tupQ x l l' i = Q.tupQ x l l' j → i = j := by
  intro x l l' i j hg ht
  have e := Q.inj x _ _ (by rw [coordLabels_totEquiv, coordLabels_totEquiv]) hg ht
  have e' := (totEquiv Φ (someL σ') x).injective e
  exact eq_of_heq (Sigma.mk.inj e').2

/-- Two indices of a letter starting at the same label with the same grade end at the same label. -/
theorem detQ : ∀ x (l l₁ l₂ : J₀) (i : Φ.Idx (.letter (someL σ' x)) l l₁) (j : Φ.Idx (.letter (someL σ' x)) l l₂),
    Q.grQ x l l₁ i = Q.grQ x l l₂ j → l₁ = l₂ := by
  intro x l l₁ l₂ i j hg
  have h := Q.det x _ _ (by rw [coordLabels_totEquiv, coordLabels_totEquiv]) hg
  rwa [coordLabels_totEquiv, coordLabels_totEquiv] at h

variable [DecidableEq G]

/-- **The graded frames of type Q on the whole fibre**: every coordinate on its index tuple of type Q, at its grade. -/
def frames : GradedFramesOn Φ (someL σ') G (k * 2) s :=
  tupleFramesOn Φ (someL σ') s Q.grQ Q.tupQ Q.injQ Q.detQ Q.pos

/-- **The support of the graded frames of type Q**: the tuples of the coordinates of a grade at a pair of labels. -/
def SpF : ∀ x (_ _ : J₀), G → (Fin (s x) → Fin (k * 2)) → Prop := Q.frames.sp

/-- The grades of the total coordinates are the live grades. -/
theorem grT_grQ (x : Fin n) (t : Fin (pdim Φ (someL σ') x)) : grT Φ (someL σ') Q.grQ x t = Q.grF x t := by
  show Q.grF x (totEquiv Φ (someL σ') x ((totEquiv Φ (someL σ') x).symm t)) = _
  rw [Equiv.apply_symm_apply]

/-- The tuples of the total coordinates are the live tuples. -/
theorem tupT_tupQ (x : Fin n) (t : Fin (pdim Φ (someL σ') x)) : tupT Φ (someL σ') s Q.tupQ x t = Q.tupF x t := by
  show Q.tupF x (totEquiv Φ (someL σ') x ((totEquiv Φ (someL σ') x).symm t)) = _
  rw [Equiv.apply_symm_apply]

/-- **The support of type Q**: the tuples of the coordinates of a grade at a pair of labels. -/
theorem spF_iff (x : Fin n) (l l' : J₀) (g : G) (ι : Fin (s x) → Fin (k * 2)) :
    Q.SpF x l l' g ι ↔ ∃ t, coordLabels Φ (someL σ') x t = (l, l') ∧ Q.grF x t = g ∧ Q.tupF x t = ι := by
  constructor
  · rintro ⟨i, hg, ht⟩
    exact ⟨totEquiv Φ (someL σ') x ⟨(l, l'), i⟩, coordLabels_totEquiv _ _ _ _ _ _, hg, ht⟩
  · rintro ⟨t, hl, hg, ht⟩
    obtain ⟨⟨⟨a, b⟩, i⟩, rfl⟩ := (totEquiv Φ (someL σ') x).surjective t
    rw [coordLabels_totEquiv] at hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
    exact ⟨i, hg, ht⟩

/-- **The frames of the matrix parts** on their index tuples. -/
def W₀ {sd : ℕ} (crd : G × Fin k ↪ Fin sd) : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ s x)) (Fin (C.dim₀ x)) ℂ :=
  tupFrame₀ C.lab₀ crd s Q.gr₀ Q.tup₀

open Classical in
/-- The Gram matrix of the frame at `(l, l')` is the diagonal indicator of the coordinates labelled
    `(l, l')`. -/
theorem W₀_conj_mul {sd : ℕ} (crd : G × Fin k ↪ Fin sd) (x : Fin n) (l l' : J₀) :
    (Q.W₀ crd x l l')ᴴ * Q.W₀ crd x l l' = Matrix.diagonal fun i => if C.lab₀ x i = (l, l') then 1 else 0 :=
  tupFrame₀_conj_mul Q.pos Q.inj₀ x l l'

/-- The entries of the frame are `0` or `1`. -/
theorem W₀_zeroOne {sd : ℕ} (crd : G × Fin k ↪ Fin sd) (x : Fin n) (l l' : J₀) (c : Fin (sd ^ s x))
    (i : Fin (C.dim₀ x)) : Q.W₀ crd x l l' c i = 0 ∨ Q.W₀ crd x l l' c i = 1 :=
  tupFrame₀_zeroOne x l l' c i

variable {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd) {dQ : Fin n → ℕ}
  (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ s x) × Fin (C.μx x))

/-- **The frames of the padded atoms of type Q on the live coordinates**: the frames of the embedding with the bit on
every strand times the frames of type Q of the matrix parts. -/
def Wl (x : Fin n) (l l' : J₀) :
    Matrix (Fin (strandDim (d := sd * 2) s x)) (Fin ((liveCoords K₀ live).dim x)) ℂ :=
  (embFrame (qBitEmbK Q.hμ spS) x l l' : Matrix (Fin (strandDim (d := sd * 2) s x)) (Fin (dQ x)) ℂ) *
    (qFrame spS C.sp (Q.W₀ crd) x l l' : Matrix (Fin (dQ x)) (Fin ((liveCoords K₀ live).dim x)) ℂ)

/-- The entries of the live frame. -/
theorem Wl_apply (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd * 2) s x))
    (t : Fin ((liveCoords K₀ live).dim x)) :
    Q.Wl crd spS x l l' c t =
      if C.lab₀ x (C.sp x t).1 = (l, l') ∧ c = qBitEmb (Q.hμ x)
        (trCoord crd (Q.gr₀ x (C.sp x t).1) (Q.tup₀ x (C.sp x t).1), (C.sp x t).2) then 1 else 0 := by
  classical
  set e₀ := trCoord crd (Q.gr₀ x (C.sp x t).1) (Q.tup₀ x (C.sp x t).1) with he₀
  unfold Wl
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single ((spS x).symm (e₀, (C.sp x t).2))]
  · simp only [embFrame, qFrame, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, W₀, tupFrame₀, qBitEmbK,
      Equiv.apply_symm_apply, ← he₀, and_true, ↓reduceIte, mul_one]
    by_cases h1 : C.lab₀ x (C.sp x t).1 = (l, l') <;> by_cases h2 : c = qBitEmb (Q.hμ x) (e₀, (C.sp x t).2) <;>
      simp [h1, h2]
  · intro u _ hu
    simp only [qFrame, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, W₀, tupFrame₀]
    have hne : ¬ ((C.lab₀ x (C.sp x t).1 = (l, l') ∧ (spS x u).1 = e₀) ∧ (spS x u).2 = (C.sp x t).2) := by
      rintro ⟨⟨-, h1⟩, h2⟩
      apply hu
      rw [← h1, ← h2, Prod.mk.eta, Equiv.symm_apply_apply]
    by_cases h1 : C.lab₀ x (C.sp x t).1 = (l, l') ∧ (spS x u).1 = e₀
    · have h2 : ¬ (spS x u).2 = (C.sp x t).2 := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · rw [← he₀]
      simp [h1]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The graded frames of type Q on the whole fibre. -/
abbrev Wfull : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd * 2) s x)) (Fin (pdim Φ (someL σ') x)) ℂ :=
  grFrame Φ (someL σ') (qCrd crd) s Q.frames.gr Q.frames.B

/-- The entries of the full frame. -/
theorem Wfull_apply (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd * 2) s x)) (t : Fin (pdim Φ (someL σ') x)) :
    Q.Wfull crd x l l' c t =
      if coordLabels Φ (someL σ') x t = (l, l') ∧ c = trCoord (qCrd crd) (Q.grF x t) (Q.tupF x t) then 1 else 0 := by
  rw [Wfull, show Q.frames.gr = Q.grQ from rfl, show Q.frames.B = tupleB Φ (someL σ') s Q.tupQ from rfl,
    grFrame_tupleB]
  unfold tupCoord
  rw [show Q.grQ x _ _ ((totEquiv Φ (someL σ') x).symm t).2 = grT Φ (someL σ') Q.grQ x t from rfl,
    show Q.tupQ x _ _ ((totEquiv Φ (someL σ') x).symm t).2 = tupT Φ (someL σ') s Q.tupQ x t from rfl,
    grT_grQ, tupT_tupQ]

/-- **On the live coordinates the graded frames of type Q are the frames of the padded atoms.** -/
theorem grFrame_live (x : Fin n) (l l' : J₀) (c : Fin (strandDim (d := sd * 2) s x))
    (t : Fin ((liveCoords K₀ live).dim x)) :
    Q.Wfull crd x l l' c (liveEmbL K₀ live x t) = Q.Wl crd spS x l l' c t := by
  unfold liveEmbL
  rw [Wfull_apply, Wl_apply, Q.hgr, Q.htup]
  have hl : coordLabels Φ (someL σ') x (liveEmb K₀ live x t) = C.lab₀ x (C.sp x t).1 := C.hlab x t
  rw [hl]
  unfold qBit
  rw [trCoord_qCrd crd (C.μx x) (Q.hμ x)]

end QTuplesF

end Tuples

end SymPlGH.Evaluation.Ordinary.TypedRecord
