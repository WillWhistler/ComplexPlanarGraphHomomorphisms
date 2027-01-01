module

public import SymPlGH.Evaluation.Odd.Record.NestTrack

/-!
# Direct sums of vector tracks and the tracks of ambient vectors

Lemma 15.24
(the cap system along its own tree, read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`).

Two tracks on one tree of intervals give a track of their vectors together (`VTrack.sum`, `vec_sum`): the leaf tables
stacked, the join tensors block diagonal. The ambient vectors of a list of labels form a track on any tree of intervals
whose leaves have at most one piece (`ambTrack`, `ambTrack_vec`): at a leaf the letter basis vector of the entry of the
label there (the unit at the empty word), at a join the chain composite of the halves (`ambVec_chainOn_drop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum JoinCore JoinProg
open scoped BigOperators

namespace ITree

variable {p : ℕ}

/-- **Every leaf of a tree of intervals has at most one piece.** -/
def SmallLeaves : ITree p → Prop
  | leaf w => w.length ≤ 1
  | node l r => SmallLeaves l ∧ SmallLeaves r

/-- Folding node constructions over trees with small leaves gives a tree with small leaves. -/
theorem smallLeaves_foldl : ∀ (ts : List (ITree p)) (t : ITree p), SmallLeaves t → (∀ s ∈ ts, SmallLeaves s) →
    SmallLeaves (ts.foldl ITree.node t)
  | [], _, h, _ => h
  | s :: ts, t, h, hs => smallLeaves_foldl ts (.node t s) ⟨h, hs s (by simp)⟩ fun s' hs' => hs s' (by simp [hs'])

end ITree

namespace DTree

open ITree

variable {ν α : Type} {p : ℕ}


end DTree

namespace VerificationData
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Direct sums -/

/-- The leaf table of a direct sum: the first table on its rows, then the second. -/
def sumLeaf (k₁ : ℕ) (A₁ A₂ : ℕ → ℕ → L.K) : ℕ → ℕ → L.K :=
  fun e q => if e < k₁ then A₁ e q else A₂ (e - k₁) q

/-- The join tensor of a direct sum: block diagonal. -/
def sumJoin (k₁ a₁ b₁ : ℕ) (κ₁ κ₂ : ℕ → ℕ → ℕ → L.K) : ℕ → ℕ → ℕ → L.K := fun i c₁ c₂ =>
  if i < k₁ then (if c₁ < a₁ ∧ c₂ < b₁ then κ₁ i c₁ c₂ else 0)
  else if a₁ ≤ c₁ ∧ b₁ ≤ c₂ then κ₂ (i - k₁) (c₁ - a₁) (c₂ - b₁) else 0

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (sumJoin sumLeaf)

namespace VTrack

/-- **The direct sum of two tracks on one tree of intervals**: the vectors of the first, then those of the second. -/
def sum : ∀ {t : ITree V.pieces}, V.VTrack t → V.VTrack t → V.VTrack t
  | _, .leaf U k₁ A₁, .leaf _ k₂ A₂ => .leaf U (k₁ + k₂) (sumLeaf k₁ A₁ A₂)
  | _, .node a₁ b₁ k₁ κ₁, .node a₂ b₂ k₂ κ₂ =>
    .node (sum a₁ a₂) (sum b₁ b₂) (k₁ + k₂) (sumJoin k₁ a₁.dim b₁.dim κ₁ κ₂)

/-- The dimension of a sum of tracks is the sum of the dimensions. -/
theorem dim_sum : ∀ {t : ITree V.pieces} (S₁ S₂ : V.VTrack t), (S₁.sum S₂).dim = S₁.dim + S₂.dim
  | _, .leaf _ _ _, .leaf _ _ _ => rfl
  | _, .node _ _ _ _, .node _ _ _ _ => rfl

/-- **The vectors of a direct sum.** -/
theorem vec_sum : ∀ {t : ITree V.pieces} (S₁ S₂ : V.VTrack t) (i : ℕ),
    (S₁.sum S₂).vec i = if i < S₁.dim then S₁.vec i else S₂.vec (i - S₁.dim)
  | _, .leaf U k₁ A₁, .leaf _ k₂ A₂, i => by
    change V.leafVecs U (sumLeaf k₁ A₁ A₂) i = if i < k₁ then V.leafVecs U A₁ i else V.leafVecs U A₂ (i - k₁)
    unfold leafVecs sumLeaf
    split_ifs <;> rfl
  | _, .node (l := l) (r := r) a₁ b₁ k₁ κ₁, .node a₂ b₂ k₂ κ₂, i => by
    change (VTrack.node (a₁.sum a₂) (b₁.sum b₂) (k₁ + k₂) (sumJoin k₁ a₁.dim b₁.dim κ₁ κ₂)).vec i = _
    rw [vec_node_range, dim_sum, dim_sum, Finset.sum_range_add]
    simp only [Finset.sum_range_add]
    have hva : ∀ c, (a₁.sum a₂).vec c = if c < a₁.dim then a₁.vec c else a₂.vec (c - a₁.dim) := vec_sum a₁ a₂
    have hvb : ∀ c, (b₁.sum b₂).vec c = if c < b₁.dim then b₁.vec c else b₂.vec (c - b₁.dim) := vec_sum b₁ b₂
    change _ = if i < k₁ then (VTrack.node a₁ b₁ k₁ κ₁).vec i else (VTrack.node a₂ b₂ k₂ κ₂).vec (i - k₁)
    split_ifs with hi
    · rw [vec_node_range]
      have h0 : ∀ c₁ c₂, ¬ (c₁ < a₁.dim ∧ c₂ < b₁.dim) → sumJoin k₁ a₁.dim b₁.dim κ₁ κ₂ i c₁ c₂ = 0 := by
        intro c₁ c₂ hc
        simp [sumJoin, hi, hc]
      rw [Finset.sum_eq_zero (s := Finset.range a₂.dim) fun c _ => by
        rw [Finset.sum_eq_zero fun c' _ => by rw [h0 _ _ (by omega), zero_smul],
          Finset.sum_eq_zero fun c' _ => by rw [h0 _ _ (by omega), zero_smul], add_zero]]
      rw [add_zero]
      refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
      rw [Finset.sum_eq_zero (s := Finset.range b₂.dim) fun c' _ => by rw [h0 _ _ (by omega), zero_smul], add_zero]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      have h1 := Finset.mem_range.mp hc₁
      have h2 := Finset.mem_range.mp hc₂
      simp [sumJoin, hi, h1, h2, hva, hvb]
    · rw [vec_node_range]
      have h0 : ∀ c₁ c₂, ¬ (a₁.dim ≤ c₁ ∧ b₁.dim ≤ c₂) → sumJoin k₁ a₁.dim b₁.dim κ₁ κ₂ i c₁ c₂ = 0 := by
        intro c₁ c₂ hc
        simp [sumJoin, hi, hc]
      rw [Finset.sum_eq_zero (s := Finset.range a₁.dim) fun c _ => by
        rw [Finset.sum_eq_zero fun c' _ => by rw [h0 _ _ (by simp at *; omega), zero_smul],
          Finset.sum_eq_zero fun c' _ => by rw [h0 _ _ (by simp at *; omega), zero_smul], add_zero]]
      rw [zero_add]
      refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
      rw [Finset.sum_eq_zero (s := Finset.range b₁.dim) fun c' _ => by
        rw [h0 _ _ (by simp at *; omega), zero_smul], zero_add]
      refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
      simp [sumJoin, hi, hva, hvb]

end VTrack

/-! ## Tracks of ambient vectors -/

variable (V) in
/-- **The coefficients of the ambient vector of a label at a leaf** over the vectors of its position: the unit at the
empty word, the letter basis vector of the first entry at one piece. -/
def ambLeafCoeff : List (Fin V.pieces) → List (ℕ × ℕ) → ℕ → L.K
  | [], _, q => R.regAt R.unit q
  | [P], (r, i) :: _, q => if h : r < Fintype.card R.Reg ∧ i < R.letterDim (V.base P) then
      (if q = R.letterCode ((Fintype.equivFin R.Reg).symm ⟨r, h.1⟩, (⟨i, h.2⟩ : Fin (R.letterDim (V.base P))))
        then 1 else 0) else 0
  | _, _, _ => 0

variable (V) in
/-- **The track of the ambient vectors of a list of labels** along a tree of intervals, the labels read from the
position `off` of the word on. -/
def ambTrack (labs : List (List (ℕ × ℕ))) : (t : ITree V.pieces) → ℕ → V.VTrack t
  | .leaf U, off => .leaf U labs.length fun j q => V.ambLeafCoeff U ((labs.getD j []).drop off) q
  | .node l r, off => .node (ambTrack labs l off) (ambTrack labs r (off + l.word.length)) labs.length
      fun i c₁ c₂ => if c₁ = i ∧ c₂ = i then 1 else 0

/-- The dimension of the ambient track is the number of labels. -/
theorem dim_ambTrack (labs : List (List (ℕ × ℕ))) : ∀ (t : ITree V.pieces) (off : ℕ),
    (V.ambTrack labs t off).dim = labs.length
  | .leaf _, _ => rfl
  | .node _ _, _ => rfl

end VerShared

namespace VerificationData

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## Ambient vectors on leaves and joins -/

/-- The chain matrix is the extension of the chain unit through the word passage. -/
theorem chainMat_eq_extend {w : List (Fin R.letters)} (s : SlotWord w) (d : R.SIdx s) :
    R.chainMat laws s d = RightLinVec.extend laws (wordPassage (R.refPassage laws) w) (R.chainUnit laws s d) := by
  ext p q
  simp only [RecordDatum.chainMat, RightLinVec.extend, Matrix.of_apply]
  rw [R.chainCol_rightAct laws]

/-- **The vector of a letter position at the code of an ambient label entry is its letter basis vector.** -/
theorem letterVec_code (a : Fin R.letters) (r i : ℕ) (h : r < Fintype.card R.Reg ∧ i < R.letterDim a) :
    R.letterVec laws a (R.letterCode ((Fintype.equivFin R.Reg).symm ⟨r, h.1⟩, (⟨i, h.2⟩ : Fin (R.letterDim a)))) =
      letterBasisVec laws a (r, i) := by
  simp only [RecordDatum.letterVec, R.letterCode_lt, dite_true, R.letterDecode_code]
  rw [chainMat_eq_extend, R.chainUnit_letter_nil laws]
  unfold letterBasisVec
  congr 1
  funext ⟨q₁, q₂, u⟩
  simp only [Pi.single_apply, Prod.mk.injEq, and_true]
  have e1 : q₁ = (Fintype.equivFin R.Reg).symm ⟨r, h.1⟩ ↔ ((Fintype.equivFin R.Reg) q₁).val = r := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff]
  have e2 : q₂ = (⟨i, h.2⟩ : Fin (R.letterDim a)) ↔ q₂.val = i := Fin.ext_iff
  by_cases h1 : ((Fintype.equivFin R.Reg) q₁).val = r <;> by_cases h2 : q₂.val = i <;> simp [e1, e2, h1, h2]

/-- The letter basis vector vanishes outside the letter dimension. -/
theorem letterBasisVec_out (a : Fin R.letters) (r i : ℕ) (h : ¬ (r < Fintype.card R.Reg ∧ i < R.letterDim a)) :
    letterBasisVec laws a (r, i) = 0 := by
  unfold letterBasisVec
  have hz : (fun q : R.Reg × WordIdx R.letterDim [a] =>
      if ((Fintype.equivFin R.Reg) q.1).val = r ∧ q.2.1.val = i then (1 : L.K) else 0) = 0 := by
    funext q
    rw [Pi.zero_apply, ite_eq_right_iff]
    intro hq
    exact absurd ⟨hq.1 ▸ ((Fintype.equivFin R.Reg) q.1).isLt, hq.2 ▸ q.2.1.isLt⟩ h
  rw [hz]
  ext p q
  simp [RightLinVec.extend]

/-- The chain composite with zero on the left is zero. -/
theorem chainComp_zero_left {w₁ w₂ : List (Fin R.letters)}
    (Y : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    R.chainComp (0 : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) Y = 0 := by
  ext p q
  simp [RecordDatum.chainComp]

/-- The chain composite with zero on the right is zero. -/
theorem chainComp_zero_right {w₁ w₂ : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K) :
    R.chainComp X (0 : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) = 0 := by
  ext p q
  simp [RecordDatum.chainComp]

/-- The ambient vector of a label shorter than the word vanishes. -/
theorem ambVec_short : ∀ (w : List (Fin R.letters)) (ps : List (ℕ × ℕ)), ps.length < w.length →
    ambVec laws w ps = 0
  | [], _, h => absurd h (by simp)
  | _ :: _, [], _ => rfl
  | a :: w, p :: ps, h => by
    change R.chainComp (letterBasisVec laws a p) (ambVec laws w ps) = 0
    rw [ambVec_short w ps (by simpa using h), chainComp_zero_right]

/-- The ambient vector of a label reads only as many entries as the word has letters. -/
theorem ambVec_take : ∀ (w : List (Fin R.letters)) (ps : List (ℕ × ℕ)), ambVec laws w (ps.take w.length) = ambVec laws w ps
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: w, p :: ps => by
    change R.chainComp (letterBasisVec laws a p) (ambVec laws w (ps.take w.length)) =
      R.chainComp (letterBasisVec laws a p) (ambVec laws w ps)
    rw [ambVec_take w ps]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (ambVec_short ambVec_take chainComp_zero_left letterBasisVec_out letterVec_code
  sum_regAt_unit_multVec)

/-- **The ambient vector of a label on a join** is the chain composite of the ambient vectors on the halves, the
second read after the letters of the first. -/
theorem ambVec_chainOn_drop (A B : List (Fin V.pieces)) (ps : List (ℕ × ℕ)) :
    chainOn A B (ambVec laws (A.map V.base) ps) (ambVec laws (B.map V.base) (ps.drop A.length)) =
      ambVec laws ((A ++ B).map V.base) ps := by
  by_cases hl : A.length ≤ ps.length
  · rw [← ambVec_take (A.map V.base) ps, List.length_map, chainOn_ambVec A B _ _ (by simp; omega),
      List.take_append_drop]
  · rw [ambVec_short (A.map V.base) ps (by simpa using hl), ambVec_short ((A ++ B).map V.base) ps (by simp; omega)]
    change (R.chainComp _ _).submatrix _ _ = 0
    rw [chainComp_zero_left]
    rfl

/-- **The leaf vectors of the ambient track are the ambient vectors.** -/
theorem leafVecs_ambLeafCoeff : ∀ (U : List (Fin V.pieces)) (ps : List (ℕ × ℕ)), U.length ≤ 1 →
    V.leafVecs U (fun _ q => V.ambLeafCoeff U ps q) 0 = ambVec laws (U.map V.base) ps
  | [], ps, _ => by
    change ∑ q ∈ Finset.range R.rdim, R.regAt R.unit q • R.multVec laws q = 1
    exact sum_regAt_unit_multVec
  | [P], [], _ => by
    change ∑ q ∈ Finset.range (R.posDim (some (V.base P))), (0 : L.K) • R.letterVec laws (V.base P) q = 0
    simp
  | [P], (r, i) :: ps, _ => by
    change ∑ q ∈ Finset.range (R.posDim (some (V.base P))), V.ambLeafCoeff [P] ((r, i) :: ps) q •
      R.letterVec laws (V.base P) q = R.chainComp (letterBasisVec laws (V.base P) (r, i))
        (1 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × Unit) L.K)
    rw [chainComp_one_right_single]
    by_cases h : r < Fintype.card R.Reg ∧ i < R.letterDim (V.base P)
    · have hc : ∀ q, V.ambLeafCoeff [P] ((r, i) :: ps) q = if q = R.letterCode ((Fintype.equivFin R.Reg).symm
          ⟨r, h.1⟩, (⟨i, h.2⟩ : Fin (R.letterDim (V.base P)))) then 1 else 0 := fun q => by
        simp only [ambLeafCoeff]
        exact dite_eq_left h
      simp only [hc, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (R.letterCode_lt _)), letterVec_code _ _ _ h]
    · have hc : ∀ q, V.ambLeafCoeff [P] ((r, i) :: ps) q = 0 := fun q => by
        simp only [ambLeafCoeff]
        exact dite_eq_right h
      simp only [hc, zero_smul, Finset.sum_const_zero]
      rw [letterBasisVec_out _ _ _ h]
  | _ :: _ :: _, _, h => absurd h (by simp)

/-- **The vectors of the ambient track are the ambient vectors of the labels** on every tree of intervals whose leaves
have at most one piece. -/
theorem ambTrack_vec (labs : List (List (ℕ × ℕ))) : ∀ (t : ITree V.pieces) (off j : ℕ), ITree.SmallLeaves t →
    j < labs.length → (V.ambTrack labs t off).vec j = ambVec laws (t.word.map V.base) ((labs.getD j []).drop off)
  | .leaf U, off, j, h, _ => leafVecs_ambLeafCoeff U _ h
  | .node l r, off, j, h, hj => by
    change (VTrack.node (V.ambTrack labs l off) (V.ambTrack labs r (off + l.word.length)) labs.length
      fun i c₁ c₂ => if c₁ = i ∧ c₂ = i then 1 else 0).vec j = _
    rw [VTrack.vec_node_range, dim_ambTrack, dim_ambTrack,
      Finset.sum_eq_single j (fun c₁ _ hc => Finset.sum_eq_zero fun c₂ _ => by simp [hc]) (by simp [hj]),
      Finset.sum_eq_single j (fun c₂ _ hc => by simp [hc]) (by simp [hj])]
    simp only [and_self, ite_true, one_smul]
    rw [ambTrack_vec labs l off j h.1 hj, ambTrack_vec labs r (off + l.word.length) j h.2 hj, ← List.drop_drop,
      ambVec_chainOn_drop]
    rfl

end VerShared

namespace VerificationData
open VerShared (VTrack ambTrack_vec)

open VerShared (chainOn)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The root vectors -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

namespace VTrack

end VTrack

end VerShared

end SymPlGH.Evaluation.Odd.Record
