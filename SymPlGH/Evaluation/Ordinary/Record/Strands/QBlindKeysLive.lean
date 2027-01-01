module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitPortKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Keyed matrix parts of the roles of a type Q record on the live coordinates

See Lemma 17.27.

The coordinates of a letter of the fibre split into the live ones, pairs of a matrix part and a bit, and the dead ones
(`liveDeadSplit`). A slot of the matrix parts lifts to the coordinates, moving the matrix part of a live coordinate and
keeping its bit, dead on the dead coordinates (`liftShiftL`), and a matrix of matrix parts lifts to the coordinates
with the bits zero (`KWL`). The units of the lifted slots act on the lifted matrix through the units on the matrix
parts (`posOp_lift_mul_KWL`, `KWL_mul_posOp_lift`), and the slot, strand and tuple conditions lift
(`slotKeeps_liftQL`, `idxStrand_liftQL`, `tupInj_liftQL`). So the matrix-unit calculation of the even matrix units
of the fibre runs on the matrix parts of the live coordinates: under the conditions of the role lemmas of the M route
on the matrix parts, the matrix of matrix parts of a role is keyed with the strand lists of its matrix parts
(`keyedBy_of_liftL`; `copy_keyedQL`, `split_keyedQL`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Ribbon Strand
open Matrix
open scoped Matrix Kronecker BigOperators

/-! ## The split of the coordinates into live and dead ones -/

section Split

variable {n : ℕ} {J₀ : Type} (K₀ : KronCoords n J₀) (live : ∀ x, Fin (K₀.dim x) → Prop)
  [∀ x, DecidablePred (live x)] (C : QCoordsK (liveCoords K₀ live))

/-- **The split of the coordinates of a letter**: a live coordinate as its matrix part and bit, a dead one by its
number. -/
def liveDeadSplit (x : Fin n) :
    Fin (K₀.dim x) ≃ (Fin (C.dim₀ x) × Fin (C.μx x)) ⊕ Fin (Fintype.card {t // ¬ live x t}) :=
  (Equiv.sumCompl (live x)).symm.trans
    (Equiv.sumCongr ((liveEnum K₀ live x).symm.trans (C.sp x)) (Fintype.equivFin _))

end Split

/-! ## Strand coordinates of matrix parts -/

section Coords

variable {n : ℕ} {dim₀ : Fin n → ℕ} {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero sd] (s : Fin n → ℕ)
  (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k) (crd : G × Fin k ↪ Fin sd)

/-- **The strand coordinates of a tuple of matrix parts**: every strand at the grade of its matrix part, with the
indices of its tuple. -/
def tupCoordsQ : ∀ w : List (Fin n), WordIdx dim₀ w → WordIdx (strandDim (d := sd) s) w
  | [], _ => ()
  | x :: w, i => (trCoord crd (gr₀ x i.1) (tup₀ x i.1), tupCoordsQ w i.2)

end Coords

/-! ## Slots lifted through a split with dead coordinates -/

section ShiftL

variable {D D₀ μ E : ℕ} (e : Fin D ≃ (Fin D₀ × Fin μ) ⊕ Fin E) {Blk : Type} [Nonempty Blk] {B : ℕ} [NeZero B]

/-- **A slot of the matrix parts on the coordinates**: on a live coordinate it moves the matrix index of the matrix part
and keeps the bit; the dead coordinates are not live for it. -/
def liftShiftL (S : IdxShift (Fin D₀) Blk B) : IdxShift (Fin D) Blk B where
  live t := Sum.elim (fun p => S.live p.1) (fun _ => false) (e t)
  blk t := Sum.elim (fun p => S.blk p.1) (fun _ => Classical.arbitrary Blk) (e t)
  idx t := Sum.elim (fun p => S.idx p.1) (fun _ => 0) (e t)
  set t r := Sum.elim (fun p => e.symm (Sum.inl (S.set p.1 r, p.2))) (fun _ => t) (e t)
  live_set t r := by rcases h : e t with p | a <;> simp [h, S.live_set]
  set_dead t r hd := by
    rcases h : e t with p | a
    · simp only [h, Sum.elim_inl] at hd ⊢
      rw [S.set_dead _ r hd, Prod.mk.eta, ← h, Equiv.symm_apply_apply]
    · simp
  idx_set t r hl := by
    rcases h : e t with p | a
    · simp only [h, Sum.elim_inl] at hl ⊢
      simp [S.idx_set _ r hl]
    · simp [h] at hl
  set_idx t := by
    rcases h : e t with p | a
    · simp only [Sum.elim_inl]
      rw [S.set_idx, Prod.mk.eta, ← h, Equiv.symm_apply_apply]
    · simp
  set_set t r r' := by rcases h : e t with p | a <;> simp [h, S.set_set]
  blk_set t r := by rcases h : e t with p | a <;> simp [h, S.blk_set]

/-- **A matrix on the coordinates agreeing with a matrix of matrix parts**: on live coordinates the matrix of matrix
parts times the identity on the bits, zero between a live and a dead coordinate. -/
structure LiveCompat (F : Matrix (Fin D) (Fin D) ℂ) (F₀ : Matrix (Fin D₀) (Fin D₀) ℂ) : Prop where
  live : ∀ p' p, F (e.symm (.inl p')) (e.symm (.inl p)) = F₀ p'.1 p.1 * if p'.2 = p.2 then 1 else 0
  mixL : ∀ p a, F (e.symm (.inl p)) (e.symm (.inr a)) = 0
  mixR : ∀ a p, F (e.symm (.inr a)) (e.symm (.inl p)) = 0

/-- The identities are live-compatible. -/
theorem liveCompat_one : LiveCompat e 1 1 where
  live p' p := by
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : p'.1 = p.1 <;> by_cases h2 : p'.2 = p.2 <;> simp [h1, h2, Prod.ext_iff]
  mixL p a := by rw [Matrix.one_apply_ne]; simp
  mixR a p := by rw [Matrix.one_apply_ne]; simp

variable [DecidableEq Blk]

/-- Lifted shift operators are live-compatible with the original ones. -/
theorem liveCompat_op (S : IdxShift (Fin D₀) Blk B) (i : Blk) (r s : Fin B) :
    LiveCompat e ((liftShiftL e S).op i r s) (S.op i r s) where
  live p' p := by
    simp only [IdxShift.op, liftShiftL, Matrix.of_apply, Equiv.apply_symm_apply, Sum.elim_inl,
      EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, Prod.ext_iff]
    by_cases h1 : S.live p.1 = true ∧ S.blk p.1 = i ∧ S.idx p.1 = s ∧ p'.1 = S.set p.1 r <;>
      by_cases h2 : p'.2 = p.2 <;> simp_all
  mixL p a := by simp [IdxShift.op, liftShiftL]
  mixR a p := by simp [IdxShift.op, liftShiftL]

end ShiftL

/-! ## Words of matrix parts embedded at the zero bits -/

section Words

variable {n : ℕ} {dim dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  (hμ : ∀ x, 0 < μ x)

/-- A matrix part as the coordinate with the bit zero. -/
def embL (x : Fin n) (i : Fin (dim₀ x)) : Fin (dim x) := (sp x).symm (.inl (i, ⟨0, hμ x⟩))

/-- **A tuple of matrix parts as the tuple of coordinates with the bits zero.** -/
def embZW : ∀ w : List (Fin n), WordIdx dim₀ w → WordIdx dim w
  | [], _ => ()
  | x :: w, o => (embL sp hμ x o.1, embZW w o.2)

/-- The matrix part of a live coordinate with the bit zero. -/
def partL (x : Fin n) (t : Fin (dim x)) : Option (Fin (dim₀ x)) :=
  Sum.elim (fun p => if p.2 = ⟨0, hμ x⟩ then some p.1 else none) (fun _ => none) (sp x t)

/-- **The tuple of matrix parts of a tuple of live coordinates with the bits zero.** -/
def partW : ∀ w : List (Fin n), WordIdx dim w → Option (WordIdx dim₀ w)
  | [], _ => some ()
  | x :: w, o => (partL sp hμ x o.1).bind fun i => (partW w o.2).map fun o₀ => (i, o₀)

/-- The live part of an embedded coordinate is the coordinate. -/
theorem partL_embL (x : Fin n) (i : Fin (dim₀ x)) : partL sp hμ x (embL sp hμ x i) = some i := by
  simp [partL, embL]

/-- A coordinate with a live part is its embedding. -/
theorem embL_of_partL {x : Fin n} {t : Fin (dim x)} {i : Fin (dim₀ x)} (h : partL sp hμ x t = some i) :
    embL sp hμ x i = t := by
  unfold partL at h
  rcases hs : sp x t with ⟨i', b⟩ | a
  · rw [hs] at h
    simp only [Sum.elim_inl] at h
    split_ifs at h with hb
    cases h
    simp only [embL]
    rw [← hb, ← hs, Equiv.symm_apply_apply]
  · rw [hs] at h
    simp at h

/-- The live part of an embedded word index is the index. -/
theorem partW_embZW : ∀ (w : List (Fin n)) (o : WordIdx dim₀ w), partW sp hμ w (embZW sp hμ w o) = some o
  | [], _ => rfl
  | x :: w, o => by simp [partW, embZW, partL_embL, partW_embZW w o.2]

/-- A word index with a live part is its embedding. -/
theorem embZW_of_partW : ∀ (w : List (Fin n)) (o : WordIdx dim w) (o₀ : WordIdx dim₀ w),
    partW sp hμ w o = some o₀ → embZW sp hμ w o₀ = o
  | [], _, _, _ => rfl
  | x :: w, (t, o), (i, o₀), h => by
    simp only [partW, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨i', hi, o', ho, rfl, rfl⟩ := h
    simp only [embZW, embL_of_partL sp hμ hi, embZW_of_partW w o o' ho]

/-- The embedding of word indices is injective. -/
theorem embZW_injective (w : List (Fin n)) : Function.Injective (embZW sp hμ w) := fun o o' h => by
  have := partW_embZW sp hμ w o
  rw [h, partW_embZW] at this
  exact (Option.some.inj this).symm

variable {u v : List (Fin n)}

/-- **A matrix of matrix parts on the coordinates**: its entries at the tuples of live coordinates with the bits zero,
zero elsewhere. -/
def KWL (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) : Matrix (WordIdx dim v) (WordIdx dim u) ℂ :=
  fun o i => ((partW sp hμ v o).bind fun o₀ => (partW sp hμ u i).map fun i₀ => M o₀ i₀).getD 0

/-- The keyed word matrix at embedded indices. -/
theorem KWL_embZW (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) (o : WordIdx dim₀ v) (i : WordIdx dim₀ u) :
    KWL sp hμ M (embZW sp hμ v o) (embZW sp hμ u i) = M o i := by
  simp [KWL, partW_embZW]

/-- A nonzero keyed word entry is at embedded indices. -/
theorem KWL_ne_zero {M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ} {o : WordIdx dim v} {i : WordIdx dim u}
    (h : KWL sp hμ M o i ≠ 0) : ∃ o₀ i₀, partW sp hμ v o = some o₀ ∧ partW sp hμ u i = some i₀ ∧ M o₀ i₀ ≠ 0 := by
  unfold KWL at h
  cases ho : partW sp hμ v o with
  | none => simp [ho] at h
  | some o₀ =>
    cases hi : partW sp hμ u i with
    | none => simp [ho, hi] at h
    | some i₀ => exact ⟨o₀, i₀, rfl, rfl, by simpa [ho, hi] using h⟩

/-- The keyed word matrix vanishes at non-embedded inputs. -/
theorem KWL_of_not {M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ} {o : WordIdx dim v} (i : WordIdx dim u)
    (h : ∀ o₀, embZW sp hμ v o₀ ≠ o) : KWL sp hμ M o i = 0 := by
  by_contra hne
  obtain ⟨o₀, -, ho, -, -⟩ := KWL_ne_zero sp hμ hne
  exact h o₀ (embZW_of_partW sp hμ v o o₀ ho)

/-- The keyed word matrix vanishes at non-embedded outputs. -/
theorem KWL_of_not' {M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ} (o : WordIdx dim v) {i : WordIdx dim u}
    (h : ∀ i₀, embZW sp hμ u i₀ ≠ i) : KWL sp hμ M o i = 0 := by
  by_contra hne
  obtain ⟨-, i₀, -, hi, -⟩ := KWL_ne_zero sp hμ hne
  exact h i₀ (embZW_of_partW sp hμ u i i₀ hi)

variable (F : PosFam dim) (F₀ : PosFam dim₀) (hF : ∀ k x, LiveCompat (sp x) (F k x) (F₀ k x))

omit hF in
/-- Position operators at embedded indices on the right. -/
theorem posOp_embZW_right : ∀ (w : List (Fin n)) (F : PosFam dim) (F₀ : PosFam dim₀)
    (_ : ∀ k x, LiveCompat (sp x) (F k x) (F₀ k x)) (o' : WordIdx dim w) (o₀ : WordIdx dim₀ w),
    posOp w F o' (embZW sp hμ w o₀) = ((partW sp hμ w o').map fun o₀' => posOp w F₀ o₀' o₀).getD 0
  | [], _, _, _, _, _ => rfl
  | x :: w, F, F₀, hF, (t', o'), (i, o₀) => by
    have ih := posOp_embZW_right w (PosFam.shift 1 F) (PosFam.shift 1 F₀) (fun k y => hF (k + 1) y) o' o₀
    simp only [embZW, posOp_cons_apply, ih, partW]
    rcases hs : sp x t' with ⟨i', b⟩ | a
    · have ht : t' = (sp x).symm (.inl (i', b)) := by rw [← hs, Equiv.symm_apply_apply]
      have hc := (hF 0 x).live (i', b) (i, ⟨0, hμ x⟩)
      rw [ht, embL, hc]
      by_cases hb : b = ⟨0, hμ x⟩
      · subst hb
        cases partW sp hμ w o' <;> simp [partL, posOp_cons_apply]
      · simp [partL, hb]
    · have ht : t' = (sp x).symm (.inr a) := by rw [← hs, Equiv.symm_apply_apply]
      rw [ht, embL, (hF 0 x).mixR]
      simp [partL]

omit hF in
/-- Position operators at embedded indices on the left. -/
theorem posOp_embZW_left : ∀ (w : List (Fin n)) (F : PosFam dim) (F₀ : PosFam dim₀)
    (_ : ∀ k x, LiveCompat (sp x) (F k x) (F₀ k x)) (o₀' : WordIdx dim₀ w) (o : WordIdx dim w),
    posOp w F (embZW sp hμ w o₀') o = ((partW sp hμ w o).map fun o₀ => posOp w F₀ o₀' o₀).getD 0
  | [], _, _, _, _, _ => rfl
  | x :: w, F, F₀, hF, (i', o₀'), (t, o) => by
    have ih := posOp_embZW_left w (PosFam.shift 1 F) (PosFam.shift 1 F₀) (fun k y => hF (k + 1) y) o₀' o
    simp only [embZW, posOp_cons_apply, ih, partW]
    rcases hs : sp x t with ⟨i, b⟩ | a
    · have ht : t = (sp x).symm (.inl (i, b)) := by rw [← hs, Equiv.symm_apply_apply]
      have hc := (hF 0 x).live (i', ⟨0, hμ x⟩) (i, b)
      rw [ht, embL, hc]
      by_cases hb : b = ⟨0, hμ x⟩
      · subst hb
        cases partW sp hμ w o <;> simp [partL, posOp_cons_apply]
      · have hb' : ¬ (⟨0, hμ x⟩ : Fin (μ x)) = b := fun h => hb h.symm
        simp [partL, hb, hb']
    · have ht : t = (sp x).symm (.inr a) := by rw [← hs, Equiv.symm_apply_apply]
      rw [ht, embL, (hF 0 x).mixL]
      simp [partL]

omit hF in
/-- A sum over word indices supported on embedded indices. -/
theorem sum_embZW {w : List (Fin n)} (f : WordIdx dim w → ℂ) (hf : ∀ o, (∀ o₀, embZW sp hμ w o₀ ≠ o) → f o = 0) :
    ∑ o, f o = ∑ o₀, f (embZW sp hμ w o₀) := by
  classical
  symm
  refine Fintype.sum_of_injective (embZW sp hμ w) (embZW_injective sp hμ w) _ _ (fun o ho => hf o ?_) (fun _ => rfl)
  intro o₀ h
  exact ho ⟨o₀, h⟩

include hF in
/-- **Operators agreeing with operators on the matrix parts act on a matrix of matrix parts from the left** through
the matrix parts. -/
theorem posOp_mul_KWL (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) :
    posOp v F * KWL sp hμ M = KWL sp hμ (posOp v F₀ * M) := by
  classical
  ext o' i
  rw [Matrix.mul_apply, sum_embZW sp hμ _ (fun o ho => by rw [KWL_of_not sp hμ i ho, mul_zero])]
  simp only [posOp_embZW_right sp hμ v F F₀ hF]
  unfold KWL
  cases ho : partW sp hμ v o' with
  | none => simp
  | some o₀' =>
    cases hi : partW sp hμ u i with
    | none => simp [partW_embZW]
    | some i₀ => simp [partW_embZW, Matrix.mul_apply]

include hF in
/-- **Operators agreeing with operators on the matrix parts act on a matrix of matrix parts from the right** through
the matrix parts. -/
theorem KWL_mul_posOp (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) :
    KWL sp hμ M * posOp u F = KWL sp hμ (M * posOp u F₀) := by
  classical
  ext o i'
  rw [Matrix.mul_apply, sum_embZW sp hμ _ (fun i hi => by rw [KWL_of_not' sp hμ o hi, zero_mul])]
  simp only [posOp_embZW_left sp hμ u F F₀ hF]
  unfold KWL
  cases ho : partW sp hμ v o with
  | none => simp
  | some o₀ =>
    cases hi : partW sp hμ u i' with
    | none => simp [partW_embZW]
    | some i₀ => simp [partW_embZW, Matrix.mul_apply]

variable {Blk : Type} [Nonempty Blk] [DecidableEq Blk] {B : ℕ} [NeZero B] (Acts : Fin n → Prop) [DecidablePred Acts]
  (S₀ : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B)

/-- The lifted slots of the letters. -/
abbrev liftShiftsL : ∀ x, Acts x → IdxShift (Fin (dim x)) Blk B := fun x h => liftShiftL (sp x) (S₀ x h)

omit hF in
/-- Families at one position are live-compatible. -/
theorem liveCompat_single (m : ℕ) (i : Blk) (r s : Fin B) (k : ℕ) (x : Fin n) :
    LiveCompat (sp x) (PosFam.single m (letterOps Acts (liftShiftsL sp Acts S₀) i r s) k x)
      (PosFam.single m (letterOps Acts S₀ i r s) k x) := by
  unfold PosFam.single
  split_ifs
  · unfold letterOps
    by_cases h : Acts x
    · simp only [h, ↓reduceDIte]
      exact liveCompat_op (sp x) (S₀ x h) i r s
    · simp only [h, ↓reduceDIte]
      exact liveCompat_one (sp x)
  · exact liveCompat_one (sp x)

omit hF in
/-- A lifted position operator times the keyed word matrix. -/
theorem posOp_lift_mul_KWL (w : List (Fin n)) (m : ℕ) (i : Blk) (r s : Fin B)
    (M : Matrix (WordIdx dim₀ w) (WordIdx dim₀ u) ℂ) :
    posOp w (PosFam.single m (letterOps Acts (liftShiftsL sp Acts S₀) i r s)) * KWL sp hμ M =
      KWL sp hμ (posOp w (PosFam.single m (letterOps Acts S₀ i r s)) * M) :=
  posOp_mul_KWL sp hμ _ _ (liveCompat_single sp Acts S₀ m i r s) M

omit hF in
/-- The keyed word matrix times a lifted position operator. -/
theorem KWL_mul_posOp_lift (w : List (Fin n)) (m : ℕ) (i : Blk) (r s : Fin B)
    (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ w) ℂ) :
    KWL sp hμ M * posOp w (PosFam.single m (letterOps Acts (liftShiftsL sp Acts S₀) i r s)) =
      KWL sp hμ (M * posOp w (PosFam.single m (letterOps Acts S₀ i r s))) :=
  KWL_mul_posOp sp hμ _ _ (liveCompat_single sp Acts S₀ m i r s) M

end Words
/-! ## Grades and index tuples on the coordinates -/

section Tuples

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (pdim Φ σ x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  {G : Type} [Nonempty G] {k : ℕ} [NeZero k] {s : Fin n → ℕ} (gr₀ : ∀ x, Fin (dim₀ x) → G)
  (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)

/-- The grade of a coordinate: that of its matrix part, on a dead coordinate that of a first matrix part. -/
def grOfL (x : Fin n) (t : Fin (pdim Φ σ x)) : G :=
  Sum.elim (fun p => gr₀ x p.1)
    (fun _ => if h : 0 < dim₀ x then gr₀ x ⟨0, h⟩ else Classical.arbitrary G) (sp x t)

/-- The index tuple of a coordinate: that of its matrix part, on a dead coordinate that of a first matrix part. -/
def tupOfL (x : Fin n) (t : Fin (pdim Φ σ x)) : Fin (s x) → Fin k :=
  Sum.elim (fun p => tup₀ x p.1) (fun _ => if h : 0 < dim₀ x then tup₀ x ⟨0, h⟩ else 0) (sp x t)

/-- **The grades of the coordinates** read through the split. -/
def liftGrL : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G :=
  fun x l l' t => grOfL sp gr₀ x (totEquiv Φ σ x ⟨(l, l'), t⟩)

/-- **The index tuples of the coordinates** read through the split. -/
def liftTupL : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k :=
  fun x l l' t => tupOfL sp tup₀ x (totEquiv Φ σ x ⟨(l, l'), t⟩)

/-- The grades of the lifted grade data. -/
theorem grT_liftGrL (x : Fin n) (t : Fin (pdim Φ σ x)) : grT Φ σ (liftGrL sp gr₀) x t = grOfL sp gr₀ x t := by
  show grOfL sp gr₀ x (totEquiv Φ σ x ((totEquiv Φ σ x).symm t)) = _
  rw [Equiv.apply_symm_apply]

/-- The tuples of the lifted tuple data. -/
theorem tupT_liftTupL (x : Fin n) (t : Fin (pdim Φ σ x)) :
    tupT Φ σ s (liftTupL sp tup₀) x t = tupOfL sp tup₀ x t := by
  show tupOfL sp tup₀ x (totEquiv Φ σ x ((totEquiv Φ σ x).symm t)) = _
  rw [Equiv.apply_symm_apply]

variable (hμ : ∀ x, 0 < μ x) [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)

/-- The tuple coordinates at embedded indices. -/
theorem tupCoords_embZW : ∀ (w : List (Fin n)) (o : WordIdx dim₀ w),
    tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) w (embZW sp hμ w o) = tupCoordsQ s gr₀ tup₀ crd w o
  | [], _ => rfl
  | x :: w, (i, o) => by
    have ih := tupCoords_embZW w o
    have hg := grT_liftGrL sp gr₀ x (embL sp hμ x i)
    have ht := tupT_liftTupL sp tup₀ x (embL sp hμ x i)
    unfold grT at hg
    unfold tupT at ht
    show (tupCoord Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) x (embL sp hμ x i),
      tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) w (embZW sp hμ w o)) = (_, _)
    rw [ih, tupCoord, hg, ht]
    simp [grOfL, tupOfL, embL]

variable {Blk : Type} [Nonempty Blk] {B : ℕ} [NeZero B]

/-- **The coordinates of the sets of matrix parts at the zero bit.** -/
def LiftQSetL (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop :=
  fun m x t => Sum.elim (fun p => Q m x p.1 ∧ p.2 = ⟨0, hμ x⟩) (fun _ => False) (sp x t)

/-- The lifted word condition on live coordinates. -/
theorem wordIn_liftQL : ∀ (w : List (Fin n)) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (o : WordIdx dim₀ w),
    WordIn₀ Q w o → WordIn (LiftQSetL sp hμ Q) w (embZW sp hμ w o)
  | [], _, _, _ => trivial
  | x :: w, Q, (a, o), ⟨h0, h⟩ => by
    refine ⟨?_, wordIn_liftQL w (fun m => Q (m + 1)) o h⟩
    show LiftQSetL sp hμ Q 0 x (embL sp hμ x a)
    simp only [LiftQSetL, embL, Equiv.apply_symm_apply, Sum.elim_inl]
    exact ⟨h0, trivial⟩

variable {u v : List (Fin n)}

/-- **The nonzero entries of the matrix on the coordinates lie in the lifted sets** when those of the matrix of matrix
parts lie in the sets. -/
theorem hnz_liftL (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ) (Qo Qi : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo v o ∧ WordIn₀ Qi u i) (o : WordIdx (pdim Φ σ) v)
    (i : WordIdx (pdim Φ σ) u) (h : KWL sp hμ M o i ≠ 0) :
    WordIn (LiftQSetL sp hμ Qo) v o ∧ WordIn (LiftQSetL sp hμ Qi) u i := by
  obtain ⟨o₀, i₀, ho, hi, hM⟩ := KWL_ne_zero sp hμ h
  obtain ⟨h1, h2⟩ := hnz _ _ hM
  rw [← embZW_of_partW sp hμ v o o₀ ho, ← embZW_of_partW sp hμ u i i₀ hi]
  exact ⟨wordIn_liftQL sp hμ v Qo _ h1, wordIn_liftQL sp hμ u Qi _ h2⟩

/-- Lifted shifts keep the slots kept by the original shifts. -/
theorem slotKeeps_liftQL (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (j : Fin (s x))
    (h : SlotKeeps₀ tup₀ x S j) : SlotKeeps (liftTupL sp tup₀) x (liftShiftL (sp x) S) j := by
  intro t r j' hj
  rw [tupT_liftTupL, tupT_liftTupL]
  rcases hs : sp x t with p | a
  · simp [liftShiftL, tupOfL, hs, h _ r j' hj]
  · simp [liftShiftL, hs]

/-- Lifted shifts act on the index strands as the original shifts. -/
theorem idxStrand_liftQL (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (j : Fin (s x))
    (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (m : ℕ) (h : IdxStrand₀ tup₀ x S j (Q m x)) :
    IdxStrand (liftTupL sp tup₀) x (liftShiftL (sp x) S) j (LiftQSetL sp hμ Q m x) where
  live t ht := by
    rcases hs : sp x t with p | a
    · simp only [LiftQSetL, hs, Sum.elim_inl] at ht
      simp [liftShiftL, hs, h.1 _ ht.1]
    · simp [LiftQSetL, hs] at ht
  strand t t' ht ht' he := by
    rw [tupT_liftTupL, tupT_liftTupL]
    rcases hs : sp x t with p | a
    · rcases hs' : sp x t' with p' | a'
      · simp only [LiftQSetL, hs, hs', Sum.elim_inl] at ht ht'
        simp only [liftShiftL, hs, hs', Sum.elim_inl] at he
        simp only [tupOfL, hs, hs', Sum.elim_inl]
        exact h.2 _ _ ht.1 ht'.1 he
      · simp [LiftQSetL, hs'] at ht'
    · simp [LiftQSetL, hs] at ht

/-- Lifted tuple data are injective where the original data are. -/
theorem tupInj_liftQL (x : Fin n) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (m : ℕ)
    (h : TupInj₀ tup₀ x (Q m x)) : TupInj (liftTupL sp tup₀) x (LiftQSetL sp hμ Q m x) := by
  intro t t' ht ht' he
  rw [tupT_liftTupL, tupT_liftTupL] at he
  rcases hs : sp x t with ⟨i, b⟩ | a
  · rcases hs' : sp x t' with ⟨i', b'⟩ | a'
    · simp only [LiftQSetL, hs, hs', Sum.elim_inl] at ht ht'
      simp only [tupOfL, hs, hs', Sum.elim_inl] at he
      have hi := h _ _ ht.1 ht'.1 he
      apply (sp x).injective
      rw [hs, hs', hi, ht.2, ht'.2]
    · simp [LiftQSetL, hs'] at ht'
  · simp [LiftQSetL, hs] at ht

/-- Lifted tuple data are constant where the original data are. -/
theorem unit_liftTupL (x : Fin n) (j : Fin (s x)) (h : UnitConst₀ tup₀ x j) (t t' : Fin (pdim Φ σ x)) :
    tupT Φ σ s (liftTupL sp tup₀) x t j = tupT Φ σ s (liftTupL sp tup₀) x t' j := by
  rw [tupT_liftTupL, tupT_liftTupL]
  have key : ∀ t'', tupOfL sp tup₀ x t'' j = if hd : 0 < dim₀ x then tup₀ x ⟨0, hd⟩ j else 0 := by
    intro t''
    rcases hs : sp x t'' with p | a
    · have hd : 0 < dim₀ x := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
      simp only [tupOfL, hs, Sum.elim_inl, hd, ↓reduceDIte]
      exact h _ _
    · simp only [tupOfL, hs, Sum.elim_inr]
      split_ifs <;> rfl
  rw [key, key]

/-- Lifted tuple data vanish where the original data vanish. -/
theorem zero_liftTupL (z : Fin n) (h : ∀ t (j : Fin (s z)), tup₀ z t j = 0) (t : Fin (pdim Φ σ z))
    (j : Fin (s z)) : tupT Φ σ s (liftTupL sp tup₀) z t j = 0 := by
  rw [tupT_liftTupL]
  rcases hs : sp z t with p | a
  · simp [tupOfL, hs, h]
  · simp only [tupOfL, hs, Sum.elim_inr]
    split_ifs
    · exact h _ j
    · rfl

omit [Fintype J₀] [DecidableEq J₀] [NeZero k] [DecidableEq G] [NeZero sd] [Nonempty G] in
/-- **Lifted slots are independent** when the slots of the matrix parts are. -/
theorem indep_liftL {D D₀ μ' E : ℕ} (e : Fin D ≃ (Fin D₀ × Fin μ') ⊕ Fin E) (S T : IdxShift (Fin D₀) Blk B)
    (h : IdxShift.Indep S T) : IdxShift.Indep (liftShiftL e S) (liftShiftL e T) where
  live_set o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.live_set]
  live_set' o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.live_set']
  blk_set o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.blk_set]
  idx_set o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.idx_set]
  blk_set' o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.blk_set']
  idx_set' o r := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.idx_set']
  comm o r r' := by rcases hs : e o with p | a <;> simp [liftShiftL, hs, h.comm]

/-- **A matrix of matrix parts is keyed with the strand lists of its matrix parts** when the matrix on the coordinates
is keyed with the strand lists of its coordinates. -/
theorem keyedBy_of_liftL {m nk : ℕ} {key : Fin m → Prop} {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk}
    (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ)
    (hk : KeyedBy key pos (fun o i => KWL sp hμ M o i)
      (fun o => toListS s v (tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) v o))
      (fun i => toListS s u (tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) u i))) :
    KeyedBy key pos (fun o i => M o i) (fun o => toListS s v (tupCoordsQ s gr₀ tup₀ crd v o))
      (fun i => toListS s u (tupCoordsQ s gr₀ tup₀ crd u i)) :=
  keyedBy_comap hk _ _ _ (embZW sp hμ v) (embZW sp hμ u) (fun o i => KWL_embZW sp hμ M o i)
    (fun o i hne => by
      obtain ⟨o₀, i₀, ho, hi, -⟩ := KWL_ne_zero sp hμ hne
      exact ⟨o₀, i₀, embZW_of_partW sp hμ v o o₀ ho, embZW_of_partW sp hμ u i i₀ hi⟩)
    (fun o => by rw [tupCoords_embZW]) (fun i => by rw [tupCoords_embZW])

end Tuples

/-! ## The keyed matrix parts of the roles -/

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (pdim Φ σ x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  {G : Type} [DecidableEq G] [Nonempty G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)
  {Blk : Type} [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B] {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B) (hμ : ∀ x, 0 < μ x)

/-- The unit laws of a lifted matrix from those of its matrix of matrix parts. -/
local macro "liftU" h:term : term =>
  `(fun i r r' => by simp only [posOp_lift_mul_KWL, KWL_mul_posOp_lift]; rw [$h i r r'])

open scoped Ribbon.Notation.SKL_LR_etc

include sp hμ in
/-- **The matrix part of a copy is keyed at its row letter** (Lemma 17.19) under the conditions of `copy_keyedM` on the
matrix parts. -/
theorem copy_keyedQL (a : Fin n) (hA : Acts a) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [a, a])
    (hwi : wi = [a]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * M)
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hkR : SlotKeeps₀ tup₀ a (Srow a hA) ⟨0, by omega⟩) (hkC : SlotKeeps₀ tup₀ a (Scol a hA) ⟨1, by omega⟩)
    (hbR : ∀ m, IdxStrand₀ tup₀ a (Srow a hA) ⟨0, by omega⟩ (Qo m a))
    (hbC : ∀ m, IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjQ : ∀ m, TupInj₀ tup₀ a (Qo m a) ∧ TupInj₀ tup₀ a (Qi m a)) :
    KeyedBy (· = 0) (copyPos crd) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    copy_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC a hA hs hwo hwi (KW M)
      (liftU hC) (liftU hU)
      (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
      (slotKeeps_liftQL sp tup₀ a _ _ hkR) (slotKeeps_liftQL sp tup₀ a _ _ hkC)
      (fun m => idxStrand_liftQL sp tup₀ hμ a _ _ Qo m (hbR m))
      (fun m => ⟨idxStrand_liftQL sp tup₀ hμ a _ _ Qo m (hbC m).1, idxStrand_liftQL sp tup₀ hμ a _ _ Qi m (hbC m).2⟩)
      (fun m => ⟨tupInj_liftQL sp tup₀ hμ a Qo m (hinjQ m).1, tupInj_liftQL sp tup₀ hμ a Qi m (hinjQ m).2⟩)

open scoped Ribbon.Notation.IS

set_option hygiene false in
local notation "IS2" x:max Q:max Q':max h:max =>
  fun m => ⟨idxStrand_liftQL sp tup₀ hμ x _ _ Q m (h m).1, idxStrand_liftQL sp tup₀ hμ x _ _ Q' m (h m).2⟩

open scoped Ribbon.Notation.TI

set_option hygiene false in
local notation "TI2" x:max Q:max Q':max h:max =>
  fun m => ⟨tupInj_liftQL sp tup₀ hμ x Q m (h m).1, tupInj_liftQL sp tup₀ hμ x Q' m (h m).2⟩

include sp hμ in
/-- **The matrix part of a split is keyed at the letter of its multiplicity strands** (Lemma 17.19) under the
conditions of `split_keyedM` on the matrix parts. -/
theorem split_keyedQL (b : Bool) (x a : Fin n) (hX : Acts x) (hA : Acts a) (hsx : s x = 4) (hsa : s a = 2)
    {wo wi : List (Fin n)} (hwo : wo = [x, a]) (hwi : wi = [x]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * M)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps₀ tup₀ a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps₀ tup₀ a (Scol a hA) ⟨1, by omega⟩)
    (hunit : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hbRa : ∀ m, IdxStrand₀ tup₀ a (Srow a hA) ⟨0, by omega⟩ (Qo m a))
    (hbCa : ∀ m, IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qo m a))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x) ∧ TupInj₀ tup₀ x (Qi m x)) (hinja : ∀ m, TupInj₀ tup₀ a (Qo m a)) :
    KeyedBy (· = if b then 2 else 1) (splitPos crd) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    split_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b x a hX hA hsx hsa hwo hwi (KW M)
      (liftU hR) (liftU hC) (liftU hU) (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
      (SKL hkRx) (SKL hkCx) (SKL hkRa) (SKL hkCa) (unit_liftTupL sp tup₀ x _ hunit)
      (IS2 x Qo Qi hbRx) (IS2 x Qo Qi hbCx) (IS a Qo hbRa) (IS a Qo hbCa) (TI2 x Qo Qi hinjx) (TI a Qo hinja)

include sp hμ in
/-- **The matrix part of a cup is keyed at the letter of its multiplicity strands** (Lemma 17.19) under the
conditions of `cup_keyedM` on the matrix parts. -/
theorem cup_keyedQL (b : Bool) (x y a : Fin n) (hX : Acts x) (hY : Acts y) (hA : Acts a) (hsx : s x = 4)
    (hsy : s y = 4) (hsa : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [x, y]) (hwi : wi = [a])
    (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * M =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * M)
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (dim₀ z) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hkRy : SlotKeeps₀ tup₀ y (Srow y hY) ⟨0, by omega⟩) (hkCy : SlotKeeps₀ tup₀ y (Scol y hY) ⟨3, by omega⟩)
    (hkRa : SlotKeeps₀ tup₀ a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps₀ tup₀ a (Scol a hA) ⟨1, by omega⟩)
    (hux : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (huy : UnitConst₀ tup₀ y ⟨if b then 2 else 1, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRy : ∀ m, IdxStrand₀ tup₀ y (Srow y hY) ⟨0, by omega⟩ (Qo m y))
    (hbCy : ∀ m, IdxStrand₀ tup₀ y (Scol y hY) ⟨3, by omega⟩ (Qo m y))
    (hbRa : ∀ m, IdxStrand₀ tup₀ a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x)) (hinjy : ∀ m, TupInj₀ tup₀ y (Qo m y))
    (hinja : ∀ m, TupInj₀ tup₀ a (Qi m a)) :
    KeyedBy (· = if b then 3 else 2) (cupPos crd) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    cup_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b x y a hX hY hA hsx hsy hsa hwo hwi
      (KW M) (liftU hR) (liftU hC) (liftU hU) (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
      (SKL hkRx) (SKL hkCx) (SKL hkRy) (SKL hkCy) (SKL hkRa) (SKL hkCa) (unit_liftTupL sp tup₀ x _ hux)
      (unit_liftTupL sp tup₀ y _ huy) (IS x Qo hbRx) (IS x Qo hbCx) (IS y Qo hbRy) (IS y Qo hbCy) (IS a Qi hbRa)
      (IS a Qi hbCa) (TI x Qo hinjx) (TI y Qo hinjy) (TI a Qi hinja)

include sp hμ in
/-- **The matrix part of a cap is keyed at the letter of its multiplicity strands** (Lemma 17.19) under the
conditions of `cap_keyedM` on the matrix parts. -/
theorem cap_keyedQL (b : Bool) (x y : Fin n) (hX : Acts x) (hY : Acts y) (hsx : s x = 4) (hsy : s y = 4)
    {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [x, y]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hP0 : ∀ i r r', M * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')) =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r' r)))
    (hP3 : ∀ i r r', M * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')) =
      M * posOp wi (PosFam.single 1 (letterOps Acts Scol i r' r)))
    (Qi : ℕ → ∀ z : Fin n, Fin (dim₀ z) → Prop) (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qi wi i)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hkRy : SlotKeeps₀ tup₀ y (Srow y hY) ⟨0, by omega⟩) (hkCy : SlotKeeps₀ tup₀ y (Scol y hY) ⟨3, by omega⟩)
    (hux : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (huy : UnitConst₀ tup₀ y ⟨if b then 2 else 1, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hbRy : ∀ m, IdxStrand₀ tup₀ y (Srow y hY) ⟨0, by omega⟩ (Qi m y))
    (hbCy : ∀ m, IdxStrand₀ tup₀ y (Scol y hY) ⟨3, by omega⟩ (Qi m y))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qi m x)) (hinjy : ∀ m, TupInj₀ tup₀ y (Qi m y)) :
    KeyedBy (· = if b then 1 else 2) (capPos crd) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    cap_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b x y hX hY hsx hsy hwo hwi (KW M)
      (liftU hP0) (liftU hP3) (LiftQSetL sp hμ Qi)
      (fun o i h => (hnz_liftL sp hμ M (fun _ _ _ => True) Qi
        (fun o i h' => ⟨wordIn₀_true wo o, hnz o i h'⟩) o i h).2)
      (SKL hkRx) (SKL hkCx) (SKL hkRy) (SKL hkCy) (unit_liftTupL sp tup₀ x _ hux) (unit_liftTupL sp tup₀ y _ huy)
      (IS x Qi hbRx) (IS x Qi hbCx) (IS y Qi hbRy) (IS y Qi hbCy) (TI x Qi hinjx) (TI y Qi hinjy)

include sp hμ in
/-- **The matrix part of a reader of `A` is keyed at its first strand** under the conditions of `readerA_keyedM` on the
matrix parts. -/
theorem readerA_keyedQL (a : Fin n) (hA : Acts a) (hsa : s a = 2) (c : Fin (s a)) (hc : c.val = 0)
    {wo wi : List (Fin n)} (hwo : wo = [a]) (hwi : wi = [a]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hkCa : SlotKeeps₀ tup₀ a (Scol a hA) ⟨1, by omega⟩)
    (hbCa : ∀ m, IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinja : ∀ m, TupInj₀ tup₀ a (Qo m a) ∧ TupInj₀ tup₀ a (Qi m a)) :
    KeyedBy (· = c) (readerPos crd (s a)) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    readerA_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LC a hA hsa c hc hwo hwi (KW M)
      (liftU hC) (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz) (SKL hkCa) (IS2 a Qo Qi hbCa)
      (TI2 a Qo Qi hinja)

include sp hμ in
/-- **The matrix part of a reader of an `X` is keyed at its multiplicity strand** under the conditions of
`readerX_keyedM` on the matrix parts. -/
theorem readerX_keyedQL (b : Bool) (x : Fin n) (hX : Acts x) (hsx : s x = 4) (c : Fin (s x))
    (hc : c.val = if b then 2 else 1) {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x])
    (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r r')) * M =
      M * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hunit : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x) ∧ TupInj₀ tup₀ x (Qi m x)) :
    KeyedBy (· = c) (readerPos crd (s x)) (fun o i => M o i)
      (fun o => toListS s wo (tupCoordsQ s gr₀ tup₀ crd wo o))
      (fun i => toListS s wi (tupCoordsQ s gr₀ tup₀ crd wi i)) :=
  keyedBy_of_liftL sp gr₀ tup₀ hμ crd M <|
    readerX_keyedM crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b x hX hsx c hc hwo hwi (KW M)
      (liftU hR) (liftU hC) (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
      (SKL hkRx) (SKL hkCx)
      (unit_liftTupL sp tup₀ x _ hunit) (IS2 x Qo Qi hbRx) (IS2 x Qo Qi hbCx) (TI2 x Qo Qi hinjx)

end Roles

end SymPlGH.Evaluation.Ordinary.TypedRecord
