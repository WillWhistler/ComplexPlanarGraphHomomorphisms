module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitWords

/-!
# Index slots on the matrix parts of the live coordinates

See Lemma 17.27.

Let the live coordinates of a set, those of an index slot, be split into a matrix part and a bit. When moving an index
keeps the bit, moves coordinates of one matrix part to coordinates of one matrix part, and the block and the index are
those of the matrix part (`IdxShift.Descends`), the slot descends to a slot of the matrix parts (`IdxShift.descend`),
and its matrix units are those of the descended slot beside the identity on the bits (`IdxShift.op_descend`).

On a coordinate structure with bit coordinates on its live coordinates, operators of the letters whose restrictions to
the live coordinates are Kronecker products of an operator of the matrix parts and one of the bits, and which keep the
live coordinates (`LetterSplit`), give operators by position on words restricting to the Kronecker products of the
operators by position (`posOp_embW`) and keeping the live tuples (`posOp_live_left`, `posOp_live_right`). So the
intertwining laws of a family with such operators restrict to laws of its restriction to the live coordinates with the
Kronecker products (`krW_comm_of_posOp`, `krW_out_of_posOp`, `krW_in_of_posOp`). The units of slots descending to the
matrix parts split with the identity on the bits (`letterSplit_letterOps`), and a diagonal sign of the bit splits with
the parity of the bits (`letterSplit_diag`). On the bit coordinates of a toggle the conditions of descent are those of
a slot commuting with the toggle (`descends_ofTog`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators Kronecker

namespace IdxShift

section Descend

variable {O M Blk : Type} {B μ : ℕ} (S : IdxShift O Blk B) (L : O → Prop) (e : {o // L o} ≃ M × Fin μ)
  (hL : ∀ o, L o ↔ S.live o = true)

/-- The move of a live coordinate by a slot, as a live coordinate. -/
def setL (t : {o // L o}) (r : Fin B) : {o // L o} :=
  ⟨S.set t.1 r, (hL _).2 (by rw [S.live_set]; exact (hL _).1 t.2)⟩

/-- **A slot descends to the matrix parts** of a split of its live coordinates into a matrix part and a bit: moving
an index keeps the bit and moves coordinates of one matrix part to coordinates of one matrix part, and the block and
the index of a coordinate are those of its matrix part. -/
structure Descends : Prop where
  snd_set : ∀ t r, (e (setL S L hL t r)).2 = (e t).2
  fst_set : ∀ t t' r, (e t).1 = (e t').1 → (e (setL S L hL t r)).1 = (e (setL S L hL t' r)).1
  blk_fst : ∀ t t' : {o // L o}, (e t).1 = (e t').1 → S.blk t.1 = S.blk t'.1
  idx_fst : ∀ t t' : {o // L o}, (e t).1 = (e t').1 → S.idx t.1 = S.idx t'.1

variable {S L e hL}

/-- Setting a live slot to its own index leaves it unchanged. -/
theorem setL_set_idx (t : {o // L o}) : setL S L hL t (S.idx t.1) = t := Subtype.ext (S.set_idx t.1)

/-- Setting a live slot twice is setting it once. -/
theorem setL_setL (t : {o // L o}) (r r' : Fin B) : setL S L hL (setL S L hL t r) r' = setL S L hL t r' :=
  Subtype.ext (S.set_set t.1 r r')

/-- The index of a set live slot is the new index. -/
theorem idx_setL (t : {o // L o}) (r : Fin B) : S.idx (setL S L hL t r).1 = r := S.idx_set t.1 r ((hL _).1 t.2)

/-- Setting a live slot does not change its block. -/
theorem blk_setL (t : {o // L o}) (r : Fin B) : S.blk (setL S L hL t r).1 = S.blk t.1 := S.blk_set t.1 r

variable (hD : Descends S L e hL) (β₀ : Fin μ)

/-- **The slot of the matrix parts**: the block, the index and the moves of a matrix part are those of any coordinate
of it. -/
def descend : IdxShift M Blk B where
  live _ := true
  blk m := S.blk (e.symm (m, β₀)).1
  idx m := S.idx (e.symm (m, β₀)).1
  set m r := (e (setL S L hL (e.symm (m, β₀)) r)).1
  live_set _ _ := rfl
  set_dead _ _ h := absurd h (by simp)
  idx_set m r _ := by
    rw [hD.idx_fst _ (setL S L hL (e.symm (m, β₀)) r) (by rw [Equiv.apply_symm_apply]), idx_setL]
  set_idx m := by
    show (e (setL S L hL (e.symm (m, β₀)) (S.idx (e.symm (m, β₀)).1))).1 = m
    rw [setL_set_idx, Equiv.apply_symm_apply]
  set_set m r r' := by
    show (e (setL S L hL (e.symm ((e (setL S L hL (e.symm (m, β₀)) r)).1, β₀)) r')).1 = _
    rw [hD.fst_set _ (setL S L hL (e.symm (m, β₀)) r) r' (by rw [Equiv.apply_symm_apply]), setL_setL]
  blk_set m r := by
    show S.blk (e.symm ((e (setL S L hL (e.symm (m, β₀)) r)).1, β₀)).1 = _
    rw [hD.blk_fst _ (setL S L hL (e.symm (m, β₀)) r) (by rw [Equiv.apply_symm_apply]), blk_setL]

/-- The block of a descended slot is the block of the original slot. -/
theorem descend_blk (t : {o // L o}) : (descend hD β₀).blk (e t).1 = S.blk t.1 :=
  hD.blk_fst _ t (by rw [Equiv.apply_symm_apply])

/-- The index of a descended slot is the index of the original slot. -/
theorem descend_idx (t : {o // L o}) : (descend hD β₀).idx (e t).1 = S.idx t.1 :=
  hD.idx_fst _ t (by rw [Equiv.apply_symm_apply])

/-- Setting a descended slot is descending the set slot. -/
theorem descend_set (t : {o // L o}) (r : Fin B) : (descend hD β₀).set (e t).1 r = (e (setL S L hL t r)).1 :=
  hD.fst_set _ t r (by rw [Equiv.apply_symm_apply])

/-- Every descended slot is live. -/
theorem descend_live (m : M) : (descend hD β₀).live m = true := rfl

/-- **A function of the coordinates kept by the moves of a slot** descends to a function of the matrix parts kept by
the moves of the descended slot (its value at the coordinate of the bit `β₀`). -/
theorem descend_keeps {γ : Type} (κ : {o // L o} → γ) (hκ : ∀ t r, κ (setL S L hL t r) = κ t) (m : M) (r : Fin B) :
    κ (e.symm ((descend hD β₀).set m r, β₀)) = κ (e.symm (m, β₀)) := by
  have e1 : ((descend hD β₀).set m r, β₀) = e (setL S L hL (e.symm (m, β₀)) r) := by
    refine Prod.ext rfl ?_
    rw [hD.snd_set, Equiv.apply_symm_apply]
  rw [e1, Equiv.symm_apply_apply, hκ]

variable [DecidableEq O] [DecidableEq M] [DecidableEq Blk]

/-- **The units of a descending slot at live coordinates are those of the slot of the matrix parts beside the identity
on the bits.** -/
theorem op_descend (i : Blk) (r s : Fin B) (t t' : {o // L o}) :
    S.op i r s t.1 t'.1 =
      (descend hD β₀).op i r s (e t).1 (e t').1 * (1 : Matrix (Fin μ) (Fin μ) ℂ) (e t).2 (e t').2 := by
  simp only [op, Matrix.of_apply, Matrix.one_apply, descend_blk, descend_idx, descend_set, descend_live,
    ite_zero_mul_ite_zero, one_mul, true_and]
  refine if_congr ?_ rfl rfl
  have hl : S.live t'.1 = true := (hL _).1 t'.2
  have key : t.1 = S.set t'.1 r ↔ (e t).1 = (e (setL S L hL t' r)).1 ∧ (e t).2 = (e t').2 := by
    rw [← hD.snd_set t' r, ← Prod.ext_iff, e.apply_eq_iff_eq]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [key]
  simp only [hl, true_and, and_assoc]

end Descend

end IdxShift

namespace LabelProp

open SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Spaces Word

section Words

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop)
  [∀ x, DecidablePred (live x)]
  (C : QCoordsK (liveCoords K live))

/-- The split of the live coordinates of a letter into a matrix part and a bit. -/
def liveSplit (x : Fin n) : {t // live x t} ≃ Fin (C.dim₀ x) × Fin (C.μx x) :=
  (liveEnum K live x).symm.trans (C.sp x)

/-- The split of an enumerated live coordinate is the split of the coordinate. -/
theorem liveSplit_enum (x : Fin n) (s : Fin ((liveCoords K live).dim x)) :
    liveSplit K live C x (liveEnum K live x s) = C.sp x s := by
  simp only [liveSplit, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- **An operator of a letter splitting on the live coordinates**: its restriction to the live coordinates is the
Kronecker product of an operator of the matrix parts and one of the bits, and it keeps the live coordinates. -/
def LetterSplit (x : Fin n) (P : Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)
    (P₀ : Matrix (Fin (C.dim₀ x)) (Fin (C.dim₀ x)) ℂ) (Z : Matrix (Fin (C.μx x)) (Fin (C.μx x)) ℂ) : Prop :=
  (∀ s s', P (liveEmb K live x s) (liveEmb K live x s') = P₀ (C.sp x s).1 (C.sp x s').1 * Z (C.sp x s).2 (C.sp x s').2)
    ∧ (∀ o s, P o (liveEmb K live x s) ≠ 0 → live x o) ∧ (∀ s o, P (liveEmb K live x s) o ≠ 0 → live x o)

/-- The identity splits. -/
theorem letterSplit_one (x : Fin n) : LetterSplit K live C x 1 1 1 := by
  refine ⟨fun s s' => ?_, fun o s h => ?_, fun s o h => ?_⟩
  · simp only [Matrix.one_apply, ite_zero_mul_ite_zero, one_mul]
    refine if_congr ?_ rfl rfl
    rw [← Prod.ext_iff, (C.sp x).apply_eq_iff_eq]
    exact (liveEmb_injective K live x).eq_iff
  · rw [Matrix.one_apply] at h
    have e : o = liveEmb K live x s := by by_contra hne; exact h (ite_eq_right hne)
    rw [e]
    exact liveEmb_live K live x s
  · rw [Matrix.one_apply] at h
    have e : liveEmb K live x s = o := by by_contra hne; exact h (ite_eq_right hne)
    rw [← e]
    exact liveEmb_live K live x s

variable {K live C}

/-- Splitting families by position: splitting at every position and letter. -/
def PosSplit (F : PosFam K.dim) (F₀ : PosFam C.dim₀) (Z : PosFam C.μx) : Prop :=
  ∀ k x, LetterSplit K live C x (F k x) (F₀ k x) (Z k x)

/-- Position splits are preserved by shifting. -/
theorem PosSplit.shift {F : PosFam K.dim} {F₀ : PosFam C.dim₀} {Z : PosFam C.μx} (h : PosSplit F F₀ Z) (m : ℕ) :
    PosSplit (PosFam.shift m F) (PosFam.shift m F₀) (PosFam.shift m Z) := fun k x => h (k + m) x

/-- **The family equal to split operators at one position and to the identity elsewhere splits.** -/
theorem posSplit_single (m : ℕ) {P : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ}
    {P₀ : ∀ x, Matrix (Fin (C.dim₀ x)) (Fin (C.dim₀ x)) ℂ} {Z : ∀ x, Matrix (Fin (C.μx x)) (Fin (C.μx x)) ℂ}
    (h : ∀ x, LetterSplit K live C x (P x) (P₀ x) (Z x)) :
    PosSplit (PosFam.single m P) (PosFam.single m P₀) (PosFam.single m Z) := by
  intro k x
  by_cases hk : k = m
  · simp only [PosFam.single, hk, ↓reduceIte]
    exact h x
  · simp only [PosFam.single, hk, ↓reduceIte]
    exact letterSplit_one K live C x

/-- **The operators by position of split families restrict on live tuples to the Kronecker products of the operators by
position.** -/
theorem posOp_embW {F : PosFam K.dim} {F₀ : PosFam C.dim₀} {Z : PosFam C.μx} (h : PosSplit F F₀ Z) :
    ∀ (w : List (Fin n)) (s s' : WordIdx (liveCoords K live).dim w),
      posOp w F (embW (liveEmb K live) w s) (embW (liveEmb K live) w s') =
        krW C.sp (posOp w F₀) (posOp w Z) s s'
  | [], _, _ => by
    rw [krW_apply, posOp_nil_apply, posOp_nil_apply, posOp_nil_apply, one_mul]
  | x :: w, (t, s), (t', s') => by
    show posOp (x :: w) F (liveEmb K live x t, embW (liveEmb K live) w s) (liveEmb K live x t', _) = _
    rw [posOp_cons_apply, (h 0 x).1, posOp_embW (h.shift 1) w s s', krW_apply, krW_apply, splitW_cons, splitW_cons,
      posOp_cons_apply, posOp_cons_apply]
    ring

/-- **The operators by position of split families keep the live tuples**, on the left. -/
theorem posOp_live_left {F : PosFam K.dim} {F₀ : PosFam C.dim₀} {Z : PosFam C.μx} (h : PosSplit F F₀ Z) :
    ∀ (w : List (Fin n)) (s : WordIdx (liveCoords K live).dim w) (o : WordIdx K.dim w),
      posOp w F (embW (liveEmb K live) w s) o ≠ 0 → LiveW (liveEmb K live) w o
  | [], _, _, _ => ⟨(), rfl⟩
  | x :: w, (t, s), (o₁, o), hne => by
    rw [show embW (liveEmb K live) (x :: w) (t, s) = (liveEmb K live x t, embW (liveEmb K live) w s) from rfl,
      posOp_cons_apply] at hne
    obtain ⟨t', ht⟩ := exists_liveEmb K live ((h 0 x).2.2 t o₁ (left_ne_zero_of_mul hne))
    obtain ⟨s', hs⟩ := posOp_live_left (h.shift 1) w s o (right_ne_zero_of_mul hne)
    exact ⟨(t', s'), by rw [embW, ht, hs]⟩

/-- **The operators by position of split families keep the live tuples**, on the right. -/
theorem posOp_live_right {F : PosFam K.dim} {F₀ : PosFam C.dim₀} {Z : PosFam C.μx} (h : PosSplit F F₀ Z) :
    ∀ (w : List (Fin n)) (o : WordIdx K.dim w) (s : WordIdx (liveCoords K live).dim w),
      posOp w F o (embW (liveEmb K live) w s) ≠ 0 → LiveW (liveEmb K live) w o
  | [], _, _, _ => ⟨(), rfl⟩
  | x :: w, (o₁, o), (t, s), hne => by
    rw [show embW (liveEmb K live) (x :: w) (t, s) = (liveEmb K live x t, embW (liveEmb K live) w s) from rfl,
      posOp_cons_apply] at hne
    obtain ⟨t', ht⟩ := exists_liveEmb K live ((h 0 x).2.1 o₁ t (left_ne_zero_of_mul hne))
    obtain ⟨s', hs⟩ := posOp_live_right (h.shift 1) w o s (right_ne_zero_of_mul hne)
    exact ⟨(t', s'), by rw [embW, ht, hs]⟩

/-- A sum over the coordinate tuples of a word vanishing off the live tuples is the sum over the live tuples. -/
theorem sum_liveW_of_supp (w : List (Fin n)) (f : WordIdx K.dim w → ℂ)
    (hf : ∀ o, f o ≠ 0 → LiveW (liveEmb K live) w o) :
    ∑ o, f o = ∑ s : WordIdx (liveCoords K live).dim w, f (embW (liveEmb K live) w s) := by
  classical
  have hinj := embW_injective (liveEmb_injective K live) w
  rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_).symm
  by_contra hne
  obtain ⟨s, rfl⟩ := hf o hne
  exact ho (Finset.mem_image_of_mem _ (Finset.mem_univ s))

variable {u v : List (Fin n)}

/-- The restriction of a product by an operator keeping the live tuples on the left. -/
theorem mul_embW_left (U : Matrix (WordIdx K.dim v) (WordIdx K.dim v) ℂ)
    (X : Matrix (WordIdx K.dim v) (WordIdx K.dim u) ℂ)
    (hU : ∀ s o, U (embW (liveEmb K live) v s) o ≠ 0 → LiveW (liveEmb K live) v o)
    (s : WordIdx (liveCoords K live).dim v) (i : WordIdx K.dim u) :
    (U * X) (embW (liveEmb K live) v s) i =
      ∑ s' : WordIdx (liveCoords K live).dim v, U (embW (liveEmb K live) v s) (embW (liveEmb K live) v s') *
        X (embW (liveEmb K live) v s') i := by
  rw [Matrix.mul_apply]
  exact sum_liveW_of_supp v _ fun o h => hU s o (left_ne_zero_of_mul h)

/-- The restriction of a product by an operator keeping the live tuples on the right. -/
theorem mul_embW_right (X : Matrix (WordIdx K.dim v) (WordIdx K.dim u) ℂ)
    (V : Matrix (WordIdx K.dim u) (WordIdx K.dim u) ℂ)
    (hV : ∀ o s, V o (embW (liveEmb K live) u s) ≠ 0 → LiveW (liveEmb K live) u o)
    (j : WordIdx K.dim v) (s : WordIdx (liveCoords K live).dim u) :
    (X * V) j (embW (liveEmb K live) u s) =
      ∑ s' : WordIdx (liveCoords K live).dim u, X j (embW (liveEmb K live) u s') *
        V (embW (liveEmb K live) u s') (embW (liveEmb K live) u s) := by
  rw [Matrix.mul_apply]
  exact sum_liveW_of_supp u _ fun o h => hV o s (right_ne_zero_of_mul h)

variable {A : Type} {inp out : A → List (Fin n)}
  (Ψk : ∀ k (_ _ : J₀), Matrix (WordIdx K.dim (out k)) (WordIdx K.dim (inp k)) ℂ)

/-- **An intertwining law of a family with split operators by position restricts to the law of its restriction to the
live coordinates with the Kronecker products of the operators by position** (Lemma 17.27). -/
theorem krW_comm_of_posOp (k : A) (a c : J₀) {Fo : PosFam K.dim} {F₀o : PosFam C.dim₀} {Zo : PosFam C.μx}
    {Fi : PosFam K.dim} {F₀i : PosFam C.dim₀} {Zi : PosFam C.μx} (ho : PosSplit Fo F₀o Zo) (hi : PosSplit Fi F₀i Zi)
    (h : posOp (out k) Fo * Ψk k a c = Ψk k a c * posOp (inp k) Fi) :
    krW C.sp (posOp (out k) F₀o) (posOp (out k) Zo) * liveFam K live Ψk k a c =
      liveFam K live Ψk k a c * krW C.sp (posOp (inp k) F₀i) (posOp (inp k) Zi) := by
  ext j i
  have e := congrFun (congrFun h (embW (liveEmb K live) _ j)) (embW (liveEmb K live) _ i)
  rw [mul_embW_left _ _ (posOp_live_left ho _) j, mul_embW_right _ _ (posOp_live_right hi _) _ i] at e
  simp only [Matrix.mul_apply, liveFam, ← posOp_embW ho, ← posOp_embW hi]
  exact e

/-- **A law of two split operators by position acting alike on the output of a family restricts to the live
coordinates.** -/
theorem krW_out_of_posOp (k : A) (a c : J₀) {F₁ : PosFam K.dim} {F₀₁ : PosFam C.dim₀} {Z₁ : PosFam C.μx}
    {F₂ : PosFam K.dim} {F₀₂ : PosFam C.dim₀} {Z₂ : PosFam C.μx} (h₁ : PosSplit F₁ F₀₁ Z₁) (h₂ : PosSplit F₂ F₀₂ Z₂)
    (h : posOp (out k) F₁ * Ψk k a c = posOp (out k) F₂ * Ψk k a c) :
    krW C.sp (posOp (out k) F₀₁) (posOp (out k) Z₁) * liveFam K live Ψk k a c =
      krW C.sp (posOp (out k) F₀₂) (posOp (out k) Z₂) * liveFam K live Ψk k a c := by
  ext j i
  have e := congrFun (congrFun h (embW (liveEmb K live) _ j)) (embW (liveEmb K live) _ i)
  rw [mul_embW_left _ _ (posOp_live_left h₁ _) j, mul_embW_left _ _ (posOp_live_left h₂ _) j] at e
  simp only [Matrix.mul_apply, liveFam, ← posOp_embW h₁, ← posOp_embW h₂]
  exact e

/-- **A law of two split operators by position acting alike on the input of a family restricts to the live
coordinates.** -/
theorem krW_in_of_posOp (k : A) (a c : J₀) {F₁ : PosFam K.dim} {F₀₁ : PosFam C.dim₀} {Z₁ : PosFam C.μx}
    {F₂ : PosFam K.dim} {F₀₂ : PosFam C.dim₀} {Z₂ : PosFam C.μx} (h₁ : PosSplit F₁ F₀₁ Z₁) (h₂ : PosSplit F₂ F₀₂ Z₂)
    (h : Ψk k a c * posOp (inp k) F₁ = Ψk k a c * posOp (inp k) F₂) :
    liveFam K live Ψk k a c * krW C.sp (posOp (inp k) F₀₁) (posOp (inp k) Z₁) =
      liveFam K live Ψk k a c * krW C.sp (posOp (inp k) F₀₂) (posOp (inp k) Z₂) := by
  ext j i
  have e := congrFun (congrFun h (embW (liveEmb K live) _ j)) (embW (liveEmb K live) _ i)
  rw [mul_embW_right _ _ (posOp_live_right h₁ _) _ i, mul_embW_right _ _ (posOp_live_right h₂ _) _ i] at e
  simp only [Matrix.mul_apply, liveFam, ← posOp_embW h₁, ← posOp_embW h₂]
  exact e

end Words

/-! ## Units of descending slots and signs of the bit -/

section Units

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} {live : ∀ x, Fin (K.dim x) → Prop}
  [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords K live)} {Blk : Type} [DecidableEq Blk] {B : ℕ} (Acts : Fin n → Prop) [DecidablePred Acts]
  (S : ∀ x, Acts x → IdxShift (Fin (K.dim x)) Blk B) (hL : ∀ x h o, live x o ↔ (S x h).live o = true)
  (hD : ∀ x h, IdxShift.Descends (S x h) (live x) (liveSplit K live C x) (hL x h)) (β₀ : ∀ x, Fin (C.μx x))

/-- **The slots of the matrix parts** descended from slots of the live coordinates. -/
def descendSlots (x : Fin n) (h : Acts x) : IdxShift (Fin (C.dim₀ x)) Blk B := IdxShift.descend (hD x h) (β₀ x)

/-- **The units of the slots split with the identity on the bits.** -/
theorem letterSplit_letterOps (i : Blk) (r s : Fin B) (x : Fin n) :
    LetterSplit K live C x (letterOps Acts S i r s x) (letterOps Acts (descendSlots Acts S hL hD β₀) i r s x) 1 := by
  by_cases h : Acts x
  · have eL : letterOps Acts S i r s x = (S x h).op i r s := dite_eq_left h
    have eR : letterOps Acts (descendSlots Acts S hL hD β₀) i r s x = (descendSlots Acts S hL hD β₀ x h).op i r s :=
      dite_eq_left h
    rw [eL, eR]
    refine ⟨fun t t' => ?_, fun o t hne => ?_, fun t o hne => ?_⟩
    · have e := IdxShift.op_descend (hD x h) (β₀ x) i r s (liveEnum K live x t) (liveEnum K live x t')
      rw [liveSplit_enum, liveSplit_enum] at e
      exact e
    · have hc : (S x h).live (liveEmb K live x t) = true ∧ (S x h).blk (liveEmb K live x t) = i ∧
          (S x h).idx (liveEmb K live x t) = s ∧ o = (S x h).set (liveEmb K live x t) r := by
        by_contra hn
        exact hne (by simp only [IdxShift.op, Matrix.of_apply]; exact ite_eq_right hn)
      rw [hc.2.2.2, hL x h, (S x h).live_set]
      exact hc.1
    · have hc : (S x h).live o = true ∧ (S x h).blk o = i ∧ (S x h).idx o = s ∧
          liveEmb K live x t = (S x h).set o r := by
        by_contra hn
        exact hne (by simp only [IdxShift.op, Matrix.of_apply]; exact ite_eq_right hn)
      exact (hL x h o).2 hc.1
  · have eL : letterOps Acts S i r s x = 1 := dite_eq_right h
    have eR : letterOps Acts (descendSlots Acts S hL hD β₀) i r s x = 1 := dite_eq_right h
    rw [eL, eR]
    exact letterSplit_one K live C x

/-- **The units of the slots at a position split with the identity on the bits.** -/
theorem posSplit_letterOps (m : ℕ) (i : Blk) (r s : Fin B) :
    PosSplit (PosFam.single m (letterOps Acts S i r s))
      (PosFam.single m (letterOps Acts (descendSlots Acts S hL hD β₀) i r s))
      (PosFam.single m 1) :=
  posSplit_single m fun x => letterSplit_letterOps Acts S hL hD β₀ i r s x

/-- **The keys of a coordinate tuple**: the list of the values of a function of the coordinates of the letters. -/
def keysW {d : Fin n → ℕ} {γ : Type} (κ : ∀ x, Fin (d x) → γ) : ∀ w : List (Fin n), WordIdx d w → List γ
  | [], _ => []
  | x :: w, s => κ x s.1 :: keysW κ w s.2

omit [DecidableEq Blk] [DecidablePred Acts] in
/-- **Operators by position keeping a function of the coordinates keep the keys of the tuples** at their nonzero
entries. -/
theorem keysW_of_posOp {d : Fin n → ℕ} {γ : Type} (κ : ∀ x, Fin (d x) → γ) (Fp : PosFam d)
    (hF : ∀ k x t t', Fp k x t t' ≠ 0 → κ x t = κ x t') :
    ∀ (w : List (Fin n)) (j j' : WordIdx d w), posOp w Fp j j' ≠ 0 → keysW κ w j = keysW κ w j' := by
  intro w
  induction w generalizing Fp with
  | nil => intro _ _ _; rfl
  | cons x w ih =>
    rintro ⟨t, j⟩ ⟨t', j'⟩ hne
    rw [posOp_cons_apply] at hne
    show κ x t :: keysW κ w j = κ x t' :: keysW κ w j'
    rw [hF 0 x t t' (left_ne_zero_of_mul hne),
      ih (PosFam.shift 1 Fp) (fun k x t t' h => hF (k + 1) x t t' h) j j' (right_ne_zero_of_mul hne)]

/-- **The units of slots at a position keep every function of the coordinates kept by the moves of the slots.** -/
theorem keys_letterOps {d : Fin n → ℕ} {γ : Type} (S₀ : ∀ x, Acts x → IdxShift (Fin (d x)) Blk B)
    (κ : ∀ x, Fin (d x) → γ) (hκ : ∀ x h t r, κ x ((S₀ x h).set t r) = κ x t) (p : ℕ) (i : Blk) (r s : Fin B) :
    ∀ k x t t', PosFam.single p (letterOps Acts S₀ i r s) k x t t' ≠ 0 → κ x t = κ x t' := by
  intro k x t t' hne
  have hone : ∀ (M : Matrix (Fin (d x)) (Fin (d x)) ℂ), M = 1 → M t t' ≠ 0 → κ x t = κ x t' := by
    rintro M rfl h
    rw [Matrix.one_apply] at h
    have e : t = t' := by by_contra hn; exact h (ite_eq_right hn)
    rw [e]
  unfold PosFam.single at hne
  split_ifs at hne with hk
  · unfold letterOps at hne
    split_ifs at hne with h
    · have hc : (S₀ x h).live t' = true ∧ (S₀ x h).blk t' = i ∧ (S₀ x h).idx t' = s ∧ t = (S₀ x h).set t' r := by
        by_contra hn
        exact hne (by simp only [IdxShift.op, Matrix.of_apply]; exact ite_eq_right hn)
      rw [hc.2.2.2, hκ]
    · exact hone _ rfl hne
  · exact hone _ rfl hne

end Units

section Signs

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} {K : KronCoords n J₀} {live : ∀ x, Fin (K.dim x) → Prop}
  [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords K live)}

end Signs

/-! ## Descent on the bit coordinates of a toggle -/

section Tog

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop)
  [∀ x, DecidablePred (live x)]
  (q : Fin n → Prop) [DecidablePred q] (tog : ∀ x, {t // live x t} → {t // live x t})
  (bit : ∀ x, {t // live x t} → Fin 2) (htog : ∀ x, q x → ∀ t, tog x (tog x t) = t)
  (hbit : ∀ x, q x → ∀ t, bit x (tog x t) = bit x t + 1)
  (htlab : ∀ x, q x → ∀ t, K.lab x (tog x t).1 = K.lab x t.1)

/-- The bit coordinates of a toggle, at a live coordinate. -/
theorem liveSplit_ofTog (x : Fin n) (t : {t // live x t}) :
    liveSplit K live (qCoordsOfTog K live q tog bit htog hbit htlab) x t =
      ((Fintype.equivFin _) (togLetterSplit K live q tog bit htog hbit x t).1,
        (togLetterSplit K live q tog bit htog hbit x t).2) := by
  show (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)) (togLetterSplit K live q tog bit htog hbit x
    ((liveEnum K live x) ((liveEnum K live x).symm t))) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The split of a coordinate under a toggle. -/
theorem togSplit_fst_val {T : Type} (tg : T → T) (bt : T → Fin 2) (htg : ∀ t, tg (tg t) = t)
    (hbt : ∀ t, bt (tg t) = bt t + 1) (t : T) :
    ((togSplit tg bt htg hbt t).1 : T) = if bt t = 0 then t else tg t := by
  simp only [togSplit, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- Two elements have the same representative of bit zero exactly when they are equal or partners. -/
theorem togSplit_fst_eq_iff {T : Type} (tg : T → T) (bt : T → Fin 2) (htg : ∀ t, tg (tg t) = t)
    (hbt : ∀ t, bt (tg t) = bt t + 1) (t t' : T) :
    (togSplit tg bt htg hbt t).1 = (togSplit tg bt htg hbt t').1 ↔ t = t' ∨ t = tg t' := by
  rw [Subtype.ext_iff, togSplit_fst_val, togSplit_fst_val]
  by_cases b : bt t = 0 <;> by_cases b' : bt t' = 0 <;> simp only [b, b', ↓reduceIte]
  · refine ⟨Or.inl, ?_⟩
    rintro (e | e)
    · exact e
    · exfalso
      have h1 := hbt t'
      rw [← e, b, b'] at h1
      exact absurd h1 (by decide)
  · refine ⟨Or.inr, ?_⟩
    rintro (e | e)
    · subst e
      exact absurd b b'
    · exact e
  · constructor
    · intro e
      right
      rw [← e, htg]
    · rintro (e | e)
      · subst e
        exact absurd b' b
      · rw [e, htg]
  · constructor
    · intro e
      left
      rw [← htg t, e, htg]
    · rintro (e | e)
      · rw [e]
      · exfalso
        have h1 := hbt t'
        rw [← e, fin2_ne_zero b, fin2_ne_zero b'] at h1
        exact absurd h1 (by decide)

/-- The first components of the toggled letter split agree iff the coordinates agree up to
    toggling. -/
theorem togLetterSplit_fst_eq_iff (x : Fin n) (t t' : {t // live x t}) :
    (togLetterSplit K live q tog bit htog hbit x t).1 = (togLetterSplit K live q tog bit htog hbit x t').1 ↔
      (t = t' ∨ (q x ∧ t = tog x t')) := by
  unfold togLetterSplit
  by_cases h : q x
  · simp only [h, ↓reduceDIte, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.apply_eq_iff_eq,
      true_and]
    exact togSplit_fst_eq_iff (tog x) (bit x) (htog x h) (hbit x h) t t'
  · simp only [h, ↓reduceDIte, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.apply_eq_iff_eq,
      false_and, or_false]
    constructor
    · intro e
      exact e
    · intro e
      rw [e]

/-- The bit of the toggled letter split. -/
theorem togLetterSplit_snd_val (x : Fin n) (t : {t // live x t}) :
    ((togLetterSplit K live q tog bit htog hbit x t).2 : ℕ) = if q x then (bit x t : ℕ) else 0 := by
  unfold togLetterSplit
  split_ifs with h
  · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd, finCongr_apply, Fin.val_cast, togSplit,
      Equiv.coe_fn_mk]
  · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd, finCongr_apply, Fin.val_cast]
    exact Fin.val_eq_zero _

variable {Blk : Type} {B : ℕ} {x : Fin n} (S : IdxShift (Fin (K.dim x)) Blk B) (hL : ∀ o, live x o ↔ S.live o = true)

/-- **A slot commuting with the toggle descends to the matrix parts of the bit coordinates of the toggle**: on a
letter of type Q moving an index keeps the bit and commutes with the toggle, and the toggle keeps the block and the
index. -/
theorem descends_ofTog (hb : q x → ∀ t r, bit x (IdxShift.setL S (live x) hL t r) = bit x t)
    (ht : q x → ∀ t r, tog x (IdxShift.setL S (live x) hL t r) = IdxShift.setL S (live x) hL (tog x t) r)
    (hk : q x → ∀ t, S.blk (tog x t).1 = S.blk t.1 ∧ S.idx (tog x t).1 = S.idx t.1) :
    IdxShift.Descends S (live x) (liveSplit K live (qCoordsOfTog K live q tog bit htog hbit htlab) x) hL := by
  have hfst : ∀ t t' : {t // live x t},
      (liveSplit K live (qCoordsOfTog K live q tog bit htog hbit htlab) x t).1 =
        (liveSplit K live (qCoordsOfTog K live q tog bit htog hbit htlab) x t').1 ↔
      (t = t' ∨ (q x ∧ t = tog x t')) := fun t t' => by
    rw [liveSplit_ofTog, liveSplit_ofTog]
    exact (Fintype.equivFin _).injective.eq_iff.trans (togLetterSplit_fst_eq_iff K live q tog bit htog hbit x t t')
  refine ⟨fun t r => ?_, fun t t' r e => ?_, fun t t' e => ?_, fun t t' e => ?_⟩
  · rw [liveSplit_ofTog, liveSplit_ofTog]
    apply Fin.ext
    rw [togLetterSplit_snd_val, togLetterSplit_snd_val]
    split_ifs with h
    · rw [hb h t r]
    · rfl
  · rcases (hfst t t').1 e with rfl | ⟨h, rfl⟩
    · rfl
    · exact (hfst _ _).2 (Or.inr ⟨h, (ht h t' r).symm⟩)
  · rcases (hfst t t').1 e with rfl | ⟨h, rfl⟩
    · rfl
    · exact (hk h t').1
  · rcases (hfst t t').1 e with rfl | ⟨h, rfl⟩
    · rfl
    · exact (hk h t').2

end Tog

end LabelProp

end SymPlGH.Evaluation.Ordinary.TypedRecord
