module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindKeysLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedW
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Keyed matrix parts of the gates through implementers on the live coordinates, type Q

See Lemma 17.27.

The image under an implementer of the units of a slot at a position of a word is the operator by position of a
combination of the units of the letter (`conj_wordShift_op`). Such combinations lift from the matrix parts to the
coordinates like the units (`posOp_conj_lift_mul_KWL`, `KWL_mul_posOp_conj_lift`), and so do the closure of the sets
of matrix parts under the moves of the slots, the blocks of the slots on them and the strands as images of the
indices (`liftQSetL_set`, `liftShiftL_blk`, `tupT_liftQL_idx`). So the calculation of the gates through implementers
of the M route runs on the matrix parts of the live coordinates: the matrix of matrix parts of an edge, a line
exchange, a field insertion, an odd field and an odd leaf is keyed at the keys of its implementers with rank one off
its carrier (`edge_keyedQLW`, `exch_keyedQLW`, `evenField_keyedQLW`, `oddField_keyedQLW`, `oddLeaf_keyedQLW`), the rank
condition read back through the lift (`keysSep_of_liftL`).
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

/-! ## Images of units under an implementer as operators by position -/

section Conj

variable {n : ℕ} {dim : Fin n → ℕ} {Blk : Type} [DecidableEq Blk] {B : ℕ} (Acts : Fin n → Prop)
  [DecidablePred Acts] (S : ∀ x : Fin n, Acts x → IdxShift (Fin (dim x)) Blk B)

/-- **The images of the units of the letters under an implementer**: at a letter carrying matrix units the
combination of the units of its slot at the image block, the identity times the sum of the coefficients elsewhere. -/
def conjOps (J : UnitImpl Blk B) (i : Blk) (p q : Fin B) : ∀ x : Fin n, Matrix (Fin (dim x)) (Fin (dim x)) ℂ :=
  fun x => ∑ rs : Fin B × Fin B, (J.W i rs.1 p * J.Wi i q rs.2) • letterOps Acts S (J.blk i) rs.1 rs.2 x

/-- **The image under an implementer of the units of the slot at a position of a word** is the operator by position
of the images of the units of the letters. -/
theorem conj_wordShift_op (J : UnitImpl Blk B) (w : List (Fin n)) (m : ℕ) (hm : m < w.length) (h : Acts w[m])
    (i : Blk) (p q : Fin B) :
    J.conj (fun j r s => (wordShift Acts S w m hm h).op j r s) i p q =
      posOp w (PosFam.single m (conjOps Acts S J i p q)) := by
  unfold conjOps
  rw [posOp_single_sum (fun rs : Fin B × Fin B => J.W i rs.1 p * J.Wi i q rs.2)
    (fun rs => letterOps Acts S (J.blk i) rs.1 rs.2) w m hm]
  simp only [posOp_single_op Acts S _ _ _ w m hm h]
  unfold UnitImpl.conj
  rw [← Finset.univ_product_univ, Finset.sum_product]

end Conj

/-! ## Lifting the images of the units -/

section LiftConj

variable {D D₀ μ E : ℕ} (e : Fin D ≃ (Fin D₀ × Fin μ) ⊕ Fin E)

/-- **Combinations of matrices agreeing with matrices of matrix parts agree.** -/
theorem liveCompat_sum {κ : Type} [Fintype κ] (c : κ → ℂ) (F : κ → Matrix (Fin D) (Fin D) ℂ)
    (F₀ : κ → Matrix (Fin D₀) (Fin D₀) ℂ) (h : ∀ k, LiveCompat e (F k) (F₀ k)) :
    LiveCompat e (∑ k, c k • F k) (∑ k, c k • F₀ k) where
  live p' p := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, (h _).live, Finset.sum_mul, mul_assoc]
  mixL p a := by simp [Matrix.sum_apply, (h _).mixL]
  mixR a p := by simp [Matrix.sum_apply, (h _).mixR]

end LiftConj

section LiftWords

variable {n : ℕ} {dim dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  (hμ : ∀ x, 0 < μ x) {Blk : Type} [Nonempty Blk] [DecidableEq Blk] {B : ℕ} [NeZero B] (Acts : Fin n → Prop)
  [DecidablePred Acts] (S₀ : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B) {u : List (Fin n)}

/-- The letter operators are live-compatible. -/
theorem liveCompat_letterOps (i : Blk) (r s : Fin B) (x : Fin n) :
    LiveCompat (sp x) (letterOps Acts (liftShiftsL sp Acts S₀) i r s x) (letterOps Acts S₀ i r s x) := by
  unfold letterOps
  by_cases h : Acts x
  · simp only [h, ↓reduceDIte]
    exact liveCompat_op (sp x) (S₀ x h) i r s
  · simp only [h, ↓reduceDIte]
    exact liveCompat_one (sp x)

/-- Implementer conjugations are live-compatible. -/
theorem liveCompat_conj (J : UnitImpl Blk B) (m : ℕ) (i : Blk) (p q : Fin B) (k : ℕ) (x : Fin n) :
    LiveCompat (sp x) (PosFam.single m (conjOps Acts (liftShiftsL sp Acts S₀) J i p q) k x)
      (PosFam.single m (conjOps Acts S₀ J i p q) k x) := by
  unfold PosFam.single
  split_ifs
  · unfold conjOps
    exact liveCompat_sum (sp x) (fun rs : Fin B × Fin B => J.W i rs.1 p * J.Wi i q rs.2)
      (fun rs => letterOps Acts (liftShiftsL sp Acts S₀) (J.blk i) rs.1 rs.2 x)
      (fun rs => letterOps Acts S₀ (J.blk i) rs.1 rs.2 x) fun rs => liveCompat_letterOps sp Acts S₀ _ _ _ x
  · exact liveCompat_one (sp x)

/-- **The images of the units of a lifted slot act on a lifted matrix from the left through the matrix parts.** -/
theorem posOp_conj_lift_mul_KWL (J : UnitImpl Blk B) (w : List (Fin n)) (m : ℕ) (i : Blk) (p q : Fin B)
    (M : Matrix (WordIdx dim₀ w) (WordIdx dim₀ u) ℂ) :
    posOp w (PosFam.single m (conjOps Acts (liftShiftsL sp Acts S₀) J i p q)) * KWL sp hμ M =
      KWL sp hμ (posOp w (PosFam.single m (conjOps Acts S₀ J i p q)) * M) :=
  posOp_mul_KWL sp hμ _ _ (liveCompat_conj sp Acts S₀ J m i p q) M

/-- **The images of the units of a lifted slot act on a lifted matrix from the right through the matrix parts.** -/
theorem KWL_mul_posOp_conj_lift (J : UnitImpl Blk B) (w : List (Fin n)) (m : ℕ) (i : Blk) (p q : Fin B)
    (M : Matrix (WordIdx dim₀ u) (WordIdx dim₀ w) ℂ) :
    KWL sp hμ M * posOp w (PosFam.single m (conjOps Acts (liftShiftsL sp Acts S₀) J i p q)) =
      KWL sp hμ (M * posOp w (PosFam.single m (conjOps Acts S₀ J i p q))) :=
  KWL_mul_posOp sp hμ _ _ (liveCompat_conj sp Acts S₀ J m i p q) M

end LiftWords

/-! ## Lifting the facts of the sets of matrix parts -/

section LiftSets

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (pdim Φ σ x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  {k : ℕ} [NeZero k] {s : Fin n → ℕ} (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)
  {Blk : Type} [Nonempty Blk] {B : ℕ} [NeZero B] (hμ : ∀ x, 0 < μ x)

/-- **The lifted sets are closed under the moves of a lifted slot** when the sets of matrix parts are closed under the
moves of the slot. -/
theorem liftQSetL_set (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (m : ℕ) (hQ : ∀ t r, Q m x t → Q m x (S.set t r)) (t : Fin (pdim Φ σ x)) (r : Fin B)
    (ht : LiftQSetL sp hμ Q m x t) : LiftQSetL sp hμ Q m x ((liftShiftL (sp x) S).set t r) := by
  rcases hs : sp x t with p | a
  · simp only [LiftQSetL, hs, Sum.elim_inl] at ht
    simp only [LiftQSetL, liftShiftL, hs, Sum.elim_inl, Equiv.apply_symm_apply]
    exact ⟨hQ _ r ht.1, ht.2⟩
  · simp [LiftQSetL, hs] at ht

/-- **The block of a lifted slot on a lifted set** is the block of the slot at the matrix part. -/
theorem liftShiftL_blk_of (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (m : ℕ) (β : Blk) (hβ : ∀ t, Q m x t → S.blk t = β) (t : Fin (pdim Φ σ x)) (ht : LiftQSetL sp hμ Q m x t) :
    (liftShiftL (sp x) S).blk t = β := by
  rcases hs : sp x t with p | a
  · simp only [LiftQSetL, hs, Sum.elim_inl] at ht
    simp only [liftShiftL, hs, Sum.elim_inl]
    exact hβ _ ht.1
  · simp [LiftQSetL, hs] at ht

/-- **A strand of a lifted set is the image of the index of a lifted slot** when on the set of matrix parts it is the
image of the index of the slot. -/
theorem tupT_liftQL_idx (x : Fin n) (S : IdxShift (Fin (dim₀ x)) Blk B) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop)
    (m : ℕ) (j : Fin (s x)) (f : Fin B → Fin k) (hf : ∀ t, Q m x t → tup₀ x t j = f (S.idx t)) (t : Fin (pdim Φ σ x))
    (ht : LiftQSetL sp hμ Q m x t) : tupT Φ σ s (liftTupL sp tup₀) x t j = f ((liftShiftL (sp x) S).idx t) := by
  rw [tupT_liftTupL]
  rcases hs : sp x t with p | a
  · simp only [LiftQSetL, hs, Sum.elim_inl] at ht
    simp only [tupOfL, liftShiftL, hs, Sum.elim_inl]
    exact hf _ ht.1
  · simp [LiftQSetL, hs] at ht

variable {G : Type} [Nonempty G] [DecidableEq G] {sd : ℕ} [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  (gr₀ : ∀ x, Fin (dim₀ x) → G) {u v : List (Fin n)}

/-- **The rank condition of a block read through maps of the coordinates.** -/
theorem keysSep_comap {S O I O₀ I₀ : Type} {m nk : ℕ} {key : Fin m → Prop} {c : Fin m}
    {pos : Fin m → S → S → Fin nk × Fin nk} {Bk : O → I → ℂ} {sO : O → S} {sI : I → S}
    (hk : KeysSep key c pos Bk sO sI) (B₀ : O₀ → I₀ → ℂ) (sO₀ : O₀ → S) (sI₀ : I₀ → S) (f : O₀ → O) (g : I₀ → I)
    (hB : ∀ o i, Bk (f o) (g i) = B₀ o i) (hsO : ∀ o, sO (f o) = sO₀ o) (hsI : ∀ i, sI (g i) = sI₀ i) :
    KeysSep key c pos B₀ sO₀ sI₀ := by
  intro j hj hjc o₁ i₁ o₂ i₂ o₃ i₃ o₄ i₄ h₁ h₂ h₃ h₄ hk' h13 h24
  have e := hk j hj hjc (f o₁) (g i₁) (f o₂) (g i₂) (f o₃) (g i₃) (f o₄) (g i₄) (by rwa [hB]) (by rwa [hB])
    (by rwa [hB]) (by rwa [hB]) (fun k' hk₁ hk₂ => by simp only [hsO, hsI]; exact hk' k' hk₁ hk₂)
    (by simp only [hsO, hsI]; exact h13) (by simp only [hsO, hsI]; exact h24)
  rwa [hB, hB, hB, hB] at e

/-- **The rank condition of a matrix of matrix parts read back from its lift.** -/
theorem keysSep_of_liftL {m nk : ℕ} {key : Fin m → Prop} {c : Fin m}
    {pos : Fin m → List (Fin sd) → List (Fin sd) → Fin nk × Fin nk}
    (M : Matrix (WordIdx dim₀ v) (WordIdx dim₀ u) ℂ)
    (hk : KeysSep key c pos (fun o i => KWL sp hμ M o i)
      (fun o => toListS s v (tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) v o))
      (fun i => toListS s u (tupCoords Φ σ crd s (liftGrL sp gr₀) (liftTupL sp tup₀) u i))) :
    KeysSep key c pos (fun o i => M o i) (fun o => toListS s v (tupCoordsQ s gr₀ tup₀ crd v o))
      (fun i => toListS s u (tupCoordsQ s gr₀ tup₀ crd u i)) :=
  keysSep_comap hk _ _ _ (embZW sp hμ v) (embZW sp hμ u) (fun o i => KWL_embZW sp hμ M o i)
    (fun o => by rw [tupCoords_embZW]) (fun i => by rw [tupCoords_embZW])

end LiftSets

/-! ## The keyed matrix parts of the gates through implementers -/

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {dim₀ μ dd : Fin n → ℕ} (sp : ∀ x, Fin (pdim Φ σ x) ≃ (Fin (dim₀ x) × Fin (μ x)) ⊕ Fin (dd x))
  {G : Type} [DecidableEq G] [Nonempty G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} (gr₀ : ∀ x, Fin (dim₀ x) → G) (tup₀ : ∀ x, Fin (dim₀ x) → Fin (s x) → Fin k)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] [Nonempty Blk] {B : ℕ} [NeZero B] {Acts : Fin n → Prop}
  [DecidablePred Acts] (Srow Scol : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B) (hμ : ∀ x, 0 < μ x)

open scoped Ribbon.Notation.SKL_LR_etc Ribbon.Notation.IS

set_option hygiene false in
local notation "IS2" x:max Q:max Q':max h:max =>
  fun m => ⟨idxStrand_liftQL sp tup₀ hμ x _ _ Q m (h m).1, idxStrand_liftQL sp tup₀ hμ x _ _ Q' m (h m).2⟩

open scoped Ribbon.Notation.TI

set_option hygiene false in
local notation "TI2" x:max Q:max Q':max h:max =>
  fun m => ⟨tupInj_liftQL sp tup₀ hμ x Q m (h m).1, tupInj_liftQL sp tup₀ hμ x Q' m (h m).2⟩

set_option hygiene false in
local notation "STQ" w:max => fun o => toListS s w (tupCoordsQ s gr₀ tup₀ crd w o)

/-- **An intertwining through an implementer on the output lifts**: from the matrix parts to the coordinates. -/
theorem lift_conj_out {wo wi : List (Fin n)} (J : UnitImpl Blk B) (So Si : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B)
    (mo mi : ℕ) (hmo : mo < wo.length) (hmi : mi < wi.length) (ho : Acts wo[mo]) (hi : Acts wi[mi])
    (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (h : ∀ i p q, J.conj (fun j r s => (wordShift Acts So wo mo hmo ho).op j r s) i p q * M =
      M * (wordShift Acts Si wi mi hmi hi).op i p q) (i : Blk) (p q : Fin B) :
    J.conj (fun j r s => (wordShift Acts (liftShiftsL sp Acts So) wo mo hmo ho).op j r s) i p q * KW M =
      KW M * (wordShift Acts (liftShiftsL sp Acts Si) wi mi hmi hi).op i p q := by
  rw [conj_wordShift_op, ← posOp_single_op, posOp_conj_lift_mul_KWL, KWL_mul_posOp_lift,
    ← conj_wordShift_op Acts So J wo mo hmo ho, h i p q, posOp_single_op Acts Si i p q wi mi hmi hi]

/-- **An equality through an implementer on the input lifts**: from the matrix parts to the coordinates. -/
theorem lift_conj_in {wo wi : List (Fin n)} (J : UnitImpl Blk B) (S₁ S₂ : ∀ x, Acts x → IdxShift (Fin (dim₀ x)) Blk B)
    (mi : ℕ) (hmi : mi < wi.length) (hi : Acts wi[mi]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (h : ∀ i p q, M * J.conj (fun j r s => (wordShift Acts S₁ wi mi hmi hi).op j r s) i p q =
      M * (wordShift Acts S₂ wi mi hmi hi).op i q p) (i : Blk) (p q : Fin B) :
    KW M * J.conj (fun j r s => (wordShift Acts (liftShiftsL sp Acts S₁) wi mi hmi hi).op j r s) i p q =
      KW M * (wordShift Acts (liftShiftsL sp Acts S₂) wi mi hmi hi).op i q p := by
  rw [conj_wordShift_op, KWL_mul_posOp_conj_lift, ← posOp_single_op, KWL_mul_posOp_lift,
    ← conj_wordShift_op Acts S₁ J wi mi hmi hi, h i p q, posOp_single_op Acts S₂ i q p wi mi hmi hi]

include sp hμ in
/-- **The matrix part of an edge through its two implementers is keyed at the reversal pairs and the carrier, with rank
one off the carrier** (Lemma 17.27) under the conditions of `edge_keyedW` on the matrix parts. -/
theorem edge_keyedQLW (b : Bool) (JΨ JΦ : UnitImpl Blk B) (x : Fin n) (hX : Acts x) (hsx : s x = 4)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x]) (ho0 : 0 < wo.length) (hi0 : 0 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[0]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JΨ.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Scol wi 0 hi0 hai).op i p q)
    (hV : ∀ i p q, JΦ.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Srow wi 0 hi0 hai).op i p q)
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (dim₀ z) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hunit : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x) ∧ TupInj₀ tup₀ x (Qi m x))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tup₀ x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tup₀ x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 0 x t → tup₀ x t ⟨3, by omega⟩ = gR ((Scol x hX).idx t))
    (htCi : ∀ t, Qi 0 x t → tup₀ x t ⟨0, by omega⟩ = gC ((Srow x hX).idx t)) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (edgePos crd) (fun o i => M o i) (STQ wo) (STQ wi) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (edgePos crd)
        (fun o i => M o i) (STQ wo) (STQ wi) := by
  have hK := edge_keyedW crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b JΨ JΦ x hX hsx hwo hwi ho0 hi0
    hao hai (KW M) (fun y h h' => indep_liftL (sp y) _ _ (hind y h h'))
    (lift_conj_out sp hμ JΨ Srow Scol 0 0 ho0 hi0 hao hai M hW)
    (lift_conj_out sp hμ JΦ Scol Srow 0 0 ho0 hi0 hao hai M hV)
    (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
    (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQR t r ht) (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQC t r ht)
    βR βC (fun t ht => ⟨liftShiftL_blk_of sp hμ x _ Qo 0 βR (fun t h => (hβ t h).1) t ht,
      liftShiftL_blk_of sp hμ x _ Qo 0 βC (fun t h => (hβ t h).2) t ht⟩)
    (SKL hkRx) (SKL hkCx) (unit_liftTupL sp tup₀ x _ hunit) (IS2 x Qo Qi hbRx) (IS2 x Qo Qi hbCx)
    (TI2 x Qo Qi hinjx) fR gR fC gC hfRi hgRi hfCi hgCi
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fR htR t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fC htC t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 0 _ gR htRi t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 0 _ gC htCi t ht)
  exact ⟨keyedBy_of_liftL sp gr₀ tup₀ hμ crd M hK.1, keysSep_of_liftL sp tup₀ hμ crd gr₀ M hK.2⟩

include sp hμ in
/-- **The matrix part of a line exchange through its two implementers is keyed at the row and the column of its `X`
and the carrier, with rank one off the carrier** (Lemma 17.27) under the conditions of `exch_keyedW` on the
matrix parts. -/
theorem exch_keyedQLW (b : Bool) (JL JR : UnitImpl Blk B) (x z : Fin n) (hX : Acts x) (hsx : s x = 4)
    (hsz : s z = 2) (hz : ∀ t (j : Fin (s z)), tup₀ z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x, z]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hunit : UnitConst₀ tup₀ x ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x) ∧ TupInj₀ tup₀ x (Qi m x))
    (hinjz : ∀ m, TupInj₀ tup₀ z (Qo m z) ∧ TupInj₀ tup₀ z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tup₀ x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tup₀ x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tup₀ x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tup₀ x t ⟨3, by omega⟩ = gC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (exchPos crd) (fun o i => M o i) (STQ wo) (STQ wi) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (exchPos crd)
        (fun o i => M o i) (STQ wo) (STQ wi) := by
  have hK := exch_keyedW crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC b JL JR x z hX hsx hsz
    (zero_liftTupL sp tup₀ z hz) hwo hwi ho0 hi1 hao hai (KW M) (fun y h h' => indep_liftL (sp y) _ _ (hind y h h'))
    (lift_conj_out sp hμ JL Srow Srow 0 1 ho0 hi1 hao hai M hW)
    (lift_conj_out sp hμ JR Scol Scol 0 1 ho0 hi1 hao hai M hV)
    (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
    (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQR t r ht) (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQC t r ht)
    βR βC (fun t ht => ⟨liftShiftL_blk_of sp hμ x _ Qo 0 βR (fun t h => (hβ t h).1) t ht,
      liftShiftL_blk_of sp hμ x _ Qo 0 βC (fun t h => (hβ t h).2) t ht⟩)
    (SKL hkRx) (SKL hkCx) (unit_liftTupL sp tup₀ x _ hunit) (IS2 x Qo Qi hbRx) (IS2 x Qo Qi hbCx)
    (TI2 x Qo Qi hinjx) (TI2 z Qo Qi hinjz) fR gR fC gC hfRi hgRi hfCi hgCi
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fR htR t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fC htC t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ gR htRi t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ gC htCi t ht)
  exact ⟨keyedBy_of_liftL sp gr₀ tup₀ hμ crd M hK.1, keysSep_of_liftL sp tup₀ hμ crd gr₀ M hK.2⟩

include sp hμ in
/-- **The matrix part of a field insertion through its two implementers is keyed at the row and the column of its `A`
and the line, with rank one off the line** (Lemma 17.27) under the conditions of `evenField_keyedW_of_agree`
on the matrix parts. -/
theorem evenField_keyedQLW (JL JR : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 2)
    (hz : ∀ t (j : Fin (s z)), tup₀ z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨1, by omega⟩ (Qo m x) ∧
      IdxStrand₀ tup₀ x (Scol x hX) ⟨1, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x) ∧ TupInj₀ tup₀ x (Qi m x))
    (hinjz : ∀ m, TupInj₀ tup₀ z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tup₀ x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tup₀ x t ⟨1, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tup₀ x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tup₀ x t ⟨1, by omega⟩ = gC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => M o i) (STQ wo) (STQ wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd) (fun o i => M o i) (STQ wo) (STQ wi) := by
  have hK := evenField_keyedW crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC JL JR z x hX hsz hsx
    (zero_liftTupL sp tup₀ z hz) hwo hwi ho0 hi1 hao hai (KW M) (fun y h h' => indep_liftL (sp y) _ _ (hind y h h'))
    (lift_conj_out sp hμ JL Srow Srow 0 1 ho0 hi1 hao hai M hW)
    (lift_conj_out sp hμ JR Scol Scol 0 1 ho0 hi1 hao hai M hV)
    (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
    (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQR t r ht) (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQC t r ht)
    βR βC (fun t ht => ⟨liftShiftL_blk_of sp hμ x _ Qo 0 βR (fun t h => (hβ t h).1) t ht,
      liftShiftL_blk_of sp hμ x _ Qo 0 βC (fun t h => (hβ t h).2) t ht⟩)
    (SKL hkRx) (SKL hkCx) (IS2 x Qo Qi hbRx) (IS2 x Qo Qi hbCx)
    (TI2 x Qo Qi hinjx) (TI z Qi hinjz) fR gR fC gC hfRi hgRi hfCi hgCi
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fR htR t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fC htC t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ gR htRi t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ gC htCi t ht)
  exact ⟨keyedBy_of_liftL sp gr₀ tup₀ hμ crd M hK.1, keysSep_of_liftL sp tup₀ hμ crd gr₀ M hK.2⟩

include sp hμ in
/-- **The matrix part of an odd field through its two implementers is keyed at the row and the column of its `X`
against those of the `A` after the line and at the multiplicity strand of the `X`, with rank one off the carrier**
(Lemma 17.27) under the conditions of `oddField_keyedW` on the matrix parts. -/
theorem oddField_keyedQLW (JL JR : UnitImpl Blk B) (z a x : Fin n) (hA : Acts a) (hX : Acts x) (hsz : s z = 2)
    (hsa : s a = 2) (hsx : s x = 4) (hz : ∀ t (j : Fin (s z)), tup₀ z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, a]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * M =
      M * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop)
    (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qo wo o ∧ WordIn₀ Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps₀ tup₀ a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps₀ tup₀ a (Scol a hA) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRa : ∀ m, IdxStrand₀ tup₀ a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand₀ tup₀ a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qo m x)) (hinja : ∀ m, TupInj₀ tup₀ a (Qi m a))
    (hinjz : ∀ m, TupInj₀ tup₀ z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tup₀ x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tup₀ x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 a t → tup₀ a t ⟨0, by omega⟩ = gR ((Srow a hA).idx t))
    (htCi : ∀ t, Qi 1 a t → tup₀ a t ⟨1, by omega⟩ = gC ((Scol a hA).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd) (fun o i => M o i) (STQ wo) (STQ wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd) (fun o i => M o i) (STQ wo) (STQ wi) := by
  have hK := oddField_keyedW crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC JL JR z a x hA hX hsz hsa
    hsx (zero_liftTupL sp tup₀ z hz) hwo hwi ho0 hi1 hao hai (KW M)
    (fun y h h' => indep_liftL (sp y) _ _ (hind y h h'))
    (lift_conj_out sp hμ JL Srow Srow 0 1 ho0 hi1 hao hai M hW)
    (lift_conj_out sp hμ JR Scol Scol 0 1 ho0 hi1 hao hai M hV)
    (LiftQSetL sp hμ Qo) (LiftQSetL sp hμ Qi) (hnz_liftL sp hμ M Qo Qi hnz)
    (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQR t r ht) (fun t r ht => liftQSetL_set sp hμ x _ Qo 0 hQC t r ht)
    βR βC (fun t ht => ⟨liftShiftL_blk_of sp hμ x _ Qo 0 βR (fun t h => (hβ t h).1) t ht,
      liftShiftL_blk_of sp hμ x _ Qo 0 βC (fun t h => (hβ t h).2) t ht⟩)
    (SKL hkRx) (SKL hkCx) (SKL hkRa) (SKL hkCa) (IS x Qo hbRx) (IS x Qo hbCx) (IS a Qi hbRa) (IS a Qi hbCa)
    (TI x Qo hinjx) (TI a Qi hinja) (TI z Qi hinjz) fR gR fC gC hfRi hgRi hfCi hgCi
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fR htR t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qo 0 _ fC htC t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ a _ Qi 1 _ gR htRi t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ a _ Qi 1 _ gC htCi t ht)
  exact ⟨keyedBy_of_liftL sp gr₀ tup₀ hμ crd M hK.1, keysSep_of_liftL sp tup₀ hμ crd gr₀ M hK.2⟩

include sp hμ in
/-- **The matrix part of an odd leaf through its implementer is keyed at its multiplicity strand and the letter
pairing the column and the row of its `X`, with rank one at that letter** (Lemma 17.27) under the conditions
of `oddLeaf_keyedW` on the matrix parts. -/
theorem oddLeaf_keyedQLW (J : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tup₀ z t j = 0) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [z, x])
    (hi1 : 1 < wi.length) (hai : Acts wi[1]) (M : Matrix (WordIdx dim₀ wo) (WordIdx dim₀ wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, M * J.conj (fun j r s => (wordShift Acts Srow wi 1 hi1 hai).op j r s) i p q =
      M * (wordShift Acts Scol wi 1 hi1 hai).op i q p)
    (Qi : ℕ → ∀ y : Fin n, Fin (dim₀ y) → Prop) (hnz : ∀ o i, M o i ≠ 0 → WordIn₀ Qi wi i)
    (hQR : ∀ t r, Qi 1 x t → Qi 1 x ((Srow x hX).set t r))
    (β : Blk) (hβ : ∀ t, Qi 1 x t → (Srow x hX).blk t = β)
    (hkRx : SlotKeeps₀ tup₀ x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps₀ tup₀ x (Scol x hX) ⟨3, by omega⟩)
    (hbRx : ∀ m, IdxStrand₀ tup₀ x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand₀ tup₀ x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj₀ tup₀ x (Qi m x)) (hinjz : ∀ m, TupInj₀ tup₀ z (Qi m z))
    (fC fR : Fin B → Fin k) (hfCi : Function.Injective fC) (hfRi : Function.Injective fR)
    (htR : ∀ t, Qi 1 x t → tup₀ x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qi 1 x t → tup₀ x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd) (fun o i => M o i) (STQ wo) (STQ wi) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd) (fun o i => M o i) (STQ wo) (STQ wi) := by
  have hK := oddLeaf_keyedW crd (gr := liftGrL sp gr₀) (tup := liftTupL sp tup₀) LR LC J z x hX hsz hsx
    (zero_liftTupL sp tup₀ z hz) hwo hwi hi1 hai (KW M) (fun y h h' => indep_liftL (sp y) _ _ (hind y h h'))
    (lift_conj_in sp hμ J Srow Scol 1 hi1 hai M hW) (LiftQSetL sp hμ Qi)
    (fun o i h => (hnz_liftL sp hμ M (fun _ _ _ => True) Qi
      (fun o i h' => ⟨wordIn₀_true wo o, hnz o i h'⟩) o i h).2)
    (fun t r ht => liftQSetL_set sp hμ x _ Qi 1 hQR t r ht)
    β (fun t ht => liftShiftL_blk_of sp hμ x _ Qi 1 β hβ t ht)
    (SKL hkRx) (SKL hkCx) (IS x Qi hbRx) (IS x Qi hbCx) (TI x Qi hinjx) (TI z Qi hinjz) fC fR hfCi hfRi
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ fR htR t ht)
    (fun t ht => tupT_liftQL_idx sp tup₀ hμ x _ Qi 1 _ fC htC t ht)
  exact ⟨keyedBy_of_liftL sp gr₀ tup₀ hμ crd M hK.1, keysSep_of_liftL sp tup₀ hμ crd gr₀ M hK.2⟩

end Roles

end SymPlGH.Evaluation.Ordinary.TypedRecord
