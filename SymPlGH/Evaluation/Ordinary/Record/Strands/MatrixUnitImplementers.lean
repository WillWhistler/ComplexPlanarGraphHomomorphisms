module

public import Mathlib.Data.Matrix.Basic
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRelations
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitImpl

/-!
# Implementers of a reversing gate on an index slot

Lemma 17.20, after , and Lemma 17.20: a source acts by `E_ij ⊗ u ↦ W E_ji V^* ⊗ T u`.

A family of matrices `M i` on the blocks acts on an index slot by `IdxShift.act`, the sum of the units of the slot
weighted by the entries. A block map `e` relabels the blocks of a slot (`IdxShift.reblk`). When the units of a row slot
carried by the implementer `W` with block map `e`, `∑ r s, W i r p * Wi i q s • op (e i) r s`, commute with a matrix
against the units of a column slot, and `Wi i` is a left inverse of `W i`, the matrix with the inverse implementer
applied on the row slot commutes with the units of the two slots after relabelling the row blocks by `e`
(`opCommute_act_of_impl`): removing the implementer leaves a map commuting with both matrix actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

namespace IdxShift

variable {O Blk : Type} {B : ℕ}

/-- **A slot with its blocks relabelled** by an equivalence of the blocks: the block `i` of the new slot is the block
`e i` of the old one. -/
def reblk (S : IdxShift O Blk B) (e : Blk ≃ Blk) : IdxShift O Blk B where
  live := S.live
  blk o := e.symm (S.blk o)
  idx := S.idx
  set := S.set
  live_set := S.live_set
  set_dead := S.set_dead
  idx_set := S.idx_set
  set_idx := S.set_idx
  set_set := S.set_set
  blk_set o r := by simp only [S.blk_set]

variable [DecidableEq O] [DecidableEq Blk]

/-- The units of a relabelled slot are the units of the old slot at the relabelled block. -/
theorem op_reblk (S : IdxShift O Blk B) (e : Blk ≃ Blk) (i : Blk) (r s : Fin B) :
    (S.reblk e).op i r s = S.op (e i) r s := by
  ext o' o
  simp only [op, reblk, of_apply, Equiv.symm_apply_eq]

variable [Fintype Blk]

/-- **A family of matrices on the blocks acting on a slot**: the units of the slot weighted by the entries. -/
def act (S : IdxShift O Blk B) (M : Blk → Matrix (Fin B) (Fin B) ℂ) : Matrix O O ℂ :=
  ∑ i, ∑ r, ∑ s, M i r s • S.op i r s

/-- A family acting on a slot before a matrix: at a live coordinate the row of the family at its block and index. -/
theorem act_mul_apply [Fintype O] {I : Type} (S : IdxShift O Blk B) (M : Blk → Matrix (Fin B) (Fin B) ℂ)
    (K : Matrix O I ℂ) (o : O) (x : I) :
    (S.act M * K) o x = if S.live o = true then ∑ s, M (S.blk o) (S.idx o) s * K (S.set o s) x else 0 := by
  simp only [act, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    op_mul_apply]
  by_cases hl : S.live o = true
  · rw [ite_eq_left hl]
    rw [Finset.sum_eq_single (S.blk o) (fun i _ hi => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h => hi h.2.1.symm), mul_zero]) (by simp)]
    rw [Finset.sum_eq_single (S.idx o) (fun r _ hr => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h => hr h.2.2.symm), mul_zero]) (by simp)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ite_eq_left ⟨hl, rfl, rfl⟩]
  · rw [ite_eq_right hl]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h => hl h.1), mul_zero]

omit [Fintype Blk] in
/-- **The units of two independent slots commute.** -/
theorem op_comm_of_indep [Fintype O] {S T : IdxShift O Blk B} (h : Indep S T) (j i : Blk) (a b r s : Fin B) :
    S.op j a b * T.op i r s = T.op i r s * S.op j a b := by
  ext o' o
  rw [op_mul_apply, op_mul_apply]
  simp only [op, of_apply]
  have fwd : ∀ {o' o : O}, S.live o' = true → S.blk o' = j → S.idx o' = a →
      (T.live o = true ∧ T.blk o = i ∧ T.idx o = s ∧ S.set o' b = T.set o r) →
      T.live o' = true ∧ T.blk o' = i ∧ T.idx o' = r ∧
        (S.live o = true ∧ S.blk o = j ∧ S.idx o = b ∧ T.set o' s = S.set o a) := by
    intro o' o hl' hb' hi' ⟨hl, hb, hi, he⟩
    have eL := congrArg S.live he
    have eB := congrArg S.blk he
    have eI := congrArg S.idx he
    have tL := congrArg T.live he
    have tB := congrArg T.blk he
    have tI := congrArg T.idx he
    rw [S.live_set, h.live_set] at eL
    rw [S.blk_set, h.blk_set] at eB
    rw [S.idx_set _ _ hl', h.idx_set] at eI
    rw [h.live_set', T.live_set] at tL
    rw [h.blk_set', T.blk_set] at tB
    rw [h.idx_set', T.idx_set _ _ hl] at tI
    refine ⟨tL.trans hl, tB.trans hb, tI, eL.symm.trans hl', eB.symm.trans hb', eI.symm, ?_⟩
    have e2 : o' = S.set (S.set o' b) a := by rw [S.set_set, ← hi', S.set_idx]
    have hT : T.idx (S.set o a) = s := by rw [h.idx_set', hi]
    rw [e2, he, h.comm, T.set_set, ← hT, T.set_idx]
  have bwd : ∀ {o' o : O}, T.live o' = true → T.blk o' = i → T.idx o' = r →
      (S.live o = true ∧ S.blk o = j ∧ S.idx o = b ∧ T.set o' s = S.set o a) →
      S.live o' = true ∧ S.blk o' = j ∧ S.idx o' = a ∧
        (T.live o = true ∧ T.blk o = i ∧ T.idx o = s ∧ S.set o' b = T.set o r) := by
    intro o' o hl' hb' hi' ⟨hl, hb, hi, he⟩
    have eL := congrArg T.live he
    have eB := congrArg T.blk he
    have eI := congrArg T.idx he
    have tL := congrArg S.live he
    have tB := congrArg S.blk he
    have tI := congrArg S.idx he
    rw [T.live_set, h.live_set'] at eL
    rw [T.blk_set, h.blk_set'] at eB
    rw [T.idx_set _ _ hl', h.idx_set'] at eI
    rw [h.live_set, S.live_set] at tL
    rw [h.blk_set, S.blk_set] at tB
    rw [h.idx_set, S.idx_set _ _ hl] at tI
    refine ⟨tL.trans hl, tB.trans hb, tI, eL.symm.trans hl', eB.symm.trans hb', eI.symm, ?_⟩
    have e2 : o' = T.set (T.set o' s) r := by rw [T.set_set, ← hi', T.set_idx]
    have hS : S.idx (T.set o r) = b := by rw [h.idx_set, hi]
    rw [e2, he, ← h.comm, S.set_set, ← hS, S.set_idx]
  by_cases hS : S.live o' = true ∧ S.blk o' = j ∧ S.idx o' = a
  · by_cases hT : T.live o' = true ∧ T.blk o' = i ∧ T.idx o' = r
    · rw [ite_eq_left hS, ite_eq_left hT]
      by_cases hP : T.live o = true ∧ T.blk o = i ∧ T.idx o = s ∧ S.set o' b = T.set o r
      · rw [ite_eq_left hP, ite_eq_left (fwd hS.1 hS.2.1 hS.2.2 hP).2.2.2]
      · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP (bwd hT.1 hT.2.1 hT.2.2 hQ).2.2.2)]
    · rw [ite_eq_left hS, ite_eq_right hT, ite_eq_right]
      exact fun hP => hT ⟨(fwd hS.1 hS.2.1 hS.2.2 hP).1, (fwd hS.1 hS.2.1 hS.2.2 hP).2.1,
        (fwd hS.1 hS.2.1 hS.2.2 hP).2.2.1⟩
  · rw [ite_eq_right hS]
    by_cases hT : T.live o' = true ∧ T.blk o' = i ∧ T.idx o' = r
    · rw [ite_eq_left hT, ite_eq_right]
      exact fun hQ => hS ⟨(bwd hT.1 hT.2.1 hT.2.2 hQ).1, (bwd hT.1 hT.2.1 hT.2.2 hQ).2.1,
        (bwd hT.1 hT.2.1 hT.2.2 hQ).2.2.1⟩
    · rw [ite_eq_right hT]

/-- **A family acting on a slot commutes with the units of an independent slot.** -/
theorem op_comm_act_of_indep [Fintype O] {S T : IdxShift O Blk B} (h : Indep S T) (M : Blk → Matrix (Fin B) (Fin B) ℂ)
    (i : Blk) (r s : Fin B) : T.op i r s * S.act M = S.act M * T.op i r s := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, op_comm_of_indep h]

end IdxShift

section Implementers

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [Fintype Blk]
  [DecidableEq Blk]

/-- **Removing the implementer of a reversing gate on a row slot** (Lemma 17.20): when the units of the row slot
`SO` carried by `W` with the block map `e` commute with `K` against the units of the column slot `SI` (`hW`), and
`Wi i * W i = 1`, then `SO.act (Wi ∘ e.symm) * K` commutes with the units of `SO` relabelled by `e` and of `SI`. -/
theorem opCommute_act_of_mats (SO : IdxShift O Blk B) (SI : IdxShift I Blk B) (e : Blk ≃ Blk)
    (W Wi : Blk → Matrix (Fin B) (Fin B) ℂ) (hWi : ∀ i, Wi i * W i = 1) (K : Matrix O I ℂ)
    (hW : ∀ i p q, (∑ r, ∑ s, (W i r p * Wi i q s) • SO.op (e i) r s) * K = K * SI.op i p q) :
    OpCommute (SO.reblk e) SI (SO.act (fun j => Wi (e.symm j)) * K) := by
  have hE : ∀ i p q (o : O) (x : I), SO.live o = true → SO.blk o = e i →
      W i (SO.idx o) p * ∑ s, Wi i q s * K (SO.set o s) x =
        if SI.live x = true ∧ SI.blk x = i ∧ SI.idx x = q then K o (SI.set x p) else 0 := by
    intro i p q o x hl hb
    have h := congrFun (congrFun (hW i p q) o) x
    rw [IdxShift.mul_op_apply] at h
    rw [← h]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      IdxShift.op_mul_apply]
    rw [Finset.sum_eq_single (SO.idx o) (fun r _ hr => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h' => hr h'.2.2.symm), mul_zero]) (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ite_eq_left ⟨hl, hb, rfl⟩, mul_assoc]
  have hZ : ∀ i p q (o : O) (x : I), SO.live o = true → SO.blk o ≠ e i → SI.live x = true → SI.blk x = i →
      SI.idx x = q → K o (SI.set x p) = 0 := by
    intro i p q o x hl hb hlx hbx hix
    have h := congrFun (congrFun (hW i p q) o) x
    rw [IdxShift.mul_op_apply, ite_eq_left ⟨hlx, hbx, hix⟩] at h
    rw [← h]
    simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      IdxShift.op_mul_apply]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h' => hb h'.2.1), mul_zero]
  intro i p q
  ext o x
  rw [IdxShift.op_reblk, IdxShift.op_mul_apply, IdxShift.mul_op_apply, IdxShift.act_mul_apply,
    IdxShift.act_mul_apply]
  by_cases hl : SO.live o = true
  · by_cases hb : SO.blk o = e i
    · have hl' : ∀ t, SO.live (SO.set o t) = true := fun t => (SO.live_set o t).trans hl
      have hb' : ∀ t, SO.blk (SO.set o t) = e i := fun t => (SO.blk_set o t).trans hb
      have key : ∀ t, (if SI.live x = true ∧ SI.blk x = i ∧ SI.idx x = q then K (SO.set o t) (SI.set x p) else 0) =
          W i t p * ∑ s, Wi i q s * K (SO.set o s) x := fun t => by
        rw [← hE i p q (SO.set o t) x (hl' t) (hb' t), SO.idx_set _ _ hl]
        simp only [SO.set_set]
      have hsum : (∑ t, Wi i (SO.idx o) t * W i t p) = if SO.idx o = p then 1 else 0 := by
        have := congrFun (congrFun (hWi i) (SO.idx o)) p
        rw [Matrix.mul_apply, Matrix.one_apply] at this
        exact this
      have hlhs : (if SO.live o = true ∧ SO.blk o = e i ∧ SO.idx o = p then
          (if SO.live (SO.set o q) = true then ∑ s, Wi (e.symm (SO.blk (SO.set o q))) (SO.idx (SO.set o q)) s *
            K (SO.set (SO.set o q) s) x else 0) else 0) =
          (∑ t, Wi i (SO.idx o) t * W i t p) * ∑ s, Wi i q s * K (SO.set o s) x := by
        rw [hsum]
        by_cases hp : SO.idx o = p
        · rw [ite_eq_left ⟨hl, hb, hp⟩, ite_eq_left (hl' q), ite_eq_left hp, one_mul, hb' q, Equiv.symm_apply_apply,
            SO.idx_set _ _ hl]
          simp only [SO.set_set]
        · rw [ite_eq_right (fun h => hp h.2.2), ite_eq_right hp, zero_mul]
      rw [hlhs, Finset.sum_mul]
      by_cases hx : SI.live x = true ∧ SI.blk x = i ∧ SI.idx x = q
      · rw [ite_eq_left hx, ite_eq_left hl, hb, Equiv.symm_apply_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_assoc, ← key t, ite_eq_left hx]
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun t _ => by rw [mul_assoc, ← key t, ite_eq_right hx, mul_zero]
    · have hne : ¬ (SO.live o = true ∧ SO.blk o = e i ∧ SO.idx o = p) := fun h => hb h.2.1
      rw [ite_eq_right hne]
      by_cases hx : SI.live x = true ∧ SI.blk x = i ∧ SI.idx x = q
      · rw [ite_eq_left hx, ite_eq_left hl]
        exact (Finset.sum_eq_zero fun s _ => by
          rw [hZ i p q (SO.set o s) x ((SO.live_set o s).trans hl) (by rw [SO.blk_set]; exact hb) hx.1 hx.2.1
            hx.2.2, mul_zero]).symm
      · rw [ite_eq_right hx]
  · have hne : ¬ (SO.live o = true ∧ SO.blk o = e i ∧ SO.idx o = p) := fun h => hl h.1
    rw [ite_eq_right hne]
    by_cases hx : SI.live x = true ∧ SI.blk x = i ∧ SI.idx x = q
    · rw [ite_eq_left hx, ite_eq_right hl]
    · rw [ite_eq_right hx]

/-- **Removing the two implementers of a reversing gate** (Lemma 17.20): when the units of the row
slot `SRo` of the output carried by `W` with the block map `eΨ` commute with `K` against the units of the column slot
`SCi` of the input (`hW`), the units of the column slot `SCo` of the output carried by `V` with `eΦ` commute with `K`
against the units of the row slot `SRi` of the input (`hV`), the two output slots are independent and `Wi`, `Vi` are
left inverses, then the matrix with both inverse implementers applied on the output commutes with the units of both
pairs of slots, the output blocks relabelled by the block maps. -/
theorem opCommute_reduce_mats (SRo SCo : IdxShift O Blk B) (SRi SCi : IdxShift I Blk B) (hRC : IdxShift.Indep SRo SCo)
    (eΨ eΦ : Blk ≃ Blk) (W Wi V Vi : Blk → Matrix (Fin B) (Fin B) ℂ) (hWi : ∀ i, Wi i * W i = 1)
    (hVi : ∀ i, Vi i * V i = 1) (K : Matrix O I ℂ)
    (hW : ∀ i p q, (∑ r, ∑ s, (W i r p * Wi i q s) • SRo.op (eΨ i) r s) * K = K * SCi.op i p q)
    (hV : ∀ i p q, (∑ r, ∑ s, (V i r p * Vi i q s) • SCo.op (eΦ i) r s) * K = K * SRi.op i p q) :
    OpCommute (SRo.reblk eΨ) SCi
        (SCo.act (fun j => Vi (eΦ.symm j)) * (SRo.act (fun j => Wi (eΨ.symm j)) * K)) ∧
      OpCommute (SCo.reblk eΦ) SRi
        (SCo.act (fun j => Vi (eΦ.symm j)) * (SRo.act (fun j => Wi (eΨ.symm j)) * K)) := by
  set AW := SRo.act (fun j => Wi (eΨ.symm j))
  set AV := SCo.act (fun j => Vi (eΦ.symm j))
  have cR : ∀ i r s, SRo.op i r s * AV = AV * SRo.op i r s := fun i r s =>
    IdxShift.op_comm_act_of_indep ⟨hRC.live_set', hRC.live_set, hRC.blk_set', hRC.idx_set', hRC.blk_set, hRC.idx_set,
      fun o r r' => (hRC.comm o r' r).symm⟩ _ i r s
  have cC : ∀ i r s, SCo.op i r s * AW = AW * SCo.op i r s := fun i r s => IdxShift.op_comm_act_of_indep hRC _ i r s
  have cS : ∀ i p q, (∑ r, ∑ s, (V i r p * Vi i q s) • SCo.op (eΦ i) r s) * AW =
      AW * ∑ r, ∑ s, (V i r p * Vi i q s) • SCo.op (eΦ i) r s := by
    intro i p q
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, cC]
  have hV' : ∀ i p q, (∑ r, ∑ s, (V i r p * Vi i q s) • SCo.op (eΦ i) r s) * (AW * K) = AW * K * SRi.op i p q := by
    intro i p q
    rw [← Matrix.mul_assoc, cS, Matrix.mul_assoc, hV i p q, Matrix.mul_assoc]
  have h1 := opCommute_act_of_mats SRo SCi eΨ W Wi hWi K hW
  have h2 := opCommute_act_of_mats SCo SRi eΦ V Vi hVi (AW * K) hV'
  refine ⟨fun i r s => ?_, h2⟩
  rw [IdxShift.op_reblk, ← Matrix.mul_assoc, cR, Matrix.mul_assoc, ← IdxShift.op_reblk, h1 i r s]
  simp only [Matrix.mul_assoc]
  rfl

/-- **Removing the two implementers of a reversing gate** (Lemma 17.20), for implementers of the
blocks `JΨ` on the output rows and `JΦ` on the output columns. -/
theorem opCommute_reduce (SRo SCo : IdxShift O Blk B) (SRi SCi : IdxShift I Blk B) (hRC : IdxShift.Indep SRo SCo)
    (JΨ JΦ : UnitImpl Blk B) (K : Matrix O I ℂ)
    (hW : ∀ i p q, JΨ.conj (fun j r s => SRo.op j r s) i p q * K = K * SCi.op i p q)
    (hV : ∀ i p q, JΦ.conj (fun j r s => SCo.op j r s) i p q * K = K * SRi.op i p q) :
    OpCommute (SRo.reblk JΨ.blk) SCi
        (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * K)) ∧
      OpCommute (SCo.reblk JΦ.blk) SRi
        (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * K)) :=
  opCommute_reduce_mats SRo SCo SRi SCi hRC JΨ.blk JΦ.blk JΨ.W JΨ.Wi JΦ.W JΦ.Wi JΨ.inv_mul JΦ.inv_mul K hW hV

end Implementers

end SymPlGH.Evaluation.Ordinary.TypedRecord
