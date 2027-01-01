module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplProdForm

/-!
# A pairing through one implementer

See Section 17 and Lemma 17.27.

A family on a slot of the columns acts after a matrix by the moved columns (`IdxShift.mul_act_apply`). When the units
of the row slot of the columns carried by an implementer `J` act after `K` as the units of the column slot read with
exchanged indices, the matrix with the implementer applied on the row slot pairs the two slots, the blocks of the row
slot relabelled by `J` (`opPaired_act_of_impl`). With the inverse applied again the matrix is recovered, and at one
block on the coordinates its entry is the reduced entry at the matched coordinate times one entry of the inverse
implementer (`implOne_of_reduce`). Such a block is keyed at the carrier and the letter of the paired slots, with rank
one at the letter (`keyed_of_implOne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

section One

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [Fintype Blk]
  [DecidableEq Blk]

omit [Fintype O] [DecidableEq O] in
/-- A family acting on a slot of the columns after a matrix: at a live coordinate the column of the family at its
block and index against the moved columns. -/
theorem IdxShift.mul_act_apply (S : IdxShift I Blk B) (M : Blk → Matrix (Fin B) (Fin B) ℂ) (K : Matrix O I ℂ)
    (o : O) (x : I) :
    (K * S.act M) o x = if S.live x = true then ∑ r, M (S.blk x) r (S.idx x) * K o (S.set x r) else 0 := by
  simp only [IdxShift.act, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    IdxShift.mul_op_apply]
  by_cases hl : S.live x = true
  · rw [ite_eq_left hl]
    rw [Finset.sum_eq_single (S.blk x) (fun i _ hi => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h => hi h.2.1.symm), mul_zero]) (by simp)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (S.idx x) (fun s _ hs => by rw [ite_eq_right (fun h => hs h.2.2.symm), mul_zero])
      (by simp), ite_eq_left ⟨hl, rfl, rfl⟩]
  · rw [ite_eq_right hl]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
      rw [ite_eq_right (fun h => hl h.1), mul_zero]

omit [Fintype O] [DecidableEq O] in
/-- **Removing an implementer from a pairing** (Section 17): when the units of the row slot `SR` carried by `J`
act after `K` as the units of the column slot `SC` read with exchanged indices (`hW`), the matrix with the implementer
applied on `SR` pairs `SR`, relabelled by the block map of `J`, with `SC`. -/
theorem opPaired_act_of_impl (SR SC : IdxShift I Blk B) (hInd : IdxShift.Indep SR SC) (J : UnitImpl Blk B)
    (K : Matrix O I ℂ) (hW : ∀ i p q, K * J.conj (fun j r s => SR.op j r s) i p q = K * SC.op i q p) :
    OpPairedIn (SR.reblk J.blk) SC (K * SR.act (fun j => J.W (J.blk.symm j))) := by
  -- the entries of the hypothesis at a column coordinate
  have hE : ∀ i p q (o : O) (x : I), SR.live x = true → SR.blk x = J.blk i →
      J.Wi i q (SR.idx x) * ∑ t, J.W i t p * K o (SR.set x t) =
        if SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p then K o (SC.set x q) else 0 := by
    intro i p q o x hl hb
    have h := congrFun (congrFun (hW i p q) o) x
    rw [IdxShift.mul_op_apply] at h
    rw [← h]
    simp only [UnitImpl.conj, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      IdxShift.mul_op_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (SR.idx x) (fun u _ hu => by rw [ite_eq_right (fun h' => hu h'.2.2.symm), mul_zero])
      (by simp), ite_eq_left ⟨hl, hb, rfl⟩]
    ring
  have hZ : ∀ i p q (o : O) (x : I), SR.live x = true → SR.blk x ≠ J.blk i → SC.live x = true → SC.blk x = i →
      SC.idx x = p → K o (SC.set x q) = 0 := by
    intro i p q o x hl hb hlx hbx hix
    have h := congrFun (congrFun (hW i p q) o) x
    rw [IdxShift.mul_op_apply, ite_eq_left ⟨hlx, hbx, hix⟩] at h
    rw [← h]
    simp only [UnitImpl.conj, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      IdxShift.mul_op_apply]
    exact Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun u _ => by
      rw [ite_eq_right (fun h' => hb h'.2.1), mul_zero]
  -- the entries of the matrix with the implementer applied
  have hK' : ∀ (o : O) (y : I), SR.live y = true → (K * SR.act (fun j => J.W (J.blk.symm j))) o y =
      ∑ t, J.W (J.blk.symm (SR.blk y)) t (SR.idx y) * K o (SR.set y t) := fun o y hl => by
    rw [IdxShift.mul_act_apply, ite_eq_left hl]
  have hK'0 : ∀ (o : O) (y : I), SR.live y = false → (K * SR.act (fun j => J.W (J.blk.symm j))) o y = 0 :=
    fun o y hl => by rw [IdxShift.mul_act_apply, ite_eq_right (by rw [hl]; exact Bool.false_ne_true)]
  intro i p q
  ext o x
  rw [IdxShift.op_reblk, IdxShift.mul_op_apply, IdxShift.mul_op_apply]
  by_cases hl : SR.live x = true
  · have hlR : ∀ u, SR.live (SR.set x u) = true := fun u => (SR.live_set x u).trans hl
    have hlC : SR.live (SC.set x q) = true := (hInd.live_set x q).trans hl
    by_cases hb : SR.blk x = J.blk i
    · have hbR : ∀ u, SR.blk (SR.set x u) = J.blk i := fun u => (SR.blk_set x u).trans hb
      have hbC : SR.blk (SC.set x q) = J.blk i := (hInd.blk_set x q).trans hb
      by_cases hx : SR.idx x = q
      · rw [ite_eq_left ⟨hl, by simp [hb], hx⟩, hK' o _ (hlR p), hbR, Equiv.symm_apply_apply,
          SR.idx_set _ _ hl]
        simp only [SR.set_set]
        -- the entry through the inverse implementer
        have key : ∀ u, J.Wi i q u * ∑ t, J.W i t p * K o (SR.set x t) =
            if SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p then K o (SR.set (SC.set x q) u) else 0 := by
          intro u
          have e := hE i p q o (SR.set x u) (hlR u) (hbR u)
          rw [SR.idx_set _ _ hl] at e
          simp only [SR.set_set, hInd.live_set', hInd.blk_set', hInd.idx_set'] at e
          rw [e, ← hInd.comm]
        have hsum : (∑ u, J.W i u q * J.Wi i q u) = 1 := by
          have := congrFun (congrFun (J.inv_mul i) q) q
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
          rw [← this]
          exact Finset.sum_congr rfl fun u _ => mul_comm _ _
        calc (∑ t, J.W i t p * K o (SR.set x t))
            = ∑ u, J.W i u q * (J.Wi i q u * ∑ t, J.W i t p * K o (SR.set x t)) := by
              simp only [← mul_assoc]
              rw [← Finset.sum_mul, hsum, one_mul]
          _ = _ := by
              simp only [key]
              by_cases hC : SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p
              · rw [ite_eq_left hC, hK' o _ hlC, hbC, Equiv.symm_apply_apply, hInd.idx_set, hx]
                simp only [ite_eq_left hC]
              · rw [ite_eq_right hC]
                simp only [ite_eq_right hC, mul_zero, Finset.sum_const_zero]
      · rw [ite_eq_right (fun h => hx h.2.2)]
        by_cases hC : SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p
        · rw [ite_eq_left hC, hK' o _ hlC, hbC, Equiv.symm_apply_apply, hInd.idx_set]
          -- the sum vanishes against every entry of the inverse implementer
          have hz : ∀ q' u, J.Wi i q' u * ∑ t, J.W i t (SR.idx x) * K o (SR.set (SC.set x q) t) = 0 := by
            intro q' u
            have e := hE i (SR.idx x) q' o (SR.set (SC.set x q) u)
              ((SR.live_set _ u).trans hlC) ((SR.blk_set _ u).trans hbC)
            rw [SR.idx_set _ _ hlC] at e
            simp only [SR.set_set] at e
            rw [e, ite_eq_right]
            rintro ⟨-, -, hi⟩
            rw [hInd.idx_set', SC.idx_set _ _ hC.1] at hi
            exact hx hi.symm
          have hsum : (∑ u, J.W i q u * J.Wi i u q) = 1 := by
            have := congrFun (congrFun (J.mul_inv i) q) q
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
            exact this
          calc (0 : ℂ) = ∑ u, J.W i q u * (J.Wi i u q * ∑ t, J.W i t (SR.idx x) * K o (SR.set (SC.set x q) t)) :=
                (Finset.sum_eq_zero fun u _ => by rw [hz u q, mul_zero]).symm
            _ = _ := by
                simp only [← mul_assoc]
                rw [← Finset.sum_mul, hsum, one_mul]
        · rw [ite_eq_right hC]
    · rw [ite_eq_right (fun h => hb (by simpa [IdxShift.reblk] using h.2.1))]
      by_cases hC : SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p
      · rw [ite_eq_left hC, hK' o _ hlC]
        refine (Finset.sum_eq_zero fun t _ => ?_).symm
        rw [hInd.comm, hZ i p q o (SR.set x t) (hlR t) (by rw [SR.blk_set]; exact hb)
          ((hInd.live_set' x t).trans hC.1) ((hInd.blk_set' x t).trans hC.2.1) ((hInd.idx_set' x t).trans hC.2.2),
          mul_zero]
      · rw [ite_eq_right hC]
  · rw [ite_eq_right (fun h => hl h.1)]
    by_cases hC : SC.live x = true ∧ SC.blk x = i ∧ SC.idx x = p
    · rw [ite_eq_left hC, hK'0 o _ (by rw [hInd.live_set]; simpa using hl)]
    · rw [ite_eq_right hC]

omit [Fintype O] [DecidableEq O] in
/-- **The product form of a pairing through one implementer** (Section 17): at a coordinate live in both slots
and at the block `β`, when the nonzero entries of the reduction `K * SR.act (W ∘ blk⁻¹)` match the row and the column
slots (`hKm`), the entry of `K` is the entry of the inverse implementer at the two indices times the reduction at the
coordinate with its row index moved to its column index. -/
theorem implOne_of_reduce (SR SC : IdxShift I Blk B) (hInd : IdxShift.Indep SR SC) (J : UnitImpl Blk B)
    (K : Matrix O I ℂ) (β : Blk)
    (hKm : ∀ o y, (K * SR.act (fun j => J.W (J.blk.symm j))) o y ≠ 0 → SR.idx y = SC.idx y)
    (o : O) (x : I) (hR : SR.live x = true) (hβ : SR.blk x = β) :
    K o x = J.Wi (J.blk.symm β) (SC.idx x) (SR.idx x) *
      (K * SR.act (fun j => J.W (J.blk.symm j))) o (SR.set x (SC.idx x)) := by
  set K' := K * SR.act (fun j => J.W (J.blk.symm j)) with hK'def
  -- the matrix is recovered from the reduction
  have hrec : K o x = ∑ r, J.Wi (J.blk.symm β) r (SR.idx x) * K' o (SR.set x r) := by
    have h1 : ∀ r, K' o (SR.set x r) = ∑ t, J.W (J.blk.symm β) t r * K o (SR.set x t) := fun r => by
      rw [hK'def, IdxShift.mul_act_apply, ite_eq_left ((SR.live_set x r).trans hR), SR.blk_set, hβ,
        SR.idx_set _ _ hR]
      simp only [SR.set_set]
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ t, (∑ r, J.Wi (J.blk.symm β) r (SR.idx x) * (J.W (J.blk.symm β) t r * K o (SR.set x t))) =
        (if t = SR.idx x then 1 else 0) * K o (SR.set x t) := fun t => by
      have := congrFun (congrFun (J.mul_inv (J.blk.symm β)) t) (SR.idx x)
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [← this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, SR.set_idx]
  rw [hrec, Finset.sum_eq_single (SC.idx x) (fun r _ hr => by
    by_cases h0 : K' o (SR.set x r) = 0
    · rw [h0, mul_zero]
    · exact absurd (((SR.idx_set _ _ hR).symm.trans (hKm o _ h0)).trans (hInd.idx_set' x r)) hr) (by simp)]

end One

section KeyedOne

variable {O I Blk S : Type} {B m n : ℕ} {SR SC : IdxShift I Blk B} (hInd : IdxShift.Indep SR SC)
  (OkI : I → Prop) (hlive : ∀ x, OkI x → SR.live x = true ∧ SC.live x = true)
  (hokR : ∀ x r, OkI x → OkI (SR.set x r))
  (jL c : Fin m) (pos : Fin m → S → S → Fin n × Fin n) (sO : O → S) (sI : I → S)
  (G K : Matrix O I ℂ) (WL : Matrix (Fin B) (Fin B) ℂ) (fC fR : Fin B → Fin n)

include hInd hlive hokR in
/-- **A block with one implementing matrix on a letter of two paired slots is keyed at it and at the carrier, with
rank one at the letter** (Lemma 17.27), the one-letter form of `keyed_of_implProd`. -/
theorem keyed_of_implOne (hLc : jL ≠ c)
    (hGok : ∀ o x, G o x ≠ 0 → OkI x) (hKok : ∀ o x, K o x ≠ 0 → OkI x)
    (hKm : ∀ o x, K o x ≠ 0 → SR.idx x = SC.idx x)
    (hG : ∀ o x, OkI x → G o x = WL (SC.idx x) (SR.idx x) * K o (SR.set x (SC.idx x)))
    (hK : KeyedBy (· = c) pos K sO sI)
    (hdetK : ∀ o x o' x', K o x ≠ 0 → K o' x' ≠ 0 → (∀ j, pos j (sO o) (sI x) = pos j (sO o') (sI x')) →
      o = o' ∧ x = x')
    (hkL : ∀ j, j ≠ jL → ∀ o x r, OkI x → pos j (sO o) (sI (SR.set x r)) = pos j (sO o) (sI x))
    (hfL : ∀ o x, OkI x → pos jL (sO o) (sI x) = (fC (SC.idx x), fR (SR.idx x)))
    (hfCi : Function.Injective fC) (hfRi : Function.Injective fR) :
    KeyedBy (fun j => j = c ∨ j = jL) pos G sO sI ∧ KeysSep (fun j => j = c ∨ j = jL) c pos G sO sI := by
  set dn : I → I := fun x => SR.set x (SC.idx x) with hdn
  have hdnOk : ∀ x, OkI x → OkI (dn x) := fun x hx => hokR _ _ hx
  have hdnR : ∀ x, OkI x → SR.idx (dn x) = SC.idx x := fun x hx => SR.idx_set _ _ (hlive x hx).1
  have hdnC : ∀ x, OkI x → SC.idx (dn x) = SC.idx x := fun x _ => hInd.idx_set' x _
  have hdnPos : ∀ j, j ≠ jL → ∀ o x, OkI x → pos j (sO o) (sI (dn x)) = pos j (sO o) (sI x) :=
    fun j hj o x hx => hkL j hj o x _ hx
  have hG' : ∀ o x, OkI x → G o x = WL (SC.idx x) (SR.idx x) * K o (dn x) := hG
  have hfac : ∀ o x, G o x ≠ 0 → WL (SC.idx x) (SR.idx x) ≠ 0 ∧ K o (dn x) ≠ 0 := fun o x h => by
    rw [hG' o x (hGok o x h)] at h
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  have hiL : ∀ o x o' x', OkI x → OkI x' → pos jL (sO o) (sI x) = pos jL (sO o') (sI x') →
      SC.idx x = SC.idx x' ∧ SR.idx x = SR.idx x' := fun o x o' x' hx hx' h => by
    rw [hfL _ _ hx, hfL _ _ hx', Prod.mk.injEq] at h
    exact ⟨hfCi h.1, hfRi h.2⟩
  have hred : ∀ o x o' x', G o x ≠ 0 → G o' x' ≠ 0 → pos c (sO o) (sI x) = pos c (sO o') (sI x') →
      K o (dn x) = K o' (dn x') := by
    intro o x o' x' h h' hc
    have k := (hfac o x h).2
    have k' := (hfac o' x' h').2
    have hc' : pos c (sO o) (sI (dn x)) = pos c (sO o') (sI (dn x')) := by
      rw [hdnPos c hLc.symm _ _ (hGok o x h), hdnPos c hLc.symm _ _ (hGok o' x' h'), hc]
    obtain ⟨o'', x'', hv, hp⟩ := hK.keep _ _ _ _ k k' fun j hj => by rw [hj]; exact hc'
    have k'' : K o'' x'' ≠ 0 := by rw [hv]; exact k
    obtain ⟨rfl, rfl⟩ := hdetK _ _ _ _ k'' k' hp
    exact hv.symm
  constructor
  · constructor
    · intro Pp hP
      choose oj xj hne hpj using hP
      have hK' : ∀ j, ∃ o x, K o x ≠ 0 ∧ pos j (sO o) (sI x) = pos j (sO (oj j)) (sI (dn (xj j))) :=
        fun j => ⟨_, _, (hfac _ _ (hne j)).2, rfl⟩
      obtain ⟨os, xs, hks, hps⟩ := hK.supp _ hK'
      have hxs := hKok _ _ hks
      have hm := hKm _ _ hks
      have okL := hGok _ _ (hne jL)
      have hxC : SC.idx xs = SC.idx (xj jL) := by
        have e := hps jL
        rw [hfL _ _ hxs, hfL _ _ (hdnOk _ okL), Prod.mk.injEq, hdnC _ okL] at e
        exact hfCi e.1
      set x := SR.set xs (SR.idx (xj jL)) with hx_def
      have hxOk : OkI x := hokR _ _ hxs
      have hxR : SR.idx x = SR.idx (xj jL) := SR.idx_set _ _ (hlive _ hxs).1
      have hxC' : SC.idx x = SC.idx (xj jL) := (hInd.idx_set' xs _).trans hxC
      have hdx : dn x = xs := by
        show SR.set (SR.set xs (SR.idx (xj jL))) (SC.idx (SR.set xs (SR.idx (xj jL)))) = xs
        rw [SR.set_set, hInd.idx_set', ← hm, SR.set_idx]
      refine ⟨os, x, ?_, fun j => ?_⟩
      · rw [hG' _ _ hxOk, hdx, hxR, hxC']
        exact mul_ne_zero (hfac _ _ (hne jL)).1 hks
      · by_cases hjL : j = jL
        · subst hjL
          rw [← hpj, hfL _ _ hxOk, hfL _ _ okL, hxR, hxC']
        · rw [hx_def, hkL j hjL _ _ _ hxs, hps j, hdnPos j hjL _ _ (hGok _ _ (hne j)), hpj]
    · intro o x o' x' h h' hk
      obtain ⟨hC1, hR1⟩ := hiL _ _ _ _ (hGok _ _ h) (hGok _ _ h') (hk jL (Or.inr rfl))
      refine ⟨o', x', ?_, fun _ => rfl⟩
      rw [hG' _ _ (hGok _ _ h'), hG' _ _ (hGok _ _ h), hred o x o' x' h h' (hk c (Or.inl rfl)), ← hC1, ← hR1]
  · intro j hj hjc o₁ x₁ o₂ x₂ o₃ x₃ o₄ x₄ h₁ h₂ h₃ h₄ hk h13 h24
    rcases hj with rfl | rfl
    · exact absurd rfl hjc
    obtain ⟨a13, b13⟩ := hiL _ _ _ _ (hGok _ _ h₁) (hGok _ _ h₃) h13
    obtain ⟨a24, b24⟩ := hiL _ _ _ _ (hGok _ _ h₂) (hGok _ _ h₄) h24
    rw [hG' _ _ (hGok _ _ h₁), hG' _ _ (hGok _ _ h₂), hG' _ _ (hGok _ _ h₃), hG' _ _ (hGok _ _ h₄),
      hred _ _ _ _ h₁ h₂ (hk c (Or.inl rfl) hLc.symm).1, hred _ _ _ _ h₃ h₄ (hk c (Or.inl rfl) hLc.symm).2, a13, b13,
      a24, b24]
    ring

end KeyedOne

end SymPlGH.Evaluation.Ordinary.TypedRecord
