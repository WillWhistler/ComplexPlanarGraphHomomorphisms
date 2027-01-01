module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRelations
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedLetters

/-!
# Blocks with the implementing matrices on their row and column letters

See Lemma 17.27.

Let a block `G` be, at every pair of coordinates in given sets, the entry of a matrix `WR` at the indices of a row slot
of the output and of its partner slot of the input, times the entry of a matrix `WC` at the indices of a column slot
and its partner, times the entry of a reduced block `K` at the output coordinate moved to the indices of the input
(`hG`). When `K` is keyed at a carrier letter and matched in the slots, the moves keep the positions of the other
letters and the positions of the row and column letters are injective images of the indices, the nonzero entries of
`G` are keyed at the row letter, the carrier and the column letter, with rank one at the row and the column letters
(`keyed_of_implProd`): the row and the column letters are the implementing matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

section ImplProd

variable {O I Blk S : Type} {B m n : ℕ}
  (SRo SCo : IdxShift O Blk B) (SRi SCi : IdxShift I Blk B)

/-- The output coordinate moved to the indices of the input coordinate in the row and the column slots. -/
def implDown (o : O) (x : I) : O := SRo.set (SCo.set o (SCi.idx x)) (SRi.idx x)

variable {SRo SCo SRi SCi} (hInd : IdxShift.Indep SRo SCo) (OkO : O → Prop) (OkI : I → Prop)
  (hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true)
  (hokR : ∀ o r, OkO o → OkO (SRo.set o r)) (hokC : ∀ o r, OkO o → OkO (SCo.set o r))

include hInd hlive in
/-- The row index of the implemented coordinate is the row index of `x`. -/
theorem implDown_idxR {o : O} (x : I) (ho : OkO o) : SRo.idx (implDown SRo SCo SRi SCi o x) = SRi.idx x := by
  unfold implDown
  refine SRo.idx_set _ _ ?_
  rw [hInd.live_set]
  exact (hlive o ho).1

include hInd hlive in
/-- The column index of the implemented coordinate is the column index of `x`. -/
theorem implDown_idxC {o : O} (x : I) (ho : OkO o) : SCo.idx (implDown SRo SCo SRi SCi o x) = SCi.idx x := by
  unfold implDown
  rw [hInd.idx_set']
  exact SCo.idx_set _ _ (hlive o ho).2

variable (jR jC c : Fin m) (pos : Fin m → S → S → Fin n × Fin n) (sO : O → S) (sI : I → S)
  (G K : Matrix O I ℂ) (WR WC : Matrix (Fin B) (Fin B) ℂ) (fR gR fC gC : Fin B → Fin n)

include hInd hlive hokR hokC in
/-- **A block with the implementing matrices on its row and column letters is keyed at them and at the carrier, with
rank one at the row and the column letters** (Lemma 17.19). -/
theorem keyed_of_implProd (hRc : jR ≠ c) (hCc : jC ≠ c) (hRC : jR ≠ jC)
    (hGok : ∀ o x, G o x ≠ 0 → OkO o ∧ OkI x) (hKok : ∀ o x, K o x ≠ 0 → OkO o ∧ OkI x)
    (hKm : ∀ o x, K o x ≠ 0 → SRo.idx o = SRi.idx x ∧ SCo.idx o = SCi.idx x)
    (hG : ∀ o x, OkO o → OkI x →
      G o x = WR (SRo.idx o) (SRi.idx x) * WC (SCo.idx o) (SCi.idx x) * K (implDown SRo SCo SRi SCi o x) x)
    (hK : KeyedBy (· = c) pos K sO sI)
    (hdetK : ∀ o x o' x', K o x ≠ 0 → K o' x' ≠ 0 → (∀ j, pos j (sO o) (sI x) = pos j (sO o') (sI x')) →
      o = o' ∧ x = x')
    (hkR : ∀ j, j ≠ jR → ∀ o x r, OkO o → pos j (sO (SRo.set o r)) (sI x) = pos j (sO o) (sI x))
    (hkC : ∀ j, j ≠ jC → ∀ o x r, OkO o → pos j (sO (SCo.set o r)) (sI x) = pos j (sO o) (sI x))
    (hfR : ∀ o x, OkO o → OkI x → pos jR (sO o) (sI x) = (fR (SRo.idx o), gR (SRi.idx x)))
    (hfC : ∀ o x, OkO o → OkI x → pos jC (sO o) (sI x) = (fC (SCo.idx o), gC (SCi.idx x)))
    (hfRi : Function.Injective fR) (hgRi : Function.Injective gR) (hfCi : Function.Injective fC)
    (hgCi : Function.Injective gC) :
    KeyedBy (fun j => j = jR ∨ j = c ∨ j = jC) pos G sO sI ∧
      KeysSep (fun j => j = jR ∨ j = c ∨ j = jC) c pos G sO sI := by
  set dn := implDown SRo SCo SRi SCi with hdn
  -- the positions of the moved coordinate
  have hdnOk : ∀ o x, OkO o → OkO (dn o x) := fun o x ho => hokR _ _ (hokC _ _ ho)
  have hdnPos : ∀ j, j ≠ jR → j ≠ jC → ∀ o x, OkO o → pos j (sO (dn o x)) (sI x) = pos j (sO o) (sI x) :=
    fun j hjR hjC o x ho => by
      rw [hdn, implDown, hkR j hjR _ _ _ (hokC _ _ ho), hkC j hjC _ _ _ ho]
  have hdnR : ∀ o x, OkO o → OkI x → pos jR (sO (dn o x)) (sI x) = (fR (SRi.idx x), gR (SRi.idx x)) :=
    fun o x ho hx => by rw [hfR _ _ (hdnOk o x ho) hx, hdn, implDown_idxR hInd OkO hlive x ho]
  have hdnC : ∀ o x, OkO o → OkI x → pos jC (sO (dn o x)) (sI x) = (fC (SCi.idx x), gC (SCi.idx x)) :=
    fun o x ho hx => by rw [hfC _ _ (hdnOk o x ho) hx, hdn, implDown_idxC hInd OkO hlive x ho]
  -- the factors of a nonzero entry
  have hfac : ∀ o x, G o x ≠ 0 → WR (SRo.idx o) (SRi.idx x) ≠ 0 ∧ WC (SCo.idx o) (SCi.idx x) ≠ 0 ∧
      K (dn o x) x ≠ 0 := fun o x h => by
    obtain ⟨ho, hx⟩ := hGok o x h
    rw [hG o x ho hx] at h
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h), right_ne_zero_of_mul (left_ne_zero_of_mul h),
      right_ne_zero_of_mul h⟩
  -- the indices from the positions of the row and the column letters
  have hiR : ∀ o x o' x', OkO o → OkI x → OkO o' → OkI x' → pos jR (sO o) (sI x) = pos jR (sO o') (sI x') →
      SRo.idx o = SRo.idx o' ∧ SRi.idx x = SRi.idx x' := fun o x o' x' ho hx ho' hx' h => by
    rw [hfR _ _ ho hx, hfR _ _ ho' hx', Prod.mk.injEq] at h
    exact ⟨hfRi h.1, hgRi h.2⟩
  have hiC : ∀ o x o' x', OkO o → OkI x → OkO o' → OkI x' → pos jC (sO o) (sI x) = pos jC (sO o') (sI x') →
      SCo.idx o = SCo.idx o' ∧ SCi.idx x = SCi.idx x' := fun o x o' x' ho hx ho' hx' h => by
    rw [hfC _ _ ho hx, hfC _ _ ho' hx', Prod.mk.injEq] at h
    exact ⟨hfCi h.1, hgCi h.2⟩
  -- two nonzero entries with the same carrier position have the same reduced entry
  have hred : ∀ o x o' x', G o x ≠ 0 → G o' x' ≠ 0 → pos c (sO o) (sI x) = pos c (sO o') (sI x') →
      K (dn o x) x = K (dn o' x') x' := by
    intro o x o' x' h h' hc
    obtain ⟨ho, hx⟩ := hGok o x h
    obtain ⟨ho', hx'⟩ := hGok o' x' h'
    have k := (hfac o x h).2.2
    have k' := (hfac o' x' h').2.2
    have hc' : pos c (sO (dn o x)) (sI x) = pos c (sO (dn o' x')) (sI x') := by
      rw [hdnPos c hRc.symm hCc.symm _ _ ho, hdnPos c hRc.symm hCc.symm _ _ ho', hc]
    obtain ⟨o'', x'', hv, hp⟩ := hK.keep _ _ _ _ k k' fun j hj => by rw [hj]; exact hc'
    have k'' : K o'' x'' ≠ 0 := by rw [hv]; exact k
    obtain ⟨rfl, rfl⟩ := hdetK _ _ _ _ k'' k' hp
    exact hv.symm
  constructor
  · constructor
    · -- the positions of the nonzero entries form a product
      intro Pp hP
      choose oj xj hne hpj using hP
      have hK' : ∀ j, ∃ o x, K o x ≠ 0 ∧ pos j (sO o) (sI x) = pos j (sO (dn (oj j) (xj j))) (sI (xj j)) :=
        fun j => ⟨_, _, (hfac _ _ (hne j)).2.2, rfl⟩
      obtain ⟨os, xs, hks, hps⟩ := hK.supp _ hK'
      obtain ⟨hos, hxs⟩ := hKok _ _ hks
      obtain ⟨hmR, hmC⟩ := hKm _ _ hks
      have okR := hGok _ _ (hne jR)
      have okC := hGok _ _ (hne jC)
      have hxR : SRi.idx xs = SRi.idx (xj jR) := by
        have e := hps jR
        rw [hfR _ _ hos hxs, hdnR _ _ okR.1 okR.2, Prod.mk.injEq] at e
        exact hgRi e.2
      have hxC : SCi.idx xs = SCi.idx (xj jC) := by
        have e := hps jC
        rw [hfC _ _ hos hxs, hdnC _ _ okC.1 okC.2, Prod.mk.injEq] at e
        exact hgCi e.2
      set o := SRo.set (SCo.set os (SCo.idx (oj jC))) (SRo.idx (oj jR)) with ho_def
      have hoOk : OkO o := hokR _ _ (hokC _ _ hos)
      have hoR : SRo.idx o = SRo.idx (oj jR) := by
        rw [ho_def]
        refine SRo.idx_set _ _ ?_
        rw [hInd.live_set]
        exact (hlive _ hos).1
      have hoC : SCo.idx o = SCo.idx (oj jC) := by
        rw [ho_def, hInd.idx_set']
        exact SCo.idx_set _ _ (hlive _ hos).2
      have hdo : dn o xs = os := by
        rw [hdn, implDown, ho_def, ← hInd.comm, SCo.set_set, SRo.set_set, ← hmC, SCo.set_idx, ← hmR, SRo.set_idx]
      refine ⟨o, xs, ?_, fun j => ?_⟩
      · rw [hG _ _ hoOk hxs, hoR, hoC, hxR, hxC, hdo]
        exact mul_ne_zero (mul_ne_zero (hfac _ _ (hne jR)).1 (hfac _ _ (hne jC)).2.1) hks
      · by_cases hjR : j = jR
        · subst hjR
          rw [← hpj, hfR _ _ hoOk hxs, hfR _ _ okR.1 okR.2, hoR, hxR]
        · by_cases hjC : j = jC
          · subst hjC
            rw [← hpj, hfC _ _ hoOk hxs, hfC _ _ okC.1 okC.2, hoC, hxC]
          · have e1 : pos j (sO o) (sI xs) = pos j (sO os) (sI xs) := by
              rw [ho_def, hkR j hjR _ _ _ (hokC _ _ hos), hkC j hjC _ _ _ hos]
            have hok := hGok _ _ (hne j)
            rw [e1, hps j, hdnPos j hjR hjC _ _ hok.1, hpj]
    · -- two nonzero entries with the same positions at the keys have the same value
      intro o x o' x' h h' hk
      obtain ⟨ho, hx⟩ := hGok o x h
      obtain ⟨ho', hx'⟩ := hGok o' x' h'
      obtain ⟨hR1, hR2⟩ := hiR _ _ _ _ ho hx ho' hx' (hk jR (Or.inl rfl))
      obtain ⟨hC1, hC2⟩ := hiC _ _ _ _ ho hx ho' hx' (hk jC (Or.inr (Or.inr rfl)))
      refine ⟨o', x', ?_, fun _ => rfl⟩
      rw [hG _ _ ho' hx', hG _ _ ho hx, ← hR1, ← hR2, ← hC1, ← hC2,
        hred o x o' x' h h' (hk c (Or.inr (Or.inl rfl)))]
  · -- rank one at the row and the column letters
    intro j hj hjc o₁ x₁ o₂ x₂ o₃ x₃ o₄ x₄ h₁ h₂ h₃ h₄ hk h13 h24
    obtain ⟨ok₁, kx₁⟩ := hGok _ _ h₁
    obtain ⟨ok₂, kx₂⟩ := hGok _ _ h₂
    obtain ⟨ok₃, kx₃⟩ := hGok _ _ h₃
    obtain ⟨ok₄, kx₄⟩ := hGok _ _ h₄
    rw [hG _ _ ok₁ kx₁, hG _ _ ok₂ kx₂, hG _ _ ok₃ kx₃, hG _ _ ok₄ kx₄]
    rcases hj with rfl | rfl | rfl
    · obtain ⟨a13, b13⟩ := hiR _ _ _ _ ok₁ kx₁ ok₃ kx₃ h13
      obtain ⟨a24, b24⟩ := hiR _ _ _ _ ok₂ kx₂ ok₄ kx₄ h24
      obtain ⟨c12, d12⟩ := hiC _ _ _ _ ok₁ kx₁ ok₂ kx₂ (hk jC (Or.inr (Or.inr rfl)) hRC.symm).1
      obtain ⟨c34, d34⟩ := hiC _ _ _ _ ok₃ kx₃ ok₄ kx₄ (hk jC (Or.inr (Or.inr rfl)) hRC.symm).2
      rw [a13, b13, a24, b24, c12, d12, c34, d34, hred _ _ _ _ h₁ h₂ (hk c (Or.inr (Or.inl rfl)) hRc.symm).1,
        hred _ _ _ _ h₃ h₄ (hk c (Or.inr (Or.inl rfl)) hRc.symm).2]
      ring
    · exact absurd rfl hjc
    · obtain ⟨c13, d13⟩ := hiC _ _ _ _ ok₁ kx₁ ok₃ kx₃ h13
      obtain ⟨c24, d24⟩ := hiC _ _ _ _ ok₂ kx₂ ok₄ kx₄ h24
      obtain ⟨a12, b12⟩ := hiR _ _ _ _ ok₁ kx₁ ok₂ kx₂ (hk jR (Or.inl rfl) hRC).1
      obtain ⟨a34, b34⟩ := hiR _ _ _ _ ok₃ kx₃ ok₄ kx₄ (hk jR (Or.inl rfl) hRC).2
      rw [c13, d13, c24, d24, a12, b12, a34, b34, hred _ _ _ _ h₁ h₂ (hk c (Or.inr (Or.inl rfl)) hCc.symm).1,
        hred _ _ _ _ h₃ h₄ (hk c (Or.inr (Or.inl rfl)) hCc.symm).2]
      ring

end ImplProd

end SymPlGH.Evaluation.Ordinary.TypedRecord
