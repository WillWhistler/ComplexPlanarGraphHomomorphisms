module

public import SymPlGH.Paper.Section14RecordNodesNormRec
public import SymPlGH.Paper.Section14RecordWiringNodesItems

/-!
# The normal form writes every node for consecutive items, from the near sides of the crossings (Lemma 14.39 (b))

`NearCov σ L`: the near side of every crossing of the state stands in an entry of the readings `L`. With the groups
of the steps (`PiecesOK`), the items a merging or an absorption joins then stand together in that entry
(`mergeSegs_near`, `absorbSegs_near`), which is all the steps of the normal form need to write their nodes for
consecutive items (`normStep_merge'`, `normStep_absorb'`, `normFoldB_nodes'`, as `normStep_merge`, `normStep_absorb`,
`normFoldB_nodes` with `NormCov`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14OpenUnmarked

/-- **The near side of every crossing of the state stands in an entry of the readings.** -/
def NearCov (σ : NState) (L : List (List ℕ × List (List RItem) × ℕ)) : Prop :=
  ∀ c ∈ σ.cross, ∃ f ∈ L, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e

/-- **Items standing together in an entry are read, fully, as nodes consecutive in a round.** -/
theorem nearCov_group {W : WordProgram} {N : ℕ} {σ : NState} {pr : RItem → ℕ × Bool}
    {L₀ L : List (List ℕ × List (List RItem) × ℕ)} (he : NormExpands W N σ pr L₀ L)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ L) {e : List RItem} (hee : e ∈ f.2.1) {G : List RItem}
    (hG : G <:+: e) : ∃ ys, List.Forall₂ (NormItemExp W N σ) G ys ∧ NormTgt pr L₀ ys.flatten := by
  obtain ⟨xs, hxs, ht⟩ := he f hf e hee
  obtain ⟨ys, hys, hinf⟩ := forall₂_infix_flatten hG hxs
  exact ⟨ys, hys, ht.of_infix hinf⟩

section Steps

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {R : Record} {σ : NState}
  {L L₀ : List (List ℕ × List (List RItem) × ℕ)} {N : ℕ} {pr : RItem → ℕ × Bool}

theorem normStep_merge' {key k₁ k₂ p₁ : ℕ} {inv₁ : Bool} {p₂ : ℕ} {inv₂ : Bool} {ws : WordProgram}
    {B : ℕ} (hI : Record.StepInvB Cat K R σ L B) (hp : (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).Pre σ)
    (hpre : (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 <+: R.program) (hN : N ≤ σ.ws.length) (hpc : PiecesOK σ.cits L)
    (hc : NearCov σ L) (he : NormExpands R.program N σ pr L₀ L) :
    NearCov ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ)
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) ∧
      NormExpands R.program N ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ) pr L₀
        (stepFaces (TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).step L) ∧
      NodesFrom R.program N σ.ws.length ((TStep.merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws).apply σ).ws.length
        (NormTgt pr L₀) := by
  obtain ⟨hws, hkey, hne, h₁, h₂, hC⟩ := hp
  subst hws hkey
  have hnd := hI.crossNd
  have o₁ : ∀ b, σ.itemOrient ⟨k₁, some b, p₁⟩ = (if b then inv₁ else !inv₁) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd h₁]
  have o₂ : ∀ b, σ.itemOrient ⟨k₂, some b, p₂⟩ = (if b then inv₂ else !inv₂) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd h₂]
  obtain ⟨f₀, hf₀, e₀, he₀, hm₀⟩ := hc _ h₁
  have hgrp : [(⟨k₁, some false, p₁⟩ : RItem), ⟨k₂, some false, p₂⟩] <:+: e₀ :=
    mergeSegs_near (mergeSegs_of_pieces hC hpc f₀ hf₀ e₀ he₀) hm₀
  obtain ⟨ys, hys, hT⟩ := nearCov_group he hf₀ he₀ hgrp
  obtain ⟨X₁, X₂, rfl, ⟨Lp₁, hL₁, rfl⟩, ⟨Lp₂, hL₂, rfl⟩⟩ : ∃ X₁ X₂, ys = [X₁, X₂] ∧
      NormItemExp R.program N σ ⟨k₁, some false, p₁⟩ X₁ ∧ NormItemExp R.program N σ ⟨k₂, some false, p₂⟩ X₂ := by
    cases hys with
    | cons h₁' hys' => cases hys' with
      | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
  have hT' : NormTgt pr L₀ (orientPairs inv₂ Lp₂ ++ orientPairs inv₁ Lp₁) := by
    apply NormTgt.of_dual
    rw [wlpDualPairs_append_rev, ← orientPairs_not, ← orientPairs_not]
    simpa [o₁, o₂] using hT
  refine ⟨fun c hc' => ?_, fun f' hf' e' he' => ?_, ?_⟩
  · simp only [TStep.apply, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hc'
    rcases hc' with rfl | ⟨hcm, hc₁, hc₂⟩
    · refine ⟨_, List.mem_map_of_mem hf₀, _, List.mem_map_of_mem he₀, ?_⟩
      have hs := applyItems_infix (TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).step hgrp
      simp only [TStep.step] at hs
      rw [merge_applyItems_near hne] at hs
      exact hs.subset List.mem_cons_self
    · obtain ⟨f, hf, e, hee, hm⟩ := hc c hcm
      refine ⟨_, List.mem_map_of_mem hf, _, List.mem_map_of_mem hee, ?_⟩
      have hs := applyItems_infix (TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).step
        ((List.singleton_infix_iff _ _).2 hm)
      rw [NormStep.applyItems_free _ _ (fun it hit => by
        simp only [List.mem_singleton] at hit; subst hit
        simp [TStep.step, NormStep.Touches, hc₁, hc₂])] at hs
      exact hs.subset List.mem_cons_self
  · -- every entry after the step is read fully
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e, hee, rfl⟩ := List.mem_map.mp he'
    obtain ⟨xs, hxs, ht⟩ := he f hf e hee
    obtain ⟨segs, hseg, hsegs⟩ := mergeSegs_of_pieces hC hpc f hf e hee
    subst hseg
    suffices hS : ∀ g ∈ segs, ∀ ys, List.Forall₂ (NormItemExp R.program N σ) g ys →
        ∃ ys', List.Forall₂ (NormItemExp R.program N ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).apply σ))
          ((TStep.merge σ.b k₁ k₂ p₁ inv₁ p₂ inv₂ σ.ws).step.applyItems g) ys' ∧ ys'.flatten = ys.flatten by
      obtain ⟨xs', hxs', heq⟩ := normExp_flatten _ segs hS xs hxs
      exact ⟨xs', hxs', heq ▸ ht⟩
    intro g hg ys hys
    rcases hsegs g hg with hfree | rfl | rfl
    · refine ⟨ys, ?_, rfl⟩
      rw [NormStep.applyItems_free _ g (fun it hit => by simpa [TStep.step, NormStep.Touches, MergeTouch] using hfree it hit)]
      refine forall₂_exp_transfer g ys (fun it hit => ?_) hys
      obtain ⟨k, sd, p⟩ := it
      have hk := hfree _ hit
      have hlt : k < σ.b := hI.itemsLt f hf _ hee _ (List.mem_flatten.mpr ⟨g, hg, hit⟩)
      rcases sd with _ | b
      · rfl
      · have hk₁ : k ≠ k₁ := fun e => hk ⟨.inl e, rfl⟩
        have hk₂ : k ≠ k₂ := fun e => hk ⟨.inr e, rfl⟩
        cases b <;> simp [NState.itemOrient, merge_invAt_ne (Nat.ne_of_lt hlt) hk₁ hk₂]
    · obtain ⟨Y₁, Y₂, rfl, ⟨M₁, hM₁, rfl⟩, ⟨M₂, hM₂, rfl⟩⟩ : ∃ Y₁ Y₂, ys = [Y₁, Y₂] ∧
          NormItemExp R.program N σ ⟨k₁, some false, p₁⟩ Y₁ ∧
          NormItemExp R.program N σ ⟨k₂, some false, p₂⟩ Y₂ := by
        cases hys with
        | cons h₁' hys' => cases hys' with
          | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
      obtain ⟨⟨LP, hLP, hLPe⟩, -⟩ := mergeNodes_full hpre hN hM₁ hM₂
      refine ⟨[orientPairs (!(mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.1) LP], ?_, ?_⟩
      · simp only [TStep.step]
        rw [merge_applyItems_near hne]
        exact .cons ⟨LP, hLP, by simp [NState.itemOrient, merge_invAt_key]⟩ .nil
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [orientPairs_not, hLPe, wlpDualPairs_append_rev, ← orientPairs_not, ← orientPairs_not, o₁, o₂]
        simp
    · obtain ⟨Y₂, Y₁, rfl, ⟨M₂, hM₂, rfl⟩, ⟨M₁, hM₁, rfl⟩⟩ : ∃ Y₂ Y₁, ys = [Y₂, Y₁] ∧
          NormItemExp R.program N σ ⟨k₂, some true, p₂⟩ Y₂ ∧
          NormItemExp R.program N σ ⟨k₁, some true, p₁⟩ Y₁ := by
        cases hys with
        | cons h₁' hys' => cases hys' with
          | cons h₂' hnil => cases hnil; exact ⟨_, _, rfl, h₁', h₂'⟩
      obtain ⟨⟨LP, hLP, hLPe⟩, -⟩ := mergeNodes_full hpre hN hM₁ hM₂
      refine ⟨[orientPairs (mergeNodes σ.ws p₁ inv₁ p₂ inv₂).2.1 LP], ?_, ?_⟩
      · simp only [TStep.step]
        rw [merge_applyItems_far hne]
        exact .cons ⟨LP, hLP, by simp [NState.itemOrient, merge_invAt_key]⟩ .nil
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hLPe, o₁, o₂]
        simp
  · -- the nodes written
    obtain ⟨-, hnodes⟩ := mergeNodes_full hpre hN hL₁ hL₂
    refine hnodes.mono fun L hL => ?_
    rcases hL with h | h
    · exact hT'.of_infix h
    · exact (hT'.of_infix h).of_dual

/-- **An absorption step**: the contour is still read in the entries, every entry is still read, fully, as nodes
consecutive in a round, and every node the absorption writes reads, through its children, nodes consecutive in a
round. -/
theorem normStep_absorb' {key kc kr pc : ℕ} {inv : Bool} {z d : ℕ} {ws : WordProgram}
    {B : ℕ} (hI : Record.StepInvB Cat K R σ L B) (hp : (TStep.absorb key kc kr pc inv z d ws).Pre σ)
    (hpre : ws ++ absorbNodes ws pc z inv <+: R.program) (hN : N ≤ σ.ws.length) (hpc : PiecesOK σ.cits L)
    (hc : NearCov σ L) (he : NormExpands R.program N σ pr L₀ L) :
    NearCov ((TStep.absorb key kc kr pc inv z d ws).apply σ)
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) ∧
      NormExpands R.program N ((TStep.absorb key kc kr pc inv z d ws).apply σ) pr L₀
        (stepFaces (TStep.absorb key kc kr pc inv z d ws).step L) ∧
      NodesFrom R.program N σ.ws.length ((TStep.absorb key kc kr pc inv z d ws).apply σ).ws.length
        (NormTgt pr L₀) := by
  obtain ⟨hws, hkey, hc₁, hr₁, hC⟩ := hp
  subst hws hkey
  have hnd := hI.crossNd
  have hne : kc ≠ kr := hI.crossRead hc₁ hr₁
  have oc : ∀ b, σ.itemOrient ⟨kc, some b, pc⟩ = (if b then inv else !inv) := by
    intro b; cases b <;> simp [NState.itemOrient, σ.invAt_of_mem hnd hc₁]
  obtain ⟨f₀, hf₀, e₀, he₀, hm₀⟩ := hc _ hc₁
  have hgrp : [(⟨kc, some false, pc⟩ : RItem), ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] <:+: e₀ :=
    absorbSegs_near (absorbSegs_of_pieces hC hpc f₀ hf₀ e₀ he₀) hm₀
  have grp : ∀ ys, List.Forall₂ (NormItemExp R.program N σ)
      [(⟨kc, some false, pc⟩ : RItem), ⟨kr, none, z⟩, ⟨kc, some true, pc⟩] ys →
      ∃ Lc Lz, WFull R.program N pc Lc ∧ WFull R.program N z Lz ∧
        ys.flatten = orientPairs (!inv) Lc ++ Lz ++ orientPairs inv Lc := by
    intro ys hys
    cases hys with
    | cons h₁' hys' => cases hys' with
      | cons h₂' hys'' => cases hys'' with
        | cons h₃' hnil =>
          cases hnil
          obtain ⟨Lc, hLc, e₁⟩ := h₁'
          obtain ⟨Lz, hLz, e₂⟩ := h₂'
          obtain ⟨Lc', hLc', e₃⟩ := h₃'
          have hcc : Lc = Lc' := hLc.unique hLc'
          refine ⟨Lc, Lz, hLc, hLz, ?_⟩
          subst e₁ e₂ e₃ hcc
          rw [oc, oc]
          simp
  obtain ⟨ys, hys, hT⟩ := nearCov_group he hf₀ he₀ hgrp
  obtain ⟨Lc, Lz, hLc, hLz, hys'⟩ := grp ys hys
  rw [hys'] at hT
  refine ⟨fun c hc' => ?_, fun f' hf' e' he' => ?_, ?_⟩
  · simp only [TStep.apply, List.mem_filter, decide_eq_true_eq] at hc'
    obtain ⟨hcm, hck⟩ := hc'
    obtain ⟨f, hf, e, hee, hm⟩ := hc c hcm
    refine ⟨_, List.mem_map_of_mem hf, _, List.mem_map_of_mem hee, ?_⟩
    have hs := applyItems_infix (TStep.absorb σ.b kc kr pc inv z d σ.ws).step
      ((List.singleton_infix_iff _ _).2 hm)
    rw [NormStep.applyItems_free _ _ (fun it hit => by
      simp only [List.mem_singleton] at hit; subst hit
      simp [TStep.step, NormStep.Touches, hck])] at hs
    exact hs.subset List.mem_cons_self
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    obtain ⟨e, hee, rfl⟩ := List.mem_map.mp he'
    obtain ⟨xs, hxs, ht⟩ := he f hf e hee
    obtain ⟨segs, hseg, hsegs⟩ := absorbSegs_of_pieces hC hpc f hf e hee
    subst hseg
    suffices hS : ∀ g ∈ segs, ∀ ys, List.Forall₂ (NormItemExp R.program N σ) g ys →
        ∃ ys', List.Forall₂ (NormItemExp R.program N ((TStep.absorb σ.b kc kr pc inv z d σ.ws).apply σ))
          ((TStep.absorb σ.b kc kr pc inv z d σ.ws).step.applyItems g) ys' ∧ ys'.flatten = ys.flatten by
      obtain ⟨xs', hxs', heq⟩ := normExp_flatten _ segs hS xs hxs
      exact ⟨xs', hxs', heq ▸ ht⟩
    intro g hg ys hys
    rcases hsegs g hg with hfree | rfl
    · refine ⟨ys, ?_, rfl⟩
      rw [NormStep.applyItems_free _ g (fun it hit => by simpa [TStep.step, NormStep.Touches, AbsorbTouch] using hfree it hit)]
      refine forall₂_exp_transfer g ys (fun it hit => ?_) hys
      obtain ⟨k, sd, p⟩ := it
      have hk := hfree _ hit
      rcases sd with _ | b
      · rfl
      · have hkc : k ≠ kc := fun e => hk (.inl ⟨e, rfl⟩)
        cases b <;> simp [NState.itemOrient, absorb_invAt_ne hkc]
    · obtain ⟨Mc, Mz, hMc, hMz, hfl⟩ := grp ys hys
      refine ⟨[orientPairs (!inv) Mc ++ Mz ++ orientPairs inv Mc], ?_, by simp [hfl]⟩
      simp only [TStep.step]
      rw [absorb_applyItems hne]
      exact .cons ⟨_, (absorbNodes_full hpre hN hMc hMz).1, by simp [NState.itemOrient, orientPairs_false]⟩ .nil
  · have hlen : ((TStep.absorb σ.b kc kr pc inv z d σ.ws).apply σ).ws.length = σ.ws.length + 3 := by
      simp [TStep.apply, absorbNodes_length]
    rw [hlen]
    refine (absorbNodes_full hpre hN hLc hLz).2.mono fun L hL => ?_
    rcases hL with h | h
    · exact hT.of_infix h
    · exact (hT.of_infix h).of_dual

end Steps

section FoldB

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

theorem normFoldB_nodes' {R : Record} {lo B N lo' : ℕ} (pr : RItem → ℕ × Bool)
    (L₀ : List (List ℕ × List (List RItem) × ℕ)) :
    ∀ (tr : List TStep) (σ σe : NState) (L : List (List ℕ × List (List RItem) × ℕ)),
    NRun tr σ σe → (∃ more, R.program = σe.ws ++ more) → σe.ws.length ≤ B →
    Record.AbsentAbove (Cat := Cat) (K := K) R L lo B → Record.StepInvB Cat K R σ L B → lo ≤ σ.ws.length →
    N ≤ σ.ws.length → PiecesOK σ.cits L → NearCov σ L → NormExpands R.program N σ pr L₀ L →
    NodesFrom R.program N lo' σ.ws.length (NormTgt pr L₀) →
    NodesFrom R.program N lo' σe.ws.length (NormTgt pr L₀)
  | [], σ, _, _, h, _, _, _, _, _, _, _, _, _, hD => by rw [← h.2.2.2.1]; exact hD
  | x :: tr, σ, σe, L, ⟨hp, h⟩, hRe, hBe, hab, hI, hle, hN, hpc, hc, he, hD => by
    obtain ⟨m, hm⟩ := NRun.ws_prefix h
    obtain ⟨m', hm'⟩ := hRe
    have hpre : ∃ more, R.program = (x.apply σ).ws ++ more := ⟨m ++ m', by rw [hm', hm, List.append_assoc]⟩
    have hpreW : (x.apply σ).ws <+: R.program := by
      obtain ⟨more, e⟩ := hpre; exact ⟨more, e.symm⟩
    obtain ⟨m₁, hm₁⟩ := NRun.ws_prefix (tr := [x]) (σ := σ) (σ' := x.apply σ) ⟨hp, NState.Eqv.refl _⟩
    have hN' : N ≤ (x.apply σ).ws.length := by rw [hm₁, List.length_append]; omega
    cases x with
    | stub => exact hp.elim
    | merge key k₁ k₂ p₁ inv₁ p₂ inv₂ ws =>
      obtain ⟨hI', hle'⟩ := stepInvB_merge hab hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_merge' hI hp hpreW hN hpc hc he
      exact normFoldB_nodes' pr L₀ tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' hN' (piecesOK_step _ hpc) hc' he'
        (hD.append hD')
    | absorb key kc kr pc inv z d ws =>
      obtain ⟨hI', hle'⟩ := stepInvB_absorb hab hI hp hpre hle
      obtain ⟨hc', he', hD'⟩ := normStep_absorb' hI hp hpreW hN hpc hc he
      exact normFoldB_nodes' pr L₀ tr _ σe _ h ⟨m', hm'⟩ hBe (hab.ofStep _) hI' hle' hN' (piecesOK_step _ hpc) hc' he'
        (hD.append hD')

end FoldB

end SymPlGH.Paper.Section14Record
