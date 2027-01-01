module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePost

/-!
# The runs of the shaded doubled leaf: the steps of the move on the entries after the merge (Lemma
14.40)

The steps of the normal form of the closed tree of the leaf touch keys of that tree or fresh keys of its normal form;
the steps of the normal form of the hub write fresh keys below those of the leaf when the hub comes first. So on
items with no key of the closed tree of the leaf and keys below the first fresh key of the move, the steps of the
move act as the steps of the hub (`Record.sl_steps_hub`). Their removals act on no item of a face other than `W`, and
on the merged face, with the sides of the removed crossings of the hub taken out, as nothing
(`NormStep.applyAll_drop_stubs`, `NormStep.applyAll_filter_stubs`). So the steps of the move act on the entries after
the merge as the steps of the hub without its removals (`Record.sl_stepO`, `Record.sl_stepM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **An item after steps is an item before them or has a key that the steps write.** -/
theorem NormStep.mem_applyAll_or : ∀ (steps : List NormStep) (l : List RItem) (it : RItem),
    it ∈ NormStep.applyAll steps l → it ∈ l ∨ it.key ∈ writtenKeys steps
  | [], _, _, h => Or.inl h
  | x :: xs, l, it, h => by
    rw [show x :: xs = [x] ++ xs from rfl, writtenKeys_append]
    rcases NormStep.mem_applyAll_or xs (x.applyItems l) it h with h' | h'
    · rcases NormStep.mem_applyItems h' with ⟨h'', -⟩ | ⟨hk, hns⟩
      · exact Or.inl h''
      · refine Or.inr (List.mem_append_left _ ?_)
        cases x with
        | stub key p inv => exact absurd trivial hns
        | merge key k₁ k₂ n₁ n₂ P => simp [writtenKeys, NormStep.writes, hk, NormStep.newKey]
        | absorb key kc kr n m P => simp [writtenKeys, NormStep.writes, hk, NormStep.newKey]
    · exact Or.inr (List.mem_append_right _ h')

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- The steps of the normal form of the hub are those of its end. -/
theorem slHubT_step (r : Record) (d : ℕ) : (r.slHubT d).map TStep.step =
    if r.graph.slSide d then (r.slParts d).nx.2.2 else (r.slParts d).ny.2.2 := by
  unfold slHubT slHubPre slHubS
  rw [RTree.normT_step]
  cases r.graph.slSide d <;> rfl

/-- The steps of the normal form of the hub without its removals. -/
theorem slHubNS_eq (r : Record) (d : ℕ) :
    r.slHubNS d = ((r.slHubT d).map TStep.step).filter fun x => !x.isStubB := by
  unfold slHubNS
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp, TStep.isStub_step]

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

/-- **On items with no key of the closed tree of the leaf and keys below the first fresh key of the move, the steps
of the move act as the steps of the normal form of the hub.** -/
theorem sl_steps_hub (l : List RItem) (hl : ∀ it ∈ l, it.key ∉ (r.slTu₀ d).keys ∧ it.key < (r.sbS₀ d).2) :
    NormStep.applyAll (r.slParts d).steps l = NormStep.applyAll ((r.slHubT d).map TStep.step) l := by
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
  have hny : (r.slParts d).ny = (r.slTy d).norm (r.slParts d).nx.2.1 := Record.slParts_ny r d
  have e₀ : (r.sbS₀ d).2 = 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := rfl
  rw [hsteps, NormStep.applyAll_append, slHubT_step]
  cases hs : r.graph.slSide d
  · simp only [Bool.false_eq_true, ite_false]
    rw [Record.slTu₀_side_false r d hs] at hl
    congr 1
    apply applyAll_untouched
    intro x hx it hit hm
    rw [hnx] at hx
    rcases RTree.norm_touched' _ _ x hx _ hm with h' | h'
    · exact (hl it hit).1 h'
    · have := (hl it hit).2; omega
  · simp only [ite_true]
    rw [Record.slTu₀_side_true r d hs] at hl
    apply applyAll_untouched
    intro x hx it hit hm
    rw [hny] at hx
    obtain ⟨hw, hle⟩ := RTree.norm_written (r.slTx d) (r.sbS₀ d)
    rw [← hnx] at hw hle
    rcases RTree.norm_touched' _ _ x hx _ hm with h' | h'
    · rcases NormStep.mem_applyAll_or _ l it hit with h'' | h''
      · exact (hl it h'').1 h'
      · have := (hw.2 _ h'').1
        have := Record.sl_ty_lt hI h h'
        omega
    · rcases NormStep.mem_applyAll_or _ l it hit with h'' | h''
      · have := (hl it h'').2; omega
      · have := (hw.2 _ h'').2; omega

variable (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hcnt

/-- **No step of the normal form of the hub reads or writes the key of one of its removed crossings.** -/
theorem slHub_keysOf : ∀ x ∈ r.slHubT d, ∀ κ ∈ x.keysOf, κ ∉ r.slHubStubKeys d := by
  obtain ⟨A, Bt, hAB⟩ := slTreesWithHub_split r d (by unfold slIh; split <;> [exact h.ix_lt; exact h.iy_lt])
    (by unfold slIl; split <;> [exact h.iy_lt; exact h.ix_lt])
    (by unfold slIh slIl; split <;> [exact h.ix_ne; exact h.ix_ne.symm])
  obtain ⟨hnd, hlt⟩ := slPostTrees_keys hI h hcnt
  have hSb := slHub_stub_lt hI h hcnt
  set S := r.slHubStubKeys d with hS
  set s₀ := r.slHubS d with hs₀
  set tr := r.slHubT d with htr
  set σ₀ := treesState (r.slPostTrees d) s₀ with hσ₀
  set σe := treesState (A ++ ((r.slHubPre d).norm s₀).1 :: Bt) ((r.slHubPre d).norm s₀).2.1 with hσe
  have hpre : r.slPostTrees d = A ++ r.slHubPre d :: Bt := hAB _
  have hrunD : NRunD tr σ₀ σe := by
    rw [hσ₀, hpre]; rw [hpre] at hnd hlt
    exact norm_runD_mid A Bt (r.slHubPre d) s₀ hnd hlt
  have hstubS : ∀ key p inv, TStep.stub key p inv ∈ tr → key ∈ S := by
    intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs (tr.map TStep.step) :=
      List.mem_filterMap.mpr ⟨NormStep.stub key p inv, List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  have hSstub : ∀ κ ∈ S, ∃ p inv, TStep.stub κ p inv ∈ tr := by
    intro κ hκ
    obtain ⟨⟨k, p, inv⟩, hm, rfl⟩ := List.mem_map.mp hκ
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases y with
    | stub k' p' i' => simp [TStep.step] at hxe; obtain ⟨rfl, rfl, rfl⟩ := hxe; exact ⟨_, _, hy⟩
    | merge => simp [TStep.step] at hxe
    | absorb => simp [TStep.step] at hxe
  have hScross : ∀ κ ∈ S, ∃ q, q ∈ σ₀.cross ∧ q.1 = κ := fun κ hκ => by
    obtain ⟨p, inv, hm⟩ := hSstub κ hκ; exact NRunD.stub_mem tr σ₀ σe hrunD κ p inv hm (hSb κ hκ)
  have hdisj : (σ₀.cross.map Prod.fst ++ σ₀.reads.map Prod.fst).Nodup :=
    (keys_perm_flat (r.slPostTrees d)).nodup_iff.mp hnd
  have hSr : ∀ c ∈ σ₀.reads, c.1 ∉ S := fun c hc hcS => by
    obtain ⟨q, hq, hqk⟩ := hScross _ hcS
    exact (List.nodup_append.mp hdisj).2.2 _ (List.mem_map_of_mem hq) _ (List.mem_map_of_mem hc) hqk
  have hcb : ∀ c ∈ σ₀.cross, c.1 < σ₀.b := fun c hc => hlt c.1 (by
    have := (keys_perm_flat (r.slPostTrees d)).symm.subset
      (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) hc))
    exact this)
  exact (NRunD.dropStubs S tr σ₀ σe hrunD hcb hSb hSr (fun κ hκ => .inl (hSstub κ hκ)) hstubS).2

omit hcnt in
/-- **The removed crossings of the hub, as the move filters them, are those of the normal form of the hub.** -/
theorem slStubsH_mem {κ : ℕ} : κ ∈ (r.slStubsH d).map Prod.fst ↔ κ ∈ r.slHubStubKeys d := by
  rw [slHubStubKeys_eq]
  unfold slStubsH
  have hst : r.slStubs d = (r.slTx d).deadCross ++ (r.slTy d).deadCross := sl_stubs_eq
  rw [hst]
  cases hs : r.graph.slSide d
  · have hh : r.slHubPre d = r.slTy d := by unfold slHubPre; rw [hs]; rfl
    rw [hh, Record.slTu₀_side_false r d hs]
    constructor
    · intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hy, hyk⟩ := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hyk
      rcases List.mem_append.mp hy with hy | hy
      · exact absurd (RTree.deadCross_keys _ y hy) hyk
      · exact List.mem_map_of_mem hy
    · intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_append_right _ hy, ?_⟩)
      simp only [decide_eq_true_eq]
      exact fun hx => sl_XY_disj hI h hx (RTree.deadCross_keys _ y hy)
  · have hh : r.slHubPre d = r.slTx d := by unfold slHubPre; rw [hs]; rfl
    rw [hh, Record.slTu₀_side_true r d hs]
    constructor
    · intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hy, hyk⟩ := List.mem_filter.mp hy
      simp only [decide_eq_true_eq] at hyk
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_map_of_mem hy
      · exact absurd (RTree.deadCross_keys _ y hy) hyk
    · intro hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      refine List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_append_left _ hy, ?_⟩)
      simp only [decide_eq_true_eq]
      exact fun hx => sl_XY_disj hI h (RTree.deadCross_keys _ y hy) hx

omit hcnt in
/-- The removed crossings of the hub are removed crossings of the move. -/
theorem slHubStub_stubs {κ : ℕ} (hκ : κ ∈ r.slHubStubKeys d) :
    κ ∈ (NormStep.stubs (r.slParts d).steps).map Prod.fst := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((slStubsH_mem hI h).mpr hκ)
  exact List.mem_map_of_mem (List.mem_filter.mp hy).1

omit hI h hcnt in
/-- An item of a face other than `W` is an item before the steps. -/
theorem mem_slS_other {i : ℕ} (hi : i < r.faces.length) (hiW : i ≠ Section14Record.faceOf r (r.graph.L d))
    {en : List RItem} (hen : en ∈ (r.faces.getD i ([], [], 0)).2.1) {it : RItem} (hit : it ∈ en) : it ∈ r.slS d := by
  rw [List.getD_eq_getElem _ _ hi] at hen
  refine List.mem_flatten.mpr ⟨r.slP d i r.faces[i], List.mem_mapIdx.mpr ⟨i, hi, rfl⟩, ?_⟩
  unfold slP
  simp only [hiW, ↓reduceIte]
  exact List.mem_flatten.mpr ⟨en, hen, hit⟩

omit hI h hcnt in
/-- An item of a new entry of the merged face is an item before the steps. -/
theorem mem_slS_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    {en : List RItem} (hen : en ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast) {it : RItem} (hit : it ∈ en) :
    it ∈ r.slS d := by
  refine List.mem_flatten.mpr ⟨r.slP d _ r.faces[Section14Record.faceOf r (r.graph.L d)],
    List.mem_mapIdx.mpr ⟨_, hW, rfl⟩, ?_⟩
  unfold slP
  simp only [↓reduceIte]
  exact List.mem_flatten.mpr ⟨en, hen, hit⟩

end Record

/-! ## The steps on the entries after the merge -/

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {x : Input D} {r : Record} {d : ℕ}

/-- **On the entries of the faces other than `W`, re-keyed, the steps of the move act as the steps of the normal
form of the hub without its removals**, at a record of the run where the move applies outside the final digon. -/
theorem Record.sl_stepO (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hf : r.graph.slFinal d = false) :
    ∀ i < r.faces.length, i ≠ SymPlGH.Paper.Section14Record.faceOf r (r.graph.L d) →
      ∀ e ∈ (r.faces.getD i ([], [], 0)).2.1,
        NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d)) = NormStep.applyAll (r.slHubNS d) (e.map (r.slRR d)) := by
  have hfree := Record.sl_preFaces_stubFree hH hA hf
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨em, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hrun hA
  have hcnt := sl_hub_counts hde hu hA
  intro i hi hiW en hen
  have hitems : ∀ it ∈ en.map (r.slRR d), it.key ∉ (r.slTu₀ d).keys ∧ it.key < (r.sbS₀ d).2 := by
    intro it hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    exact Record.sl_S_keys hde hu hrun hA hf it₀ (Record.mem_slS_other hi hiW hen hit₀)
  rw [Record.sl_steps_hub hrun hS _ hitems, Record.slHubNS_eq]
  refine NormStep.applyAll_drop_stubs (r.slHubStubKeys d) _ ?_ ?_ _ ?_
  · intro y hy κ hκ
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [TStep.keysOf_step] at hκ
    exact Record.slHub_keysOf hrun hS hcnt z hz κ hκ
  · intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs ((r.slHubT d).map TStep.step) :=
      List.mem_filterMap.mpr ⟨NormStep.stub key p inv, hm, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  · intro it hit hS'
    have hmem : ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.slRR d)),
        (r.faces.getD i ([], [], 0)).2.2) ∈ r.slPreFaces d :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hiW⟩, rfl⟩
    exact hfree _ hmem _ (List.mem_map.mpr ⟨en, hen, rfl⟩) it hit (Record.slHubStub_stubs hrun hS hS')

/-- **On the new entries of the merged face, re-keyed, with the sides of the removed crossings of the hub taken out,
the steps of the move act as the steps of the normal form of the hub without its removals**, at a record of the run
where the move applies outside the final digon. -/
theorem Record.sl_stepM (hH : Holds D K Kt letters decs PM x r) (hA : Applies r .shadedLeaf d)
    (hf : r.graph.slFinal d = false) :
    ∀ e ∈ r.slE₁ d :: ((r.slEn d).drop 1).dropLast.dropLast,
      (NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
        NormStep.applyAll (r.slHubNS d) ((e.map (r.slRR d)).filter
          (fun it => decide (it.key ∉ (r.slStubsH d).map Prod.fst))) := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH
  obtain ⟨em, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hrun hA
  have hFS := slFaceShape_of_denotes hde hu hrun hA hf
  have hcnt := sl_hub_counts hde hu hA
  intro en hen
  have hitems : ∀ it ∈ en.map (r.slRR d), it.key ∉ (r.slTu₀ d).keys ∧ it.key < (r.sbS₀ d).2 := by
    intro it hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    exact Record.sl_S_keys hde hu hrun hA hf it₀ (Record.mem_slS_W hFS.W_lt hen hit₀)
  have hp : (fun it : RItem => decide (it.key ∉ (r.slStubsH d).map Prod.fst)) =
      fun it => decide (it.key ∉ r.slHubStubKeys d) := by
    funext it
    simp only [Record.slStubsH_mem hrun hS]
  rw [Record.sl_steps_hub hrun hS _ hitems, Record.slHubNS_eq, hp]
  refine NormStep.applyAll_filter_stubs (r.slHubStubKeys d) _ ?_ ?_ _ ?_
  · intro y hy κ hκ
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    rw [TStep.keysOf_step] at hκ
    exact Record.slHub_keysOf hrun hS hcnt z hz κ hκ
  · intro key p inv hm
    have hm' : (key, p, inv) ∈ NormStep.stubs ((r.slHubT d).map TStep.step) :=
      List.mem_filterMap.mpr ⟨NormStep.stub key p inv, hm, rfl⟩
    exact List.mem_map_of_mem (f := Prod.fst) hm'
  · -- an item with the key of a removed crossing of the hub is a side of a crossing
    intro it hit hkS
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    have hkS' := hkS
    rw [Record.slHubStubKeys_eq] at hkS'
    obtain ⟨y, hy, hyk⟩ := List.mem_map.mp hkS'
    rcases Record.sl_S_cases hde hu hrun hA hf it₀ (Record.mem_slS_W hFS.W_lt hen hit₀) with hA' | ⟨hrr, ho⟩
    · cases hsd : (r.slRR d it₀).side with
      | some b => rfl
      | none =>
        exfalso
        have hc : Sum.inl (r.slRR d it₀) ∈ (r.slHubPre d).citems := by
          have := hA'
          rw [RTree.ritems_eq] at this
          obtain ⟨z, hz, hze⟩ := List.mem_filterMap.mp this
          cases z with
          | inl a => simp [Sum.getLeft?] at hze; rw [← hze]; exact hz
          | inr c => simp [Sum.getLeft?] at hze
        have hr := RTree.citems_none _ _ hc hsd
        have hcr := RTree.deadCross_crossT _ y hy
        have hmem : r.slHubPre d ∈ r.slPreTrees d := by
          unfold Record.slHubPre; split
          · exact Record.slTx_mem_pre hS
          · exact Record.slTy_mem_pre hS
        have hnd := (List.nodup_flatMap.mp (Record.slPre_keys hrun hS hcnt).1).1 _ hmem
        have hdisj := (keys_perm_flat [r.slHubPre d]).nodup_iff.mp (by simpa using hnd)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hdisj
        obtain ⟨c, hc', hck⟩ := List.mem_map.mp hr
        exact (List.nodup_append.mp hdisj).2.2 _ (List.mem_map_of_mem hcr) _ (List.mem_map_of_mem hc')
          (by rw [hyk, hck])
    · exfalso
      rw [hrr] at hkS
      obtain ⟨nx, ny, -⟩ := Record.sl_other_not_pre hrun hS ho
      rw [Record.slHubStubKeys_eq] at hkS
      have hk := RTree.mem_deadCross_keys hkS
      unfold Record.slHubPre at hk
      split at hk
      · exact nx hk
      · exact ny hk

end SymPlGH.Paper.Section14Record
