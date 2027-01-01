module

public import SymPlGH.Even.Direct.AppendCouponLabels
public import SymPlGH.Even.Direct.MergeRegionLabels
public import SymPlGH.Even.Direct.StepCarries
public import SymPlGH.Even.Direct.StepOwnersAt
public import SymPlGH.Even.Direct.Leaf.LeafPetalPrepare

/-!
# The labels through the preparation of an endpoint of degree two

Lemmas 14.7, 14.9, 14.23 and 14.34. The contraction of
the chain of strips on a COPY node of one leg (`ReplayTable.dropChain`) merges the region of the chain, the two `Y`
ribbons of each strip becoming one, which the strip gives one replay, and puts a COPY node of one leg on the last leg,
a coupon reading a strand letter. So it carries the labels on states whose strips carry equal replays, keeps the replay
facts and carries the owner labels (`ReplayTable.dropChain_carriesOwners`). With the strip on the empty word that
follows it, the preparation of an endpoint of degree two does the same (`ReplayTable.leafPrepare_carriesOwners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The contraction of a chain on a COPY node of one leg carries the labels on states whose strips carry equal
replays, keeps the replay facts and carries the owner labels** (Lemmas 14.7, 14.23 and 14.34): the merge of the region
of the chain, whose strips give each merged pair of `Y` ribbons one replay, then the COPY node of one leg on the last
leg, a coupon reading a strand letter. -/
theorem dropChain_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (r₀ : ℕ) (links : List StripLink)
    (X : List MacroVertex) (hn : st.1.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links) ++ X))
    (nd : (linkLegs r₀ links ++ links.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) r₀ links)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.dropChain st.1 s r₀ links) []) ∧
      LabelReplay T (st.afterMove (T.dropChain st.1 s r₀ links) []) L) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.dropChain st.1 s r₀ links) []) := by
  set R := copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ links with hR
  set I := (linkLegs r₀ links).dropLast with hI
  set pairs := chainPairs links with hpairs
  set ℓ := linkEnd r₀ links with hℓ
  have sub : R.Subperm st.1.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have cntR := List.perm_iff_count.mp (T.oneLegChain_portList s r₀ links)
  have ndAll : (I ++ (pairs.map Prod.fst ++ pairs.map Prod.snd ++ [ℓ])).Nodup := chainLegs_nodup r₀ links nd
  obtain ⟨ndI, ndPℓ, disIP⟩ := List.nodup_append.mp ndAll
  obtain ⟨ndP, -, disPℓ⟩ := List.nodup_append.mp ndPℓ
  have cntI : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [cntR x, List.count_append, List.count_append, List.count_eq_one_of_mem ndI hx,
      List.count_eq_zero_of_not_mem (fun h => disIP _ hx _ h rfl)]
  have hX : (eraseAll st.1.2.2 R).Perm X := by
    have := eraseAll_perm R hn
    rwa [eraseAll_append_left] at this
  have outside : ∀ v ∈ X, ∀ q ∈ v.2, q.1 ∉ I := fun v hv q hq hqI =>
    eraseAll_away st.1 wf _ sub q.1 (cntI q.1 hqI) v (hX.symm.subset hv) (List.mem_map_of_mem hq)
  have physI : ∀ e ∈ I, ∀ c ∈ macroWord st.1 e, c.1 ∉ T.oldLetters := fun e he c hc hold => by
    rw [cw.1 e ((List.dropLast_sublist _).subset he), List.mem_singleton] at hc
    rw [hc] at hold
    exact T.strand_not_old s hold
  have fstI : ∀ p ∈ pairs, p.1 ∉ I := fun p hp h =>
    disIP _ h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))) rfl
  have words : ∀ p ∈ pairs, macroWord st.1 p.2 = macroWord st.1 p.1 := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact (cw.2 l hl).1
  have kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ pairs := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [copyNode, hostPassNode] at this
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [copyNode, stripNode] at this
    · obtain ⟨l, hl, legIn₀, legOut₀, -, -, rfl⟩ := mem_linkNodes (T.strip s) r₀ links v hv
      refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h
        simp [stripNode, hostPassNode] at this
      · obtain ⟨-, hports⟩ := Prod.mk.inj h
        simp only [List.cons.injEq, Prod.mk.injEq] at hports
        obtain ⟨-, ⟨h₁, -⟩, -, ⟨h₂, -⟩, -⟩ := hports
        rw [← h₁, ← h₂]
        exact List.mem_map_of_mem (f := fun l : StripLink => (l.1, l.2.1)) hl
  have ok : StripLabels T st → ∀ p ∈ pairs, MergedPairLabels T st X p := by
    intro I3 p hp
    refine ⟨words p hp, Or.inl ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    obtain ⟨legIn, legOut, hstrip⟩ := linkNodes_of_link (T.strip s) r₀ links l hl
    have hvS : stripNode (T.strip s) legIn l.1 l.2.1 legOut ∈ st.1.2.2 :=
      sub.subset (List.mem_cons_of_mem _ hstrip)
    exact (I3 _ hvS s legIn l.1 l.2.1 legOut rfl).symm
  have c₁ := T.mergeRegion_carriesOwners listOne tsrc st R X I pairs hn kinds outside physI ndP fstI ok
  have lr₁ := lr.mergeRegion hn outside ndP fstI words
  -- the COPY node of one leg on the last leg
  have ℓI : ℓ ∉ I := fun h => disIP _ h ℓ (by simp) rfl
  have ℓS : ℓ ∉ pairs.map Prod.snd := fun h =>
    disPℓ ℓ (List.mem_append_right _ h) ℓ (List.mem_singleton_self _) rfl
  have wℓ : macroWord (st.afterMove (st.1.mergeRegion R I pairs) []).1 ℓ = [(T.L.strand s,false)] := by
    rw [MacroState.afterMove_fst, Macro.macroWord_mergeRegion st.1 R I pairs ℓ ℓI ℓS]
    exact cw.1 ℓ (linkEnd_mem _ _)
  have c₂ := T.addCoupons_carriesOwners listOne tsrc (st := st.afterMove (st.1.mergeRegion R I pairs) [])
    (st' := st.afterMove (T.dropChain st.1 s r₀ links) []) [copyNode T.L [ℓ]] rfl rfl rfl rfl rfl
    (fun v hv => by
      rw [List.mem_singleton] at hv
      subst hv
      exact ⟨_, rfl⟩)
    (fun v hv q hq => by
      rw [List.mem_singleton] at hv
      subst hv
      simp only [copyNode, List.map_cons, List.map_nil, List.mem_singleton] at hq
      subst hq
      rfl)
    (fun v hv q hq a ha => by
      rw [List.mem_singleton] at hv
      subst hv
      simp only [copyNode, List.map_cons, List.map_nil, List.mem_singleton] at hq
      subst hq
      rw [wℓ, List.mem_singleton] at ha
      rw [ha]
      exact T.strand_not_old s)
    lr₁
  exact ⟨⟨c₁.1.trans c₂.1.1.on, c₂.1.2⟩, CarriesOwners.trans_on c₁.1 c₁.2 c₂.2⟩

/-- **The preparation of an endpoint of degree two carries the labels on states whose strips carry equal replays,
keeps the replay facts and carries the owner labels** (Lemmas 14.7, 14.9, 14.23 and 14.34): the contraction of
the chain on the one leg, then the strip on the empty word on the new COPY leg, whose two wires carry no labelled
letters. -/
theorem leafPrepare_carriesOwners (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (r₀ : ℕ) (La : List StripLink)
    (X : List MacroVertex) (base K e₀ : ℕ)
    (hn : st.1.2.2.Perm ((copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La) ++ X))
    (nd : (linkLegs r₀ La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup)
    (cw : ChainWords (macroWord st.1) T.oldLetters T.letterPath (T.L.strand s) r₀ La)
    (fresh : ∀ e ∈ st.1.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : st.1.1.word e₀ = []) (helen : e₀ < st.1.1.length) (rec : WiringWellFormed st.wiring)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (f₁ : L (sweepName base K 1) = [])
    (f₂ : L (sweepName base K 2) = []) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.leafPrepare st.1 s r₀ La base K e₀) []) ∧
      LabelReplay T (st.afterMove (T.leafPrepare st.1 s r₀ La base K e₀) []) L) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.leafPrepare st.1 s r₀ La base K e₀) []) := by
  obtain ⟨nD, keepD, namesD, progD⟩ := T.dropChain_spec st.1 s r₀ La X hn
  set mD := T.dropChain st.1 s r₀ La with hmD
  have wfD : mD.WellFormed := T.dropChain_wellFormed st.1 wf s r₀ La X hn nd
  set ℓ := linkEnd r₀ La with hℓ
  have split := linkLegs_dropLast_end r₀ La
  have ndL : (linkLegs r₀ La).Nodup := (List.nodup_append.mp nd).1
  have ℓI : ℓ ∉ (linkLegs r₀ La).dropLast := by
    intro h
    rw [split] at ndL
    exact (List.nodup_append.mp ndL).2.2 ℓ h ℓ (List.mem_singleton_self _) rfl
  have sndY : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ La.flatMap fun l => [l.1,l.2.1] := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact List.mem_flatMap.mpr ⟨l, hl, by simp⟩
  have ℓS : ℓ ∉ (chainPairs La).map Prod.snd := fun h =>
    (List.nodup_append.mp nd).2.2 ℓ (linkEnd_mem r₀ La) ℓ (sndY ℓ h) rfl
  have sub : (copyNode T.L [r₀] :: linkNodes (T.strip s) r₀ La).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have ℓIn : ℓ ∈ st.1.2.1.map Prod.fst :=
    st.1.portList_mem wf sub ((T.oneLegChain_portList s r₀ La).symm.subset (by simp [hℓ]))
  have kℓ := keepD ℓ ℓIn ℓI ℓS
  have wℓ : macroWord st.1 ℓ = [(T.L.strand s,false)] := cw.1 ℓ (linkEnd_mem r₀ La)
  have newK : ∀ j, sweepName base K j ∉ st.1.2.1.map Prod.fst := sweepName_not_mem st.1 base K fresh
  have newD : ∀ x ∈ [sweepName base K 0,sweepName base K 1,sweepName base K 2], x ∉ mD.2.1.map Prod.fst := by
    intro x hx h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact newK _ (namesD _ h)
  have ndN : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have hnD : mD.2.2.Perm (copyNode T.L (ℓ :: []) :: X.map (renameNode (mergeRename (chainPairs La)))) :=
    nD.trans List.perm_append_comm
  have emD : mD.1.word e₀ = [] := by rw [progD]; exact empty
  have lnD : e₀ < mD.1.length := by rw [progD]; exact helen
  have wℓD : macroWord mD ℓ = [(T.L.strand s,false)] := by rw [kℓ.2]; exact wℓ
  -- the contraction of the chain
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := T.dropChain_carriesOwners listOne tsrc st wf s r₀ La X hn nd cw lr
  -- the strip on the empty word
  have rec₁ : WiringWellFormed (st.afterMove mD []).wiring := by
    rw [MacroState.wiring_afterMove, List.append_nil]
    exact rec
  obtain ⟨c₂, lr₂⟩ := T.insertStrip_carries listOne tsrc (st.afterMove mD []) s ℓ (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ [] rec₁ wfD _ hnD wℓD newD ndN emD lnD
    (fun e he => absurd he List.not_mem_nil) lr₁ f₁ f₂
  have o₂ : CarriesOwners T listOne tsrc (st.afterMove mD [])
      ((st.afterMove mD []).afterMove (T.insertStrip mD s ℓ (sweepName base K 0) (sweepName base K 1)
        (sweepName base K 2) e₀ []) []) := fun _ ho =>
    T.insertStrip_owners listOne tsrc (st.afterMove mD []) s ℓ (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ [] rec₁ wfD _ hnD wℓD newD ndN emD lnD (fun e he => absurd he List.not_mem_nil)
      (lr₁.nil f₁) (lr₁.nil f₂) ho
  have e : (st.afterMove mD []).afterMove (T.insertStrip mD s ℓ (sweepName base K 0) (sweepName base K 1)
      (sweepName base K 2) e₀ []) [] = st.afterMove (T.leafPrepare st.1 s r₀ La base K e₀) [] := by
    rw [MacroState.afterMove_afterMove, List.append_nil]
    rfl
  exact ⟨⟨(c₁.trans c₂.on).of_eq e, lr₂.of_eq e⟩, (CarriesOwners.trans_on c₁ o₁ o₂).of_eq e⟩

end ReplayTable

end SymPlGH.Record.Direct
