module

public import SymPlGH.Even.Direct.White.WhitePetalMergeLabels
public import SymPlGH.Even.Direct.White.WhitePetalLoopLabels
public import SymPlGH.Even.Direct.White.WhitePetalClear

/-!
# The labels through the clear of a transparent interior

Lemmas 14.11, 14.23 and 14.34. The loop around a
transparent interior leaves (`ReplayTable.petalClear`): the COPY node of the hub with the two ends of the loop and the
loop strip go, the interior reads the outer ribbon `vo` of the loop strip in place of its loop ribbon `u`, and the COPY
node of the hub without the loop comes. On a state whose strips carry equal replays the loop strip gives `u` and `vo`
one replay, so this is a merge of `u` into `vo` with a new coupon of strand letters: it carries the labels on such
states and the owner labels, and keeps the replay facts (`ReplayTable.petalClear_labelStepOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The merge of `u` into `vo` is the renaming of the loop ribbon onto the outer ribbon. -/
theorem mergeRename_loop {u vo : ℕ} (uvo : u ≠ vo) : mergeRename [(vo,u)] = loopRename u vo := by
  have nd : ([(vo,u)].map Prod.fst ++ [(vo,u)].map Prod.snd).Nodup := by
    simp [Ne.symm uvo]
  funext e
  by_cases h : e = u
  · subst h
    rw [mergeRename_snd [(vo,e)] nd (vo,e) (List.mem_singleton_self _)]
    simp [loopRename]
  · rw [mergeRename_off_snd [(vo,u)] e (by simpa using h)]
    simp [loopRename, h]


/-- **The loop around a transparent interior leaves, carrying the labels on states whose strips carry equal replays,
and the owner labels, and keeping the replay facts** (Lemmas 14.11, 14.23 and 14.34): the interior `O` reads its
internal ribbons `IO`, each twice, and the loop ribbon `u` once, which carries the word of the outer ribbon `vo`; the
other legs of the hub carry no old letter. -/
theorem petalClear_labelStepOn (st : MacroState) (wf : st.1.WellFormed) (s : Bool) (ℓ₁ ℓ₂ la u vo : ℕ)
    (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (hn : st.1.2.2.Perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,u,vo,ℓ₂].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,u] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,ℓ₂]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u])))
    (wX : ∀ o ∈ ℓ₂ :: (X₁ ++ X₂), ∀ c ∈ macroWord st.1 o, c.1 ∉ T.oldLetters)
    (wu : macroWord st.1 u = Y) (wvo : macroWord st.1 vo = Y)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.petalClear st.1 s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) []) ∧
      LabelReplay T (st.afterMove (T.petalClear st.1 s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) []) L) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.petalClear st.1 s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) []) := by
  set st' := st.afterMove (T.petalClear st.1 s ℓ₁ ℓ₂ la u vo X₁ X₂ IO O) [] with hst'
  set R := [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)), stripNode (T.strip s) la vo u ℓ₁] with hR
  set N := [copyNode T.L (ℓ₂ :: (X₁ ++ X₂))] with hN
  set I := [ℓ₁,la] ++ ([u] ++ IO) with hI
  set fr := IO.map fun e => (e, st.1.address e) with hfr
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,-⟩ := distinct
  have hρ := mergeRename_loop j1
  have nd : ([(vo,u)].map Prod.fst ++ [(vo,u)].map Prod.snd).Nodup := by simp [Ne.symm j1]
  have sub : (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hn' : st.1.2.2.Perm (R ++ (O ++ Z)) := hn.trans (List.Perm.of_eq (by simp [hR,clearRegion]))
  have hZ : (eraseAll st.1.2.2 (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O)).Perm Z := by
    have := eraseAll_perm (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) hn
    rwa [eraseAll_append_left] at this
  have inO : ∀ v ∈ O, v ∈ st.1.2.2 := fun v hv => sub.subset (by simp [clearRegion,hv])
  have inZ : ∀ v ∈ Z, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  -- the ports of the interior: its internal ribbons and the loop ribbon
  have cntO := List.perm_iff_count.mp oPorts
  have portsO : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ∨ q.1 = u := by
    intro v hv q hq
    have hp : q.1 ∈ portList O := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hq⟩
    rcases List.mem_append.mp (oPorts.subset hp) with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.mp h)
  have ioNames : ∀ e ∈ IO, e ∈ st.1.2.1.map Prod.fst := by
    intro e he
    have hp : e ∈ portList O := oPorts.symm.subset (List.mem_append_left _ he)
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hp
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
    exact wf.ports v (inO v hv) q hq'
  -- the internal ribbons of the region are read twice inside it
  have uIO : u ∉ IO := fun h => ioApart u h (by simp)
  have ℓ₁IO : ℓ₁ ∉ IO := fun h => ioApart ℓ₁ h (by simp)
  have laIO : la ∉ IO := fun h => ioApart la h (by simp)
  have xℓ₁ : ℓ₁ ∉ X₁ ∧ ℓ₁ ∉ X₂ := ⟨fun h => (apart ℓ₁ (List.mem_append_left _ h)).1 (by simp),
    fun h => (apart ℓ₁ (List.mem_append_right _ h)).1 (by simp)⟩
  have xla : la ∉ X₁ ∧ la ∉ X₂ := ⟨fun h => (apart la (List.mem_append_left _ h)).1 (by simp),
    fun h => (apart la (List.mem_append_right _ h)).1 (by simp)⟩
  have xu : u ∉ X₁ ∧ u ∉ X₂ := ⟨fun h => (apart u (List.mem_append_left _ h)).1 (by simp),
    fun h => (apart u (List.mem_append_right _ h)).1 (by simp)⟩
  have cO : ∀ e, e ∉ IO → e ≠ u → (portList O).count e = 0 := fun e h₁ h₂ => by
    rw [cntO e, List.count_append, List.count_append, List.count_eq_zero_of_not_mem h₁,
      List.count_eq_zero_of_not_mem (fun h => h₂ (List.mem_singleton.mp h))]
  have cOu : (portList O).count u = 1 := by
    rw [cntO u]
    simp [List.count_append, List.count_eq_zero_of_not_mem uIO]
  have hpl : portList (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) =
      (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)) ++ ([la,vo,ℓ₁,u] ++ portList O) := by
    simp only [clearRegion,portList_append,portList_cons,ports_copyNode,stripNode,List.map_cons,List.map_nil]
    simp [portList,List.append_assoc]
  have count2 : ∀ e ∈ [ℓ₁,la,u], (portList (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O)).count e = 2 := by
    intro e he
    rw [hpl]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · have c₀ := cO e ℓ₁IO n2
      simp only [List.count_append,List.count_cons,c₀,List.count_eq_zero_of_not_mem xℓ₁.1,
        List.count_eq_zero_of_not_mem xℓ₁.2,List.count_nil]
      simp [n1,n2,n3,n4,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4]
    · have c₀ := cO e laIO k1
      simp only [List.count_append,List.count_cons,c₀,List.count_eq_zero_of_not_mem xla.1,
        List.count_eq_zero_of_not_mem xla.2,List.count_nil]
      simp [n1,k1,k2,k3,Ne.symm n1,Ne.symm k1,Ne.symm k2,Ne.symm k3]
    · simp only [List.count_append,List.count_cons,cOu,List.count_eq_zero_of_not_mem xu.1,
        List.count_eq_zero_of_not_mem xu.2,List.count_nil]
      simp [n2,k1,j1,j2,Ne.symm n2,Ne.symm k1,Ne.symm j1,Ne.symm j2]
  have offZ : ∀ v ∈ Z, ∀ q ∈ v.2, q.1 ∉ [ℓ₁,la,u] := by
    intro v hv q hq hqI
    exact eraseAll_away st.1 wf _ sub q.1 (count2 q.1 hqI) v (hZ.symm.subset hv) (List.mem_map_of_mem hq)
  -- the names and words of the new drawing
  have frNames : fr.map Prod.fst = IO := by simp [hfr, Function.comp_def]
  have ndFresh : (fr.map Prod.fst).Nodup := by rw [frNames]; exact ioNd
  have memI : ∀ e, e ∈ I ↔ e = ℓ₁ ∨ e = la ∨ e = u ∨ e ∈ IO := by
    intro e
    simp only [hI, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have notL : ∀ e, e ∉ [ℓ₁,la,u] → e ≠ ℓ₁ ∧ e ≠ la ∧ e ≠ u := fun e he =>
    ⟨fun h => he (by simp [h]), fun h => he (by simp [h]), fun h => he (by simp [h])⟩
  have inL : ∀ e, (e = ℓ₁ ∨ e = la ∨ e = u) → e ∈ [ℓ₁,la,u] := fun e h => by
    rcases h with h | h | h <;> simp [h]
  have words' : ∀ e, e ∉ [ℓ₁,la,u] → macroWord st'.1 e = macroWord st.1 e := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := notL e he
    show macroWord (st.1.replaceRegion (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) (T.clearOut ℓ₂ u vo X₁ X₂ O) I fr) e = _
    by_cases eIO : e ∈ IO
    · exact macroWord_replaceRegion_fresh st.1 _ _ I fr ndFresh e (st.1.address e) (List.mem_map.mpr ⟨e, eIO, rfl⟩)
        (fun _ => (memI e).mpr (Or.inr (Or.inr (Or.inr eIO))))
    · refine macroWord_replaceRegion st.1 _ _ I fr e (fun h => ?_) (by rw [frNames]; exact eIO)
      rcases (memI e).mp h with h | h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact eIO h
  have names' : ∀ e ∈ st'.1.2.1.map Prod.fst, e ∈ st.1.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u] := by
    intro e he
    have he' : e ∈ (st.1.replaceRegion (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) (T.clearOut ℓ₂ u vo X₁ X₂ O) I
      fr).2.1.map Prod.fst := he
    rw [mem_names_replaceRegion, frNames] at he'
    rcases he' with ⟨hN', hI'⟩ | eIO
    · refine ⟨hN', fun h => hI' ((memI e).mpr ?_)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · refine ⟨ioNames e eIO, fun h => ioApart e eIO ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  -- the nodes of the new drawing
  have nodes'' : st'.1.2.2 = eraseAll st.1.2.2 (T.clearRegion s ℓ₁ ℓ₂ la u vo X₁ X₂ O) ++
      T.clearOut ℓ₂ u vo X₁ X₂ O := rfl
  have fixZ : ∀ v ∈ Z, renameNode (mergeRename [(vo,u)]) v = v := fun v hv => renameNode_eq_self _ v fun q hq => by
    rw [hρ]
    have hqu : q.1 ≠ u := fun h => offZ v hv q hq (by simp [h])
    simp [loopRename, hqu]
  have nodes' : ∀ v' ∈ st'.1.2.2, (∃ v ∈ O ++ Z, v' = renameNode (mergeRename [(vo,u)]) v) ∨ v' ∈ N := by
    intro v' hv'
    rw [nodes''] at hv'
    rcases List.mem_append.mp hv' with h | h
    · have hvZ := hZ.subset h
      exact Or.inl ⟨v', List.mem_append_right _ hvZ, (fixZ v' hvZ).symm⟩
    · simp only [clearOut, List.mem_append, List.mem_map, List.mem_singleton] at h
      rcases h with ⟨v, hv, rfl⟩ | rfl
      · exact Or.inl ⟨v, List.mem_append_left _ hv, by rw [hρ]⟩
      · exact Or.inr (List.mem_singleton_self _)
  have inS' : ∀ v ∈ O ++ Z, renameNode (mergeRename [(vo,u)]) v ∈ st'.1.2.2 := by
    intro v hv
    rw [nodes'']
    rcases List.mem_append.mp hv with h | h
    · rw [hρ]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))
    · rw [fixZ v h]
      exact List.mem_append_left _ (hZ.symm.subset h)
  have wordX : ∀ v ∈ O ++ Z, ∀ q ∈ v.2, macroWord st'.1 (mergeRename [(vo,u)] q.1) = macroWord st.1 q.1 := by
    intro v hv q hq
    rw [hρ]
    by_cases hqu : q.1 = u
    · rw [hqu]
      have e₁ : loopRename u vo u = vo := by simp [loopRename]
      rw [e₁, words' vo (by simp [Ne.symm n3, Ne.symm k2, Ne.symm j1]), wvo, wu]
    · have e₁ : loopRename u vo q.1 = q.1 := by simp [loopRename, hqu]
      rw [e₁]
      refine words' q.1 fun h => ?_
      rcases List.mem_append.mp hv with hO | hZ'
      · rcases portsO v hO q hq with hio | hu
        · refine ioApart q.1 hio ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact hqu hu
      · exact offZ v hZ' q hq h
  -- the region: a COPY node and the loop strip passing the merged pair
  have kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ [(vo,u)] := by
    intro v hv
    simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h =>
        absurd h (T.copyNode_ne_strip _ _ _ _ _ _)⟩
      have h1 := congrArg Prod.fst h
      simp only [copyNode, hostPassNode, Sum.inl.injEq] at h1
      exact T.hostPassApart.2.1 h1.symm
    · refine ⟨fun recipe h => (by cases h), fun g h => ?_, fun sh legIn yIn yOut legOut h => ?_⟩
      · have h1 := congrArg Prod.fst h
        simp only [stripNode, hostPassNode, Sum.inl.injEq] at h1
        exact (T.hostPassApart.2.2.2.2.2 s).1 h1.symm
      · obtain ⟨-, hports⟩ := Prod.mk.inj h
        simp only [List.cons.injEq, Prod.mk.injEq] at hports
        obtain ⟨-, ⟨h₁, -⟩, -, ⟨h₂, -⟩, -⟩ := hports
        rw [← h₁, ← h₂]
        exact List.mem_singleton_self _
  have stripIn : stripNode (T.strip s) la vo u ℓ₁ ∈ st.1.2.2 := sub.subset (by simp [clearRegion])
  have ok : StripLabels T st → ∀ p ∈ [(vo,u)], MergedPairLabels T st (O ++ Z) p := by
    intro I3 p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨wu.trans wvo.symm, Or.inl (I3 _ stripIn s la vo u ℓ₁ rfl).symm⟩
  -- the new COPY node of the hub carries strand letters
  have newKinds : ∀ v ∈ N, (∀ recipe, v.1 ≠ .inr recipe) ∧ ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v ≠ stripNode (T.strip sh) legIn yIn yOut legOut := by
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact ⟨fun recipe h => (by cases h), fun sh legIn yIn yOut legOut => T.copyNode_ne_strip _ _ _ _ _ _⟩
  have wN : ∀ o ∈ ℓ₂ :: (X₁ ++ X₂), ∀ c ∈ macroWord st'.1 o, c.1 ∉ T.oldLetters := fun o ho => by
    refine (words' o fun h => ?_) ▸ wX o ho
    rcases List.mem_cons.mp ho with rfl | hoX
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact n4 h.symm
      · exact k3 h.symm
      · exact j2 h.symm
    · exact (apart o hoX).1 h
  have newStarts : ∀ v ∈ N, ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x →
      x ∈ oldStarts T listOne tsrc st ∧ x.1 ∉ [(vo,u)].map Prod.snd := by
    intro v hv x hx old
    exfalso
    rw [List.mem_singleton.mp hv] at hx
    obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hx
    simp only [copyNode, List.mem_map] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    have hx1 : x.1 = o := (mem_portPlaces hxq).1
    obtain ⟨c, hc, hold⟩ := old
    rw [hx1] at hc
    exact wN o ho c (List.mem_of_getElem? hc) hold
  -- the items of the merge
  have inS : ∀ v ∈ O ++ Z, v ∈ st.1.2.2 := fun v hv => (List.mem_append.mp hv).elim (inO v) (inZ v)
  have hstr : st'.strands = st.strands := rfl
  have hwir : st'.wiring = st.wiring := by rw [hst', MacroState.wiring_afterMove, List.append_nil]
  have prog : st'.1.1 = st.1.1 := rfl
  have namesM : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ e ∉ [(vo,u)].map Prod.snd ∧
      macroWord st'.1 e = macroWord st.1 e) ∨ (∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters) := fun e he => by
    obtain ⟨h₁, h₂⟩ := names' e he
    refine Or.inl ⟨h₁, fun h => h₂ ?_, words' e h₂⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
    simp [h]
  have namesR : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ macroWord st'.1 e = macroWord st.1 e) ∨
      (macroWord st'.1 e ≠ [] ∧ ∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters) := fun e he => by
    obtain ⟨h₁, h₂⟩ := names' e he
    exact Or.inl ⟨h₁, words' e h₂⟩
  have lr' := LabelReplay.merge_like lr inS nodes' namesR wordX hstr hwir newKinds
  refine ⟨⟨fun I3 => (CarriesLabels.of_moves (T.mergeLike_labels listOne tsrc st st' R (O ++ Z) N [(vo,u)] hn' nodes'
    inS' namesM wordX prog hstr hwir kinds nd (ok I3) newKinds newStarts)).on I3, lr'⟩, fun I3 hs =>
    T.mergeLike_owners listOne tsrc st st' (O ++ Z) N [(vo,u)] inS nodes' prog hstr hwir nd (ok I3)
      (fun v hv => (newKinds v hv).1) hs⟩

end ReplayTable

end SymPlGH.Record.Direct
