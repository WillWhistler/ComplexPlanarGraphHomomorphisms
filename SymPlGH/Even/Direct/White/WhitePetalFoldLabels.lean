module

public import SymPlGH.Even.Direct.White.WhitePetalClearLabels
public import SymPlGH.Even.Direct.White.WhitePetalFoldStep

/-!
# The labels through the fold of a gathered vacuum

Lemmas 14.11 and 14.34. The fold of a
petal (`ReplayTable.petalFold`) removes the COPY node of the hub with the two ends of the loop, the vacuum on the born
wire, the corner of the leg of the hub and the loop strip; the owner of the gathered interior reads the outer ribbon
`vo` of the loop strip in place of its loop ribbon `u`; the COPY node of the hub without the loop, the decoder of the
vacuum on the born wire with a new leg, and two corners with a new host ribbon come. The decoder starts strands where
the vacuum started them, and the other new nodes read letters that are not old. On a state whose strips carry equal
replays this is a merge of `u` into `vo` with new coupons: it carries the labels on such states and the owner labels,
and keeps the replay facts (`ReplayTable.foldOut_labelStepOn`).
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

/-- The starts of a coupon node are leaving places of its ports. -/
theorem nodeStartsAt_inl_sub {p : MacroState} {l : ℕ} {ports : List (ℕ × Bool)} {x : ℕ × ℕ}
    (hx : x ∈ nodeStartsAt T listOne tsrc p (.inl l, ports)) :
    ∃ q ∈ ports, x ∈ ((portPlaces p q).zip (portLabels p q)).filterMap fun z =>
      if z.2.2.2 then some z.1 else none := by
  simp only [nodeStartsAt] at hx
  split_ifs at hx
  · exact absurd hx List.not_mem_nil
  · exact List.mem_flatMap.mp hx

/-- **The fold of a gathered vacuum carries the labels on states whose strips carry equal replays, and the owner
labels, and keeps the replay facts** (Lemmas 14.11 and 14.34): at a new state written by the nodes `foldOut`
besides the rest, with the names of the drawing outside the ends of the loop and its loop ribbon and two new names of
letters that are not old, the other ribbons keeping their words, the record and the word program kept; the owner `O`
reads its internal ribbons `IO`, each twice, the loop ribbon `u` and the born wire `r`, the vacuum on `r` is a vacuum of
the bank `s`, and `u` carries the word of the outer ribbon `vo`. -/
theorem foldOut_labelStepOn (st st' : MacroState) (wf : st.1.WellFormed) (s : Bool) (X : T.FoldedExtraction)
    (ω ℓ₁ ℓ₂ la u vo r a b ℓd h : ℕ) (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (hn : st.1.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O ++ Z))
    (nodes : st'.1.2.2.Perm (Z ++ T.foldOut s X ω ℓ₂ u vo r ℓd h a b X₁ X₂ O))
    (names' : ∀ e, e ∈ st'.1.2.1.map Prod.fst ↔ (e ∈ st.1.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u]) ∨ e = ℓd ∨ e = h)
    (words' : ∀ e, e ∉ [ℓ₁,la,u,ℓd,h] → macroWord st'.1 e = macroWord st.1 e)
    (wℓd : macroWord st'.1 ℓd = [(T.L.strand s,false)]) (wh : macroWord st'.1 h = [(T.L.host,false)])
    (prog : st'.1.1 = st.1.1) (hstr : st'.strands = st.strands) (hwir : st'.wiring = st.wiring)
    (distinct : [ℓ₁,la,u,vo,ℓ₂,r].Nodup) (freshN : ℓd ∉ st.1.2.1.map Prod.fst ∧ h ∉ st.1.2.1.map Prod.fst)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,u])
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,u,vo,r])
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (hω : ω ∈ T.vacua s)
    (wX : ∀ o ∈ ℓ₂ :: (X₁ ++ X₂), ∀ c ∈ macroWord st.1 o, c.1 ∉ T.oldLetters)
    (wa : macroWord st.1 a = [(T.L.host,false)]) (wb : macroWord st.1 b = [(T.L.host,false)])
    (ℓ₂abN : ℓ₂ ∉ [ℓ₁,la,u,ℓd,h] ∧ a ∉ [ℓ₁,la,u,ℓd,h] ∧ b ∉ [ℓ₁,la,u,ℓd,h])
    (wu : macroWord st.1 u = Y) (wvo : macroWord st.1 vo = Y)
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) :
    (CarriesLabelsOn T listOne tsrc st st' ∧ LabelReplay T st' L) ∧ CarriesOwners T listOne tsrc st st' := by
  set R := [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)), vacuumNode ω r, cornerNode (T.L.corner s) ℓ₂ a b,
    stripNode (T.strip s) la vo u ℓ₁] with hR
  set N := [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)), decoderNode (X.vacDecoder ω) r ℓd, cornerNode (T.L.corner s) ℓd a h,
    cornerNode (T.L.corner s) ℓ₂ h b] with hN
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4,n5⟩,⟨k1,k2,k3,k4⟩,⟨j1,j2,j3⟩,⟨i1,i2⟩,-⟩ := distinct
  -- `n1 : ℓ₁ ≠ la`, `n2 : ℓ₁ ≠ u`, `n3 : ℓ₁ ≠ vo`, `n4 : ℓ₁ ≠ ℓ₂`, `n5 : ℓ₁ ≠ r`, `k1 : la ≠ u`, `k2 : la ≠ vo`,
  -- `k3 : la ≠ ℓ₂`, `k4 : la ≠ r`, `j1 : u ≠ vo`, `j2 : u ≠ ℓ₂`, `j3 : u ≠ r`, `i1 : vo ≠ ℓ₂`, `i2 : vo ≠ r`
  have hρ := mergeRename_loop j1
  have nd : ([(vo,u)].map Prod.fst ++ [(vo,u)].map Prod.snd).Nodup := by simp [Ne.symm j1]
  have sub : (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O).Subperm st.1.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hn' : st.1.2.2.Perm (R ++ (O ++ Z)) := hn.trans (List.Perm.of_eq (by simp [hR,foldRegion]))
  have hZ : (eraseAll st.1.2.2 (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O)).Perm Z := by
    have := eraseAll_perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O) hn
    rwa [eraseAll_append_left] at this
  have inO : ∀ v ∈ O, v ∈ st.1.2.2 := fun v hv => sub.subset (by simp [foldRegion,hv])
  have inZ : ∀ v ∈ Z, v ∈ st.1.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  -- the ports of the owner: its internal ribbons, the loop ribbon and the born wire
  have cntO := List.perm_iff_count.mp oPorts
  have portsO : ∀ v ∈ O, ∀ q ∈ v.2, q.1 ∈ IO ∨ q.1 = u ∨ q.1 = r := by
    intro v hv q hq
    have hp : q.1 ∈ portList O := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hq⟩
    rcases List.mem_append.mp (oPorts.subset hp) with h' | h'
    · exact Or.inl h'
    · rcases List.mem_append.mp h' with h' | h'
      · exact Or.inl h'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
  -- the internal ribbons of the region are read twice inside it
  have uIO : u ∉ IO := fun h' => ioApart u h' (by simp)
  have ℓ₁IO : ℓ₁ ∉ IO := fun h' => ioApart ℓ₁ h' (by simp)
  have laIO : la ∉ IO := fun h' => ioApart la h' (by simp)
  have xℓ₁ : ℓ₁ ∉ X₁ ∧ ℓ₁ ∉ X₂ := ⟨fun h' => apart ℓ₁ (List.mem_append_left _ h') (by simp),
    fun h' => apart ℓ₁ (List.mem_append_right _ h') (by simp)⟩
  have xla : la ∉ X₁ ∧ la ∉ X₂ := ⟨fun h' => apart la (List.mem_append_left _ h') (by simp),
    fun h' => apart la (List.mem_append_right _ h') (by simp)⟩
  have xu : u ∉ X₁ ∧ u ∉ X₂ := ⟨fun h' => apart u (List.mem_append_left _ h') (by simp),
    fun h' => apart u (List.mem_append_right _ h') (by simp)⟩
  have cO : ∀ e, e ∉ IO → e ≠ u → e ≠ r → (portList O).count e = 0 := fun e h₁ h₂ h₃ => by
    rw [cntO e, List.count_append, List.count_append, List.count_eq_zero_of_not_mem h₁,
      List.count_eq_zero_of_not_mem (by simp [h₂, h₃])]
  have cOu : (portList O).count u = 1 := by
    rw [cntO u]
    simp [List.count_append, List.count_eq_zero_of_not_mem uIO, List.count_cons, j3]
  have hpl : portList (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O) =
      (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)) ++ [r] ++ [ℓ₂,a,b] ++ [la,vo,ℓ₁,u] ++ portList O :=
    T.portList_foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O
  have count2 : ∀ e ∈ [ℓ₁,la,u], (portList (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O)).count e = 2 := by
    intro e he
    rw [hpl]
    have aN := ℓ₂abN.2.1
    have bN := ℓ₂abN.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at aN bN
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · have c₀ := cO e ℓ₁IO n2 n5
      simp only [List.count_append,List.count_cons,c₀,List.count_eq_zero_of_not_mem xℓ₁.1,
        List.count_eq_zero_of_not_mem xℓ₁.2,List.count_nil]
      simp [n1,n2,n3,n4,n5,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,aN.1,bN.1,Ne.symm aN.1,
        Ne.symm bN.1]
    · have c₀ := cO e laIO k1 k4
      simp only [List.count_append,List.count_cons,c₀,List.count_eq_zero_of_not_mem xla.1,
        List.count_eq_zero_of_not_mem xla.2,List.count_nil]
      simp [n1,k1,k2,k3,k4,Ne.symm n1,Ne.symm k1,Ne.symm k2,Ne.symm k3,Ne.symm k4,aN.2.1,bN.2.1,Ne.symm aN.2.1,
        Ne.symm bN.2.1]
    · simp only [List.count_append,List.count_cons,cOu,List.count_eq_zero_of_not_mem xu.1,
        List.count_eq_zero_of_not_mem xu.2,List.count_nil]
      simp [n2,k1,j1,j2,j3,Ne.symm n2,Ne.symm k1,Ne.symm j1,Ne.symm j2,Ne.symm j3,aN.2.2.1,bN.2.2.1,
        Ne.symm aN.2.2.1,Ne.symm bN.2.2.1]
  have offZ : ∀ v ∈ Z, ∀ q ∈ v.2, q.1 ∉ [ℓ₁,la,u] := by
    intro v hv q hq hqI
    exact eraseAll_away st.1 wf _ sub q.1 (count2 q.1 hqI) v (hZ.symm.subset hv) (List.mem_map_of_mem hq)
  have notF : ∀ v ∈ O ++ Z, ∀ q ∈ v.2, q.1 ≠ ℓd ∧ q.1 ≠ h := fun v hv q hq => by
    have hq' : q.1 ∈ st.1.2.1.map Prod.fst :=
      wf.ports v ((List.mem_append.mp hv).elim (inO v) (inZ v)) q hq
    exact ⟨fun e => freshN.1 (e ▸ hq'), fun e => freshN.2 (e ▸ hq')⟩
  -- the nodes of the new drawing
  have fixZ : ∀ v ∈ Z, renameNode (mergeRename [(vo,u)]) v = v := fun v hv => renameNode_eq_self _ v fun q hq => by
    rw [hρ]
    have hqu : q.1 ≠ u := fun h' => offZ v hv q hq (by simp [h'])
    simp [loopRename, hqu]
  have nodes' : ∀ v' ∈ st'.1.2.2, (∃ v ∈ O ++ Z, v' = renameNode (mergeRename [(vo,u)]) v) ∨ v' ∈ N := by
    intro v' hv'
    rcases List.mem_append.mp (nodes.subset hv') with h' | h'
    · exact Or.inl ⟨v', List.mem_append_right _ h', (fixZ v' h').symm⟩
    · simp only [foldOut, List.mem_append, List.mem_map] at h'
      rcases h' with ⟨v, hv, rfl⟩ | h'
      · exact Or.inl ⟨v, List.mem_append_left _ hv, by rw [hρ]⟩
      · exact Or.inr h'
  have inS' : ∀ v ∈ O ++ Z, renameNode (mergeRename [(vo,u)]) v ∈ st'.1.2.2 := by
    intro v hv
    refine nodes.symm.subset ?_
    rcases List.mem_append.mp hv with h' | h'
    · rw [hρ]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h'))
    · rw [fixZ v h']
      exact List.mem_append_left _ h'
  have stripIn : stripNode (T.strip s) la vo u ℓ₁ ∈ st.1.2.2 := sub.subset (by simp [foldRegion])
  have vacIn : vacuumNode ω r ∈ st.1.2.2 := sub.subset (by simp [foldRegion])
  have voS : vo ∈ st.1.2.1.map Prod.fst := wf.ports _ stripIn (vo, false) (by simp [stripNode])
  have rS : r ∈ st.1.2.1.map Prod.fst := wf.ports _ vacIn (r, false) (by simp [vacuumNode])
  have voN : vo ∉ [ℓ₁,la,u,ℓd,h] := by
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact n3 hm.symm
    · exact k2 hm.symm
    · exact j1 hm.symm
    · exact freshN.1 (hm ▸ voS)
    · exact freshN.2 (hm ▸ voS)
  have rN : r ∉ [ℓ₁,la,u,ℓd,h] := by
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm
    · exact n5 hm.symm
    · exact k4 hm.symm
    · exact j3 hm.symm
    · exact freshN.1 (hm ▸ rS)
    · exact freshN.2 (hm ▸ rS)
  have wordX : ∀ v ∈ O ++ Z, ∀ q ∈ v.2, macroWord st'.1 (mergeRename [(vo,u)] q.1) = macroWord st.1 q.1 := by
    intro v hv q hq
    rw [hρ]
    obtain ⟨fℓ, fh⟩ := notF v hv q hq
    by_cases hqu : q.1 = u
    · rw [hqu]
      have e₁ : loopRename u vo u = vo := by simp [loopRename]
      rw [e₁, words' vo voN, wvo, wu]
    · have e₁ : loopRename u vo q.1 = q.1 := by simp [loopRename, hqu]
      rw [e₁]
      refine words' q.1 fun hm => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases List.mem_append.mp hv with hO | hZ'
      · rcases portsO v hO q hq with hio | hu | hr
        · rcases hm with hm | hm | hm | hm | hm
          · exact ioApart q.1 hio (by simp [hm])
          · exact ioApart q.1 hio (by simp [hm])
          · exact ioApart q.1 hio (by simp [hm])
          · exact fℓ hm
          · exact fh hm
        · exact hqu hu
        · rcases hm with hm | hm | hm | hm | hm
          · exact n5 (hm.symm.trans hr)
          · exact k4 (hm.symm.trans hr)
          · exact j3 (hm.symm.trans hr)
          · exact fℓ hm
          · exact fh hm
      · rcases hm with hm | hm | hm | hm | hm
        · exact offZ v hZ' q hq (by simp [hm])
        · exact offZ v hZ' q hq (by simp [hm])
        · exact offZ v hZ' q hq (by simp [hm])
        · exact fℓ hm
        · exact fh hm
  -- the region: the COPY node, the vacuum, the corner and the loop strip passing the merged pair
  have kinds : ∀ v ∈ R, (∀ recipe, v.1 ≠ .inr recipe) ∧ (∀ g, v ≠ hostPassNode T.hostPass g) ∧
      ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ), v = stripNode (T.strip sh) legIn yIn yOut legOut →
        (yIn, yOut) ∈ [(vo,u)] := by
    intro v hv
    simp only [hR, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · refine ⟨fun recipe h' => (by cases h'), fun g h' => ?_, fun sh legIn yIn yOut legOut h' =>
        absurd h' (T.copyNode_ne_strip _ _ _ _ _ _)⟩
      have h1 := congrArg Prod.fst h'
      simp only [copyNode, hostPassNode, Sum.inl.injEq] at h1
      exact T.hostPassApart.2.1 h1.symm
    · refine ⟨fun recipe h' => (by cases h'), fun g h' => ?_, fun sh legIn yIn yOut legOut h' => ?_⟩
      · have := congrArg (fun v : MacroVertex => v.2.length) h'
        simp [vacuumNode, hostPassNode] at this
      · have := congrArg (fun v : MacroVertex => v.2.length) h'
        simp [vacuumNode, stripNode] at this
    · refine ⟨fun recipe h' => (by cases h'), fun g h' => ?_, fun sh legIn yIn yOut legOut h' =>
        absurd h' (cornerNode_ne_strip _ _ _ _ _ _ _ _ _)⟩
      have := congrArg (fun v : MacroVertex => v.2.length) h'
      simp [cornerNode, hostPassNode] at this
    · refine ⟨fun recipe h' => (by cases h'), fun g h' => ?_, fun sh legIn yIn yOut legOut h' => ?_⟩
      · have h1 := congrArg Prod.fst h'
        simp only [stripNode, hostPassNode, Sum.inl.injEq] at h1
        exact (T.hostPassApart.2.2.2.2.2 s).1 h1.symm
      · obtain ⟨-, hports⟩ := Prod.mk.inj h'
        simp only [List.cons.injEq, Prod.mk.injEq] at hports
        obtain ⟨-, ⟨h₁, -⟩, -, ⟨h₂, -⟩, -⟩ := hports
        rw [← h₁, ← h₂]
        exact List.mem_singleton_self _
  have ok : StripLabels T st → ∀ p ∈ [(vo,u)], MergedPairLabels T st (O ++ Z) p := by
    intro I3 p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨wu.trans wvo.symm, Or.inl (I3 _ stripIn s la vo u ℓ₁ rfl).symm⟩
  -- the new coupons
  have newKinds : ∀ v ∈ N, (∀ recipe, v.1 ≠ .inr recipe) ∧ ∀ (sh : Bool) (legIn yIn yOut legOut : ℕ),
      v ≠ stripNode (T.strip sh) legIn yIn yOut legOut := by
    intro v hv
    simp only [hN, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨fun recipe h' => (by cases h'), fun sh legIn yIn yOut legOut => T.copyNode_ne_strip _ _ _ _ _ _⟩
    · refine ⟨fun recipe h' => (by cases h'), fun sh legIn yIn yOut legOut h' => ?_⟩
      have := congrArg (fun v : MacroVertex => v.2.length) h'
      simp [decoderNode, stripNode] at this
    · exact ⟨fun recipe h' => (by cases h'), fun sh legIn yIn yOut legOut => cornerNode_ne_strip _ _ _ _ _ _ _ _ _⟩
    · exact ⟨fun recipe h' => (by cases h'), fun sh legIn yIn yOut legOut => cornerNode_ne_strip _ _ _ _ _ _ _ _ _⟩
  have copyIn : copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)) ∈ st.1.2.2 := sub.subset (by simp [foldRegion])
  have xN : ∀ o ∈ X₁ ++ X₂, o ≠ ℓd ∧ o ≠ h := fun o ho => by
    have hoS : o ∈ st.1.2.1.map Prod.fst := wf.ports _ copyIn (o, false) (by
      simp only [copyNode, List.mem_map, Prod.mk.injEq, and_true]
      rcases List.mem_append.mp ho with ho | ho
      · exact ⟨o, by simp [ho], rfl⟩
      · exact ⟨o, by simp [ho], rfl⟩)
    exact ⟨fun e => freshN.1 (e ▸ hoS), fun e => freshN.2 (e ▸ hoS)⟩
  have wNe : ∀ o ∈ ℓ₂ :: (X₁ ++ X₂), ∀ c ∈ macroWord st'.1 o, c.1 ∉ T.oldLetters := fun o ho => by
    refine (words' o fun hm => ?_) ▸ wX o ho
    rcases List.mem_cons.mp ho with rfl | hoX
    · exact ℓ₂abN.1 hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm | hm | hm
      · exact apart o hoX (by simp [hm])
      · exact apart o hoX (by simp [hm])
      · exact apart o hoX (by simp [hm])
      · exact (xN o hoX).1 hm
      · exact (xN o hoX).2 hm
  have waN : macroWord st'.1 a = [(T.L.host,false)] := (words' a ℓ₂abN.2.1).trans wa
  have wbN : macroWord st'.1 b = [(T.L.host,false)] := (words' b ℓ₂abN.2.2).trans wb
  have notOldAt : ∀ x : ℕ × ℕ, ∀ (W : Word), macroWord st'.1 x.1 = W → (∀ c ∈ W, c.1 ∉ T.oldLetters) →
      ¬OldPlace T st' x := fun x W hW hn' ⟨c, hc, hold⟩ => by
    rw [hW] at hc
    exact hn' c (List.mem_of_getElem? hc) hold
  have leavingPort : ∀ (p : MacroState) (q : ℕ × Bool) (x : ℕ × ℕ),
      x ∈ ((portPlaces p q).zip (portLabels p q)).filterMap (fun z => if z.2.2.2 then some z.1 else none) →
      x ∈ portPlaces p q := fun p q x hx => by
    obtain ⟨z, hz, hzx⟩ := List.mem_filterMap.mp hx
    have hxz : x = z.1 := by
      split_ifs at hzx
      exact (Option.some.inj hzx).symm
    rw [hxz]
    exact (List.of_mem_zip hz).1
  have hωold := T.vacuaOld s ω hω
  have hωne : ¬(ω = T.hostPass ∨ ω = T.strip false ∨ ω = T.strip true) := by
    rintro (e | e | e) <;> rw [e] at hωold
    · exact T.hostPassApart.1 hωold
    · exact T.strip_not_old false hωold
    · exact T.strip_not_old true hωold
  have newStarts : ∀ v ∈ N, ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x →
      x ∈ oldStarts T listOne tsrc st ∧ x.1 ∉ [(vo,u)].map Prod.snd := by
    classical
    intro v hv x hx old
    simp only [hN, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exfalso
      obtain ⟨q, hq, hxq⟩ := nodeStartsAt_inl_sub T listOne tsrc hx
      simp only [copyNode, List.mem_map] at hq
      obtain ⟨o, ho, rfl⟩ := hq
      have hx1 : x.1 = o := (mem_portPlaces (leavingPort _ _ _ hxq)).1
      exact notOldAt x _ (by rw [hx1]) (wNe o ho) old
    · obtain ⟨q, hq, hxq⟩ := nodeStartsAt_inl_sub T listOne tsrc hx
      simp only [decoderNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have hrw : macroWord st'.1 r = macroWord st.1 r := words' r rN
        have hpp : portPlaces st' (r, false) = portPlaces st (r, false) := portPlaces_congr hrw
        have hpl : portLabels st' (r, false) = portLabels st (r, false) := portLabels_congr hstr hwir _
        rw [hpp, hpl] at hxq
        have hvs : x ∈ nodeStartsAt T listOne tsrc st (vacuumNode ω r) := by
          simp only [nodeStartsAt, vacuumNode]
          rw [ite_eq_right hωne]
          exact List.mem_flatMap.mpr ⟨(r,false), List.mem_singleton_self _, hxq⟩
        have hx1 : x.1 = r := (mem_portPlaces (leavingPort _ _ _ hxq)).1
        refine ⟨List.mem_filter.mpr ⟨by
          rw [nodeStartPlaces_eq]
          exact List.mem_flatMap.mpr ⟨_, vacIn, hvs⟩, decide_eq_true ?_⟩, ?_⟩
        · obtain ⟨c, hc, hold⟩ := old
          refine ⟨c, ?_, hold⟩
          rw [hx1] at hc ⊢
          rw [← hrw]
          exact hc
        · simp only [List.map_cons, List.map_nil, List.mem_singleton]
          rw [hx1]
          exact Ne.symm j3
      · exfalso
        have hx1 : x.1 = ℓd := (mem_portPlaces (leavingPort _ _ _ hxq)).1
        exact notOldAt x _ (by rw [hx1]; exact wℓd) (T.not_old_strand s) old
    · exfalso
      obtain ⟨q, hq, hxq⟩ := nodeStartsAt_inl_sub T listOne tsrc hx
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hx1 := (mem_portPlaces (leavingPort _ _ _ hxq)).1
      rcases hq with rfl | rfl | rfl
      · exact notOldAt x _ (by rw [hx1]; exact wℓd) (T.not_old_strand s) old
      · exact notOldAt x _ (by rw [hx1]; exact waN) T.not_old_host old
      · exact notOldAt x _ (by rw [hx1]; exact wh) T.not_old_host old
    · exfalso
      obtain ⟨q, hq, hxq⟩ := nodeStartsAt_inl_sub T listOne tsrc hx
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hx1 := (mem_portPlaces (leavingPort _ _ _ hxq)).1
      rcases hq with rfl | rfl | rfl
      · exact notOldAt x _ (by rw [hx1]) (wNe ℓ₂ List.mem_cons_self) old
      · exact notOldAt x _ (by rw [hx1]; exact wh) T.not_old_host old
      · exact notOldAt x _ (by rw [hx1]; exact wbN) T.not_old_host old
  -- the items of the merge
  have inS : ∀ v ∈ O ++ Z, v ∈ st.1.2.2 := fun v hv => (List.mem_append.mp hv).elim (inO v) (inZ v)
  have namesM : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ e ∉ [(vo,u)].map Prod.snd ∧
      macroWord st'.1 e = macroWord st.1 e) ∨ (∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters) := fun e he => by
    rcases (names' e).mp he with ⟨h₁, h₂⟩ | rfl | rfl
    · have hN' : e ∉ [ℓ₁,la,u,ℓd,h] := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h₂
        rcases hm with hm | hm | hm | hm | hm
        · exact h₂ (Or.inl hm)
        · exact h₂ (Or.inr (Or.inl hm))
        · exact h₂ (Or.inr (Or.inr hm))
        · exact freshN.1 (hm ▸ h₁)
        · exact freshN.2 (hm ▸ h₁)
      refine Or.inl ⟨h₁, fun hm => h₂ ?_, words' e hN'⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      simp [hm]
    · exact Or.inr (by rw [wℓd]; exact T.not_old_strand s)
    · exact Or.inr (by rw [wh]; exact T.not_old_host)
  have namesR : ∀ e ∈ st'.1.2.1.map Prod.fst, (e ∈ st.1.2.1.map Prod.fst ∧ macroWord st'.1 e = macroWord st.1 e) ∨
      (macroWord st'.1 e ≠ [] ∧ ∀ c ∈ macroWord st'.1 e, c.1 ∉ T.oldLetters) := fun e he => by
    rcases (names' e).mp he with ⟨h₁, h₂⟩ | rfl | rfl
    · have hN' : e ∉ [ℓ₁,la,u,ℓd,h] := by
        intro hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm h₂
        rcases hm with hm | hm | hm | hm | hm
        · exact h₂ (Or.inl hm)
        · exact h₂ (Or.inr (Or.inl hm))
        · exact h₂ (Or.inr (Or.inr hm))
        · exact freshN.1 (hm ▸ h₁)
        · exact freshN.2 (hm ▸ h₁)
      exact Or.inl ⟨h₁, words' e hN'⟩
    · exact Or.inr ⟨by rw [wℓd]; simp, by rw [wℓd]; exact T.not_old_strand s⟩
    · exact Or.inr ⟨by rw [wh]; simp, by rw [wh]; exact T.not_old_host⟩
  have lr' := LabelReplay.merge_like lr inS nodes' namesR wordX hstr hwir newKinds
  refine ⟨⟨fun I3 => (CarriesLabels.of_moves (T.mergeLike_labels listOne tsrc st st' R (O ++ Z) N [(vo,u)] hn' nodes'
    inS' namesM wordX prog hstr hwir kinds nd (ok I3) newKinds newStarts)).on I3, lr'⟩, fun I3 hs =>
    T.mergeLike_owners listOne tsrc st st' (O ++ Z) N [(vo,u)] inS nodes' prog hstr hwir nd (ok I3)
      (fun v hv => (newKinds v hv).1) hs⟩

end ReplayTable

end SymPlGH.Record.Direct
