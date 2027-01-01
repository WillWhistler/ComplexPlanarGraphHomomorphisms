module

public import SymPlGH.Even.Direct.Leaf.LeafDropChainLabels
public import SymPlGH.Even.Direct.Leaf.LeafDigonFacts
public import SymPlGH.Even.Direct.PassOptLabels

/-!
# The preparation of the digon carries the label invariants

Lemmas 14.7, 14.9, 14.11, 14.23 and 14.34. The
preparation of a black leaf petal whose hub has degree two writes the empty word and the pass of the corner of `d`
(`ReplayTable.digon_passCarriesOwners`), then prepares both endpoints as leaves
(`ReplayTable.digonPrepare_carriesOwners`). Each step carries the labels on states whose strips carry equal replays
and the owner labels and keeps the replay facts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The pass stage of the digon carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): the empty word and the pass of the corner of `d`, from replay facts whose labelled
letters are empty on the names of the move; the labelled letters stay empty on the names of the steps from `2` on and on
the first three names of the step `1`. -/
theorem digon_passCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = []) :
    let e := M.face d
    let sd := M.shore d
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt (st.1.extendWords [.empty]) sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
      (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let P := if fringe d = [] then [] else passEvents (fun x => (macroWord (st.1.extendWords [.empty]) x).length)
      (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)
    WiringWellFormed (st.wiring ++ P) →
      (CarriesLabels T listOne tsrc st (st.afterMove m₄ P) ∧ LabelReplay T (st.afterMove m₄ P) (replayRecord Lw P) ∧
        ∀ k j, (2 ≤ k ∨ (k = 1 ∧ j < 3)) → replayRecord Lw P (sweepName b k j) = []) ∧
        CarriesOwners T listOne tsrc st (st.afterMove m₄ P) := by
  intro e sd σ m₄ P rec
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have col := W.coloured
  obtain ⟨-,inB,-,-,-,-,-,-,-,-,-⟩ := blackDigon_darts T st.1 hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨-,-,-,-,ndOld,-⟩ := blackDigon_separation T st.1 hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨ndPath,ℓOld,aOld,chainOut⟩ := digon_pass_sep T st.1 hostIn legs physical old root stem fringe W d bl rr
  have L := blackDigon_layout T st.1 hostIn legs physical old root stem fringe W d bl rr
  dsimp only at L
  have dB := inB d List.mem_cons_self
  have eB := inB e (List.mem_cons_of_mem _ List.mem_cons_self)
  have hostIn' := hostInWord_of T M st.1 hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the empty word
  set m₀ := st.1.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := st.1.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet st.1 = macroDenote T.alphabet m₀ :=
    (macroDenote_extendWords T.alphabet st.1 W.wf _).symm
  have w₀ : ∀ x, macroWord m₀ x = macroWord st.1 x := fun x => macroWord_extendEmpty st.1 W.wf x
  have names₀ : m₀.2.1 = st.1.2.1 := rfl
  have prog₀ : m₀.1 = st.1.1 ++ [.empty] := rfl
  have empty₀ : m₀.1.word st.1.1.length = [] := by rw [prog₀]; exact word_append_empty st.1.1
  have len₀ : st.1.1.length < m₀.1.length := by rw [prog₀]; simp
  set Rst := blackDigonRest T M hostIn legs old root stem fringe d with hRst
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  -- the pass
  have lw : legName (M.name d) = linkEnd (root d) (stem d) := (W.ends d dB).symm
  have hdOut : hostName (M.name d) ∈ st.1.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem dB))))))
      (hostName (M.name d),false) (by simp [cornerNode])
  have hdIn : hostIn d ∈ st.1.2.1.map Prod.fst :=
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem dB))))))
      (hostIn d,false) (by simp [cornerNode])
  have cornerD : M.cornerOf T.L hostIn d = cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d)
      (hostName (M.name d)) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,lw]; rfl
  set Y := copyNode T.L [root d] :: copyNode T.L [root e] :: M.cornerOf T.L hostIn e ::
      (S d ++ S e ++ F e ++ Rst) with hY
  have hn₀ : m₀.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [← cornerD]
    refine L.trans ?_
    rw [hY,List.perm_iff_count]; intro v
    simp only [hS,hF,hRst,he,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
      List.append_assoc]
    omega
  have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have new0 : ∀ j, sweepName b 0 j ∉ m₀.2.1.map Prod.fst := fun j h => by
    have := hb _ h; have := sweepName_ge b 0 j; omega
  have ndσ : (((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨olds_d.map_on fun a ha c _ h => passName_injOn b 0 5 _ ha h,?_,?_⟩
    · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective b h).2 <;> omega
    · intro a ha c hc h
      subst h
      obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with h | h | h <;> have := (sweepName_injective b h).2 <;> omega
  have freshNew : ∀ x ∈ ((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2],
      x ∉ m₀.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact new0 _
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact new0 _
  have leavesD := fun f hf => W.leaves d dB f hf
  have shapes : ∀ f ∈ fringe d, T.LeafShape (macroWord m₀) f := fun f hf => by
    obtain ⟨mem,fl,ch,oi,-⟩ := leavesD f hf
    exact LeafShape.congr T ⟨mem,fl,ch,oi⟩ fun x _ => w₀ x
  have subS : (S d).Subperm m₀.2.2 := by
    refine List.subperm_ext_iff.mpr fun v _ => ?_
    rw [hn₀.count_eq,hY]
    simp only [List.count_append,List.count_cons,List.cons_append]
    omega
  have legsIn : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∈ m₀.2.1.map Prod.fst := fun x hx =>
    W.stemNames dB x hx
  -- the facts of the two steps
  have ndFresh : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
      (hostName (M.name d) :: pathInternal (fringe d)))).Nodup := by
    have ndH : (hostName (M.name d) :: pathInternal (fringe d)).Nodup :=
      ndPath.sublist ((pathInternal_sublist (fringe d)).cons_cons _)
    have hdIn' := hdOut
    have oldH : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x < b := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb _ hdIn'
      · exact hb x (W.fringe_names dB x ((pathInternal_sublist _).subset hx))
    have e₁ : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
        (hostName (M.name d) :: pathInternal (fringe d)))).Perm
        ((((fringe d).flatMap leafOld).map σ ++ [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2]) ++
          (hostName (M.name d) :: pathInternal (fringe d))) := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]; exact List.Perm.refl _
    refine e₁.nodup_iff.mpr (List.nodup_append.mpr ⟨ndσ,ndH,fun a ha c hc h => ?_⟩)
    subst h
    have := oldH a hc
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp ha
      have h1 : σ y = sweepName b 0 (5 + ((fringe d).flatMap leafOld).idxOf y) := rfl
      rw [h1] at this
      have := sweepName_ge b 0 (5 + ((fringe d).flatMap leafOld).idxOf y)
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with h | h | h <;> rw [h] at this
      · have := sweepName_ge b 0 0; omega
      · have := sweepName_ge b 0 1; omega
      · have := sweepName_ge b 0 2; omega
  have new0' : ∀ j, sweepName b 1 (3 + j) ∉ m₀.2.1.map Prod.fst := fun j h => by
    have := hb _ h; have := sweepName_ge b 1 (3 + j); omega
  have tmpOut : ∀ j, sweepName b 1 (3 + j) ∉ m₀.2.1.map Prod.fst ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      ∀ y ∈ (fringe d).flatMap leafOld, sweepName b 1 (3 + j) ≠ σ y := by
    intro j
    refine ⟨new0' j,fun h => ?_,fun h => ?_,fun y _ h => ?_⟩ <;> have := (sweepName_injective b h).1 <;> omega
  have F₀ := T.writerFacts_extendWords st.1.1 st.1.1.length (fun x => ∃ k j, x = sweepName b k j) st.1
    (NamesOK.of_wellFormed W.wf)
  have F₁ := T.writerFacts_passOpt st.1.1 (fun x => ∃ k j, x = sweepName b k j)
    (fun x => ∃ k j, x = sweepName b k j ∧ (2 ≤ k ∨ (k = 1 ∧ j < 3))) m₀ wf₀ ⟨[.empty],rfl⟩ sd σ (fringe d) (root d)
    (stem d) (hostIn d) (hostName (M.name d)) (hostIn e) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    st.1.1.length Y hn₀ (W.paths d dB) ndPath shapes (fun f hf => by rw [w₀]; exact W.hostOutWord d dB f hf)
    (by rw [w₀]; exact W.hostWord d dB) ℓOld aOld freshNew ndFresh
    (by
      have c := W.chains d dB
      exact ⟨fun x hx => by rw [w₀]; exact c.1 x hx,fun l hl => by rw [w₀,w₀]; exact c.2 l hl⟩)
    len₀ (fun j => sweepName b 1 (3 + j)) (fun j j' h => by have := (sweepName_injective b h).2; omega) tmpOut
    ⟨0,1,rfl⟩ ⟨0,2,rfl⟩ (fun y _ => ⟨0,_,rfl⟩) (fun j => ⟨1,_,rfl⟩) (by
      rintro x ⟨k,j,rfl,hk⟩
      refine ⟨⟨k,j,rfl⟩,fun h => ?_,fun h => ?_,fun h => ?_,fun j' h => ?_⟩
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
      · obtain ⟨y,-,h⟩ := List.mem_map.mp h
        have := (sweepName_injective b h).1; omega
      · have := sweepName_injective b h; omega)
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  -- the empty word
  obtain ⟨c₀, lr₀⟩ := T.extendWords_carries listOne tsrc st [.empty] rec₀ W.wf lr
  have o₀ : CarriesOwners T listOne tsrc st (st.afterMove m₀ []) := fun _ ho =>
    T.extendWords_owners listOne tsrc st [.empty] rec₀ W.wf ho
  -- the pass of the corner of `d`
  have opp₀ : OldOpposite T.oldLetters m₀ := F₀.opposite opp
  have oldsOld : ∀ x ∈ (fringe d).flatMap leafOld, ∀ a ∈ macroWord m₀ x, a.1 ∈ T.oldLetters :=
    T.leafOld_old (macroWord m₀) (fringe d) shapes
  have oldsIn : ∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₀.2.1.map Prod.fst := fun x hx => by
    obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx
    exact W.fringe_names dB x (List.mem_flatMap.mpr ⟨f, hf, leafOld_mem_ribbons f x hx'⟩)
  have inputs : ∀ f ∈ fringe d, (f.input, true) ∈ m₀.2.2.flatMap Prod.snd := fun f hf => by
    have hx : f.input ∈ (fringe d).flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
    exact (opp₀ f.input (oldsIn _ hx) (oldsOld _ hx)).2
  have hostsOld₀ : ∀ f ∈ fringe d, macroWord m₀ f.hostOut = [(T.L.host,false)] := fun f hf => by
    rw [w₀]; exact W.hostOutWord d dB f hf
  have wh₀ : macroWord m₀ (hostName (M.name d)) = [(T.L.host,false)] := by rw [w₀]; exact W.hostWord d dB
  have wa₀ : macroWord m₀ (hostIn d) = [(T.L.host,false)] := by rw [w₀]; exact hostIn' d dB
  have hostsIn₀ : ∀ f ∈ fringe d, macroWord m₀ f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs (fringe d) _ _ (W.paths d dB) f hf with h | h
    · rw [h]; exact wh₀
    · obtain ⟨g, hg, hgo⟩ := List.mem_map.mp h
      rw [← hgo]; exact hostsOld₀ g hg
  have cw₀ : ChainWords (macroWord m₀) T.oldLetters T.letterPath (T.L.strand sd) (root d) (stem d) := by
    have c := W.chains d dB
    exact ⟨fun x hx => by rw [w₀]; exact c.1 x hx, fun l hl => by rw [w₀, w₀]; exact c.2 l hl⟩
  have tmpNe : ∀ j, sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 0 ∧ ∀ x ∈ (fringe d).flatMap leafOld, sweepName b 1 (3 + j) ≠ σ x :=
    fun j => ⟨fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun x _ h => by have := (sweepName_injective b h).1; omega⟩
  obtain ⟨rep₁, off₁⟩ := F₁.replays Lw lr₀.replays (fun x ⟨k, j, h⟩ => by rw [h]; exact emptyL k j)
  obtain ⟨⟨c₁, lr₁⟩, o₁⟩ := T.passOpt_carriesOwners listOne tsrc (st.afterMove m₀ []) sd σ (fringe d)
    (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2) st.1.1.length (fun j => sweepName b 1 (3 + j)) _ wf₀ hn₀ (W.paths d dB) ndPath shapes
    hostsOld₀ hostsIn₀ wh₀ wa₀ ℓOld aOld freshNew ndFresh (cw₀.1 _ (linkEnd_mem _ _)) empty₀ len₀
    (fun x hx => mates _ (oldsOld x hx))
    (fun a c h => by
      have := (sweepName_injective b (show sweepName b 1 (3 + a) = sweepName b 1 (3 + c) from h)).2
      omega)
    new0' tmpNe (show WiringWellFormed ((st.wiring ++ []) ++ P) by simp only [List.append_nil]; exact rec)
    inputs lr₀ (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) (fun x _ => emptyL 0 _) rep₁
  have e₅ : (st.afterMove m₀ []).afterMove
      (T.passOpt (st.afterMove m₀ []).1 sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
        (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length)
      (if fringe d = [] then [] else passEvents (fun x => (macroWord (st.afterMove m₀ []).1 x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) =
      st.afterMove m₄ P := by
    rw [MacroState.afterMove_afterMove, List.nil_append]
    rfl
  exact ⟨⟨(c₀.trans c₁).of_eq e₅, lr₁.of_eq e₅, fun k j h => off₁ _ ⟨k, j, rfl, h⟩⟩,
    (CarriesOwners.trans c₀ o₀ o₁).of_eq e₅⟩

/-- **The preparation of the digon carries the labels on states whose strips carry equal replays, keeps the replay
facts and carries the owner labels** (Lemmas 14.7, 14.9, 14.23 and 14.34): the pass stage, then the preparations
of the endpoint of `d` and of the endpoint of `e`, from replay facts whose labelled letters are empty on the names of
the move; the labelled letters stay empty on the names of the steps from `2` on. -/
theorem digonPrepare_carriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (rr : M.rot (M.rot (M.face d)) = M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = []) :
    let EV := if fringe d = [] then [] else passEvents (fun x => (macroWord (st.1.extendWords [.empty]) x).length)
      (fun j => sweepName b 1 (3 + j)) (passName b 0 5 ((fringe d).flatMap leafOld)) (fringe d) (sweepName b 0 1)
      (sweepName b 0 2)
    WiringWellFormed (st.wiring ++ EV) →
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.tag2PrepareT M hostIn root stem fringe d b st.1) EV) ∧
      LabelReplay T (st.afterMove (T.tag2PrepareT M hostIn root stem fringe d b st.1) EV) (replayRecord Lw EV) ∧
      ∀ k j, 2 ≤ k → replayRecord Lw EV (sweepName b k j) = []) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.tag2PrepareT M hostIn root stem fringe d b st.1) EV) := by
  intro EV rec
  have F₁ := T.digon_passFacts M st.1 hostIn legs physical old root stem fringe W d bl rr b hb
  dsimp only at F₁
  have P := T.digon_passStage M st.1 hostIn legs physical old root stem fringe W d bl rr b hb mates
  have RP := T.digon_regionPorts M st.1 hostIn legs physical old root stem fringe W d bl rr b
  dsimp only at P RP
  obtain ⟨val₄,wf₄,⟨Z₄,n₄⟩,keep₄,names₄,cw₄,win₄,leaves₄,emp₄,len₄,he₄,typ₄⟩ := P
  obtain ⟨nd2,inB,vde,fe,se',vx,vy,-,-,-,-⟩ :=
    blackDigon_darts T st.1 hostIn legs physical old root stem fringe W d bl rr
  obtain ⟨ndM,ysOut,oldOut,ysNd,ndOld,ysOld⟩ := blackDigon_separation T st.1 hostIn legs physical old root stem fringe
    W d bl rr
  have dB := inB d List.mem_cons_self
  have eB := inB _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hse : (!M.shore (M.face d)) = M.shore d := by rw [se']; simp
  set e := M.face d with he
  set sd := M.shore d with hsd
  set σ := passName b 0 5 ((fringe d).flatMap leafOld) with hσ
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa
  set fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hfd
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set e₀ := st.1.1.length with he₀
  set m₄ := T.passOpt (st.1.extendWords [.empty]) sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e)
    (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) e₀ with hm₄
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++
    (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
    (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++
    ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have below : ∀ x ∈ st.1.2.1.map Prod.fst, x < b := hb
  have notS : ∀ x, x < b → ∀ k j, x ≠ sweepName b k j := fun x hx k j h => by
    have := sweepName_ge b k j; omega
  have hostNameIn : ∀ i ∈ M.blackDarts, hostName (M.name i) ∈ st.1.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostName (M.name i),false) (by simp [LiveMap.cornerOf,cornerNode])
  have hostInIn : ∀ i ∈ M.blackDarts, hostIn i ∈ st.1.2.1.map Prod.fst := fun i hi =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
      (hostIn i,false) (by simp [LiveMap.cornerOf,cornerNode])
  have masterIn : ∀ x ∈ master, x ∈ st.1.2.1.map Prod.fst := by
    intro x hx
    simp only [hmaster,List.mem_append,List.mem_cons] at hx
    rcases hx with (((((h | h) | h | h) | h | h) | h) | h)
    · exact W.stemNames dB x (List.mem_append_left _ h)
    · exact W.stemNames eB x (List.mem_append_left _ h)
    · rw [h]; exact hostNameIn d dB
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)
    · rw [h]; exact hostNameIn e eB
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      exact W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩)
    · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      exact W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,h]⟩)
    · obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp h
      exact W.fringe_names eB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons,h]⟩)
  have masterB : ∀ x ∈ master, x < b := fun x hx => below x (masterIn x hx)
  have oldE : ∀ x ∈ (fringe e).flatMap leafOld, x < b := fun x hx => by
    obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp hx
    exact below x (W.fringe_names eB x (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f x hx'⟩))
  -- the legs and wires of the stem of `d` after the pass
  set G : List ℕ := if fringe d = [] then [] else [sweepName b 0 0] with hG
  set Bs : List ℕ := if fringe d = [] then [] else [sweepName b 0 1,sweepName b 0 2] with hBs
  have legsLa : linkLegs (root d) La = linkLegs (root d) (stem d) ++ G := linkLegs_passLinks _ _ _ _ _ _
  have ysLa : chainYs La = chainYs (stem d) ++ Bs := chainYs_passLinks_eq _ _ _ _ _
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d List.mem_cons_self
  have ysOutE : ∀ y ∈ chainYs (stem e), y ∉ master := ysOut e (List.mem_cons_of_mem _ List.mem_cons_self)
  have ysNdD : (chainYs (stem d)).Nodup := ysNd d List.mem_cons_self
  have ysNdE : (chainYs (stem e)).Nodup := ysNd e (List.mem_cons_of_mem _ List.mem_cons_self)
  have cntA : ∀ x, (linkLegs (root d) (stem d)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have cntE : ∀ x, (linkLegs (root e) (stem e)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have baseD := nodup_inside_outside ndM cntA ysNdD ysOutD
  have baseE := nodup_inside_outside ndM cntE ysNdE ysOutE
  have oldBelowD : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x < b := fun x hx =>
    below x (W.stemNames dB x hx)
  have oldBelowE : ∀ x ∈ linkLegs (root e) (stem e) ++ chainYs (stem e), x < b := fun x hx =>
    below x (W.stemNames eB x hx)
  have ndN : (G ++ Bs).Nodup := by
    rw [hG,hBs]; split_ifs
    · simp
    · simp only [List.singleton_append,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true,not_false_eq_true]
      refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective b h).2 <;> omega
  have newN : ∀ x ∈ G ++ Bs, b ≤ x := by
    intro x hx
    rw [hG,hBs] at hx; split_ifs at hx
    · simp at hx
    · simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h <;> rw [h] <;> exact sweepName_ge b 0 _
  have bigD : ((linkLegs (root d) (stem d) ++ chainYs (stem d)) ++ (G ++ Bs)).Nodup :=
    List.nodup_append.mpr ⟨baseD,ndN,fun a ha c hc h => by
      subst h
      have := newN a hc
      have := oldBelowD a ha
      omega⟩
  have ndLa : (linkLegs (root d) La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup := by
    show (linkLegs (root d) La ++ chainYs La).Nodup
    rw [legsLa,ysLa]
    exact nodup_of_count_le bigD fun x => by simp only [List.count_append]; omega
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  -- the merged ribbons of the two stems
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    rw [hLa] at hl
    unfold passLinks at hl
    split_ifs at hl with hfd₀
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  have sndE : ∀ x ∈ (chainPairs (stem e)).map Prod.snd, x ∈ chainYs (stem e) := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have legsLaIn : ∀ x ∈ linkLegs (root d) La, x ∈ linkLegs (root d) (stem d) ∨ x = sweepName b 0 0 := fun x hx =>
    mem_linkLegs_passLinks hx
  -- the region nodes are kept by both merges
  set E := M.cornerOf T.L hostIn e :: cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
    ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)) with hE
  have OkD : ∀ x, (x ∈ master ∨ x ∈ (fringe e).flatMap leafOld ∨ ∃ j, j ≠ 1 ∧ j ≠ 2 ∧ x = sweepName b 0 j) →
      x ∉ chainYs (stem d) ∧ x ≠ sweepName b 0 2 ∧ x ∉ chainYs (stem e) := by
    intro x hx
    rcases hx with h | h | ⟨j,h1,h2,rfl⟩
    · have lt := masterB x h
      exact ⟨fun hy => ysOutD x hy h,notS x lt 0 2,fun hy => ysOutE x hy h⟩
    · have lt := oldE x h
      obtain ⟨f,hf,hx'⟩ := List.mem_flatMap.mp h
      exact ⟨fun hy => W.stemOld d dB e eB f hf x hy hx',notS x lt 0 2,fun hy => W.stemOld e eB e eB f hf x hy hx'⟩
    · refine ⟨fun hy => ?_,fun h => h2 (sweepName_injective b h).2,fun hy => ?_⟩
      · have := oldBelowD _ (List.mem_append_right _ hy); have := sweepName_ge b 0 j; omega
      · have := oldBelowE _ (List.mem_append_right _ hy); have := sweepName_ge b 0 j; omega
  have fixE₅ : ∀ v ∈ E, renameNode (mergeRename (chainPairs La)) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => by
      obtain ⟨a₁,a₂,-⟩ := OkD p.1 (RP v hv p hp)
      rcases sndLa p.1 hs with h | h
      · exact a₁ h
      · exact a₂ h
  have fixE₆ : ∀ v ∈ E, renameNode (mergeRename (chainPairs (stem e))) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs =>
      (OkD p.1 (RP v hv p hp)).2.2 (sndE p.1 hs)
  set Hn := copyNode T.L [root e] :: linkNodes (T.strip (M.shore e)) (root e) (stem e) with hHn
  have okHub : ∀ v ∈ Hn, ∀ p ∈ v.2, p.1 ∉ chainYs (stem d) ∧ p.1 ≠ sweepName b 0 2 := by
    intro v hv p hp
    have hx : p.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) := by
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [copyNode,List.mem_map,List.mem_singleton] at hp
        obtain ⟨x,rfl,rfl⟩ := hp
        exact List.mem_append_left _ (head_mem_linkLegs _ _)
      · have hx : p.1 ∈ portList (linkNodes (T.strip (M.shore e)) (root e) (stem e)) :=
          List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
        rcases List.mem_append.mp ((linkNodes_portList _ _ _).subset hx) with h | h
        · exact List.mem_append_left _ (List.dropLast_subset _ h)
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ (List.tail_subset _ h)
          · exact List.mem_append_right _ h
    refine ⟨fun hy => ?_,notS _ (oldBelowE _ hx) 0 2⟩
    rcases List.mem_append.mp hx with h | h
    · exact ysOutD _ hy (by simp only [hmaster,List.mem_append,h,true_or,or_true])
    · exact W.stemsApart e eB d dB (Ne.symm vde) _ h hy
  have fixH₅ : ∀ v ∈ Hn, renameNode (mergeRename (chainPairs La)) v = v := fun v hv =>
    renameNode_eq_self _ v fun p hp => mergeRename_off_snd _ p.1 fun hs => by
      rcases sndLa p.1 hs with h | h
      · exact (okHub v hv p hp).1 h
      · exact (okHub v hv p hp).2 h
  -- the leaf
  have n₄' : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++ (Hn ++ (E ++ Z₄))) := by
    refine n₄.trans ?_
    rw [hHn,hE]
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  obtain ⟨v₅,wf₅,n₅,keep₅,names₅,fresh₅,wV₅,prog₅,typ₅⟩ :=
    T.leafPrepare_spec m₄ wf₄ sd (root d) La (Hn ++ (E ++ Z₄)) b 1 e₀ n₄' ndLa cw₄ fresh₄ emp₄ len₄
  set V := leafSide (root d) La b 1 with hV
  set m₅ := T.leafPrepare m₄ sd (root d) La b 1 e₀ with hm₅
  have mapHn : Hn.map (renameNode (mergeRename (chainPairs La))) = Hn :=
    (List.map_congr_left fixH₅).trans (List.map_id Hn)
  have mapE₅ : E.map (renameNode (mergeRename (chainPairs La))) = E :=
    (List.map_congr_left fixE₅).trans (List.map_id E)
  rw [List.map_append,List.map_append,mapHn,mapE₅] at n₅
  -- the words of the stem of `e`
  have keep45 : ∀ x ∈ st.1.2.1.map Prod.fst, x ∉ hostName (M.name d) :: pathInternal (fringe d) →
      x ∉ chainYs (stem d) → x ∉ linkLegs (root d) (stem d) →
      x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord st.1 x := by
    intro x hx h₀ hY hL
    have lt := below x hx
    have k := keep₄ x hx h₀
    have k' := keep₅ x k.1 (fun h => by
      rcases legsLaIn x (List.dropLast_subset _ h) with h | h
      · exact hL h
      · exact notS x lt 0 0 h) (fun h => by
      rcases sndLa x h with h | h
      · exact hY h
      · exact notS x lt 0 2 h)
    exact ⟨k'.1,k'.2.trans k.2⟩
  have pathD : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x ∈ master := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · simp [hmaster]
    · rcases pathInternal_mem (fringe d) h with h | h <;> simp [hmaster,h]
  have masterNd : ∀ (A B : List ℕ), (∀ v, A.count v + B.count v ≤ master.count v) → ∀ x ∈ A, x ∉ B :=
    fun A B h x hA hB => List.disjoint_of_nodup_append (nodup_of_count_le ndM fun v => by
      rw [List.count_append]; exact h v) hA hB
  have stemE_keep : ∀ x ∈ linkLegs (root e) (stem e) ++ chainYs (stem e),
      x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord st.1 x := by
    intro x hx
    refine keep45 x (W.stemNames eB x hx) (fun hp => ?_) (fun hy => ?_) (fun hl => ?_)
    · rcases List.mem_append.mp hx with h | h
      · exact masterNd (linkLegs (root e) (stem e)) (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ++
          (fringe d).flatMap fun f => linkLegs f.leg f.links) (fun v => by
            simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x h (by
          rcases List.mem_cons.mp hp with hp | hp
          · rw [hp]; simp
          · rcases pathInternal_mem (fringe d) hp with hp | hp <;> simp [hp])
      · exact ysOutE x h (pathD x hp)
    · rcases List.mem_append.mp hx with h | h
      · exact ysOutD x hy (by simp only [hmaster,List.mem_append,h,true_or,or_true])
      · exact W.stemsApart e eB d dB (Ne.symm vde) x h hy
    · rcases List.mem_append.mp hx with h | h
      · exact masterNd (linkLegs (root d) (stem d)) (linkLegs (root e) (stem e)) (fun v => by
          simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega) x hl h
      · exact ysOutE x h (by simp only [hmaster,List.mem_append,hl,true_or])
  have cwE : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand (M.shore e)) (root e) (stem e) := by
    have c := W.chains e eB
    refine ⟨fun x hx => by rw [(stemE_keep x (List.mem_append_left _ hx)).2]; exact c.1 x hx,fun l hl => ?_⟩
    have m₁ : l.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    have m₂ : l.2.1 ∈ linkLegs (root e) (stem e) ++ chainYs (stem e) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    rw [(stemE_keep _ m₁).2,(stemE_keep _ m₂).2]
    exact c.2 l hl
  have ndE : (linkLegs (root e) (stem e) ++ (stem e).flatMap fun l => [l.1,l.2.1]).Nodup := baseE
  have fresh₅' : ∀ x ∈ m₅.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 4 ∧ x = sweepName b k' j := fun x hx =>
    (fresh₅ x hx).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have emp₅ : m₅.1.word e₀ = [] := by rw [prog₅]; exact emp₄
  have len₅ : e₀ < m₅.1.length := by rw [prog₅]; exact len₄
  set Vn : List MacroVertex := [copyNode T.L [V.n],bundleNode e₀ e₀ V.y₂ [],stripNode (T.strip sd) V.ℓ V.y₁ V.y₂ V.n,
    unbundleNode e₀ e₀ V.y₁ (fun e => e) []] with hVn
  have n₅' : m₅.2.2.Perm ((copyNode T.L [root e] :: linkNodes (T.strip (M.shore e)) (root e) (stem e)) ++
      (E ++ (Z₄.map (renameNode (mergeRename (chainPairs La))) ++ Vn))) := by
    refine n₅.trans ?_
    rw [hHn]
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  -- the corner of `d` after the pass and the corner of `e`, apart from the `Y` ribbons of the stems
  have hdK : hostIn d ∈ master := by
    have pe := W.paths e eB
    rw [fe] at pe
    have := hostPath_ins _ _ _ pe
    have h₁ : hostIn d ∈ hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut := by
      rw [← this]; exact List.mem_append_right _ (List.mem_singleton_self _)
    simp only [hmaster,List.mem_append]
    tauto
  have heK : hostIn e ∈ master := by
    have := hostPath_ins (fringe d) _ _ (W.paths d dB)
    have h₁ : hostIn e ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut := by
      rw [← this]; exact List.mem_append_right _ (List.mem_singleton_self _)
    simp only [hmaster,List.mem_append]
    tauto
  have vInK : vIn ∈ master := by
    by_cases hfd₀ : fringe d = []
    · have : vIn = hostIn d := by simp [hvIn,passIn,hfd₀]
      rw [this]; exact hdK
    · have : vIn = hostName (M.name d) := by simp [hvIn,passIn,hfd₀]
      rw [this]; simp [hmaster]
  have hnD : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++
      (cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
        (Hn ++ (M.cornerOf T.L hostIn e :: ((fringe e).flatMap (FringeLeaf.nodes T) ++
          fd.flatMap (FringeLeaf.nodes T) ++ Z₄))))) := by
    refine n₄'.trans ?_
    rw [hE,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  have hCD : ∀ n ∈ (cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e)).2.map Prod.fst,
      n ∉ chainYs La := by
    intro n hn hy
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    have notBs : ∀ x, x < b → x ∉ Bs := fun x hx hB => by
      rw [hBs] at hB; split_ifs at hB
      · exact absurd hB List.not_mem_nil
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
        rcases hB with h | h
        · exact notS x hx 0 1 h
        · exact notS x hx 0 2 h
    rcases hn with rfl | rfl | rfl
    · exact (List.nodup_append.mp ndLa).2.2 _ (linkEnd_mem _ _) _ hy rfl
    · rw [ysLa] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ysOutD _ hy vInK
      · exact notBs _ (masterB _ vInK) hy
    · rw [ysLa] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ysOutD _ hy heK
      · exact notBs _ (masterB _ heK) hy
  have hCE : ∀ n ∈ (M.cornerOf T.L hostIn e).2.map Prod.fst, n ∉ chainYs (stem e) := by
    intro n hn hy
    have hc : M.cornerOf T.L hostIn e = cornerNode (T.L.corner (M.shore e)) (linkEnd (root e) (stem e)) (hostIn e)
        (hostName (M.name e)) := by
      simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,W.ends e eB]
    rw [hc] at hn
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact (List.nodup_append.mp baseE).2.2 _ (linkEnd_mem _ _) _ hy rfl
    · exact ysOutE _ hy heK
    · exact ysOutE _ hy (by simp [hmaster])
  have hnE : m₅.2.2.Perm ((copyNode T.L [root e] :: linkNodes (T.strip (M.shore e)) (root e) (stem e)) ++
      (M.cornerOf T.L hostIn e :: (cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
        ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)) ++
          (Z₄.map (renameNode (mergeRename (chainPairs La))) ++ Vn)))) := by
    refine n₅'.trans ?_
    rw [hE]
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  -- the pass stage
  have Fp := T.digon_passCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bl rr b hb mates
    opp lr emptyL
  dsimp only at Fp
  obtain ⟨⟨c₁, lr₁, e₁⟩, o₁⟩ := Fp rec
  -- the preparation of the endpoint of `d`
  obtain ⟨⟨c₂, lr₂⟩, o₂⟩ := T.leafPrepare_carriesOwners listOne tsrc (st.afterMove m₄ EV) wf₄ sd (root d) La _ b 1 e₀
    hnD ndLa cw₄ fresh₄ emp₄ len₄ rec lr₁ (e₁ 1 1 (Or.inr ⟨rfl, by omega⟩)) (e₁ 1 2 (Or.inr ⟨rfl, by omega⟩))
  -- the preparation of the endpoint of `e`
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.leafPrepare_carriesOwners listOne tsrc ((st.afterMove m₄ EV).afterMove m₅ []) wf₅
    (M.shore e) (root e) (stem e) _ b 4 e₀ hnE ndE cwE fresh₅' emp₅ len₅
    (by rw [MacroState.wiring_afterMove, List.append_nil]; exact rec) lr₂ (e₁ 4 1 (Or.inl (by omega)))
    (e₁ 4 2 (Or.inl (by omega)))
  have e₆ : ((st.afterMove m₄ EV).afterMove m₅ []).afterMove
      (T.leafPrepare ((st.afterMove m₄ EV).afterMove m₅ []).1 (M.shore e) (root e) (stem e) b 4 e₀) [] =
      st.afterMove (T.tag2PrepareT M hostIn root stem fringe d b st.1) EV := by
    simp only [MacroState.afterMove_afterMove, List.append_nil]
    rfl
  exact ⟨⟨((c₁.on.trans c₂).trans c₃).of_eq e₆, lr₃.of_eq e₆, fun k j hk => e₁ k j (Or.inl hk)⟩,
    (CarriesOwners.trans_on (c₁.on.trans c₂) (CarriesOwners.trans_on c₁.on o₁ o₂) o₃).of_eq e₆⟩

end ReplayTable

end SymPlGH.Record.Direct
