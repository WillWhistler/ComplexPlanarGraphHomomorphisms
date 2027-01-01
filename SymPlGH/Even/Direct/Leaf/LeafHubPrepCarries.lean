module

public import SymPlGH.Even.Direct.Leaf.LeafDropChainLabels
public import SymPlGH.Even.Direct.Leaf.LeafHubPrepFacts
public import SymPlGH.Even.Direct.Tag1PrepareCarries

/-!
# The preparation of the black leaf petal carries the label invariants

Lemmas 14.7, 14.9, 14.23 and 14.34. The preparation of a
black leaf petal whose hub has degree at least three writes the empty word, the two-leg COPY node of the bare corner of
the hub, the COPY node of the hub listed from the corner of the face and the pass of the corner of `d`
(`ReplayTable.tag2_passCarriesOwners`), then prepares the leaf and the hub. Each step carries the labels and the owner
labels and keeps the replay facts.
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

/-- **The pass stage of the black leaf petal carries the labels and the owner labels and keeps the replay facts**
(Lemmas 14.9, 14.23 and 14.34): the empty word, the two-leg COPY node of the bare corner of the hub, the COPY node of
the hub listed from the corner of the face and the pass of the corner of `d`, from replay facts whose labelled letters
are empty on the names of the move; the labelled letters stay empty on the names of the steps from `2` on and on the
first three names of the step `1`. -/
theorem tag2_passCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = []) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₂ := T.insertHostCopy (st.1.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay))
      (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let P := if fringe d = [] then [] else passEvents (fun x => (macroWord m₃ x).length)
      (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)
    WiringWellFormed (st.wiring ++ P) →
      (CarriesLabels T listOne tsrc st (st.afterMove m₄ P) ∧ LabelReplay T (st.afterMove m₄ P) (replayRecord Lw P) ∧
        ∀ k j, (2 ≤ k ∨ (k = 1 ∧ j < 3)) → replayRecord Lw P (sweepName b k j) = []) ∧
        CarriesOwners T listOne tsrc st (st.afterMove m₄ P) := by
  intro e ay sd m₂ m₃ σ m₄ P rec
  set osy := tag1OthersY M legs root d with hosy₀
  set La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) with hLa₀
  set fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hfd₀
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn₀
  have hsd : sd = M.shore d := rfl
  have he : e = M.face d := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have col := W.coloured
  obtain ⟨-,inB,vby,-,-,-,sby,-,vy,-⟩ := blackLeaf_darts T st.1 hostIn legs physical old root stem fringe W d bl hub
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  obtain ⟨-,-,-,-,-,ndOld,-,hostSep⟩ := blackLeaf_separation T st.1 hostIn legs physical old root stem fringe W d bl ay
    (mem3 ay (by simp)) vby hub osy py₂
  obtain ⟨ndPath,ℓOld,aOld,chainOut⟩ := leaf_pass_sep T st.1 hostIn legs physical old root stem fringe W d bl hub
  obtain ⟨one,L⟩ := blackLeaf_layout T st.1 hostIn legs physical old root stem fringe W d bl hub
  dsimp only at L
  have oneEq : legs (M.vertex d) = [root d] := List.perm_singleton.mp one
  have say : M.shore ay = M.shore e := sby
  have dB := mem3 d (by simp)
  have eB := mem3 e (by simp)
  have byB := mem3 ay (by simp)
  have hostIn' := hostInWord_of T M st.1 hostIn fringe col W.paths W.hostWord W.hostOutWord
  -- the empty word, the identity COPY node and the reordered COPY node
  set m₀ := st.1.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := st.1.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet st.1 = macroDenote T.alphabet m₀ :=
    (macroDenote_extendWords T.alphabet st.1 W.wf _).symm
  set u₂ := sweepName b 0 4 with hu₂
  have u₂ge : b ≤ u₂ := sweepName_ge b 0 4
  have u₂m : u₂ ∉ st.1.2.1.map Prod.fst := fun h => by have := hb _ h; omega
  set Rst := blackLeafRest T M hostIn legs old root stem fringe d with hRst
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  have cby : M.cornerOf T.L hostIn ay = cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) := by simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,say]
  have hn₀ : m₀.2.2.Perm (cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) ::
      (copyNode T.L (legs (M.vertex e)) :: copyNode T.L [root d] :: M.cornerOf T.L hostIn d ::
        M.cornerOf T.L hostIn e :: (S d ++ S e ++ S ay ++ F d ++ F e ++ Rst))) := by
    rw [← cby,← oneEq]; refine L.trans ?_
    simp only [hS,hF,hRst,he,hby]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  have ndBy : [legName (M.name ay),hostIn ay,hostName (M.name ay)].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    exact ⟨⟨hostSep.2.1,hostSep.2.2⟩,hostSep.1⟩
  obtain ⟨vh₂,wfh₂,nh₂,keeph₂,namesh₂,wu₂,progh₂⟩ := T.insertHostCopy_spec m₀ wf₀ (T.L.corner (M.shore e))
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂ _ hn₀
    (by rw [macroWord_extendEmpty st.1 W.wf]; exact hostIn' ay byB) ndBy u₂m
  set X₁ := copyNode T.L [root d] :: M.cornerOf T.L hostIn d :: M.cornerOf T.L hostIn e ::
    (S d ++ S e ++ S ay ++ F d ++ F e ++ Rst) ++
    [cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)),
      copyNode T.L [hostIn ay,u₂]] with hX₁
  have hnh₂ : m₂.2.2.Perm ([copyNode T.L (legs (M.vertex e))] ++ X₁) := by
    refine nh₂.trans ?_
    rw [hX₁,List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
  obtain ⟨v₁',wf₁',n₁⟩ := T.permCopy_spec m₂ wfh₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    (rotateAt_perm _ _).symm X₁ hnh₂
  have v₁ : macroDenote T.alphabet m₂ = macroDenote T.alphabet m₃ := v₁'
  have wf₂ : m₃.WellFormed := wf₁'
  have n₂ : m₃.2.2.Perm (X₁ ++ [copyNode T.L (root e :: root ay :: osy)]) := n₁.trans (by rw [hry'])
  have m₃eq : m₃ = T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) := rfl
  have w₃ : ∀ x ∈ st.1.2.1.map Prod.fst, macroWord m₃ x = macroWord st.1 x := fun x hx => by
    rw [m₃eq,T.permCopy_word,(keeph₂ x hx).2,macroWord_extendEmpty st.1 W.wf]
  have names₃ : ∀ x ∈ m₃.2.1.map Prod.fst, x ∈ st.1.2.1.map Prod.fst ∨ x = u₂ := fun x h =>
    namesh₂ x (T.permCopy_names' _ _ _ x h)
  have names₃' : ∀ x ∈ st.1.2.1.map Prod.fst, x ∈ m₃.2.1.map Prod.fst := fun x h =>
    (T.permCopy_names m₂ _ _ x (keeph₂ x h).1).1
  have prog₃ : m₃.1 = st.1.1 ++ [.empty] := by
    show (T.permCopy m₂ _ _).1 = _
    rw [T.permCopy_prog,progh₂]; rfl
  have empty₃ : m₃.1.word st.1.1.length = [] := by rw [prog₃]; exact word_append_empty st.1.1
  have len₃ : st.1.1.length < m₃.1.length := by rw [prog₃]; simp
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
  set Y := copyNode T.L (root e :: root ay :: osy) :: copyNode T.L [root d] ::
    M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay)) u₂ (hostName (M.name ay)) ::
      (S d ++ S e ++ S ay ++ F e ++ (Rst ++ [copyNode T.L [hostIn ay,u₂]])) with hY
  have hn₃ : m₃.2.2.Perm ((cornerNode (T.L.corner sd) (linkEnd (root d) (stem d)) (hostIn d) (hostName (M.name d)) ::
      (fringe d).flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [← cornerD]
    refine n₂.trans ?_
    rw [hY,List.perm_iff_count]; intro v
    simp only [hX₁,hF,List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,
      List.append_assoc]
    omega
  have olds_d : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have new0 : ∀ j, j ≠ 4 → sweepName b 0 j ∉ m₃.2.1.map Prod.fst := fun j hj h => by
    rcases names₃ _ h with h | h
    · have := hb _ h; have := sweepName_ge b 0 j; omega
    · exact hj (sweepName_injective b h).2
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
      x ∉ m₃.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y,-,rfl⟩ := List.mem_map.mp h; exact new0 _ (by omega)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h] <;> exact new0 _ (by omega)
  have leavesD := fun f hf => W.leaves d dB f hf
  have shapes : ∀ f ∈ fringe d, T.LeafShape (macroWord m₃) f := fun f hf => by
    obtain ⟨mem,fl,ch,oi,-⟩ := leavesD f hf
    refine LeafShape.congr T ⟨mem,fl,ch,oi⟩ fun x hx => w₃ x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f,hf,hx⟩))
  have subS : (S d).Subperm m₃.2.2 := by
    refine List.subperm_ext_iff.mpr fun v _ => ?_
    rw [hn₃.count_eq,hY]
    simp only [List.count_append,List.count_cons,List.cons_append]
    omega
  have legsIn : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∈ m₃.2.1.map Prod.fst := by
    intro x hx
    by_cases hL : stem d = []
    · have hx' : x = root d := by
        simp only [hL,linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at hx; exact hx
      subst hx'
      have hv : copyNode T.L [root d] ∈ m₃.2.2 := hn₃.symm.subset (by rw [hY]; simp)
      exact wf₂.ports _ hv (root d,false) (by simp [copyNode])
    · rcases List.mem_append.mp hx with hx | hx
      · exact m₃.portList_mem wf₂ subS (linkLegs_mem_portList _ _ _ hL x hx)
      · exact m₃.portList_mem wf₂ subS ((linkNodes_portList _ (root d) (stem d)).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ hx)))
  -- the facts of the four steps
  have hostIn₀ : macroWord m₀ (hostIn ay) = [(T.L.host,false)] := by
    rw [macroWord_extendEmpty st.1 W.wf]; exact hostIn' ay byB
  have F₀ := T.writerFacts_extendWords st.1.1 st.1.1.length (fun x => ∃ k j, x = sweepName b k j) st.1
    (NamesOK.of_wellFormed W.wf)
  have Fh := T.writerFacts_insertHostCopy st.1.1 st.1.1.length (fun x => ∃ k j, x = sweepName b k j) m₀ wf₀ (M.shore e)
    (legName (M.name ay)) (hostIn ay) (hostName (M.name ay)) u₂ _ hn₀ hostIn₀ ndBy u₂m
  have Fp := T.writerFacts_permCopy st.1.1 st.1.1.length (fun x => ∃ k j, x = sweepName b k j) m₂ wfh₂
    (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e))) X₁ hnh₂ (rotateAt_isRotated _ _).symm
  have ndFresh : (((fringe d).flatMap leafOld).map σ ++ (sweepName b 0 0 :: sweepName b 0 1 :: sweepName b 0 2 ::
      (hostName (M.name d) :: pathInternal (fringe d)))).Nodup := by
    have ndH : (hostName (M.name d) :: pathInternal (fringe d)).Nodup :=
      ndPath.sublist ((pathInternal_sublist (fringe d)).cons_cons _)
    have oldH : ∀ x ∈ hostName (M.name d) :: pathInternal (fringe d), x < b := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb _ hdOut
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
  have new1 : ∀ j, sweepName b 1 (3 + j) ∉ m₃.2.1.map Prod.fst := fun j h => by
    rcases names₃ _ h with h | h
    · have := hb _ h; have := sweepName_ge b 1 (3 + j); omega
    · have := (sweepName_injective b h).1; omega
  have tmpOut : ∀ j, sweepName b 1 (3 + j) ∉ m₃.2.1.map Prod.fst ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      ∀ y ∈ (fringe d).flatMap leafOld, sweepName b 1 (3 + j) ≠ σ y := by
    intro j
    refine ⟨new1 j,fun h => ?_,fun h => ?_,fun y _ h => ?_⟩ <;> have := (sweepName_injective b h).1 <;> omega
  have F₁ := T.writerFacts_passOpt st.1.1 (fun x => ∃ k j, x = sweepName b k j)
    (fun x => ∃ k j, x = sweepName b k j ∧ (2 ≤ k ∨ (k = 1 ∧ j < 3))) m₃ wf₂ ⟨[.empty],prog₃⟩ sd σ (fringe d)
    (root d) (stem d) (hostIn d) (hostName (M.name d)) (hostIn e) (sweepName b 0 0) (sweepName b 0 1)
    (sweepName b 0 2) st.1.1.length Y hn₃ (W.paths d dB) ndPath shapes
    (fun f hf => by
      rw [w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))]
      exact W.hostOutWord d dB f hf)
    (by rw [w₃ _ hdOut]; exact W.hostWord d dB) ℓOld aOld freshNew ndFresh
    (by
      have c := W.chains d dB
      exact ⟨fun x hx => by rw [w₃ x (W.stemNames dB x (List.mem_append_left _ hx))]; exact c.1 x hx,fun l hl => by
        rw [w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
          w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))]
        exact c.2 l hl⟩)
    len₃ (fun j => sweepName b 1 (3 + j)) (fun j j' h => by have := (sweepName_injective b h).2; omega) tmpOut
    ⟨0,1,rfl⟩ ⟨0,2,rfl⟩ (fun y _ => ⟨0,_,rfl⟩) (fun j => ⟨1,_,rfl⟩) (by
      rintro x ⟨k,j,rfl,hk⟩
      refine ⟨⟨k,j,rfl⟩,fun h => ?_,fun h => ?_,fun h => ?_,fun j' h => ?_⟩
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
      · obtain ⟨y,-,h⟩ := List.mem_map.mp h
        have := (sweepName_injective b h).1; omega
      · have := sweepName_injective b h; omega)
  -- the words of the ribbons the insertion and the listing move
  have legWord : ∀ i ∈ M.blackDarts, macroWord st.1 (legName (M.name i)) = [(T.L.strand (M.shore i),false)] :=
    fun i hi => by rw [← W.ends i hi]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
  have phys₁ : ∀ x ∈ [legName (M.name ay), hostName (M.name ay)], ∀ a ∈ macroWord st.1 x, a.1 ∉ T.oldLetters := by
    intro x hx a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [legWord ay byB, List.mem_singleton] at ha
      rw [ha]; exact T.strand_notOld _
    · rw [W.hostWord ay byB, List.mem_singleton] at ha
      rw [ha]; exact T.physicalLetters.2.2
  have copyIn : ∀ x ∈ legs (M.vertex e), x ∈ st.1.2.1.map Prod.fst := fun x hx =>
    W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map_of_mem vy))))))
      (x, false) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have physE : ∀ x ∈ legs (M.vertex e), ∀ a ∈ macroWord m₂ x, a.1 ∉ T.oldLetters := by
    intro x hx a ha
    rw [(keeph₂ x (copyIn x hx)).2, macroWord_extendEmpty st.1 W.wf] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((W.copyLegs _ vy).subset hx)
    rw [(W.chains i (List.mem_filter.mp hi).1).1 _ (head_mem_linkLegs _ _), List.mem_singleton] at ha
    rw [ha]; exact T.strand_notOld _
  have rec₀ : WiringWellFormed st.wiring := wiringWellFormed_of_append_left rec
  -- the empty word and the two-leg COPY node of the bare corner of the hub
  obtain ⟨c₁, lr₁⟩ := T.insertHostCopy_carries listOne tsrc st [.empty] (T.L.corner (M.shore e)) (legName (M.name ay))
    (hostIn ay) (hostName (M.name ay)) u₂ rec₀ W.wf _ hn₀ (hostIn' ay byB) ndBy u₂m phys₁ lr
  have o₁ : CarriesOwners T listOne tsrc st (st.afterMove m₂ []) := fun _ ho =>
    T.insertHostCopy_owners listOne tsrc st [.empty] (T.L.corner (M.shore e)) (legName (M.name ay)) (hostIn ay)
      (hostName (M.name ay)) u₂ rec₀ W.wf _ hn₀ (hostIn' ay byB) ndBy u₂m phys₁ ho
  -- the COPY node of the hub listed from the corner of the face
  have rec₁ : WiringWellFormed (st.afterMove m₂ []).wiring := by
    simpa only [MacroState.wiring_afterMove, List.append_nil] using rec₀
  obtain ⟨c₂, lr₂⟩ := T.permCopy_carries listOne tsrc (st.afterMove m₂ []) (legs (M.vertex e))
    (rotateAt (root e) (legs (M.vertex e))) (rotateAt_perm _ _).symm rec₁ wfh₂ X₁ hnh₂ physE lr₁
  have o₂ : CarriesOwners T listOne tsrc (st.afterMove m₂ []) ((st.afterMove m₂ []).afterMove m₃ []) := fun _ ho =>
    T.permCopy_owners listOne tsrc (st.afterMove m₂ []) (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
      (rotateAt_perm _ _).symm rec₁ wfh₂ X₁ hnh₂ physE ho
  -- the pass of the corner of `d`
  have opp₃ : OldOpposite T.oldLetters m₃ := ((F₀.trans Fh).trans Fp).opposite opp
  have oldsOld : ∀ x ∈ (fringe d).flatMap leafOld, ∀ a ∈ macroWord m₃ x, a.1 ∈ T.oldLetters :=
    T.leafOld_old (macroWord m₃) (fringe d) shapes
  have oldsIn : ∀ x ∈ (fringe d).flatMap leafOld, x ∈ m₃.2.1.map Prod.fst := fun x hx => by
    obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx
    exact names₃' x (W.fringe_names dB x (List.mem_flatMap.mpr ⟨f, hf, leafOld_mem_ribbons f x hx'⟩))
  have inputs : ∀ f ∈ fringe d, (f.input, true) ∈ m₃.2.2.flatMap Prod.snd := fun f hf => by
    have hx : f.input ∈ (fringe d).flatMap leafOld := List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_self⟩
    exact (opp₃ f.input (oldsIn _ hx) (oldsOld _ hx)).2
  have hostsOld₃ : ∀ f ∈ fringe d, macroWord m₃ f.hostOut = [(T.L.host,false)] := fun f hf => by
    rw [w₃ _ (W.fringe_names dB _ (List.mem_flatMap.mpr ⟨f,hf,by simp [leafRibbons]⟩))]
    exact W.hostOutWord d dB f hf
  have wh₃ : macroWord m₃ (hostName (M.name d)) = [(T.L.host,false)] := by rw [w₃ _ hdOut]; exact W.hostWord d dB
  have wa₃ : macroWord m₃ (hostIn d) = [(T.L.host,false)] := by rw [w₃ _ hdIn]; exact hostIn' d dB
  have hostsIn₃ : ∀ f ∈ fringe d, macroWord m₃ f.hostIn = [(T.L.host,false)] := fun f hf => by
    rcases hostPath_hostIn_outs (fringe d) _ _ (W.paths d dB) f hf with h | h
    · rw [h]; exact wh₃
    · obtain ⟨g, hg, hgo⟩ := List.mem_map.mp h
      rw [← hgo]; exact hostsOld₃ g hg
  have cw₃ : ChainWords (macroWord m₃) T.oldLetters T.letterPath (T.L.strand sd) (root d) (stem d) := by
    have c := W.chains d dB
    exact ⟨fun x hx => by rw [w₃ x (W.stemNames dB x (List.mem_append_left _ hx))]; exact c.1 x hx, fun l hl => by
      rw [w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))),
        w₃ _ (W.stemNames dB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))]
      exact c.2 l hl⟩
  have tmpNe : ∀ j, sweepName b 1 (3 + j) ≠ sweepName b 0 1 ∧ sweepName b 1 (3 + j) ≠ sweepName b 0 2 ∧
      sweepName b 1 (3 + j) ≠ sweepName b 0 0 ∧ ∀ x ∈ (fringe d).flatMap leafOld, sweepName b 1 (3 + j) ≠ σ x :=
    fun j => ⟨fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun h => by have := (sweepName_injective b h).1; omega,
      fun x _ h => by have := (sweepName_injective b h).1; omega⟩
  obtain ⟨rep₄, off₄⟩ := F₁.replays Lw lr₂.replays (fun x ⟨k, j, h⟩ => by rw [h]; exact emptyL k j)
  obtain ⟨⟨c₃, lr₃⟩, o₃⟩ := T.passOpt_carriesOwners listOne tsrc ((st.afterMove m₂ []).afterMove m₃ []) sd σ
    (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d)) (sweepName b 0 0)
    (sweepName b 0 1) (sweepName b 0 2) st.1.1.length (fun j => sweepName b 1 (3 + j)) _ wf₂ hn₃ (W.paths d dB) ndPath
    shapes hostsOld₃ hostsIn₃ wh₃ wa₃ ℓOld aOld freshNew ndFresh (cw₃.1 _ (linkEnd_mem _ _)) empty₃ len₃
    (fun x hx => mates _ (oldsOld x hx))
    (fun a c h => by
      have := (sweepName_injective b (show sweepName b 1 (3 + a) = sweepName b 1 (3 + c) from h)).2
      omega)
    new1 tmpNe (show WiringWellFormed (((st.wiring ++ []) ++ []) ++ P) by simp only [List.append_nil]; exact rec)
    inputs lr₂ (fun j => emptyL 1 (3 + j)) (emptyL 0 1) (emptyL 0 2) (fun x _ => emptyL 0 _) rep₄
  have e₅ : ((st.afterMove m₂ []).afterMove m₃ []).afterMove
      (T.passOpt ((st.afterMove m₂ []).afterMove m₃ []).1 sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d)
        (hostIn e) (hostName (M.name d)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length)
      (if fringe d = [] then [] else passEvents
        (fun x => (macroWord ((st.afterMove m₂ []).afterMove m₃ []).1 x).length)
        (fun j => sweepName b 1 (3 + j)) σ (fringe d) (sweepName b 0 1) (sweepName b 0 2)) =
      st.afterMove m₄ P := by
    rw [MacroState.afterMove_afterMove, MacroState.afterMove_afterMove, List.nil_append, List.nil_append]
    rfl
  exact ⟨⟨(c₁.trans (c₂.trans c₃)).of_eq e₅, lr₃.of_eq e₅, fun k j h => off₄ _ ⟨k, j, rfl, h⟩⟩,
    (CarriesOwners.trans c₁ o₁ (CarriesOwners.trans c₂ o₂ o₃)).of_eq e₅⟩

/-- **The preparation of the leaf at a black leaf petal carries the labels on states whose strips carry equal
replays, keeps the replay facts and carries the owner labels** (Lemmas 14.7, 14.9, 14.23 and 14.34): after the
pass stage, the contraction of the chain on the stem of `d` and the strip on the empty word, with no event. -/
theorem tag2_leafCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) (P : List WiringEvent) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₂ := T.insertHostCopy (st.1.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay))
      (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    WiringWellFormed (st.wiring ++ P) →
    ∀ {Lw : ℕ → LabelledWord}, LabelReplay T (st.afterMove m₄ P) Lw → Lw (sweepName b 1 1) = [] →
      Lw (sweepName b 1 2) = [] →
      (CarriesLabelsOn T listOne tsrc (st.afterMove m₄ P)
          ((st.afterMove m₄ P).afterMove (T.leafPrepare m₄ sd (root d) La b 1 st.1.1.length) []) ∧
        LabelReplay T ((st.afterMove m₄ P).afterMove (T.leafPrepare m₄ sd (root d) La b 1 st.1.1.length) []) Lw) ∧
      CarriesOwners T listOne tsrc (st.afterMove m₄ P)
        ((st.afterMove m₄ P).afterMove (T.leafPrepare m₄ sd (root d) La b 1 st.1.1.length) []) := by
  intro e ay sd m₂ m₃ σ m₄ La rec Lw lr f₁ f₂
  set osy := tag1OthersY M legs root d with hosy₀
  set fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hfd₀
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn₀
  obtain ⟨-,wf₄,⟨Z₄,n₄⟩,-,names₄,cw₄,-,-,emp₄,len₄,-,-,-⟩ :=
    T.tag2_passStage M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,inB,vby,-,-,-,-,-,-,-⟩ := blackLeaf_darts T st.1 hostIn legs physical old root stem fringe W d bl hub
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  have dB := mem3 d (by simp)
  have byB := mem3 ay (by simp)
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackLeaf_separation T st.1 hostIn legs physical old root stem fringe W d bl ay
    byB vby hub osy py₂
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name ay)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  have ysNdD : (chainYs (stem d)).Nodup := ysNd d (by simp)
  have cntA : ∀ x, (linkLegs (root d) (stem d)).count x ≤ master.count x := fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have baseD := nodup_inside_outside ndM cntA ysNdD ysOutD
  have oldBelow : ∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x < b := fun x hx =>
    hb x (W.stemNames dB x hx)
  -- the legs and wires of the stem of `d` after the pass
  set G : List ℕ := if fringe d = [] then [] else [sweepName b 0 0] with hG
  set Bs : List ℕ := if fringe d = [] then [] else [sweepName b 0 1,sweepName b 0 2] with hBs
  have legsLa : linkLegs (root d) La = linkLegs (root d) (stem d) ++ G := linkLegs_passLinks _ _ _ _ _ _
  have ysLa : chainYs La = chainYs (stem d) ++ Bs := chainYs_passLinks_eq _ _ _ _ _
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
  have big : ((linkLegs (root d) (stem d) ++ chainYs (stem d)) ++ (G ++ Bs)).Nodup :=
    List.nodup_append.mpr ⟨baseD,ndN,fun a ha c hc h => by
      subst h
      have := newN a hc
      have := oldBelow a ha
      omega⟩
  have nd : (linkLegs (root d) La ++ La.flatMap fun l => [l.1,l.2.1]).Nodup := by
    show (linkLegs (root d) La ++ chainYs La).Nodup
    rw [legsLa,ysLa]
    exact nodup_of_count_le big fun x => by simp only [List.count_append]; omega
  have fresh₄ : ∀ x ∈ m₄.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 1 ∧ x = sweepName b k' j := fun x hx =>
    (names₄ x hx).imp_right fun ⟨j,h⟩ => ⟨0,j,by omega,h⟩
  -- the nodes kept by the merge of the wires
  set E' := copyNode T.L (root e :: root ay :: osy) ::
    (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
      (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
          (sweepName b 0 4) (hostName (M.name ay)) ::
        cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
          ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)))) with hE'
  have fix : ∀ v ∈ E', renameNode (mergeRename (chainPairs La)) v = v :=
    T.tag2_leafFix M st.1 hostIn legs physical old root stem fringe W d bl hub b hb hry
  have mapE : E'.map (renameNode (mergeRename (chainPairs La))) = E' :=
    (List.map_congr_left fix).trans (List.map_id E')
  have n₄' : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++ (E' ++ Z₄)) := by
    refine n₄.trans ?_
    rw [hE']
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  -- the corner of `d` after the pass, apart from the `Y` ribbons of the stem of the leaf
  obtain ⟨-,-,-,-,fe,-⟩ := blackLeaf_darts T st.1 hostIn legs physical old root stem fringe W d bl hub
  have eB := mem3 e (by simp)
  have fe' : M.face e = d := fe
  have cornerIn : ∀ i ∈ M.blackDarts, hostIn i ∈ st.1.2.1.map Prod.fst ∧ hostName (M.name i) ∈ st.1.2.1.map Prod.fst :=
    fun i hi => ⟨W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
        (hostIn i,false) (by simp [cornerNode]),
      W.wf.ports _ (W.nodes.symm.subset (by
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem hi))))))
        (hostName (M.name i),false) (by simp [cornerNode])⟩
  have hdK : hostIn d ∈ master := by
    have pe := W.paths e eB
    rw [fe'] at pe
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
  have vInK : vIn ∈ master ∧ vIn < b := by
    by_cases hfd₀ : fringe d = []
    · have : vIn = hostIn d := by simp [hvIn₀,passIn,hfd₀]
      rw [this]; exact ⟨hdK,hb _ (cornerIn d dB).1⟩
    · have : vIn = hostName (M.name d) := by simp [hvIn₀,passIn,hfd₀]
      rw [this]; exact ⟨by simp [hmaster],hb _ (cornerIn d dB).2⟩
  have heB : hostIn e < b := hb _ (cornerIn e eB).1
  have notBs : ∀ x, x < b → x ∉ Bs := fun x hx hB => by
    rw [hBs] at hB; split_ifs at hB
    · exact absurd hB List.not_mem_nil
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hB
      rcases hB with h | h
      · have := sweepName_ge b 0 1; omega
      · have := sweepName_ge b 0 2; omega
  have hC : ∀ n ∈ (cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e)).2.map Prod.fst,
      n ∉ chainYs La := by
    intro n hn hy
    simp only [cornerNode,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact (List.nodup_append.mp nd).2.2 _ (linkEnd_mem _ _) _ hy rfl
    · rw [ysLa] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ysOutD _ hy vInK.1
      · exact notBs _ vInK.2 hy
    · rw [ysLa] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact ysOutD _ hy heK
      · exact notBs _ heB hy
  have hnC : m₄.2.2.Perm ((copyNode T.L [root d] :: linkNodes (T.strip sd) (root d) La) ++
      (cornerNode (T.L.corner sd) (linkEnd (root d) La) vIn (hostIn e) ::
        (copyNode T.L (root e :: root ay :: osy) ::
          (linkNodes (T.strip (M.shore e)) (root e) (stem e) ++ linkNodes (T.strip (M.shore e)) (root ay) (stem ay) ++
            (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
              ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T)))) ++ Z₄))) := by
    refine n₄'.trans ?_
    rw [hE',List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  exact T.leafPrepare_carriesOwners listOne tsrc (st.afterMove m₄ P) wf₄ sd (root d) La _ b 1 st.1.1.length hnC nd
    cw₄ fresh₄ emp₄ len₄ rec lr f₁ f₂

/-- **The preparation of the hub at a black leaf petal carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.7, 14.9, 14.23 and 14.34): after the pass stage and the preparation of the leaf, the strip on
the empty word and the two clearings at the hub, as at the endpoint `y` of the black bigon. -/
theorem tag2_yCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d) (P : List WiringEvent) :
    let e := M.face d
    let ay := M.rot (M.rot e)
    let sd := M.shore d
    let m₂ := T.insertHostCopy (st.1.extendWords [.empty]) (T.L.corner (M.shore e)) (legName (M.name ay))
      (hostIn ay) (hostName (M.name ay)) (sweepName b 0 4)
    let m₃ := T.permCopy m₂ (legs (M.vertex e)) (rotateAt (root e) (legs (M.vertex e)))
    let σ := passName b 0 5 ((fringe d).flatMap leafOld)
    let m₄ := T.passOpt m₃ sd σ (fringe d) (linkEnd (root d) (stem d)) (hostIn d) (hostIn e) (hostName (M.name d))
      (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) st.1.1.length
    let La := passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)
    let se := M.shore e
    let osy := tag1OthersY M legs root d
    let m₅ := T.leafPrepare m₄ sd (root d) La b 1 st.1.1.length
    let m₈ := T.sideBY (T.sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 st.1.1.length) se
      (linkEnd (root e) (stem e)) (sweepName b 5 (2 * osy.length + 1))
      (((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse)
      ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay) b 6
      st.1.1.length
    let Q := clearStepEventsRev (T.insertStrip m₅ se (root e) (sweepName b 4 0) (sweepName b 4 1) (sweepName b 4 2)
        st.1.1.length (root ay :: osy)) b 5 (root ay :: osy)
        ((sweepName b 4 1,sweepName b 4 2,root e,false) :: stem e) ++
      clearStepEventsRev (T.sideA m₅ se (root e) (root ay :: osy) (stem e) b 4 st.1.1.length) b 6
        (((clearChain b 5 osy.reverse 0).map (·.2.1)).reverse ++ [linkEnd (root e) (stem e)])
        ((sweepName b 5 (2 * osy.length),sweepName b 5 (2 * osy.length + 2),root ay,false) :: stem ay)
    WiringWellFormed (((st.wiring ++ P) ++ []) ++ Q) →
    ∀ {Lw : ℕ → LabelledWord}, LabelReplay T ((st.afterMove m₄ P).afterMove m₅ []) Lw →
      Lw (sweepName b 4 1) = [] → Lw (sweepName b 4 2) = [] → (∀ k' j, 4 < k' → Lw (sweepName b k' j) = []) →
      (CarriesLabels T listOne tsrc ((st.afterMove m₄ P).afterMove m₅ [])
          (((st.afterMove m₄ P).afterMove m₅ []).afterMove m₈ Q) ∧
        LabelReplay T (((st.afterMove m₄ P).afterMove m₅ []).afterMove m₈ Q) (replayRecord Lw Q) ∧
        ∀ x, (∀ k' j, 4 < k' → k' ≤ 4 + 2 → x ≠ sweepName b k' j) → replayRecord Lw Q x = Lw x) ∧
      CarriesOwners T listOne tsrc ((st.afterMove m₄ P).afterMove m₅ [])
        (((st.afterMove m₄ P).afterMove m₅ []).afterMove m₈ Q) := by
  intro e ay sd m₂ m₃ σ m₄ La se osy m₅ m₈ Q rec Lw lr f₁ f₂ emptyL
  set fd := shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) with hfd₀
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn₀
  set V := leafSide (root d) La b 1 with hV₀
  have he : e = M.face d := rfl
  have hby : ay = M.rot (M.rot (M.face d)) := rfl
  have hsd : sd = M.shore d := rfl
  have hse : se = M.shore (M.face d) := rfl
  have hosy : osy = tag1OthersY M legs root d := rfl
  have hLa' : La = passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) := rfl
  have hvIn : vIn = passIn (fringe d) (hostIn d) (hostName (M.name d)) := rfl
  have hσ : σ = passName b 0 5 ((fringe d).flatMap leafOld) := rfl
  have hfd' : fd = shiftPath (hostIn d) (hostName (M.name d)) ((fringe d).map (renameLeaf σ)) := rfl
  have hV : V = leafSide (root d) La b 1 := rfl
  obtain ⟨-,-,-,keep₄,-,-,-,-,emp₄,len₄,-,-,-⟩ :=
    T.tag2_passStage M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,wf₅,⟨Z₅,n₅⟩,keep₅,fresh₅,-,prog₅,-⟩ :=
    T.tag2_leafStage M st.1 hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have emp₅ : m₅.1.word st.1.1.length = [] := by rw [prog₅]; exact emp₄
  have len₅ : st.1.1.length < m₅.1.length := by rw [prog₅]; exact len₄
  obtain ⟨-,inB,vby,vde,-,-,sby,-,vy,-⟩ := blackLeaf_darts T st.1 hostIn legs physical old root stem fringe W d bl hub
  have mem3 : ∀ i ∈ [d,e,ay], i ∈ M.blackDarts := inB
  have dB := mem3 d (by simp)
  have eB := mem3 e (by simp)
  have byB := mem3 ay (by simp)
  have say : M.shore ay = M.shore e := sby
  have hry' : rotateAt (root e) (legs (M.vertex e)) = root e :: root ay :: osy := hry
  have py₂ : (legs (M.vertex e)).Perm (root e :: root ay :: osy) := by
    have p := (rotateAt_perm (root e) (legs (M.vertex e))).symm
    rw [hry'] at p
    exact p
  obtain ⟨-,ndM,ysOut,-,ysNd,-,-,-⟩ := blackLeaf_separation T st.1 hostIn legs physical old root stem fringe W d bl ay
    byB vby hub osy py₂
  have osyIn : ∀ x ∈ osy, x ∈ legs (M.vertex e) := fun x hx =>
    py₂.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  set master := linkLegs (root d) (stem d) ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ osy ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name e) :: (fringe e).map FringeLeaf.hostOut) ++ [hostName (M.name ay)] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++ ((fringe e).flatMap fun f => linkLegs f.leg f.links)
    with hmaster
  have ysOutD : ∀ y ∈ chainYs (stem d), y ∉ master := ysOut d (by simp)
  have ysOutE : ∀ y ∈ chainYs (stem e), y ∉ master := ysOut e (List.mem_cons_of_mem _ List.mem_cons_self)
  have ysOutBy : ∀ y ∈ chainYs (stem ay), y ∉ master := ysOut ay (by simp)
  have cntA : ∀ x, (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay)).count x ≤ master.count x :=
    fun x => by simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndL₁ : (osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay)).Nodup :=
    nodup_of_count_le (nodup_inside_outside ndM cntA (ysNd e (List.mem_cons_of_mem _ List.mem_cons_self)) ysOutE)
      fun x => by
      simp only [List.count_append]; omega
  have ndL₂ : (osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay) ++ chainYs (stem ay)).Nodup :=
    nodup_inside_outside ndM cntA (ysNd ay (by simp)) ysOutBy
  -- the ribbons at the hub keep their words through the pass and the preparation of the leaf
  set PD := hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
    (fringe d).flatMap fun f => linkLegs f.leg f.links) ++ linkLegs (root d) (stem d) with hPD
  have cntX : ∀ x, ((osy ++ linkLegs (root e) (stem e) ++ linkLegs (root ay) (stem ay)) ++ PD).count x ≤
      master.count x := fun x => by
    simp only [hPD,hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have ndX := nodup_of_count_le ndM cntX
  have PDm : ∀ x ∈ PD, x ∈ master := fun x hx => by
    have c := cntX x
    have : 1 ≤ PD.count x := one_le_count hx
    rw [List.count_append] at c
    exact List.count_pos_iff.mp (by omega)
  have yNames : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∈ st.1.2.1.map Prod.fst := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact W.copy_leg_names vy x (osyIn x hx)
    · exact W.stemNames eB x (List.mem_append_left _ hx)
    · exact W.stemNames eB x (List.mem_append_right _ hx)
    · exact W.stemNames byB x (List.mem_append_left _ hx)
    · exact W.stemNames byB x (List.mem_append_right _ hx)
  have notPD : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∉ PD := by
    intro x hx hP
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact ysOutE x hx (PDm x hP)
    · exact List.disjoint_of_nodup_append ndX (by simp [hx]) hP
    · exact ysOutBy x hx (PDm x hP)
  have notYd : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∉ chainYs (stem d) := by
    intro x hx hY
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact W.stemsApart e eB d dB (Ne.symm vde) x hx hY
    · exact ysOutD x hY (by simp only [hmaster,List.mem_append,hx,true_or,or_true])
    · exact W.stemsApart ay byB d dB (by rw [vby]; exact Ne.symm vde) x hx hY
  -- the legs and wires of the stem of `d` merged at the preparation of the leaf
  have legsLa : ∀ x ∈ linkLegs (root d) La, x ∈ linkLegs (root d) (stem d) ∨ x = sweepName b 0 0 := fun x hx =>
    mem_linkLegs_passLinks hx
  have sndLa : ∀ x ∈ (chainPairs La).map Prod.snd, x ∈ chainYs (stem d) ∨ x = sweepName b 0 2 := by
    intro x hx
    simp only [chainPairs,List.map_map,Function.comp_def,List.mem_map] at hx
    obtain ⟨l,hl,rfl⟩ := hx
    simp only [La,passLinks] at hl
    split_ifs at hl with hfd
    · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · exact Or.inl (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl
        rw [hl]
        exact Or.inr rfl
  have keepY : ∀ x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay), x ∈ m₅.2.1.map Prod.fst ∧ macroWord m₅ x = macroWord st.1 x := by
    intro x hx
    have xm := yNames x hx
    have np := notPD x hx
    have k₄ := keep₄ x xm (fun h => np (by
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (pathInternal_mem (fringe d) h |>.elim
          (fun h => List.mem_append_left _ h) (fun h => List.mem_append_right _ h)))))
    have k₅ := keep₅ x k₄.1
      (fun h => by
        rcases legsLa x (List.dropLast_subset _ h) with h | h
        · exact np (List.mem_append_right _ h)
        · have := hb x xm; have := sweepName_ge b 0 0; omega)
      (fun h => by
        rcases sndLa x h with h | h
        · exact notYd x hx h
        · have := hb x xm; have := sweepName_ge b 0 2; omega)
    exact ⟨k₅.1,k₅.2.trans k₄.2⟩
  have mOs : ∀ x ∈ osy, x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++ linkLegs (root ay) (stem ay) ++
      chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have mLe : ∀ x ∈ linkLegs (root e) (stem e), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have mYe : ∀ x ∈ chainYs (stem e), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  have mLb : ∀ x ∈ linkLegs (root ay) (stem ay), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h =>
    List.mem_append_left _ (List.mem_append_right _ h)
  have mYb : ∀ x ∈ chainYs (stem ay), x ∈ osy ++ linkLegs (root e) (stem e) ++ chainYs (stem e) ++
      linkLegs (root ay) (stem ay) ++ chainYs (stem ay) := fun x h => List.mem_append_right _ h
  have cwA : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand se) (root e) (stem e) := by
    have c := W.chains e eB
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLe x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem e) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYe _ y₁)).2,(keepY _ (mYe _ y₂)).2]; exact c.2 l hl
  have cwB : ChainWords (macroWord m₅) T.oldLetters T.letterPath (T.L.strand se) (root ay) (stem ay) := by
    have c := W.chains ay byB
    rw [say] at c
    refine ⟨fun x hx => ?_,fun l hl => ?_⟩
    · rw [(keepY x (mLb x hx)).2]; exact c.1 x hx
    · have y₁ : l.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      have y₂ : l.2.1 ∈ chainYs (stem ay) := List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [(keepY _ (mYb _ y₂)).2,(keepY _ (mYb _ y₁)).2]; exact c.2 l hl
  have wO : ∀ o ∈ osy, macroWord m₅ o = [(T.L.strand se,false)] := fun o ho => by
    rw [(keepY o (mOs o ho)).2]
    exact W.copy_leg_word eB o (osyIn o ho)
  have fresh₅' : ∀ x ∈ m₅.2.1.map Prod.fst, x < b ∨ ∃ k' j, k' < 4 ∧ x = sweepName b k' j := fun x hx =>
    (fresh₅ x hx).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
  have hn₅ : m₅.2.2.Perm ((copyNode T.L (root e :: root ay :: osy) :: linkNodes (T.strip se) (root e) (stem e)) ++
      (linkNodes (T.strip se) (root ay) (stem ay) ++
        (T.graftSideNodes sd V vIn (hostIn e) ++
          (M.cornerOf T.L hostIn e :: cornerNode (T.L.corner (M.shore e)) (legName (M.name ay))
              (sweepName b 0 4) (hostName (M.name ay)) ::
            ((fringe e).flatMap (FringeLeaf.nodes T) ++ fd.flatMap (FringeLeaf.nodes T) ++ Z₅))))) := by
    refine n₅.trans ?_
    simp only [he,hby,hsd,hse,hosy,hLa',hvIn,hfd',hσ,hV]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc]
    omega
  exact T.sidesY_carriesOwners listOne tsrc ((st.afterMove m₄ P).afterMove m₅ []) wf₅ se (root e) (root ay) osy
    (stem e) (stem ay) _ b 4 st.1.1.length hn₅ ndL₁ ndL₂ cwA cwB wO fresh₅' emp₅ len₅ mates rec lr f₁ f₂ emptyL

/-- **The preparation of the black leaf petal carries the labels on states whose strips carry equal replays, keeps
the replay facts and carries the owner labels** (Lemmas 14.9, 14.23 and 14.34): the pass stage, then the preparations
of the leaf and of the hub, from replay facts whose labelled letters are empty on the names of the move; the labelled
letters stay empty on the names of the steps from `7` on. -/
theorem tag2_prepareCarriesOwners (M : LiveMap) (st : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M st.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ st.1.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (opp : OldOpposite T.oldLetters st.1) {Lw : ℕ → LabelledWord} (lr : LabelReplay T st Lw)
    (emptyL : ∀ k j, Lw (sweepName b k j) = [])
    (rec : WiringWellFormed (st.wiring ++ T.tag2PrepEvents M hostIn legs root stem fringe d b st.1)) :
    (CarriesLabelsOn T listOne tsrc st (st.afterMove (T.tag2Prepare M hostIn legs root stem fringe d b st.1)
        (T.tag2PrepEvents M hostIn legs root stem fringe d b st.1)) ∧
      LabelReplay T (st.afterMove (T.tag2Prepare M hostIn legs root stem fringe d b st.1)
        (T.tag2PrepEvents M hostIn legs root stem fringe d b st.1))
        (replayRecord Lw (T.tag2PrepEvents M hostIn legs root stem fringe d b st.1)) ∧
      ∀ k j, 7 ≤ k →
        replayRecord Lw (T.tag2PrepEvents M hostIn legs root stem fringe d b st.1) (sweepName b k j) = []) ∧
      CarriesOwners T listOne tsrc st (st.afterMove (T.tag2Prepare M hostIn legs root stem fringe d b st.1)
        (T.tag2PrepEvents M hostIn legs root stem fringe d b st.1)) := by
  have F := T.tag2_passCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bl hub b hb mates
    hry opp lr emptyL
  have G := T.tag2_leafCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bl hub b hb mates
    hry
  have H := T.tag2_yCarriesOwners listOne tsrc M st hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  dsimp only at F G H
  unfold tag2PrepEvents at rec ⊢
  unfold tag2Prepare
  dsimp only at rec ⊢
  rw [List.append_assoc, ← List.append_assoc] at rec
  obtain ⟨⟨cP, lrP, eP⟩, oP⟩ := F (wiringWellFormed_of_append_left rec)
  obtain ⟨⟨cX, lrX⟩, oX⟩ := G _ (wiringWellFormed_of_append_left rec) lrP (eP 1 1 (Or.inr ⟨rfl, by omega⟩))
    (eP 1 2 (Or.inr ⟨rfl, by omega⟩))
  obtain ⟨⟨cY, lrY, offY⟩, oY⟩ := H _ (by simpa only [List.append_nil] using rec) lrX (eP 4 1 (Or.inl (by omega)))
    (eP 4 2 (Or.inl (by omega))) (fun k' j h => eP k' j (Or.inl (by omega)))
  refine ⟨⟨((cP.on.trans cX).trans cY.on).of_eq (by
      simp only [MacroState.afterMove_afterMove, List.append_nil, List.append_assoc]), ?_, fun k j hk => ?_⟩,
    (CarriesOwners.trans_on (cP.on.trans cX) (CarriesOwners.trans_on cP.on oP oX) oY).of_eq (by
      simp only [MacroState.afterMove_afterMove, List.append_nil, List.append_assoc])⟩
  · rw [List.append_assoc, replayRecord_append]
    exact lrY.of_eq (by simp only [MacroState.afterMove_afterMove, List.append_nil, List.append_assoc])
  · rw [List.append_assoc, replayRecord_append, offY _ fun k' j' _ h₂ e => by
      have := (sweepName_injective b e).1; omega]
    exact eP k j (Or.inl (by omega))

end ReplayTable

end SymPlGH.Record.Direct
