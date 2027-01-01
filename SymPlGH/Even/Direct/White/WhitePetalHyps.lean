module

public import SymPlGH.Even.Direct.White.WhitePetalLoopChain
public import SymPlGH.Even.Direct.White.WhitePetalWords
public import SymPlGH.Even.Direct.White.WhitePetalTyped

/-!
# The data of the loop passage of a petal

See Section 14. The hypotheses of the loop
passage on a drawing (`ReplayTable.PetalConnectHyps`: the node layout of the region, the host path of the interval `F`,
the words and the separation of the ribbons of the region, fresh names for the pass and the clearing) give its value,
well-formedness and nodes (`PetalConnectHyps.spec`), its typing (`PetalConnectHyps.typed`) and its words
(`PetalConnectHyps.words`): every ribbon is a ribbon of the drawing with its word, or a ribbon created by the pass or
the clearing with the word of its kind (`ReplayTable.petalConnectNew`).

* `WordsVia.keep_old`, `WordsVia.of_new`.
* `ReplayTable.PetalConnectHyps`, `PetalConnectHyps.spec`, `PetalConnectHyps.typed`, `PetalConnectHyps.names`,
  `PetalConnectHyps.words`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A ribbon of both drawings keeps its word when the created ribbons are new. -/
theorem WordsVia.keep_old {m m' : Macro} {F : ℕ → Word → Prop} (h : WordsVia m m' F)
    (hF : ∀ e w, F e w → e ∉ m.2.1.map Prod.fst) {e : ℕ} (he' : e ∈ m'.2.1.map Prod.fst)
    (he : e ∈ m.2.1.map Prod.fst) : macroWord m' e = macroWord m e := by
  rcases h e he' with ⟨-,hw⟩ | hf
  · exact hw
  · exact absurd he (hF e _ hf)

/-- A ribbon of the new drawing that is not a ribbon of the old one is created, with the word of its kind. -/
theorem WordsVia.of_new {m m' : Macro} {F : ℕ → Word → Prop} (h : WordsVia m m' F) {e : ℕ}
    (he' : e ∈ m'.2.1.map Prod.fst) (he : e ∉ m.2.1.map Prod.fst) : F e (macroWord m' e) := by
  rcases h e he' with ⟨h₁,-⟩ | hf
  · exact absurd h₁ he
  · exact hf

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The data of the loop passage of a petal on a drawing** (Lemma 14.11): the node layout of the region (the corner
of `P_i` with the leaves of the interval `F`, the stem of `P_i`, the COPY node of the hub with the stem of `P_j`, the
corner of `P_j`, the rest `X₀`), the host path of `F`, the words of the region, the separation of its ribbons, fresh
names for the pass and the clearing, and an empty word. -/
structure PetalConnectHyps (m : Macro) (s : Bool) (rx : ℕ) (Lx : List StripLink) (ax hx : ℕ) (fs : List FringeLeaf)
    (bx rb : ℕ) (Ob : List ℕ) (Lb : List StripLink) (hb : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ))
    (Bc Bc' e₀ : ℕ) (X₀ : List MacroVertex) : Prop where
  wf : m.WellFormed
  hn : m.2.2.Perm ((cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)) ++
    (linkNodes (T.strip s) rx Lx ++ ((copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb) ++
      ([cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb] ++ X₀))))
  rxOb : rx ∈ Ob
  path : HostPath hx fs bx
  ndPath : (hx :: fs.flatMap leafRibbons).Nodup
  shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f
  hostsOld : ∀ f ∈ fs, macroWord m f.hostOut = [(T.L.host,false)]
  inputsBased : ∀ f ∈ fs, PathChain T.letterPath 1 (macroWord m f.input)
  wax : macroWord m ax = [(T.L.host,false)]
  whx : macroWord m hx = [(T.L.host,false)]
  wbx : macroWord m bx = [(T.L.host,false)]
  whb : macroWord m hb = [(T.L.host,false)]
  cwx : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rx Lx
  cwb : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand s) rb Lb
  wOb : ∀ o ∈ Ob, macroWord m o = [(T.L.strand s,false)]
  ndb : (Ob ++ (linkLegs rb Lb ++ chainYs Lb)).Nodup
  ndx : ((linkLegs rx Lx).tail ++ chainYs Lx).Nodup
  phys : (Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ (ax :: hx :: fs.flatMap leafRibbons ++ [hb])).Nodup
  ysPhys : ∀ y ∈ chainYs Lx ++ chainYs Lb,
    y ∉ Ob ++ linkLegs rb Lb ++ (linkLegs rx Lx).tail ++ hx :: pathInternal fs
  fresh : ((fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb))).Nodup
  freshOut : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'] ++ (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)),
    x ∉ m.2.1.map Prod.fst
  tbO : tb.map (·.1) = Ob
  tbOut : chainOut Bc tb = Bc'
  empty : m.1.word e₀ = []
  helen : e₀ < m.1.length

variable {T} {m : Macro} {s : Bool} {rx : ℕ} {Lx : List StripLink} {ax hx : ℕ} {fs : List FringeLeaf} {bx rb : ℕ}
  {Ob : List ℕ} {Lb : List StripLink} {hb : ℕ} {σ : ℕ → ℕ} {g B B' : ℕ} {tb : List (ℕ × ℕ × ℕ)} {Bc Bc' e₀ : ℕ}
  {X₀ : List MacroVertex}

/-- The value, well-formedness and nodes of the loop passage. -/
theorem PetalConnectHyps.spec (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m = macroDenote T.alphabet
        (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) ∧
      (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀).WellFormed ∧
      (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀).2.2.Perm
        (X₀ ++ T.petalLoopNodes m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) :=
  T.petalConnect_spec m H.wf s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀ H.hn H.rxOb H.path H.ndPath
    H.shapes H.hostsOld H.inputsBased H.wax H.whx H.wbx H.whb H.cwx H.cwb H.wOb H.ndb H.ndx H.phys H.ysPhys H.fresh
    H.freshOut H.tbO H.tbOut H.empty H.helen mates

/-- The typing of the route through the loop passage. -/
theorem PetalConnectHyps.typed (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀)
    (R : RouteTyping) (Pone : T.PhysicalOne R)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    TypedStep T R m (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) :=
  T.petalConnect_typed R Pone m H.wf s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀ H.hn H.rxOb H.path
    H.ndPath H.shapes H.hostsOld H.inputsBased H.wax H.whx H.wbx H.whb H.cwx H.cwb H.wOb H.ndb H.ndx H.phys H.ysPhys
    H.fresh H.freshOut H.tbO H.tbOut H.empty H.helen mates

/-- **The ribbons of the region of the loop passage**: the ribbons read by the corner of `P_i` and its leaves, by the
stem of `P_i`, by the hub COPY node with the stem of `P_j` and by the corner of `P_j` are ribbons of the drawing; the
interior of the host path of `F` avoids the hub legs, the stem of `P_j` and its crossings, and the leg `rb` is not
an inner leg of its stem. -/
theorem PetalConnectHyps.names (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀) :
    (∀ e ∈ hx :: pathInternal fs, e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ fs.flatMap leafRibbons, e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ m.2.1.map Prod.fst) ∧
    (∀ e ∈ Ob ++ (linkLegs rb Lb ++ chainYs Lb), e ∈ m.2.1.map Prod.fst) ∧
    ax ∈ m.2.1.map Prod.fst ∧ bx ∈ m.2.1.map Prod.fst ∧ hb ∈ m.2.1.map Prod.fst ∧
    (∀ e ∈ linkLegs rb Lb, e ∉ hx :: pathInternal fs) ∧
    (∀ y ∈ chainYs Lb, y ∉ hx :: pathInternal fs) ∧
    (∀ o ∈ Ob, o ∉ hx :: pathInternal fs) ∧
    rb ∉ (linkLegs rb Lb).tail.dropLast := by
  have PIsub : ∀ e ∈ pathInternal fs, e ∈ fs.flatMap leafRibbons := fun e he => (pathInternal_sublist fs).subset he
  have subA : (cornerNode (T.L.corner s) (linkEnd rx Lx) ax hx :: fs.flatMap (FringeLeaf.nodes T)).Subperm m.2.2 :=
    (List.sublist_append_left _ _).subperm.trans H.hn.symm.subperm
  have subLx : (linkNodes (T.strip s) rx Lx).Subperm m.2.2 :=
    ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).subperm.trans H.hn.symm.subperm
  have subB : (copyNode T.L (rb :: Ob) :: linkNodes (T.strip s) rb Lb).Subperm m.2.2 :=
    (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).subperm.trans H.hn.symm.subperm
  have subCb : [cornerNode (T.L.corner s) (linkEnd rb Lb) bx hb].Subperm m.2.2 :=
    ((((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)).subperm.trans H.hn.symm.subperm
  have namesB := T.stemNames m H.wf s rb Ob Lb subB
  have rxIn : rx ∈ m.2.1.map Prod.fst := namesB rx (List.mem_append_left _ H.rxOb)
  have namesX : ∀ e ∈ linkLegs rx Lx ++ chainYs Lx, e ∈ m.2.1.map Prod.fst := by
    intro e he
    by_cases hl : Lx = []
    · subst hl
      simp only [linkLegs,chainYs,List.flatMap_nil,List.append_nil,List.mem_singleton] at he
      rw [he]; exact rxIn
    · rcases List.mem_append.mp he with h | h
      · exact m.portList_mem H.wf subLx (linkLegs_mem_portList _ _ _ hl e h)
      · exact m.portList_mem H.wf subLx ((linkNodes_portList (T.strip s) rx Lx).symm.subset
          (List.mem_append_right _ (List.mem_append_right _ h)))
  have hxIn : hx ∈ m.2.1.map Prod.fst := m.portList_mem H.wf subA (by simp [portList,cornerNode])
  have axIn : ax ∈ m.2.1.map Prod.fst := m.portList_mem H.wf subA (by simp [portList,cornerNode])
  have bxIn : bx ∈ m.2.1.map Prod.fst := m.portList_mem H.wf subCb (by simp [portList,cornerNode])
  have hbIn : hb ∈ m.2.1.map Prod.fst := m.portList_mem H.wf subCb (by simp [portList,cornerNode])
  have ribIn : ∀ e ∈ fs.flatMap leafRibbons, e ∈ m.2.1.map Prod.fst := by
    intro e he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    refine m.portList_mem H.wf subA ?_
    rw [portList_cons,portList_flatMap]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,leafRibbons_ports T f e he⟩)
  -- the separation of the region
  have dis := List.disjoint_of_nodup_append H.phys
  have lastPath : ∀ e ∈ hx :: pathInternal fs, e ∈ ax :: hx :: fs.flatMap leafRibbons ++ [hb] := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (PIsub e he)))
  have legsBOut : ∀ e ∈ linkLegs rb Lb, e ∉ hx :: pathInternal fs := fun e he h =>
    dis (List.mem_append_left _ (List.mem_append_right _ he)) (lastPath e h)
  have ObOut : ∀ o ∈ Ob, o ∉ hx :: pathInternal fs := fun o ho h =>
    dis (List.mem_append_left _ (List.mem_append_left _ ho)) (lastPath o h)
  have ysBOut : ∀ y ∈ chainYs Lb, y ∉ hx :: pathInternal fs := fun y hy h =>
    H.ysPhys y (List.mem_append_right _ hy) (List.mem_append_right _ h)
  have legsBNd : (linkLegs rb Lb).Nodup := (List.nodup_append.mp (List.nodup_append.mp H.ndb).2.1).1
  have rootOut : rb ∉ (linkLegs rb Lb).tail.dropLast := by
    intro h
    rw [linkLegs_eq_cons_tail] at legsBNd
    exact (List.nodup_cons.mp legsBNd).1 (List.dropLast_subset _ h)
  exact ⟨fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hxIn
      · exact ribIn e (PIsub e he),
    ribIn,namesX,namesB,axIn,bxIn,hbIn,legsBOut,ysBOut,ObOut,rootOut⟩

/-- **The kinds of the ribbons created by the loop passage** (Section 14): a renamed old ribbon of a passed
leaf (the word of its original), the new leg of the pass or a new leg of the clearing (the strand letter), a bundle of
the pass (the concatenated word of the crossings of the path), a bundle or middle of the clearing (the concatenated
word of the crossings of the cleared stem). -/
def petalConnectNew (m : Macro) (s : Bool) (fs : List FringeLeaf) (Lb : List StripLink) (σ : ℕ → ℕ) (g B B' : ℕ)
    (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' : ℕ) (e : ℕ) (w : Word) : Prop :=
  (∃ e' ∈ fs.flatMap leafOld, e = σ e' ∧ w = macroWord m e') ∨
  ((e = g ∨ (Lb ≠ [] ∧ e ∈ tb.map (·.2.1))) ∧ w = [(T.L.strand s,false)]) ∨
  ((e = B ∨ e = B') ∧ w = crossWord (macroWord m) (pathCrossings fs)) ∨
  (Lb ≠ [] ∧ (e = Bc ∨ e = Bc' ∨ e ∈ chainMiddles tb) ∧ w = crossWord (macroWord m) (chainCross Lb))

/-- **The words after the loop passage** (Section 14): every ribbon is a ribbon of the drawing with its word or
a created ribbon with the word of its kind. -/
theorem PetalConnectHyps.words (H : T.PetalConnectHyps m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀ X₀) :
    NamesOK (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀) ∧
      WordsVia m (T.petalConnect m s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb Bc Bc' e₀)
        (T.petalConnectNew m s fs Lb σ g B B' tb Bc Bc') := by
  obtain ⟨inI,ribIn,namesX,namesB,-,-,-,legsBOut,ysBOut,-,rootOut⟩ := H.names
  have FA := List.nodup_append.mp H.fresh
  have freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst := fun x hx =>
    H.freshOut x (List.mem_append_left _ hx)
  have ndOldPath : (hx :: pathInternal fs).Nodup :=
    H.ndPath.sublist (List.Sublist.cons_cons _ (pathInternal_sublist fs))
  have ndPass : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs))).Nodup := by
    have e : (fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hx :: pathInternal fs)) =
        ((fs.flatMap leafOld).map σ ++ [g,B,B']) ++ (hx :: pathInternal fs) := by simp
    rw [e]
    refine List.nodup_append.mpr ⟨FA.1,ndOldPath,fun x hx' y hy exy => ?_⟩
    subst exy
    exact freshNew x hx' (inI x hy)
  have inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst := by
    intro e he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact ribIn e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩)
  have inℓ : linkEnd rx Lx ∈ m.2.1.map Prod.fst := namesX _ (List.mem_append_left _ (linkEnd_mem rx Lx))
  have inRoot : rb ∈ m.2.1.map Prod.fst :=
    namesB rb (List.mem_append_right _ (List.mem_append_left _ (head_mem_linkLegs _ _)))
  have rbPath : rb ∉ hx :: pathInternal fs := legsBOut rb (head_mem_linkLegs _ _)
  have yOf : ∀ l ∈ Lb, linkOuter l ∈ chainYs Lb := fun l hl => by
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have inCross : ∀ e ∈ (chainCross Lb).map Prod.fst, e ∈ m.2.1.map Prod.fst ∧ e ∉ hx :: pathInternal fs := by
    intro e he
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    exact ⟨namesB _ (List.mem_append_right _ (List.mem_append_right _ (yOf l hl))),ysBOut _ (yOf l hl)⟩
  have clearFresh : ∀ x ∈ Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb),
      x ∉ m.2.1.map Prod.fst ∧ x ∉ (fs.flatMap leafOld).map σ ++ [g,B,B'] :=
    fun x hx' => ⟨H.freshOut x (List.mem_append_right _ hx'),fun h => FA.2.2 x h x hx' rfl⟩
  obtain ⟨ok,wv⟩ := T.petalConnect_words m (NamesOK.of_wellFormed H.wf) s rx Lx ax hx fs bx rb Ob Lb hb σ g B B' tb
    Bc Bc' e₀ freshNew ndPass inI inOld inℓ inRoot rbPath rootOut inCross clearFresh FA.2.1
  -- the words after the pass
  set m₁ := T.passOpt m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ with hm₁
  obtain ⟨-,wP⟩ := T.passOpt_words m (NamesOK.of_wellFormed H.wf) s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀ freshNew
    ndPass inI inOld inℓ
  have keepP : ∀ e ∈ m.2.1.map Prod.fst, e ∉ hx :: pathInternal fs → macroWord m₁ e = macroWord m e := by
    intro e he hnot
    refine wP.keep_old (fun e' w h => ?_) ((T.passOpt_names m s σ fs (linkEnd rx Lx) ax bx hx g B B' e₀).1 e he hnot) he
    rcases h with ⟨e'',he'',rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl | rfl,-⟩
    · exact freshNew _ (List.mem_append_left _ (List.mem_map_of_mem he''))
    · exact freshNew _ (by simp)
    · exact freshNew _ (by simp)
    · exact freshNew _ (by simp)
  have crossEq : crossWord (macroWord m₁) (chainCross Lb) = crossWord (macroWord m) (chainCross Lb) :=
    crossWord_congr _ _ _ fun e he => keepP e (inCross e he).1 (inCross e he).2
  have rbWord : macroWord m₁ rb = [(T.L.strand s,false)] := by
    rw [keepP rb inRoot rbPath]
    exact H.cwb.1 rb (head_mem_linkLegs _ _)
  have ℓWord : macroWord m (linkEnd rx Lx) = [(T.L.strand s,false)] := H.cwx.1 _ (linkEnd_mem rx Lx)
  refine ⟨ok,wv.mono fun e w h => ?_⟩
  rcases h with (h | ⟨rfl,hw⟩ | h) | (⟨hL,he,hw⟩ | ⟨hL,he,hw⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨Or.inl rfl,by rw [hw,ℓWord]⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hL,he,by rw [hw,crossEq]⟩))
  · exact Or.inr (Or.inl ⟨Or.inr ⟨hL,he⟩,by rw [hw,rbWord]⟩)

end ReplayTable

end SymPlGH.Record.Direct
