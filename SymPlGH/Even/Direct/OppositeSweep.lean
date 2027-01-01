module

public import SymPlGH.Even.Direct.OppositePass

/-!
# The two ends of the old ribbons through the steps of the black bigon move

Lemmas 14.7, 14.9 and 14.23. The steps proper to the black
bigon move keep every ribbon of old letters with a port of each flag: the deletion of the face, the two halves of the
preparation of an endpoint (`sideA_opposite`, `sideBX_opposite`, `sideBY_opposite`, `sidesX_opposite`,
`sidesY_opposite`), the clearing of the one strip of a side (`clearSide_opposite`), and the plane slides
(`slideAfterPlane_opposite`, `slideBeforePlane_opposite`): the moved leaf keeps the ports of its old ribbons, the strip
of the visit is cut into two strips whose middle wire has both ends, and the ribbons renamed by the slide carry letters
that are not old. By induction along the interval the sweep keeps them (`sweep_opposite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The host ribbons of a fringe leaf are unflagged ports of its corner. -/
theorem leaf_host_ports (f : FringeLeaf) :
    (f.hostIn,false) ∈ (FringeLeaf.nodes T f).flatMap Prod.snd ∧
      (f.hostOut,false) ∈ (FringeLeaf.nodes T f).flatMap Prod.snd := by
  have hv : cornerNode (T.L.corner f.shore) (linkEnd f.leg f.links) f.hostIn f.hostOut ∈ FringeLeaf.nodes T f := by
    simp [FringeLeaf.nodes]
  exact ⟨List.mem_flatMap.mpr ⟨_,hv,by simp [cornerNode]⟩,List.mem_flatMap.mpr ⟨_,hv,by simp [cornerNode]⟩⟩

/-- The crossings of a leaf with one more strip at the end of its chain contain the crossings of the leaf, the first
`Y` ribbon of the new strip flagged and the second unflagged. -/
theorem leafCrossings_extend (input : ℕ) (links : List StripLink) (l : StripLink) :
    (∀ c ∈ leafCrossings input links, c ∈ leafCrossings input (links ++ [l])) ∧
      (l.1,true) ∈ leafCrossings input (links ++ [l]) ∧ (l.2.1,false) ∈ leafCrossings input (links ++ [l]) := by
  rw [leafCrossings_append_single]
  exact ⟨fun c hc => List.mem_cons_of_mem _ (List.mem_append_left _ hc),List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- **The plane slide of a leaf after the corner of `A` keeps the two ends of the old ribbons**
(Section 14): the cut piece `y_m` of the wire of `A` has both ends, at the strip of `A` and at the
new strip of the leaf.
-/
theorem slideAfterPlane_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (sub : (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hmid) (fout : f.hostOut = hout)
    (nd : (nA :: rB :: ℓA :: ym :: b₀ :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wI : ∀ e ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  have ndF : ((slideFresh m f nA rB ℓA ym y₁ b₀ hmid g).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nd
  have node : ∀ v ∈ T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others, ∀ q ∈ v.2,
      q ∈ (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd :=
    fun v hv q hq => List.mem_flatMap.mpr ⟨v,hv,hq⟩
  have nCopy : copyNode T.L (nA :: rB :: others) ∈
      T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesAfterPlane
    exact List.mem_cons_self
  have nStrip : stripNode (T.strip s) ℓA ym y₂ nA ∈
      T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesAfterPlane
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have nA' : cornerNode (T.L.corner s) ℓA hin hout ∈
      T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesAfterPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have nB : cornerNode (T.L.corner s) rB b₀ bout ∈
      T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesAfterPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _))))
  have leaf : ∀ p ∈ (FringeLeaf.nodes T (slideLeafBefore f y₁ ym g bin b₀)).flatMap Prod.snd,
      p ∈ (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd := by
    intro p hp
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
    refine node v ?_ p hp
    unfold slideNewNodesAfterPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hv)))
  have cross : ∀ c ∈ leafCrossings f.input (f.links ++ [(y₁,ym,g,true)]),
      (c.1,!c.2) ∈ (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd :=
    fun c hc => leaf _ (T.leafNode_crossPorts (slideLeafBefore f y₁ ym g bin b₀) c hc)
  obtain ⟨crossOld,crossY₁,crossYm⟩ := leafCrossings_extend f.input f.links (y₁,ym,g,true)
  have nonOld : ∀ e x, (e,m.address x) ∈ slideFresh m f nA rB ℓA ym y₁ b₀ hmid g →
      (e ∈ m.2.1.map Prod.fst → e ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) →
      (∃ y ∈ macroWord m x, y.1 ∉ T.oldLetters) →
      ∃ y ∈ macroWord (m.replaceRegion (T.slideAfterOld s f ℓA nA rB y₁ y₂ hin hmid bin bout others)
        (T.slideNewNodesAfterPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
        (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh m f nA rB ℓA ym y₁ b₀ hmid g)) e,
        y.1 ∉ T.oldLetters := by
    intro e x mem notKept w
    rw [macroWord_replaceRegion_fresh m _ _ _ _ ndF e _ mem notKept]
    exact w
  unfold slideAfterPlane
  refine OldOpposite.rename_swap ?_ b₀ bin
  refine opp.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · simp only [slideAfterOld,List.flatMap_cons,List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq
    · simp only [copyNode,List.map_cons,List.mem_cons,List.mem_map] at hq
      rcases hq with rfl | rfl | ⟨o,ho,rfl⟩
      · exact absurd List.mem_cons_self hI
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hI
      · exact node _ nCopy _ (by simp [copyNode,ho])
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact cross _ crossY₁
      · exact absurd List.mem_cons_self hI
      · exact node _ nStrip _ (by simp [stripNode])
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact leaf _ (T.leaf_host_ports (slideLeafBefore f y₁ ym g bin b₀)).1
      · exact node _ nB _ (by simp [cornerNode])
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact node _ nA' _ (by simp [cornerNode])
      · exact absurd (by simp) hI
    · rcases T.leafNode_ports f q hq with hl | rfl | rfl | hc
      · exact absurd (by simp [hl]) hI
      · exact absurd (by simp [fin]) hI
      · exact node _ nA' _ (by simp [cornerNode,fout])
      · have := cross _ (crossOld _ hc)
        simpa using this
  · rw [slideFresh_names,linkLegs_append_single] at he
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with h | h | h | h | h | h | h
    · rw [h]
      exact Or.inr (nonOld nA nA (by simp [slideFresh]) (fun _ => by simp) (wI nA (by simp)))
    · rw [h]
      exact Or.inr (nonOld rB rB (by simp [slideFresh]) (fun _ => by simp) (wI rB (by simp)))
    · rw [h]
      exact Or.inr (nonOld ℓA ℓA (by simp [slideFresh]) (fun _ => by simp) (wI ℓA (by simp)))
    · rw [h]
      exact Or.inl ⟨node _ nStrip _ (by simp [stripNode]),cross _ crossYm⟩
    · rw [h]
      exact Or.inr (nonOld b₀ hmid (by simp [slideFresh]) (fun h' => absurd h' b₀New) (wI hmid (by simp)))
    · exact Or.inr (nonOld e e (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
        (fun _ => by simp [h]) (wI e (by simp [h])))
    · rw [h]
      exact Or.inr (nonOld g f.leg (by simp [slideFresh]) (fun h' => absurd h' gNew)
        (wI f.leg (by simp [head_mem_linkLegs])))

/-- **The plane slide of a leaf before the corner of `A` keeps the two ends of the old ribbons**
(Section 14): the cut piece `y_m` of the wire of `A` has both ends, at the strip of `A` and at the
new strip of the leaf.
-/
theorem slideBeforePlane_opposite (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (sub : (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others).Subperm m.2.2)
    (fin : f.hostIn = hin) (fout : f.hostOut = hmid)
    (nd : (nA :: rB :: ℓA :: ym :: b₀ :: (linkLegs f.leg f.links ++ [g])).Nodup)
    (b₀New : b₀ ∉ m.2.1.map Prod.fst) (gNew : g ∉ m.2.1.map Prod.fst)
    (wI : ∀ e ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links, ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  have ndF : ((slideFresh m f nA rB ℓA ym y₂ b₀ hmid g).map Prod.fst).Nodup := by
    rw [slideFresh_names,linkLegs_append_single]
    exact nd
  have node : ∀ v ∈ T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others, ∀ q ∈ v.2,
      q ∈ (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd :=
    fun v hv q hq => List.mem_flatMap.mpr ⟨v,hv,hq⟩
  have nCopy : copyNode T.L (nA :: (others ++ [rB])) ∈
      T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesPlane
    exact List.mem_cons_self
  have nStrip : stripNode (T.strip s) ℓA y₁ ym nA ∈
      T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesPlane
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have nA' : cornerNode (T.L.corner s) ℓA hin hout ∈
      T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have nB : cornerNode (T.L.corner s) rB bin b₀ ∈
      T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others := by
    unfold slideNewNodesPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have leaf : ∀ p ∈ (FringeLeaf.nodes T (slideLeaf f ym y₂ g b₀ bout)).flatMap Prod.snd,
      p ∈ (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd := by
    intro p hp
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hp
    refine node v ?_ p hp
    unfold slideNewNodesPlane
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
  have cross : ∀ c ∈ leafCrossings f.input (f.links ++ [(ym,y₂,g,true)]),
      (c.1,!c.2) ∈ (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others).flatMap Prod.snd :=
    fun c hc => leaf _ (T.leafNode_crossPorts (slideLeaf f ym y₂ g b₀ bout) c hc)
  obtain ⟨crossOld,crossYm,crossY₂⟩ := leafCrossings_extend f.input f.links (ym,y₂,g,true)
  have nonOld : ∀ e x, (e,m.address x) ∈ slideFresh m f nA rB ℓA ym y₂ b₀ hmid g →
      (e ∈ m.2.1.map Prod.fst → e ∈ nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) →
      (∃ y ∈ macroWord m x, y.1 ∉ T.oldLetters) →
      ∃ y ∈ macroWord (m.replaceRegion (T.slideBeforeOldPlane s f ℓA nA rB y₁ y₂ hmid hout bin bout others)
        (T.slideNewNodesPlane s f ℓA nA rB y₁ y₂ ym hin hout bin bout b₀ g others)
        (nA :: rB :: ℓA :: hmid :: linkLegs f.leg f.links) (slideFresh m f nA rB ℓA ym y₂ b₀ hmid g)) e,
        y.1 ∉ T.oldLetters := by
    intro e x mem notKept w
    rw [macroWord_replaceRegion_fresh m _ _ _ _ ndF e _ mem notKept]
    exact w
  unfold slideBeforePlane
  refine OldOpposite.rename_swap ?_ b₀ bout
  refine opp.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · simp only [slideBeforeOldPlane,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
      List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq
    · simp only [copyNode,List.map_cons,List.map_append,List.map_nil,List.mem_cons,List.mem_append,List.mem_map,
        List.not_mem_nil,or_false] at hq
      rcases hq with rfl | ⟨o,ho,rfl⟩ | rfl
      · exact absurd List.mem_cons_self hI
      · exact node _ nCopy _ (by simp [copyNode,ho])
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hI
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact node _ nStrip _ (by simp [stripNode])
      · exact absurd List.mem_cons_self hI
      · exact cross _ crossY₂
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact node _ nB _ (by simp [cornerNode])
      · exact leaf _ (T.leaf_host_ports (slideLeaf f ym y₂ g b₀ bout)).2
    · rcases T.leafNode_ports f q hq with hl | rfl | rfl | hc
      · exact absurd (by simp [hl]) hI
      · exact node _ nA' _ (by simp [cornerNode,fin])
      · exact absurd (by simp [fout]) hI
      · have := cross _ (crossOld _ hc)
        simpa using this
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd (by simp) hI
      · exact absurd (by simp) hI
      · exact node _ nA' _ (by simp [cornerNode])
  · rw [slideFresh_names,linkLegs_append_single] at he
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at he
    rcases he with h | h | h | h | h | h | h
    · rw [h]
      exact Or.inr (nonOld nA nA (by simp [slideFresh]) (fun _ => by simp) (wI nA (by simp)))
    · rw [h]
      exact Or.inr (nonOld rB rB (by simp [slideFresh]) (fun _ => by simp) (wI rB (by simp)))
    · rw [h]
      exact Or.inr (nonOld ℓA ℓA (by simp [slideFresh]) (fun _ => by simp) (wI ℓA (by simp)))
    · rw [h]
      exact Or.inl ⟨cross _ crossYm,node _ nStrip _ (by simp [stripNode])⟩
    · rw [h]
      exact Or.inr (nonOld b₀ hmid (by simp [slideFresh]) (fun h' => absurd h' b₀New) (wI hmid (by simp)))
    · exact Or.inr (nonOld e e (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)))
        (fun _ => by simp [h]) (wI e (by simp [h])))
    · rw [h]
      exact Or.inr (nonOld g f.leg (by simp [slideFresh]) (fun h' => absurd h' gNew)
        (wI f.leg (by simp [head_mem_linkLegs])))

/-! ## The preparation of the endpoints and the clearing of a side -/

/-- **The deletion of a face keeps the two ends of the old ribbons**: its region carries only the corner legs, the
two host ribbons and the legs of the two COPY nodes. -/
theorem oldOpposite_deleteFace (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ)
    (ox oy : List ℕ) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm m.2.2) :
    OldOpposite T.oldLetters (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) := by
  unfold deleteFace
  refine opp.replaceRegion _ _ _ [] sub (fun q hq hI _ => ?_) (fun e he => absurd he List.not_mem_nil)
  have inR' : ∀ o ∈ ox ++ oy, (o,false) ∈ [copyNode T.L ox,copyNode T.L oy].flatMap Prod.snd := by
    intro o ho
    simp only [copyNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_map]
    rcases List.mem_append.mp ho with ho | ho
    · exact Or.inl ⟨o,ho,rfl⟩
    · exact Or.inr ⟨o,ho,rfl⟩
  simp only [deleteFaceNodes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hq
  rcases hq with hq | hq | hq | hq
  · simp only [copyNode,List.map_cons,List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact absurd (by simp) hI
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hq
      exact inR' o (List.mem_append_left _ ho)
  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact absurd (by simp) hI
  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact absurd (by simp) hI
  · simp only [copyNode,List.map_cons,List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact absurd (by simp) hI
    · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hq
      exact inR' o (List.mem_append_right _ ho)

/-- **The second half of the preparation of `x` keeps the two ends of the old ribbons** (Section 14). -/
theorem sideBX_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.sideBX m t ℓ f rest L base K e₀) := by
  have e : linkEnd f L :: (clearChainRev base K (ℓ :: rest)).map (·.2.1) = linkEnd f L ::
      sweepName base K (2 * rest.length + 1) :: ((clearChain base K rest.reverse 0).map (·.2.1)).reverse := by
    rw [clearChainRev_new,List.reverse_cons,clearChain_append_single]
    simp
  unfold sideBX
  refine T.clearRot_opposite m wf t f (ℓ :: (rest ++ [f])) (ℓ :: rest) L Z base K e₀ lne _
    (stepChain_rev base K (ℓ :: rest) (List.cons_ne_nil _ _)) (List.perm_append_singleton f (ℓ :: rest)) hn nd cw wO
    fresh empty helen mates _ (fun x hx => ?_) opp
  rw [e] at hx
  simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
  (first | (clear * -; tauto) | tauto)

/-- **The second half of the preparation of `y` keeps the two ends of the old ribbons** (Section 14). -/
theorem sideBY_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.sideBY m t ℓ f rest L base K e₀) := by
  have pe : (rest ++ [ℓ]).Perm (ℓ :: rest) := List.perm_append_singleton ℓ rest
  have pr : (ℓ :: f :: rest).Perm (f :: (rest ++ [ℓ])) := (List.Perm.swap f ℓ rest).trans (List.Perm.cons f pe.symm)
  have nd' : ((rest ++ [ℓ]) ++ (linkLegs f L ++ chainYs L)).Nodup := (pe.append_right _).nodup_iff.mpr nd
  have e : linkEnd f L :: (clearChainRev base K (rest ++ [ℓ])).map (·.2.1) = linkEnd f L ::
      (((clearChain base K rest.reverse 2).map (·.2.1)).reverse ++ [sweepName base K 1]) := by
    rw [clearChainRev_new,List.reverse_append,List.reverse_singleton,List.singleton_append]
    simp [clearChain]
  unfold sideBY
  refine T.clearRot_opposite m wf t f (ℓ :: f :: rest) (rest ++ [ℓ]) L Z base K e₀ lne _
    (stepChain_rev base K (rest ++ [ℓ]) (by simp)) pr hn nd' cw (fun o ho => wO o (pe.subset ho))
    fresh empty helen mates _ (fun x hx => ?_) opp
  rw [e] at hx
  simp only [List.mem_cons,List.mem_append,List.mem_singleton] at hx ⊢
  (first | (clear * -; tauto) | tauto)

/-- **The first half of the preparation of an endpoint keeps the two ends of the old ribbons** (Section 14):
the strip on the empty word, then the clearing of the stem of the corner of the face. -/
theorem sideA_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (ra : ℕ) (others : List ℕ) (La : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : others ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La) ++ Y))
    (nd : (others ++ linkLegs ra La ++ chainYs La).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.sideA m t ra others La base K e₀) := by
  have inM : ∀ x ∈ portList (copyNode T.L (ra :: others) :: linkNodes (T.strip t) ra La),
      x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have copyIn : ∀ x ∈ ra :: others, x ∈ m.2.1.map Prod.fst := fun x hx =>
    inM x (by rw [portList_cons]; exact List.mem_append_left _ (by simpa [ports_copyNode] using hx))
  have AIn : ∀ x ∈ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · by_cases hL : La = []
      · subst hL; simp only [linkLegs,List.mem_singleton] at hx; rw [hx]; exact copyIn ra List.mem_cons_self
      · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (linkLegs_mem_portList (T.strip t) ra La hL x hx)
        exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
    · obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip t) ra La x hx)
      exact inM x (List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ hv,hp⟩)
  have oldIn : ∀ x ∈ others ++ linkLegs ra La ++ chainYs La, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact copyIn x (List.mem_cons_of_mem _ hx)
    · exact AIn x hx
  have newK : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have nd3 : [sweepName base K 0,sweepName base K 1,sweepName base K 2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true,List.nodup_nil,
      and_true]
    refine ⟨⟨fun h => ?_,fun h => ?_⟩,fun h => ?_⟩ <;> have := (sweepName_injective base h).2 <;> omega
  have wra : macroWord m ra = [(T.L.strand t,false)] := cwA.1 ra (by cases La <;> simp [linkLegs])
  obtain ⟨-,wf₁,n₁,keep₁,names₁,wra',wy,wy',prog₁⟩ := T.insertStrip_spec m wf t ra (sweepName base K 0)
    (sweepName base K 1) (sweepName base K 2) e₀ others (linkNodes (T.strip t) ra La ++ Y) hn wra (fun e he => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl | rfl | rfl <;> exact newK _) nd3 empty helen
  have opp₁ := T.oldOpposite_insertStrip m opp t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀
    others (List.singleton_sublist.mpr (hn.symm.subset (List.mem_append_left _ List.mem_cons_self))).subperm
    ⟨(T.L.strand t,false),by rw [wra']; exact List.mem_singleton_self _,T.strand_notOld t⟩
  set m₁ := T.insertStrip m t ra (sweepName base K 0) (sweepName base K 1) (sweepName base K 2) e₀ others with hm₁
  have hLA : linkNodes (T.strip t) (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) =
      stripNode (T.strip t) ra (sweepName base K 1) (sweepName base K 2) (sweepName base K 0) ::
        linkNodes (T.strip t) ra La := by simp [linkNodes]
  have hn₁ : m₁.2.2.Perm ((copyNode T.L (sweepName base K 0 :: others) :: linkNodes (T.strip t) (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La)) ++ (Y ++
        [bundleNode e₀ e₀ (sweepName base K 2) [],unbundleNode e₀ e₀ (sweepName base K 1) (fun e => e) []])) := by
    refine n₁.trans ?_
    rw [hLA,List.perm_iff_count]; intro v
    simp only [List.cons_append,List.nil_append,List.append_assoc,List.count_append,List.count_cons,List.count_nil]
    omega
  have oldNd : ([sweepName base K 0,sweepName base K 1,sweepName base K 2] ++
      (others ++ linkLegs ra La ++ chainYs La)).Nodup :=
    List.nodup_append.mpr ⟨nd3,nd,fun a ha b hb e => by
      subst e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact newK _ (oldIn _ hb)⟩
  have nd₁ : (others ++ (linkLegs (sweepName base K 0) ((sweepName base K 1,sweepName base K 2,ra,false) :: La) ++
      chainYs ((sweepName base K 1,sweepName base K 2,ra,false) :: La))).Nodup := by
    refine nodup_of_count_le oldNd fun x => ?_
    simp only [linkLegs,chainYs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,List.count_append,
      List.count_cons,List.count_nil]
    omega
  have k₁ : ∀ e ∈ m.2.1.map Prod.fst, macroWord m₁ e = macroWord m e := fun e he => (keep₁ e he).2
  have cw₁ : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand t) (sweepName base K 0)
      ((sweepName base K 1,sweepName base K 2,ra,false) :: La) := by
    refine ⟨fun e he => ?_,fun l hl => ?_⟩
    · rcases List.mem_cons.mp (by simpa [linkLegs] using he) with rfl | he
      · exact wra'
      · rw [k₁ e (AIn e (List.mem_append_left _ he))]; exact cwA.1 e he
    · rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨by rw [wy,wy'],fun a ha => by rw [wy] at ha; simp at ha,by rw [wy]; simp [PathChain]⟩
      · have y₁ := AIn l.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        have y₂ := AIn l.2.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
        rw [k₁ _ y₁,k₁ _ y₂]; exact cwA.2 l hl
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => by
    rw [k₁ o (copyIn o (List.mem_cons_of_mem _ ho))]; exact wO o ho
  have fresh₁ : ∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j := fun e he => by
    rcases names₁ e he with h | h
    · exact (fresh e h).imp_right fun ⟨k',j,hk,h⟩ => ⟨k',j,by omega,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl <;> exact Or.inr ⟨K,_,Nat.lt_succ_self K,rfl⟩
  unfold sideA
  rw [← hm₁]
  exact T.clearChainGen_opposite m₁ wf₁ t (sweepName base K 0) others
    ((sweepName base K 1,sweepName base K 2,ra,false) :: La) _ base (K+1) e₀ (clearChainRev base (K+1) others)
    (stepChain_rev base (K+1) others one) hn₁ nd₁ cw₁ wO₁ fresh₁
    (by rw [prog₁]; exact empty) (by rw [prog₁]; exact helen) opp₁

/-- **The preparation of the endpoint `x` keeps the two ends of the old ribbons** (Section 14). -/
theorem sidesX_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: (os ++ [rb])) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.sideBX (T.sideA m t ra (os ++ [rb]) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) 1) (((clearChain base (K+1) os.reverse 2).map (·.2.1)).reverse)
      ((sweepName base (K+1) 0,sweepName base (K+1) 2,rb,false) :: Lb) base (K+2) e₀) := by
  have nd : ((os ++ [rb]) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ os ++ [rb], macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_append.mp ho with ho | ho
    · exact wO o ho
    · rw [List.mem_singleton.mp ho]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
  have oA := T.sideA_opposite m wf t ra (os ++ [rb]) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀ (by simp) hn nd
    cwA wO' fresh empty helen opp
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAX_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBX_opposite _ wf₅ t (linkEnd ra La) (sweepName base (K+1) 1) _ _ _ base (K+2) e₀ (List.cons_ne_nil _ _)
    n₅ ndOut₅ cwLB wleg₅ fresh₅ emp₅ len₅ mates oA

/-- **The preparation of the endpoint `y` keeps the two ends of the old ribbons** (Section 14). -/
theorem sidesY_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (ra rb : ℕ) (os : List ℕ) (La Lb : List StripLink)
    (Y : List MacroVertex) (base K e₀ : ℕ)
    (hn : m.2.2.Perm ((copyNode T.L (ra :: rb :: os) :: linkNodes (T.strip t) ra La) ++
      (linkNodes (T.strip t) rb Lb ++ Y)))
    (ndL₁ : (os ++ linkLegs ra La ++ chainYs La ++ linkLegs rb Lb).Nodup)
    (ndL₂ : (os ++ linkLegs ra La ++ linkLegs rb Lb ++ chainYs Lb).Nodup)
    (cwA : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) ra La)
    (cwB : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) rb Lb)
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.sideBY (T.sideA m t ra (rb :: os) La base K e₀) t (linkEnd ra La)
      (sweepName base (K+1) (2 * os.length + 1)) (((clearChain base (K+1) os.reverse 0).map (·.2.1)).reverse)
      ((sweepName base (K+1) (2 * os.length),sweepName base (K+1) (2 * os.length + 2),rb,false) :: Lb) base (K+2)
      e₀) := by
  have nd : ((rb :: os) ++ linkLegs ra La ++ chainYs La).Nodup := nodup_of_count_le ndL₁ fun x => by
    rw [linkLegs_eq_cons_tail rb Lb]
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have wO' : ∀ o ∈ rb :: os, macroWord m o = [(T.L.strand t,false)] := fun o ho => by
    rcases List.mem_cons.mp ho with h | ho
    · rw [h]; exact cwB.1 rb (by cases Lb <;> simp [linkLegs])
    · exact wO o ho
  have oA := T.sideA_opposite m wf t ra (rb :: os) La (linkNodes (T.strip t) rb Lb ++ Y) base K e₀
    (List.cons_ne_nil _ _) hn nd cwA wO' fresh empty helen opp
  obtain ⟨-,wf₅,⟨J₅,n₅⟩,-,fresh₅,cwLB,wleg₅,ndOut₅,-,emp₅,len₅⟩ :=
    T.sideAY_spec m wf t ra rb os La Lb Y base K e₀ hn ndL₁ ndL₂ cwA cwB wO fresh empty helen mates
  exact T.sideBY_opposite _ wf₅ t (linkEnd ra La) _ _ _ _ base (K+2) e₀ (List.cons_ne_nil _ _) n₅ ndOut₅ cwLB wleg₅
    fresh₅ emp₅ len₅ mates oA

/-- **The clearing of the one strip of one side keeps the two ends of the old ribbons** (Section 14). -/
theorem clearSide_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (W : SlideSide) (os : List ℕ)
    (Y : List MacroVertex) (base K e₀ : ℕ) (one : os ≠ [])
    (hn : m.2.2.Perm ([copyNode T.L (W.n :: os),stripNode (T.strip t) W.ℓ W.y₁ W.y₂ W.n] ++ Y))
    (nd : (os ++ [W.n,W.ℓ,W.y₁,W.y₂]).Nodup)
    (wℓ : macroWord m W.ℓ = [(T.L.strand t,false)]) (wn : macroWord m W.n = [(T.L.strand t,false)])
    (wO : ∀ o ∈ os, macroWord m o = [(T.L.strand t,false)])
    (wy : macroWord m W.y₂ = macroWord m W.y₁) (oldY : ∀ a ∈ macroWord m W.y₁, a.1 ∈ T.oldLetters)
    (basedY : PathChain T.letterPath 1 (macroWord m W.y₁))
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.clearOpt m t W.n [(W.y₁,W.y₂,W.ℓ,false)] (clearChain base K os 0)
      (sweepName base K 0) (chainOut (sweepName base K 0) (clearChain base K os 0)) e₀) := by
  obtain ⟨nd',cw⟩ := T.clearSide_link m t W os nd wℓ wn wy oldY basedY
  exact T.clearChainGen_opposite m wf t W.n os [(W.y₁,W.y₂,W.ℓ,false)] Y base K e₀
    (clearChain base K os 0) (stepChain_clearChain base K os one) hn nd' cw wO fresh empty helen opp

/-! ## The steps of the sweep -/

/-- **A slide to `U` with its junction keeps the two ends of the old ribbons.** -/
theorem slideAfterJ_opposite (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = s)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.slideAfterJ m s f U uIn base k e₀) := by
  obtain ⟨nd,-,sub⟩ := T.sweepCore_after_data m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T)
  have new := sweepName_not_mem m base k St.fresh
  have nd' : (U.n :: U.r :: U.ℓ :: sweepName base k 0 :: sweepName base k 1 ::
      (linkLegs f.leg f.links ++ [sweepName base k 2])).Nodup := nodup_of_count_le nd fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have wI : ∀ e ∈ U.n :: U.r :: U.ℓ :: f.hostIn :: linkLegs f.leg f.links,
      ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters := fun e he =>
    T.sweepCore_after_notOld m s U _ _ _ uIn vIn f rest base e₀ k X (St.toCore T) e (by
      simp only [List.mem_cons] at he ⊢; (first | (clear * -; tauto) | tauto))
  have o₁ := T.slideAfterPlane_opposite m opp s f U.ℓ U.n U.r U.y₁ U.y₂ (sweepName base k 0) uIn f.hostIn f.hostOut
    U.bin U.bout (sweepName base k 1) (sweepName base k 2) U.others sub rfl rfl nd' (new 1) (new 2) wI
  obtain ⟨C,-⟩ := T.sweepCore_after_next m s U _ _ _ uIn f.hostIn vIn f rest base e₀ k X (St.toCore T) hf
  have p := C.junction_perm T _ _ (slideLeafBefore_perm T f U.y₁ (sweepName base k 0) (sweepName base k 2)
    (sweepName base k 1) U.bin (X.map (renameNode (Equiv.swap (sweepName base k 1) U.bin))))
  exact o₁.junctionAfter _ _ _ _ _ _ e₀ (List.singleton_sublist.mpr (p.symm.subset List.mem_cons_self)).subperm

/-- **A slide to `V` with its junction keeps the two ends of the old ribbons.** -/
theorem slideBeforeJ_opposite (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut f.hostOut (fs ++ [f]) base e₀ (k+1) X) (hf : f.shore = !s)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.slideBeforeJ m s f V uIn f.hostOut base k e₀) := by
  obtain ⟨nd,-,sub⟩ := T.sweepState_before_data m s U V uIn uOut fs f base e₀ (k+1) X St
  have new := sweepName_not_mem m base (k+1) St.fresh
  have nd' : (V.n :: V.r :: V.ℓ :: sweepName base (k+1) 0 :: sweepName base (k+1) 1 ::
      (linkLegs f.leg f.links ++ [sweepName base (k+1) 2])).Nodup := nodup_of_count_le nd fun x => by
    simp only [List.count_cons,List.count_append,List.count_nil]; omega
  have wI : ∀ e ∈ V.n :: V.r :: V.ℓ :: f.hostOut :: linkLegs f.leg f.links,
      ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters := fun e he =>
    T.sweepState_before_notOld m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St e (by
      simp only [List.mem_cons] at he ⊢; (first | (clear * -; tauto) | tauto))
  have o₁ := T.slideBeforePlane_opposite m opp (!s) f V.ℓ V.n V.r V.y₁ V.y₂ (sweepName base (k+1) 0) f.hostIn
    f.hostOut uIn V.bin V.bout (sweepName base (k+1) 1) (sweepName base (k+1) 2) V.others sub rfl rfl nd' (new 1)
    (new 2) wI
  have St' := T.sweepState_before_next m s U V uIn uOut f.hostOut fs f base e₀ (k+1) X St hf
  have p := (St'.toCore T).junction_perm T _ _ (slideLeaf_perm T f (sweepName base (k+1) 0) V.y₂
    (sweepName base (k+1) 2) V.bout (sweepName base (k+1) 1)
    (X.map (renameNode (Equiv.swap (sweepName base (k+1) 1) V.bout))))
  exact o₁.junctionAfter _ _ _ _ _ _ e₀ (List.singleton_sublist.mpr (p.symm.subset List.mem_cons_self)).subperm

/-- **The pass of a leaf of the shore of `V` over the rest of the interval keeps the two ends of the old ribbons.** -/
theorem sweepPass_opposite (m : Macro) (s : Bool) (U V : SlideSide) (uIn vIn : ℕ) (f : FringeLeaf)
    (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn f.hostIn vIn (f :: rest) base e₀ k X) (hf : f.shore = !s)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
      f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀) := by
  unfold passOpt
  split
  · exact opp
  rename_i ne
  obtain ⟨hn,-,-,-,freshNew,ndF⟩ := T.sweepState_pass_data m s U V uIn vIn f rest base e₀ k X St hf
  have hostNot : ∀ e, macroWord m e = [(T.L.host,false)] → ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters :=
    fun e h => ⟨_,by rw [h]; exact List.mem_singleton_self _,T.physicalLetters.2.2⟩
  have strandNot : ∀ (t : Bool) (e : ℕ), macroWord m e = [(T.L.strand t,false)] →
      ∃ x ∈ macroWord m e, x.1 ∉ T.oldLetters :=
    fun t e h => ⟨_,by rw [h]; exact List.mem_singleton_self _,T.strand_notOld t⟩
  refine T.passStep_opposite m St.wf opp (!s) _ rest _ _ _ _ _ _ _ e₀ ne
    ((List.sublist_append_left _ _).subperm.trans hn.symm.subperm) St.path.2 ndF (freshNew _ (by simp))
    (strandNot _ _ ((St.leaves f List.mem_cons_self).1.chain.1 _ (linkEnd_mem _ _))) fun e he => ?_
  rcases List.mem_cons.mp he with h | he
  · rw [h]
    exact hostNot _ (St.leafHosts f List.mem_cons_self)
  · rcases pathInternal_mem rest he with ho | hl
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ho
      exact hostNot _ (St.leafHosts g (List.mem_cons_of_mem _ hg))
    · obtain ⟨g,hg,hl⟩ := List.mem_flatMap.mp hl
      exact strandNot _ _ ((St.leaves g (List.mem_cons_of_mem _ hg)).1.chain.1 e hl)

/-- **The sweep keeps the two ends of the old ribbons** (Section 14). -/
theorem sweep_opposite (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U V : SlideSide) (uIn uOut vIn : ℕ) (X : List MacroVertex),
      fs.length ≤ n → T.SweepState m s U V uIn uOut vIn fs base e₀ k X → OldOpposite T.oldLetters m →
        OldOpposite T.oldLetters (T.sweep s base e₀ n k fs m U V uIn vIn) := by
  intro n
  induction n with
  | zero =>
      intro k fs m U V uIn uOut vIn X _ _ opp
      exact opp
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St opp
      rcases fs with _ | ⟨f,rest⟩
      · exact opp
      have lenRest : rest.length ≤ n := by simpa using len
      obtain ⟨fin,-⟩ := St.path
      subst fin
      by_cases hf : f.shore = s
      · -- a slide to `U`
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn = T.sweep s base e₀ n (k+1) rest
            (T.slideAfterJ m s f U uIn base k e₀) { U with y₁ := sweepName base k 0 } V uIn vIn :=
          T.sweep_after s base e₀ n k f rest m U V uIn vIn hf
        have o₁ := T.slideAfterJ_opposite m s U V uIn vIn f rest base e₀ k X St hf opp
        have St' := T.sweepState_afterJ_next m s U V uIn f.hostIn vIn f rest base e₀ k X St hf
        rw [es]
        exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' o₁
      · -- a pass and a slide to `V`
        have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        set σ₀ : ℕ → ℕ := sweepPassName base k rest with hσ₀
        set m₁ := T.passOpt m (!s) σ₀ rest (linkEnd f.leg f.links) f.hostIn vIn f.hostOut (sweepName base k 3)
          (sweepName base k 4) (sweepName base k 5) e₀ with hm₁
        set f' := passedLeaf rest f (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) vIn with hf'd
        set fs' := shiftPath f.hostIn f.hostOut (rest.map (renameLeaf σ₀)) with hfs'
        have es : T.sweep s base e₀ (n+1) k (f :: rest) m U V uIn vIn =
            T.sweep s base e₀ n (k+2) fs' (T.slideBeforeJ m₁ s f' V uIn vIn base k e₀) U
              { V with y₂ := sweepName base (k+1) 0 } uIn f'.hostIn :=
          T.sweep_pass s base e₀ n k f rest m U V uIn vIn hf
        have o₁ : OldOpposite T.oldLetters m₁ := T.sweepPass_opposite m s U V uIn vIn f rest base e₀ k X St hf' opp
        -- the state after the pass
        obtain ⟨X₁,St₁⟩ : ∃ X₁, T.SweepState m₁ s U V uIn f.hostIn vIn (fs' ++ [f']) base e₀ (k+1) X₁ :=
          T.sweepState_passOpt_next m s U V uIn vIn f rest base e₀ k X St hf' mates
        -- the slide of the passed leaf with its junction
        have o₂ := T.slideBeforeJ_opposite m₁ s U V uIn f.hostIn fs' f' base e₀ k X₁ St₁ hf' o₁
        have yoNew : sweepName base k 0 ∉ m₁.2.1.map Prod.fst :=
          T.sweepState_pass_yoNew m s U V uIn f.hostIn vIn f rest base e₀ k X St
        have St₂ := T.sweepState_beforeJ_next m₁ s U V uIn f.hostIn vIn _ f' base e₀ k _ St₁ hf' yoNew
        have lenFs' : fs'.length ≤ n := by rw [hfs',shiftPath_length,List.length_map]; exact lenRest
        rw [es]
        exact ih (k+2) fs' _ U _ uIn f.hostIn _ _ lenFs' St₂ o₂

end ReplayTable

end SymPlGH.Record.Direct
