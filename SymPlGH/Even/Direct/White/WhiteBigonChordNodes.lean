module

public import SymPlGH.Even.Direct.White.WhiteBigonChordNext

/-!
# The nodes of the state after the move on a white bigon read as one chord

See Section 14. After the move the nodes of the drawing are the corners
of the live map after the cut (the surviving `P` reading the host ribbon of the deleted `P`, the surviving `Q` the one
of the deleted `Q`, every corner of the segment reading its leg name again), the COPY nodes with the renamed legs (the
vertices of the bigon without the roots of the deleted corners), the physical material with one more strip on every
stem and on every fringe leaf of the segment, and the old nodes: the old nodes of the state but the interior, the
interior writing `e₁`, and the grouping junctions of the unfolded segment (`tag3WriteChord_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The strips of a chain with every name renamed are the renamed strips. -/
theorem linkNodes_renameLink (σ : ℕ → ℕ) (label prev : ℕ) (links : List StripLink) :
    linkNodes label (σ prev) (links.map (renameLink σ)) = (linkNodes label prev links).map (renameNode σ) :=
  (linkNodes_renameAll σ label prev links).symm

/-- The link end of renamed links is the renamed link end. -/
theorem linkEnd_renameLink (σ : ℕ → ℕ) (prev : ℕ) (links : List StripLink) :
    linkEnd (σ prev) (links.map (renameLink σ)) = σ (linkEnd prev links) :=
  linkEnd_renameAll σ prev links

/-- The nodes of a fringe leaf of the segment after the move: its decoder and chain, the new strip, and its corner
reading the new leg. -/
theorem chordLeaf_nodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (base w j : ℕ) (f : FringeLeaf) :
    FringeLeaf.nodes T (chordLeaf base w j f) =
      decoderNode f.decoder f.input f.leg :: (linkNodes (T.strip f.shore) f.leg f.links ++
        [leafStrip base w T j f,leafCorner base T.L j f]) := by
  simp only [FringeLeaf.nodes,chordLeaf,linkNodes_append_single,linkEnd_append_single,leafStrip,leafCorner,
    List.append_assoc,List.singleton_append]

/-- The nodes of a fringe leaf: its decoder and chain, then its corner. -/
theorem fringeLeaf_nodes_split {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (f : FringeLeaf) :
    FringeLeaf.nodes T f = (decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links) ++
      [fringeCorner T.L f] := by
  simp [FringeLeaf.nodes,fringeCorner]


/-- A chain whose names are fixed by a renaming is fixed by it. -/
theorem linkNodes_fixed (σ : ℕ → ℕ) (label prev : ℕ) (links : List StripLink) (hp : σ prev = prev)
    (hl : ∀ l ∈ links, renameLink σ l = l) :
    (linkNodes label prev links).map (renameNode σ) = linkNodes label prev links := by
  rw [← linkNodes_renameLink,hp]
  congr 1
  conv_rhs => rw [← List.map_id links]
  exact List.map_congr_left hl

/-- A fringe leaf whose ribbons are fixed by a renaming is fixed by it. -/
theorem fringeNodes_fixed {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (σ : ℕ → ℕ) (f : FringeLeaf)
    (h : ∀ e ∈ f.hostIn :: ReplayTable.leafRibbons f, σ e = e) :
    (FringeLeaf.nodes T f).map (renameNode σ) = FringeLeaf.nodes T f := by
  have legs : ∀ e ∈ linkLegs f.leg f.links, σ e = e := fun e he =>
    h e (by simp [ReplayTable.leafRibbons,he])
  have ys : ∀ l ∈ f.links, σ l.1 = l.1 ∧ σ l.2.1 = l.2.1 := fun l hl =>
    ⟨h _ (by simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr
      (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))))),
     h _ (by simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inr
      (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))))⟩
  have nexts : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links, l.2.2.1 ∈ linkLegs prev links := by
    intro prev links
    induction links generalizing prev with
    | nil => intro l hl; exact absurd hl List.not_mem_nil
    | cons l' rest ih =>
        intro l hl
        obtain ⟨a,b,c,e⟩ := l'
        simp only [linkLegs]
        rcases List.mem_cons.mp hl with rfl | hl
        · cases rest <;> simp [linkLegs]
        · exact List.mem_cons_of_mem _ (ih c l hl)
  have hl : ∀ l ∈ f.links, renameLink σ l = l := fun l hl' => by
    obtain ⟨y1,y2⟩ := ys l hl'
    have hn := legs _ (nexts f.leg f.links l hl')
    obtain ⟨a,b,c,e⟩ := l
    simp only [renameLink] at y1 y2 hn ⊢
    rw [y1,y2,hn]
  simp only [FringeLeaf.nodes,List.map_cons,List.map_append,List.map_nil]
  rw [linkNodes_fixed σ _ _ _ (legs _ (ReplayTable.head_mem_linkLegs _ _)) hl]
  simp only [decoderNode,renameNode,cornerNode,List.map_cons,List.map_nil]
  rw [h f.input (by simp [ReplayTable.leafRibbons]), legs _ (ReplayTable.head_mem_linkLegs _ _),
      legs _ (ReplayTable.linkEnd_mem _ _),
    h f.hostIn List.mem_cons_self,h f.hostOut (by simp [ReplayTable.leafRibbons])]

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Blocks

variable (M : LiveMap) (hostIn root : ℕ → ℕ) (legs : ℕ → List ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (base d w : ℕ)

/-- The physical material of a black dart: its stem and its fringe leaves. -/
def chordPhys (o : ℕ) : List MacroVertex :=
  linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)

/-- The black darts away from the bigon and the segment. -/
def chordOthers : List ℕ :=
  M.blackDarts.filter fun i => decide (i ∉ M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d)

/-- The vertices away from the bigon. -/
def chordOtherReps : List ℕ :=
  M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.bigonP d),M.vertex (M.bigonQ d)])

/-- The COPY nodes of some vertices, their legs renamed by the move. -/
def chordCopies (vs : List ℕ) : List MacroVertex :=
  vs.map fun v => copyNode T.L ((legs v).map (chordRename M fringe base d))

/-- The renamed stems of the darts of the segment. -/
def chordStemsRen : List MacroVertex :=
  (M.chordDarts d).flatMap fun o =>
    (linkNodes (T.strip (M.shore o)) (root o) (stem o)).map (renameNode (chordRename M fringe base d))

/-- The decoders and chains of the fringe leaves of the segment. -/
def chordDecoders : List MacroVertex :=
  (M.chordDarts d).flatMap fun o => (fringe o).flatMap fun f =>
    decoderNode f.decoder f.input f.leg :: linkNodes (T.strip f.shore) f.leg f.links

/-- The corners of the fringe leaves of the segment. -/
def chordFringeCorners : List MacroVertex := (M.chordDarts d).flatMap fun o => (fringe o).map (fringeCorner T.L)

/-- The new strips on the stems of the darts of the segment. -/
def chordLiveStrips : List MacroVertex :=
  (M.chordDarts d).map fun o => liveStrip M base w T (chordIdx fringe 0 (M.chordDarts d) o) o

/-- The new strips of the fringe leaves of the segment. -/
def chordLeafStrips : List MacroVertex :=
  (M.chordDarts d).flatMap fun o => (fringe o).zipIdx.map fun p =>
    leafStrip base w T (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1

/-- The unfolded corners of the fringe leaves of the segment. -/
def chordLeafCorners : List MacroVertex :=
  (M.chordDarts d).flatMap fun o => (fringe o).zipIdx.map fun p =>
    leafCorner base T.L (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1

/-- The corners of the darts of the run after the surviving `P`. -/
def chordRunCorners : List MacroVertex := (M.chordRun d).map (M.cornerOf T.L hostIn)

/-- The unfolded corners of the fringe leaves of the surviving `P`. -/
def chordFirstLeafCorners : List MacroVertex :=
  (fringe (M.face (M.bigonQ d))).zipIdx.map fun p => leafCorner base T.L (1 + p.2) p.1

/-- The unfolded corners of the fringe leaves of the darts of the run after the surviving `P`. -/
def chordRunLeafCorners : List MacroVertex :=
  (M.chordRun d).flatMap fun o => (fringe o).zipIdx.map fun p =>
    leafCorner base T.L (chordIdx fringe (1 + (fringe (M.face (M.bigonQ d))).length) (M.chordRun d) o + 1 + p.2) p.1

/-- The old region of the move in the prepared drawing. -/
def chordRegionOld (e₁ u w e₃ : ℕ) (Oold : List MacroVertex) : List MacroVertex :=
  segCorners T.L (hostName (M.name (M.face (M.bigonQ d)))) (chordRest M fringe base d) ++
    T.chordOld ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
      ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) Oold
      (chordNamesOf M hostIn root d e₁ u w e₃ base)

/-- The new region of the move. -/
def chordRegionNew (e₁ u w e₃ : ℕ) (Oold : List MacroVertex) (m : Macro) : List MacroVertex :=
  T.chordUnfolded ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
    ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))
    (chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold) (chordNamesOf M hostIn root d e₁ u w e₃ base)
    m.1.length (m.address e₃) (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d)

end Blocks

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The corners of the unfolded segment in the state** (Theorem 14.10): the surviving `P` reads the host ribbon of the
deleted `P`; then the corners of its fringe leaves, reading their new legs; then the corner of every dart of the run
with its fringe leaves, every corner keeping its host ribbons; the last writes the host ribbon of the deleted `Q`. -/
theorem chordSeg_unfoldCorners (base : ℕ) :
    unfoldCorners T.L (hostIn (M.bigonQ d)) (hostIn (M.bigonP d)) ((chordSeg M fringe base d).map SegTerm.xOut) =
      cornerNode (T.L.corner false) (legName (M.name (M.face (M.bigonQ d)))) (hostIn (M.bigonP d))
          (hostName (M.name (M.face (M.bigonQ d)))) ::
        ((fringe (M.face (M.bigonQ d))).zipIdx.map (fun p => leafCorner base T.L (1 + p.2) p.1) ++
          (M.chordRun d).flatMap fun o => M.cornerOf T.L hostIn o ::
            (fringe o).zipIdx.map fun p => leafCorner base T.L
              (chordIdx fringe (1 + (fringe (M.face (M.bigonQ d))).length) (M.chordRun d) o + 1 + p.2) p.1) := by
  have col := W.coloured
  obtain ⟨⟨-,-,-,pSB⟩,⟨-,-,-,spS⟩,-,-⟩ := b.byShore col W.shored
  obtain ⟨q,qpos,Deq,lastF,Dnd,DB,-,-,-⟩ := chordDarts_facts col W.shored b
  set pS := M.face (M.bigonQ d) with hpS
  have runEq : M.chordRun d = (List.range (q - 1)).map fun i => M.face^[i] (M.face pS) := by
    have h : M.chordDarts d = pS :: M.chordRun d := rfl
    rw [Deq,show q = (q - 1) + 1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map] at h
    rw [← (List.cons.inj h).2]
    refine List.map_congr_left fun i _ => ?_
    simp [Function.comp_def,Function.iterate_succ_apply]
  have runFin : M.face^[q - 1] (M.face pS) = M.bigonQ d := by
    rw [← Function.iterate_succ_apply,show (q - 1).succ = q by omega,lastF]
  have pathS := W.paths _ pSB
  have runPaths : ∀ i < q - 1, HostPath (hostName (M.name (M.face^[i] (M.face pS)))) (fringe (M.face^[i] (M.face pS)))
      (hostIn (M.face (M.face^[i] (M.face pS)))) := fun i hi => by
    have mem : M.face^[i] (M.face pS) ∈ M.chordRun d := by
      rw [runEq]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    exact W.paths _ (DB _ (List.mem_cons_of_mem _ mem))
  have runNd : (M.chordRun d).Nodup := (List.nodup_cons.mp (show (pS :: M.chordRun d).Nodup from Dnd)).2
  rw [chordSeg_eq,← hpS]
  by_cases hrest : chordRest M fringe base d = []
  · -- no fringe leaf after the surviving `P` and an empty run
    have hf : fringe pS = [] := by
      unfold chordRest at hrest
      cases h : fringe pS with
      | nil => rfl
      | cons f fs => rw [← hpS,h] at hrest; simp [fringeTerms] at hrest
    have hr : M.chordRun d = [] := by
      unfold chordRest at hrest
      rw [← hpS,hf] at hrest
      simp only [fringeTerms,List.nil_append] at hrest
      cases h : M.chordRun d with
      | nil => rfl
      | cons o run => rw [h] at hrest; simp [chordTerms] at hrest
    have q1 : q = 1 := by
      have := congrArg List.length runEq
      rw [hr] at this
      simp at this
      omega
    rw [hrest,unfoldCorners_single_xOut,hf,hr]
    rw [hf] at pathS
    simp only [HostPath] at pathS
    subst q1
    simp only [Function.iterate_one] at lastF
    rw [lastF] at pathS
    simp [liveTerm,spS,pathS]
  · rw [unfoldCorners_cons_xOut T.L _ _ _ _ hrest]
    simp only [liveTerm,spS]
    congr 1
    unfold chordRest
    rw [← hpS]
    by_cases hr : M.chordRun d = []
    · have q1 : q = 1 := by
        have := congrArg List.length runEq
        rw [hr] at this
        simp at this
        omega
      subst q1
      simp only [Function.iterate_one] at lastF
      have hf : fringe pS ≠ [] := by
        intro hf
        apply hrest
        unfold chordRest
        rw [← hpS,hf,hr]
        simp [fringeTerms,chordTerms]
      rw [hr]
      simp only [chordTerms,List.append_nil,List.flatMap_nil]
      rw [lastF] at pathS
      have := unfoldCorners_fringeTerms_last base T.L 1 _ _ (fringe pS) pathS hf
      rw [this]
    · have ne : chordTerms M fringe base (1 + (fringe pS).length) (M.chordRun d) ≠ [] := by
        cases h : M.chordRun d with
        | nil => exact absurd h hr
        | cons o run => simp [chordTerms]
      rw [unfoldCorners_fringeTerms base T.L 1 _ _ _ (fringe pS) _ pathS ne]
      congr 1
      have := unfoldCorners_chordTerms M fringe base T.L hostIn (q - 1) (1 + (fringe pS).length) (M.face pS)
        runPaths (by rw [← runEq]; exact runNd) (by
          rcases Nat.lt_or_ge 1 q with h | h
          · omega
          · exfalso; apply hr; rw [runEq,show q - 1 = 0 by omega]; rfl)
      rw [runFin,← runEq] at this
      rw [this]
      refine List.flatMap_congr fun o _ => ?_
      simp [LiveMap.cornerOf,LiveMap.cornerLabel_eq]


include W b in
/-- **The renaming of the move fixes the fringe leaves, and the stems of the darts outside the segment.** -/
theorem chord_physFixed (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ o ∈ M.blackDarts, ∀ f ∈ fringe o,
      (FringeLeaf.nodes T f).map (renameNode (chordRename M fringe base d)) = FringeLeaf.nodes T f) ∧
    ∀ o ∈ M.blackDarts, o ∉ M.chordDarts d →
      (linkNodes (T.strip (M.shore o)) (root o) (stem o)).map (renameNode (chordRename M fringe base d)) =
        linkNodes (T.strip (M.shore o)) (root o) (stem o) := by
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  set σ := chordRename M fringe base d with hσ
  -- an old ribbon of the physical material is fixed
  have oldFix : ∀ o ∈ M.blackDarts, ∀ e ∈ shapeOld stem fringe o, e ∈ m.2.1.map Prod.fst → σ e = e :=
    fun o oB e he hn => fixOld e hn (fun hs => sep e hs (List.mem_flatMap.mpr ⟨o,oB,he⟩))
  refine ⟨fun o oB f hf => fringeNodes_fixed T σ f fun e he => ?_,fun o oB oD => ?_⟩
  · have path := W.paths o oB
    rcases List.mem_cons.mp he with rfl | he
    · -- the host ribbon read by the fringe leaf
      have : ∀ (a : ℕ) (fs : List FringeLeaf) (z : ℕ), HostPath a fs z → (a = hostName (M.name o) ∨
          a ∈ (fringe o).map FringeLeaf.hostOut) → fs.Sublist (fringe o) → ∀ g ∈ fs,
          g.hostIn = hostName (M.name o) ∨ g.hostIn ∈ (fringe o).map FringeLeaf.hostOut := by
        intro a fs
        induction fs generalizing a with
        | nil => intro _ _ _ _ g hg; exact absurd hg List.not_mem_nil
        | cons g' fs ih =>
            intro z hp ha sub g hg
            obtain ⟨hin',hp'⟩ := hp
            rcases List.mem_cons.mp hg with rfl | hg
            · rw [hin']; exact ha
            · exact ih g'.hostOut z hp' (Or.inr (List.mem_map_of_mem (sub.subset List.mem_cons_self)))
                ((List.sublist_cons_self _ _).trans sub) g hg
      refine fixSlot _ oB 1 (by omega) _ ?_ (by omega)
      rcases this _ _ _ path (Or.inl rfl) (List.Sublist.refl _) f hf with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    · have hn := W.fringe_names oB e (List.mem_flatMap.mpr ⟨f,hf,he⟩)
      simp only [ReplayTable.leafRibbons,List.mem_cons,List.mem_append] at he
      rcases he with rfl | rfl | he | he
      · exact fixSlot _ oB 1 (by omega) _ (hostOut_slot M fringe hf) (by omega)
      · exact oldFix o oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,by simp [ReplayTable.leafOld]⟩)) hn
      · exact fixSlot _ oB 2 (by omega) _ (List.mem_flatMap.mpr ⟨f,hf,he⟩) (by omega)
      · exact oldFix o oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,by simp [ReplayTable.leafOld,he]⟩)) hn
  · refine linkNodes_fixed σ _ _ _ (fixSlot _ oB 0 (by omega) _ (root_slot M fringe o) (fun _ => oD)) fun l hl => ?_
    have nexts : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links, l.2.2.1 ∈ linkLegs prev links := by
      intro prev links
      induction links generalizing prev with
      | nil => intro l hl; exact absurd hl List.not_mem_nil
      | cons l' rest ih =>
          intro l hl
          obtain ⟨a,b',c,e⟩ := l'
          simp only [linkLegs]
          rcases List.mem_cons.mp hl with rfl | hl
          · cases rest <;> simp [linkLegs]
          · exact List.mem_cons_of_mem _ (ih c l hl)
    have y1 : σ l.1 = l.1 := oldFix o oB _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      (W.stemNames oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))
    have y2 : σ l.2.1 = l.2.1 := oldFix o oB _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))
      (W.stemNames oB _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)))
    have hn := fixSlot _ oB 0 (by omega) _ (nexts (root o) (stem o) l hl) (fun _ => oD)
    obtain ⟨a,b',c,e⟩ := l
    simp only [renameLink] at y1 y2 hn ⊢
    rw [y1,y2,hn]

include W b in
/-- **The physical material after the move, dart by dart** (Theorem 14.10): a dart outside the
segment keeps its stem and
its fringe leaves; a dart of the segment has its renamed stem with the new strip and its fringe leaves with their new
strips and corners. -/
theorem chordPhys_dart (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) (w : ℕ) (o : ℕ)
    (oB : o ∈ M.blackDarts) :
    (o ∉ M.chordDarts d → linkNodes (T.strip (M.shore o)) (chordRename M fringe base d (root o))
        (chordStem M stem fringe (chordRename M fringe base d) (M.chordDarts d) base w o) ++
        (chordFringe fringe (M.chordDarts d) base w o).flatMap (FringeLeaf.nodes T) =
      linkNodes (T.strip (M.shore o)) (root o) (stem o) ++ (fringe o).flatMap (FringeLeaf.nodes T)) ∧
    (o ∈ M.chordDarts d → linkNodes (T.strip (M.shore o)) (chordRename M fringe base d (root o))
        (chordStem M stem fringe (chordRename M fringe base d) (M.chordDarts d) base w o) ++
        (chordFringe fringe (M.chordDarts d) base w o).flatMap (FringeLeaf.nodes T) =
      (linkNodes (T.strip (M.shore o)) (root o) (stem o)).map (renameNode (chordRename M fringe base d)) ++
        [liveStrip M base w T (chordIdx fringe 0 (M.chordDarts d) o) o] ++
        (fringe o).zipIdx.flatMap fun p => decoderNode p.1.decoder p.1.input p.1.leg ::
          (linkNodes (T.strip p.1.shore) p.1.leg p.1.links ++
            [leafStrip base w T (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1,
              leafCorner base T.L (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1])) := by
  obtain ⟨-,-,-,-,Dnd,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨inj,invol,pairs,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  set σ := chordRename M fringe base d with hσ
  -- the names of the stem of `o`: its legs (slot 0) and its `Y` ribbons
  have stemFix : o ∉ M.chordDarts d → ∀ l ∈ stem o, renameLink σ l = l := by
    intro oD l hl
    have l1 : σ l.1 = l.1 := fixOld _ (W.stemNames oB _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))) (fun hs => sep _ hs (List.mem_flatMap.mpr ⟨o,oB,
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩))
    have l2 : σ l.2.1 = l.2.1 := fixOld _ (W.stemNames oB _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨l,hl,by simp⟩))) (fun hs => sep _ hs (List.mem_flatMap.mpr ⟨o,oB,
        List.mem_append_left _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)⟩))
    have l3 : σ l.2.2.1 = l.2.2.1 := by
      refine fixSlot _ oB 0 (by omega) _ ?_ (fun _ => oD)
      -- the next leg of a link is a leg of the chain
      have : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links, l.2.2.1 ∈ linkLegs prev links := by
        intro prev links
        induction links generalizing prev with
        | nil => intro l h; exact absurd h List.not_mem_nil
        | cons l' rest ih =>
            intro l h
            rcases List.mem_cons.mp h with rfl | hl'
            · obtain ⟨a,b,c,e⟩ := l
              simp [linkLegs]
              cases rest <;> simp [linkLegs]
            · obtain ⟨a,b,c,e⟩ := l'
              simp only [linkLegs]
              exact List.mem_cons_of_mem _ (ih c l hl')
      exact this _ _ l hl
    obtain ⟨a,b',c,e⟩ := l
    simp only [renameLink] at l1 l2 l3 ⊢
    rw [l1,l2,l3]
  have rootFix : o ∉ M.chordDarts d → σ (root o) = root o := fun oD =>
    fixSlot _ oB 0 (by omega) _ (root_slot M fringe o) (fun _ => oD)
  refine ⟨fun oD => ?_,fun oD => ?_⟩
  · simp only [chordStem,chordFringe,oD,↓reduceIte,List.append_nil,rootFix oD]
    rw [show (stem o).map (renameLink σ) = stem o from by
      conv_rhs => rw [← List.map_id (stem o)]
      exact List.map_congr_left fun l hl => stemFix oD l hl]
  · simp only [chordStem,chordFringe,chordStemLink,oD,↓reduceIte]
    rw [linkNodes_append_single,linkNodes_renameLink,linkEnd_renameLink,W.ends o oB]
    have hp := chordLegPairs_idx M fringe base 0 (M.chordDarts d) Dnd o oD
    rw [show σ (legName (M.name o)) = chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4 from pairs _ hp]
    simp only [List.flatMap_map,chordLeaf_nodes,liveStrip,chordStemLink,List.append_assoc]

include W b in
/-- **The renaming of the move on the corners** (Theorem 14.10): it fixes the corner of a black dart outside the segment
and gives the corner of a dart of the segment its new leg. -/
theorem chordCorner_rename (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ i ∈ M.blackDarts, i ∉ M.chordDarts d →
      renameNode (chordRename M fringe base d) (M.cornerOf T.L hostIn i) = M.cornerOf T.L hostIn i) ∧
    ((M.chordDarts d).map (M.cornerOf T.L hostIn)).map (renameNode (chordRename M fringe base d)) =
      (M.chordDarts d).map (chordCorner T.L M hostIn (chordRename M fringe base d)) := by
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨-,fixSlot⟩ := chordRename_fixes T W b base below mod
  have hostSelf : ∀ i ∈ M.blackDarts, chordRename M fringe base d (hostIn i) = hostIn i := fun i hi => by
    obtain ⟨o',o'B,-,ha⟩ := W.hostIn_slot T hi
    exact fixSlot _ o'B 1 (by omega) _ ha (by omega)
  have hostNameSelf : ∀ i ∈ M.blackDarts, chordRename M fringe base d (hostName (M.name i)) = hostName (M.name i) :=
    fun i hi => fixSlot _ hi 1 (by omega) _ (hostName_slot M fringe i) (by omega)
  refine ⟨fun i hi iD => ?_,?_⟩
  · simp only [LiveMap.cornerOf,renameNode_cornerNode]
    rw [hostSelf i hi,hostNameSelf i hi,fixSlot _ hi 0 (by omega) _ (legName_slot M fringe W.ends hi) (fun _ => iD)]
  · rw [List.map_map]
    refine List.map_congr_left fun o ho => ?_
    simp only [Function.comp_apply,LiveMap.cornerOf,renameNode_cornerNode,chordCorner,LiveMap.cornerLabel_eq]
    rw [hostSelf o (DB o ho),hostNameSelf o (DB o ho)]

include W b in
/-- **The renaming of the move on the two deleted stems and the interior**: it fixes the strips of the deleted stems,
their physical material is the strip alone, and it fixes the old nodes. -/
theorem chordStrips_rename (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    renameNode (chordRename M fringe base d) (stripNode (T.strip false) (root (M.bigonP d)) e₁ u
        (legName (M.name (M.bigonP d)))) =
      stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d))) ∧
    renameNode (chordRename M fringe base d) (stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃
        (root (M.bigonQ d))) =
      stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d)) ∧
    (chordPhys T M root stem fringe (M.bigonP d)).map (renameNode (chordRename M fringe base d)) =
      [stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d)))] ∧
    (chordPhys T M root stem fringe (M.bigonQ d)).map (renameNode (chordRename M fringe base d)) =
      [stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))] ∧
    old.map (renameNode (chordRename M fringe base d)) = old ∧
    Oold.map (renameNode (chordRename M fringe base d)) = Oold := by
  obtain ⟨⟨pB,qB,-,-⟩,⟨spD,sqD,-,-⟩,-,-⟩ := b.byShore W.coloured W.shored
  obtain ⟨-,-,-,-,-,-,pD,qD,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  have yFix : ∀ i ∈ M.blackDarts, ∀ e ∈ chainYs (stem i), chordRename M fringe base d e = e := fun i hi e he =>
    fixOld e (W.stemNames hi e (List.mem_append_right _ he))
      (fun hs => (W.slots_nodup T).2 e hs (List.mem_flatMap.mpr ⟨i,hi,List.mem_append_left _ he⟩))
  have e₁F := yFix _ pB e₁ (by rw [C.stemP]; simp [chainYs])
  have uF := yFix _ pB u (by rw [C.stemP]; simp [chainYs])
  have wF := yFix _ qB w (by rw [C.stemQ]; simp [chainYs])
  have e₃F := yFix _ qB e₃ (by rw [C.stemQ]; simp [chainYs])
  have rootPF := fixSlot _ pB 0 (by omega) _ (root_slot M fringe (M.bigonP d)) (fun _ => pD)
  have rootQF := fixSlot _ qB 0 (by omega) _ (root_slot M fringe (M.bigonQ d)) (fun _ => qD)
  have legPF := fixSlot _ pB 0 (by omega) _ (legName_slot M fringe W.ends pB) (fun _ => pD)
  have legQF := fixSlot _ qB 0 (by omega) _ (legName_slot M fringe W.ends qB) (fun _ => qD)
  have stripPF : renameNode (chordRename M fringe base d) (stripNode (T.strip false) (root (M.bigonP d)) e₁ u
      (legName (M.name (M.bigonP d)))) = stripNode (T.strip false) (root (M.bigonP d)) e₁ u
      (legName (M.name (M.bigonP d))) := by
    rw [renameNode_stripNode,rootPF,e₁F,uF,legPF]
  have stripQF : renameNode (chordRename M fringe base d) (stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃
      (root (M.bigonQ d))) = stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d)) := by
    rw [renameNode_stripNode,rootQF,wF,e₃F,legQF]
  have hnodes := W.nodes
  have oldNodes : ∀ v ∈ old, v ∈ m.2.2 := fun v hv => hnodes.symm.subset (List.mem_append_right _ hv)
  have oldFix : old.map (renameNode (chordRename M fringe base d)) = old := by
    conv_rhs => rw [← List.map_id old]
    exact List.map_congr_left fun v hv => renameNode_of_ports _ v fun p hp =>
      fixOld p.1 (W.wf.ports v (oldNodes v hv) p hp) (W.old_ports_apart T v hv p hp)
  refine ⟨stripPF,stripQF,?_,?_,oldFix,?_⟩
  · unfold chordPhys
    rw [C.stemP,C.fringeP,spD]
    simp only [linkNodes,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,eq_self_iff_true,
      Bool.false_eq_true,↓reduceIte]
    rw [stripPF]
  · unfold chordPhys
    rw [C.stemQ,C.fringeQ,sqD]
    simp only [linkNodes,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,eq_self_iff_true,
      Bool.false_eq_true,↓reduceIte]
    rw [stripQF]
  · conv_rhs => rw [← List.map_id Oold]
    exact List.map_congr_left fun v hv => renameNode_of_ports _ v fun p hp =>
      fixOld p.1 (W.wf.ports v (oldNodes v (C.interior.subset hv)) p hp)
        (W.old_ports_apart T v (C.interior.subset hv) p hp)

include W b in
/-- **The renaming of the move on the physical material of a dart outside the segment** fixes it; on the darts of the
segment it renames the stems and fixes the fringe leaves. -/
theorem chordPhys_rename (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ i ∈ M.blackDarts, i ∉ M.chordDarts d →
      (chordPhys T M root stem fringe i).map (renameNode (chordRename M fringe base d)) =
          chordPhys T M root stem fringe i) ∧
    (((M.chordDarts d).flatMap (chordPhys T M root stem fringe)).map (renameNode (chordRename M fringe base d))).Perm
      (chordStemsRen T M root stem fringe base d ++ (chordDecoders T M fringe d ++ chordFringeCorners T M fringe d)) ∧
    ((M.chordDarts d).flatMap fun o => (fringe o).map (fringeCorner T.L)).map (renameNode (chordRename M fringe base d))
        =
      chordFringeCorners T M fringe d := by
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨fringeFix,stemFix⟩ := chord_physFixed T W b base below mod
  have cornerFix : ∀ o ∈ M.chordDarts d, ∀ f ∈ fringe o,
      renameNode (chordRename M fringe base d) (fringeCorner T.L f) = fringeCorner T.L f := by
    intro o ho f hf
    have h := fringeFix o (DB o ho) f hf
    rw [fringeLeaf_nodes_split,List.map_append] at h
    simp only [List.map_cons,List.map_nil] at h
    exact (List.append_inj' h rfl).2 |> fun e => by simpa using e
  refine ⟨fun i hi iD => ?_,?_,?_⟩
  · unfold chordPhys
    rw [List.map_append,stemFix i hi iD,List.map_flatMap]
    congr 1
    exact List.flatMap_congr fun f hf => fringeFix i hi f hf
  · unfold chordPhys chordStemsRen chordDecoders chordFringeCorners
    rw [List.map_flatMap]
    have e : ∀ o ∈ M.chordDarts d, (linkNodes (T.strip (M.shore o)) (root o) (stem o) ++
        (fringe o).flatMap (FringeLeaf.nodes T)).map (renameNode (chordRename M fringe base d)) =
        (linkNodes (T.strip (M.shore o)) (root o) (stem o)).map (renameNode (chordRename M fringe base d)) ++
          (fringe o).flatMap (FringeLeaf.nodes T) := fun o ho => by
      rw [List.map_append,List.map_flatMap]
      congr 1
      exact List.flatMap_congr fun f hf => fringeFix o (DB o ho) f hf
    rw [List.flatMap_congr e]
    refine (perm_flatMap_append _ _ (M.chordDarts d)).trans ?_
    refine List.Perm.append_left _ ?_
    have inner : ∀ o, ((fringe o).flatMap (FringeLeaf.nodes T)).Perm
        ((fringe o).flatMap (fun f => decoderNode f.decoder f.input f.leg ::
          linkNodes (T.strip f.shore) f.leg f.links) ++ (fringe o).map (fringeCorner T.L)) := fun o => by
      have := perm_flatMap_append (fun f => decoderNode f.decoder f.input f.leg ::
        linkNodes (T.strip f.shore) f.leg f.links) (fun f => [fringeCorner T.L f]) (fringe o)
      simp only [← fringeLeaf_nodes_split] at this
      rw [← List.map_eq_flatMap] at this
      exact this
    refine (List.Perm.flatMap_left (M.chordDarts d) fun o _ => inner o).trans ?_
    exact perm_flatMap_append _ _ (M.chordDarts d)
  · unfold chordFringeCorners
    rw [List.map_flatMap]
    refine List.flatMap_congr fun o ho => ?_
    rw [List.map_map]
    exact List.map_congr_left fun f hf => cornerFix o ho f hf

include W b in
/-- **The old nodes after the renaming, by parts** (Section 14): the four corners of the bigon and of the
segment, the deleted strips and the physical material of the surviving `Q` and of the segment, the corners, COPY
nodes and physical material of the other darts, and the old nodes. -/
theorem chordNodes_old (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (chordPrepared M fringe base d m).2.2.Perm
      ((M.cornerOf T.L hostIn (M.bigonP d) :: M.cornerOf T.L hostIn (M.bigonQ d) ::
          M.cornerOf T.L hostIn (M.face (M.bigonP d)) ::
          (M.chordDarts d).map (chordCorner T.L M hostIn (chordRename M fringe base d))) ++
        ([stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d))),
            stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))] ++
          chordPhys T M root stem fringe (M.face (M.bigonP d)) ++ chordStemsRen T M root stem fringe base d ++
          chordDecoders T M fringe d ++ chordFringeCorners T M fringe d) ++
        ((chordOthers M d).map (M.cornerOf T.L hostIn) ++ chordCopies T M legs fringe base d M.vertexReps ++
          (chordOthers M d).flatMap (chordPhys T M root stem fringe) ++ old)) := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,-⟩,-,nd4,-⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,Dnd,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨cornerFix,eqD⟩ := chordCorner_rename T W b base below mod
  obtain ⟨-,-,physP,physQ,oldFix,-⟩ := chordStrips_rename T W b base below mod C
  obtain ⟨physOf,physD,-⟩ := chordPhys_rename T W b base below mod
  have Bnd : (M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd4 ⊢
    exact ⟨⟨nd4.1.1,nd4.1.2.1,pD⟩,⟨nd4.2.1.1,qD⟩,qS,Dnd⟩
  have BB : ∀ i ∈ M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d, i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | rfl | hi
    · exact pB
    · exact qB
    · exact qSB
    · exact DB i hi
  have split := written_nodes_split T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys _ Bnd BB
  change m.2.2.Perm ((M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d).map (M.cornerOf T.L hostIn) ++
    (M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d).flatMap (chordPhys T M root stem fringe) ++
    ((chordOthers M d).map (M.cornerOf T.L hostIn) ++ M.copies T.L legs ++
      (chordOthers M d).flatMap (chordPhys T M root stem fringe) ++ old)) at split
  have BoB : ∀ i ∈ chordOthers M d, i ∈ M.blackDarts ∧ i ∉ M.chordDarts d := fun i hi => by
    unfold chordOthers at hi
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons,not_or,decide_eq_true_eq] at h2
    exact ⟨h1,h2.2.2.2⟩
  have eqC : ((M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d).map (M.cornerOf T.L hostIn)).map
      (renameNode (chordRename M fringe base d)) =
      M.cornerOf T.L hostIn (M.bigonP d) :: M.cornerOf T.L hostIn (M.bigonQ d) ::
        M.cornerOf T.L hostIn (M.face (M.bigonP d)) ::
        (M.chordDarts d).map (chordCorner T.L M hostIn (chordRename M fringe base d)) := by
    simp only [List.map_cons]
    rw [cornerFix _ pB pD,cornerFix _ qB qD,cornerFix _ qSB qS,eqD]
  have permP : ((M.bigonP d :: M.bigonQ d :: M.face (M.bigonP d) :: M.chordDarts d).flatMap
      (chordPhys T M root stem fringe)).map (renameNode (chordRename M fringe base d)) |>.Perm
      ([stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d))),
          stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))] ++
        chordPhys T M root stem fringe (M.face (M.bigonP d)) ++ chordStemsRen T M root stem fringe base d ++
        chordDecoders T M fringe d ++ chordFringeCorners T M fringe d) := by
    simp only [List.flatMap_cons,List.map_append]
    rw [physP,physQ,physOf _ qSB qS]
    simp only [List.singleton_append,List.cons_append,List.append_assoc]
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append_left
        (chordPhys T M root stem fringe (M.face (M.bigonP d)))
      physD))
  have eqBoC : ((chordOthers M d).map (M.cornerOf T.L hostIn)).map (renameNode (chordRename M fringe base d)) =
      (chordOthers M d).map (M.cornerOf T.L hostIn) := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => cornerFix i (BoB i hi).1 (BoB i hi).2
  have eqBoP : ((chordOthers M d).flatMap (chordPhys T M root stem fringe)).map
      (renameNode (chordRename M fringe base d)) =
      (chordOthers M d).flatMap (chordPhys T M root stem fringe) := by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun i hi => physOf i (BoB i hi).1 (BoB i hi).2
  have eqCop : (M.copies T.L legs).map (renameNode (chordRename M fringe base d)) =
      chordCopies T M legs fringe base d M.vertexReps := by
    unfold LiveMap.copies chordCopies
    rw [List.map_map]
    exact List.map_congr_left fun v _ => renameNode_copyNode T.L _ _
  rw [show (chordPrepared M fringe base d m).2.2 = m.2.2.map (renameNode (chordRename M fringe base d)) from rfl]
  refine (split.map _).trans ?_
  simp only [List.map_append]
  rw [eqC,eqBoC,eqCop,eqBoP,oldFix]
  exact ((List.Perm.refl _).append permP).append (List.Perm.refl _)

include W b in
/-- **The old region of the move**, by parts: the four corners of the bigon and the corners of the segment, the deleted
strips and the corners of the fringe leaves of the segment, the COPY nodes of the bigon and the interior. -/
theorem chordNodes_region (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (chordRegionOld T M hostIn root legs fringe base d e₁ u w e₃ Oold).Perm
      ((M.cornerOf T.L hostIn (M.bigonP d) :: M.cornerOf T.L hostIn (M.bigonQ d) ::
          M.cornerOf T.L hostIn (M.face (M.bigonP d)) ::
          (M.chordDarts d).map (chordCorner T.L M hostIn (chordRename M fringe base d))) ++
        ([stripNode (T.strip false) (root (M.bigonP d)) e₁ u (legName (M.name (M.bigonP d))),
            stripNode (T.strip true) (legName (M.name (M.bigonQ d))) w e₃ (root (M.bigonQ d))] ++
          chordFringeCorners T M fringe d) ++
        ([copyNode T.L ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)),
            copyNode T.L ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))] ++ Oold)) := by
  obtain ⟨⟨pB,qB,qSB,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  obtain ⟨-,-,-,-,-,-,pD,qD,qS⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨cornerFix,eqD⟩ := chordCorner_rename T W b base below mod
  obtain ⟨stripPF,stripQF,-,-,-,ooldFix⟩ := chordStrips_rename T W b base below mod C
  obtain ⟨-,-,fcFix⟩ := chordPhys_rename T W b base below mod
  obtain ⟨layout,-⟩ := chordOld_layout T W b base below mod C
  refine layout.trans (List.Perm.of_eq ?_)
  unfold chordOldBase
  simp only [List.map_append,List.map_cons,List.map_nil,List.nil_append,List.append_nil]
  rw [cornerFix _ pB pD,cornerFix _ qB qD,cornerFix _ qSB qS,eqD,stripPF,stripQF,fcFix,ooldFix,renameNode_copyNode,
    renameNode_copyNode]
  simp only [List.singleton_append,List.cons_append,List.append_assoc,List.nil_append]

include W b in
/-- The COPY nodes after the renaming: the two vertices of the bigon, then the others. -/
theorem chordNodes_copies (base : ℕ) :
    (chordCopies T M legs fringe base d M.vertexReps).Perm
      ([copyNode T.L ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)),
          copyNode T.L ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d))] ++
        chordCopies T M legs fringe base d (chordOtherReps M d)) := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,-,-⟩,-,-,⟨-,-,vxy⟩⟩ := b.byShore col W.shored
  have vx := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  have vy := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1
  have vs := perm_split M.vertexReps [M.vertex (M.bigonP d),M.vertex (M.bigonQ d)] M.vertexReps_nodup (by simp [vxy])
    (by
      intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> assumption)
  have h := vs.map fun v => copyNode T.L ((legs v).map (chordRename M fringe base d))
  rw [List.map_append] at h
  exact h

include W b in
/-- **The nodes the move writes, by parts** (Section 14): the corners of the live map after the cut (the
surviving `Q` reading the host ribbon of the deleted `Q`, the surviving `P` the one of the deleted `P`), the COPY nodes
of the two vertices without the deleted roots and the other COPY nodes, the physical material with the new strips,
and the old nodes with the interior and the grouping junctions. -/
theorem chordNodes_target (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {Oold : List MacroVertex} {M' : LiveMap} (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (M'.corners T.L (hostInW M hostIn d) ++ M'.copies T.L (chordLegsAfter M legs root fringe base d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ chordPhysicalAfter T M M' root stem fringe base d w ++
        chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m).Perm
      ((cornerNode (T.L.corner true) (legName (M.name (M.face (M.bigonP d)))) (hostIn (M.bigonQ d))
            (hostName (M.name (M.face (M.bigonP d)))) ::
          cornerNode (T.L.corner false) (legName (M.name (M.face (M.bigonQ d)))) (hostIn (M.bigonP d))
            (hostName (M.name (M.face (M.bigonQ d)))) ::
          (chordRunCorners T M hostIn d ++ (chordOthers M d).map (M.cornerOf T.L hostIn))) ++
        ([copyNode T.L (((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)).erase (root (M.bigonP d))),
            copyNode T.L (((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)).erase (root (M.bigonQ d)))]
                ++
          chordCopies T M legs fringe base d (chordOtherReps M d)) ++
        (chordPhys T M root stem fringe (M.face (M.bigonP d)) ++
          (chordStemsRen T M root stem fringe base d ++ chordLiveStrips T M fringe base d w ++
              chordDecoders T M fringe d ++
            chordLeafStrips T M fringe base d w ++ chordLeafCorners T M fringe base d) ++
          (chordOthers M d).flatMap (chordPhys T M root stem fringe)) ++
        (eraseAll old Oold ++ chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold ++
          unfoldJunctions m.1.length (m.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut))) := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,-⟩,⟨-,-,sqS,spS⟩,nd4,⟨-,-,vxy⟩⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,Dnd,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨inj,-,-,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨-,fixSlot⟩ := chordRename_fixes T W b base below mod
  have Dsplit : M.chordDarts d = M.face (M.bigonQ d) :: M.chordRun d := rfl
  have pSnot : M.face (M.bigonQ d) ∉ M.chordRun d :=
    (List.nodup_cons.mp (show (M.face (M.bigonQ d) :: M.chordRun d).Nodup from Dnd)).1
  have qSnd : M.face (M.bigonP d) ∉ M.chordDarts d := qS
  have BoB : ∀ i ∈ chordOthers M d, i ∈ M.blackDarts ∧ i ∉ M.chordDarts d := fun i hi => by
    unfold chordOthers at hi
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hi
    simp only [List.mem_cons,not_or,decide_eq_true_eq] at h2
    exact ⟨h1,h2.2.2.2⟩
  -- the survivors of the cut
  have surv : M'.blackDarts.map (fun k => (dartCrosswalk M.count (M.bigonErased d)).getD k 0) =
      M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d]) := bigon_survivors col b step
  have BkPerm : (M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).Perm
      (M.face (M.bigonP d) :: M.chordDarts d ++ chordOthers M d) := by
    have sp := perm_split (M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d]))
      (M.face (M.bigonP d) :: M.chordDarts d) (M.blackDarts_nodup.filter _) (List.nodup_cons.mpr ⟨qSnd,Dnd⟩) (by
        intro i hi
        have iB : i ∈ M.blackDarts := by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact qSB
          · exact DB i hi
        refine List.mem_filter.mpr ⟨iB,?_⟩
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq]
        rcases List.mem_cons.mp hi with rfl | hi
        · have nd4' := nd4
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd4'
          exact ⟨fun e => nd4'.1.2.1 e.symm,fun e => nd4'.2.1.1 e.symm⟩
        · exact ⟨fun e => pD (e ▸ hi),fun e => qD (e ▸ hi)⟩)
    have e : ((M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).filter fun x =>
        decide (x ∉ M.face (M.bigonP d) :: M.chordDarts d)) = chordOthers M d := by
      unfold chordOthers
      rw [List.filter_filter]
      refine List.filter_congr fun i _ => ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq,Bool.decide_and]
      by_cases h1 : i = M.bigonP d <;> by_cases h2 : i = M.bigonQ d <;> by_cases h3 : i = M.face (M.bigonP d) <;>
        by_cases h4 : i ∈ M.chordDarts d <;> simp [h1,h2,h3,h4]
    rw [e] at sp
    exact sp
  -- the corners after the cut
  have hcorners : (M'.corners T.L (hostInW M hostIn d)).Perm
      (cornerNode (T.L.corner true) (legName (M.name (M.face (M.bigonP d)))) (hostIn (M.bigonQ d))
          (hostName (M.name (M.face (M.bigonP d)))) ::
        cornerNode (T.L.corner false) (legName (M.name (M.face (M.bigonQ d)))) (hostIn (M.bigonP d))
          (hostName (M.name (M.face (M.bigonQ d)))) ::
        (chordRunCorners T M hostIn d ++ (chordOthers M d).map (M.cornerOf T.L hostIn))) := by
    let g : ℕ → MacroVertex := fun o => cornerNode (M.cornerLabel T.L o) (legName (M.name o))
      (if o = M.face (M.bigonQ d) then hostIn (M.bigonP d) else if o = M.face (M.bigonP d) then hostIn (M.bigonQ d)
        else hostIn o) (hostName (M.name o))
    have cornersNew : M'.corners T.L (hostInW M hostIn d) =
        (M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).map g := by
      unfold LiveMap.corners
      rw [← surv,List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have klt := ((M'.mem_blackDarts k).mp hk).1
      simp only [Function.comp_apply,g,LiveMap.cornerLabel,step.shore k klt,step.name k klt,hostInW]
    have ne : M.face (M.bigonP d) ≠ M.face (M.bigonQ d) := fun h => qSnd (h ▸ by rw [Dsplit]; exact List.mem_cons_self)
    have gQS : g (M.face (M.bigonP d)) = cornerNode (T.L.corner true) (legName (M.name (M.face (M.bigonP d))))
        (hostIn (M.bigonQ d)) (hostName (M.name (M.face (M.bigonP d)))) := by
      simp only [g,ne,eq_self_iff_true,↓reduceIte,LiveMap.cornerLabel_eq,sqS]
    have gPS : g (M.face (M.bigonQ d)) = cornerNode (T.L.corner false) (legName (M.name (M.face (M.bigonQ d))))
        (hostIn (M.bigonP d)) (hostName (M.name (M.face (M.bigonQ d)))) := by
      simp only [g,eq_self_iff_true,↓reduceIte,LiveMap.cornerLabel_eq,spS]
    have gOther : ∀ o, o ≠ M.face (M.bigonQ d) → o ≠ M.face (M.bigonP d) → g o = M.cornerOf T.L hostIn o :=
      fun o h1 h2 => by simp only [g,h1,h2,↓reduceIte,LiveMap.cornerOf]
    rw [cornersNew]
    refine (BkPerm.map g).trans (List.Perm.of_eq ?_)
    rw [List.map_append,List.map_cons,gQS,Dsplit,List.map_cons,gPS]
    unfold chordRunCorners
    rw [List.map_congr_left (l := M.chordRun d) fun o ho => gOther o (fun h => pSnot (h ▸ ho))
      (fun h => qSnd (by rw [← h,Dsplit]; exact List.mem_cons_of_mem _ ho)),
      List.map_congr_left (l := chordOthers M d) fun o ho => gOther o
        (fun h => (BoB o ho).2 (by rw [h,Dsplit]; exact List.mem_cons_self))
        (fun h => by
          have := (List.mem_filter.mp (show o ∈ M.blackDarts.filter fun i => decide (i ∉ M.bigonP d :: M.bigonQ d ::
            M.face (M.bigonP d) :: M.chordDarts d) from ho)).2
          simp [h] at this)]
    simp only [List.cons_append]
  -- the COPY nodes after the cut
  have hcopies : (M'.copies T.L (chordLegsAfter M legs root fringe base d)).Perm
      ([copyNode T.L (((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)).erase (root (M.bigonP d))),
          copyNode T.L (((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)).erase (root (M.bigonQ d)))]
              ++
        chordCopies T M legs fringe base d (chordOtherReps M d)) := by
    have vx := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
    have vy := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1
    have vs := perm_split M.vertexReps [M.vertex (M.bigonP d),M.vertex (M.bigonQ d)] M.vertexReps_nodup (by simp [vxy])
      (by
        intro v hv; simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl <;> assumption)
    have reps := (bigon_cut_reps col col' W.shored b step).map fun v =>
      copyNode T.L ((legsAt M legs root d v).map (chordRename M fringe base d))
    have copiesNew : M'.copies T.L (chordLegsAfter M legs root fringe base d) =
        (M'.vertexReps.map fun v' => M.vertex ((dartCrosswalk M.count (M.bigonErased d)).getD v' 0)).map fun v =>
          copyNode T.L ((legsAt M legs root d v).map (chordRename M fringe base d)) := by
      simp only [LiveMap.copies,chordLegsAfter,legsW,List.map_map]
      rfl
    have rootPF := fixSlot _ pB 0 (by omega) _ (root_slot M fringe (M.bigonP d)) (fun _ => pD)
    have rootQF := fixSlot _ qB 0 (by omega) _ (root_slot M fringe (M.bigonQ d)) (fun _ => qD)
    have lProgram : (legsAt M legs root d (M.vertex (M.bigonP d))).map (chordRename M fringe base d) =
        ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)).erase (root (M.bigonP d)) := by
      rw [show legsAt M legs root d (M.vertex (M.bigonP d)) = (legs (M.vertex (M.bigonP d))).erase (root (M.bigonP d))
        from ite_eq_left rfl,List.map_erase inj,rootPF]
    have lQ : (legsAt M legs root d (M.vertex (M.bigonQ d))).map (chordRename M fringe base d) =
        ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)).erase (root (M.bigonQ d)) := by
      rw [show legsAt M legs root d (M.vertex (M.bigonQ d)) = (legs (M.vertex (M.bigonQ d))).erase (root (M.bigonQ d))
        from (ite_eq_right (Ne.symm vxy)).trans (ite_eq_left rfl),List.map_erase inj,rootQF]
    have legsOther : (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.bigonP d),M.vertex (M.bigonQ d)])).map
        (fun v => copyNode T.L ((legsAt M legs root d v).map (chordRename M fringe base d))) =
        chordCopies T M legs fringe base d (chordOtherReps M d) := by
      unfold chordCopies chordOtherReps
      refine List.map_congr_left fun v hv => ?_
      have h := (List.mem_filter.mp hv).2
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_true_eq] at h
      rw [show legsAt M legs root d v = legs v from (ite_eq_right h.1).trans (ite_eq_right h.2)]
    rw [copiesNew]
    refine reps.trans ((vs.map _).trans (List.Perm.of_eq ?_))
    rw [List.map_append,List.map_cons,List.map_cons,List.map_nil,lProgram,lQ,legsOther]
  -- the physical material after the cut
  have hphys : (chordPhysicalAfter T M M' root stem fringe base d w).Perm
      (chordPhys T M root stem fringe (M.face (M.bigonP d)) ++
        (chordStemsRen T M root stem fringe base d ++ chordLiveStrips T M fringe base d w ++
            chordDecoders T M fringe d ++
          chordLeafStrips T M fringe base d w ++ chordLeafCorners T M fringe base d) ++
        (chordOthers M d).flatMap (chordPhys T M root stem fringe)) := by
    let newPhys : ℕ → List MacroVertex := fun o =>
      linkNodes (T.strip (M.shore o)) (chordRename M fringe base d (root o))
        (chordStem M stem fringe (chordRename M fringe base d) (M.chordDarts d) base w o) ++
        (chordFringe fringe (M.chordDarts d) base w o).flatMap (FringeLeaf.nodes T)
    have physNew : chordPhysicalAfter T M M' root stem fringe base d w =
        (M.blackDarts.filter fun i => decide (i ∉ [M.bigonP d,M.bigonQ d])).flatMap newPhys := by
      unfold chordPhysicalAfter chordRootAfter chordStemAfter chordFringeAfter
      rw [← surv,List.flatMap_map]
      refine List.flatMap_congr fun k hk => ?_
      rw [step.shore k ((M'.mem_blackDarts k).mp hk).1]
    have dartOut : ∀ o ∈ M.blackDarts, o ∉ M.chordDarts d → newPhys o = chordPhys T M root stem fringe o :=
      fun o oB oD => (chordPhys_dart T W b base below mod w o oB).1 oD
    have dartIn := fun o oB => (chordPhys_dart T W b base below mod w o oB).2
    have zipFst : ∀ (g : FringeLeaf → List MacroVertex) (fs : List FringeLeaf),
        (fs.zipIdx.flatMap fun p => g p.1) = fs.flatMap g := by
      intro g fs
      rw [← List.flatMap_map (f := Prod.fst) (g := g)]
      simp
    have blocks := perm_flatMap_blocks (M.chordDarts d)
      (fun o => (linkNodes (T.strip (M.shore o)) (root o) (stem o)).map (renameNode (chordRename M fringe base d)))
      (fun o => liveStrip M base w T (chordIdx fringe 0 (M.chordDarts d) o) o) (fun o => (fringe o).zipIdx)
      (fun p => decoderNode p.1.decoder p.1.input p.1.leg :: linkNodes (T.strip p.1.shore) p.1.leg p.1.links)
      (fun o p => leafStrip base w T (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1)
      (fun o p => leafCorner base T.L (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1)
    beta_reduce at blocks
    rw [List.flatMap_congr fun o _ => zipFst (fun f => decoderNode f.decoder f.input f.leg ::
      linkNodes (T.strip f.shore) f.leg f.links) (fringe o)] at blocks
    have dPerm : ((M.chordDarts d).flatMap newPhys).Perm
        (chordStemsRen T M root stem fringe base d ++ chordLiveStrips T M fringe base d w ++
            chordDecoders T M fringe d ++
          chordLeafStrips T M fringe base d w ++ chordLeafCorners T M fringe base d) := by
      rw [List.flatMap_congr fun o ho => dartIn o (DB o ho) ho]
      exact blocks
    have oPerm : (chordOthers M d).flatMap newPhys = (chordOthers M d).flatMap (chordPhys T M root stem fringe) :=
      List.flatMap_congr fun o ho => dartOut o (BoB o ho).1 (BoB o ho).2
    rw [physNew]
    refine (BkPerm.flatMap_right newPhys).trans ?_
    rw [List.flatMap_append,List.flatMap_cons,dartOut _ qSB qSnd,oPerm]
    exact (List.Perm.append_left _ dPerm).append (List.Perm.refl _)
  have hold : chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m =
      eraseAll old Oold ++ chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold ++
        unfoldJunctions m.1.length (m.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut) := rfl
  rw [hold,List.map_nil,List.append_nil]
  exact ((hcorners.append hcopies).append hphys).append (List.Perm.refl _)

include W b in
/-- **The new region of the move, by parts** (Theorem 14.10): the COPY nodes without the deleted roots, the interior
writing `e₁` and the surviving `Q` reading the host ribbon of the deleted `Q`; the new strips; the grouping junctions;
the corners of the segment, the surviving `P` reading the host ribbon of the deleted `P`. -/
theorem chordNodes_new (base : ℕ) {e₁ u w e₃ : ℕ} {Oold : List MacroVertex} :
    (chordRegionNew T M hostIn root legs fringe base d e₁ u w e₃ Oold m).Perm
      (([copyNode T.L (((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d)).erase (root (M.bigonP d))),
            copyNode T.L (((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)).erase (root (M.bigonQ d)))]
                ++
          chordInterior (chordNamesOf M hostIn root d e₁ u w e₃ base) Oold ++
          [cornerNode (T.L.corner true) (legName (M.name (M.face (M.bigonP d)))) (hostIn (M.bigonQ d))
            (hostName (M.name (M.face (M.bigonP d))))]) ++
        ((chordLiveStrips T M fringe base d w ++ chordLeafStrips T M fringe base d w) ++
          unfoldJunctions m.1.length (m.address e₃) e₃ ((chordSeg M fringe base d).map SegTerm.xOut) ++
          (cornerNode (T.L.corner false) (legName (M.name (M.face (M.bigonQ d)))) (hostIn (M.bigonP d))
              (hostName (M.name (M.face (M.bigonQ d)))) ::
            (chordFirstLeafCorners T M fringe base d ++
              (chordRunCorners T M hostIn d ++ chordRunLeafCorners T M fringe base d))))) := by
  have col := W.coloured
  obtain ⟨-,-,-,-,Dnd,-,-,-,-⟩ := chordDarts_facts col W.shored b
  have unf := unfoldNodes_perm T m.1.length (m.address e₃) (hostIn (M.bigonP d)) w (hostIn (M.bigonQ d)) e₃
    ((liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).map SegTerm.xOut)
  have stripsEq : unfoldStrips T w ((liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).map
      SegTerm.xOut) = (M.chordDarts d).flatMap fun o => liveStrip M base w T (chordIdx fringe 0 (M.chordDarts d) o) o ::
        (fringe o).zipIdx.map fun p => leafStrip base w T (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1 := by
    rw [unfoldStrips_xOut,← chordSeg_eq]
    have := unfoldStrips_chordTerms M fringe base w T 0 (M.chordDarts d) Dnd
    simp only [chordYIn,eq_self_iff_true,↓reduceIte] at this
    exact this
  have strips := perm_flatMap_cons (fun o => liveStrip M base w T (chordIdx fringe 0 (M.chordDarts d) o) o)
    (fun o => (fringe o).zipIdx.map fun p => leafStrip base w T (chordIdx fringe 0 (M.chordDarts d) o + 1 + p.2) p.1)
    (M.chordDarts d)
  have cornersEq := chordSeg_unfoldCorners T W b base
  rw [chordSeg_eq] at cornersEq
  have runCorners := perm_flatMap_cons (M.cornerOf T.L hostIn) (fun o => (fringe o).zipIdx.map fun p =>
    leafCorner base T.L (chordIdx fringe (1 + (fringe (M.face (M.bigonQ d))).length) (M.chordRun d) o + 1 + p.2) p.1)
    (M.chordRun d)
  unfold chordRegionNew
  show ([_,_] ++ _ ++ _ :: T.unfoldNodes m.1.length (m.address e₃) (hostIn (M.bigonP d)) w (hostIn (M.bigonQ d)) e₃
    ((liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).map SegTerm.xOut)).Perm _
  rw [← List.singleton_append (l := T.unfoldNodes _ _ _ _ _ _ _),← List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine unf.trans ?_
  rw [stripsEq,cornersEq,← chordSeg_eq]
  refine (strips.append_right _ |>.append_right _).trans ?_
  exact List.Perm.append_left _ (List.Perm.cons _ (List.Perm.append_left _ runCorners))

include W b in
/-- The unfolded corners of the fringe leaves of the segment: those of the surviving `P`, then those of the rest of
the run. -/
theorem chordLeafCorners_split (base : ℕ) :
    chordLeafCorners T M fringe base d = chordFirstLeafCorners T M fringe base d ++
        chordRunLeafCorners T M fringe base d := by
  obtain ⟨-,-,-,-,Dnd,-,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  have Dsplit : M.chordDarts d = M.face (M.bigonQ d) :: M.chordRun d := rfl
  have pSnot : M.face (M.bigonQ d) ∉ M.chordRun d :=
    (List.nodup_cons.mp (show (M.face (M.bigonQ d) :: M.chordRun d).Nodup from Dnd)).1
  have idxR : ∀ o ∈ M.chordRun d, chordIdx fringe 0 (M.face (M.bigonQ d) :: M.chordRun d) o =
      chordIdx fringe (1 + (fringe (M.face (M.bigonQ d))).length) (M.chordRun d) o :=
    fun o ho => by
      rw [chordIdx_tail fringe 0 (M.face (M.bigonQ d)) o (M.chordRun d) (fun h => pSnot (h ▸ ho)),Nat.zero_add]
  unfold chordLeafCorners chordFirstLeafCorners chordRunLeafCorners
  rw [Dsplit,List.flatMap_cons,chordIdx_head]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun p _ => by rw [Nat.zero_add])
    (List.flatMap_congr fun o ho => by rw [idxR o ho])

include W b in
/-- **The nodes of the state after the move** (Section 14): the corners of the live map after the cut, the COPY
nodes with the renamed legs, the physical material with the new strips, and the old nodes with the interior writing
`e₁` and the grouping junctions. -/
theorem tag3WriteChord_nodes (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    {M' : LiveMap} (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.bigonErased d)) (fun o => M.bigonSplice d (M.rot o)) M.pair) :
    (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.2.Perm
      (M'.corners T.L (hostInW M hostIn d) ++ M'.copies T.L (chordLegsAfter M legs root fringe base d) ++
        ([] : List (List ℕ)).map (copyNode T.L) ++ chordPhysicalAfter T M M' root stem fringe base d w ++
        chordOldAfter M hostIn root fringe d e₁ u w e₃ Oold old base m) := by
  have sub := chordOld_subperm T W b base below mod C
  have hA := chordNodes_old T W b base below mod C
  have hB := chordNodes_region T W b base below mod C
  have hC := chordNodes_copies T W b base
  have hD := chordNodes_target T W b base below mod (e₁ := e₁) (u := u) (w := w) (e₃ := e₃) (Oold := Oold) col' step
  have hE := chordNodes_new T W b base (e₁ := e₁) (u := u) (w := w) (e₃ := e₃) (Oold := Oold)
  have hF := chordLeafCorners_split T W b base
  have hO := eraseAll_append_perm old Oold C.interior
  have er := eraseAll_append_perm _ (chordRegionOld T M hostIn root legs fringe base d e₁ u w e₃ Oold) sub
  rw [show (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.2 =
    eraseAll (chordPrepared M fringe base d m).2.2 (chordRegionOld T M hostIn root legs fringe base d e₁ u w e₃ Oold) ++
      chordRegionNew T M hostIn root legs fringe base d e₁ u w e₃ Oold m from rfl]
  refine (List.Perm.append_left _ hE).trans (hD.trans ?_).symm
  rw [hF]
  refine List.perm_iff_count.mpr fun v => ?_
  have cA := hA.count_eq v
  have cB := hB.count_eq v
  have cC := hC.count_eq v
  have cO := hO.count_eq v
  have cR := er.count_eq v
  simp only [List.count_append,List.count_cons,List.count_nil] at cA cB cC cO cR ⊢
  omega

end Chord

end SymPlGH.Record.Direct
