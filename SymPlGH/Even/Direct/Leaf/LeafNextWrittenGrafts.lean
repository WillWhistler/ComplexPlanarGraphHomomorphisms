module

public import SymPlGH.Even.Direct.Leaf.LeafNextGraftWords
public import SymPlGH.Even.Direct.Leaf.LeafNextWritten

/-!
# The written data after the black leaf petal with grafts

Lemmas 14.8, 14.9 and 14.22. When a
leaf of the shore of the leaf lies on the interval, the black leaf petal grafts the leaves of that shore onto the COPY
node of the leaf, and the drawing it writes writes the live map after the cut with the detached COPY node of the leaf
and its grafted decoders (`tag2Write_written`). The closing clears the stem of the leaf onto the legs of the grafts:
its new legs carry the strand of the leaf and its wires the crossing word of the strip of the leaf (`close2_vWords`),
so each grafted decoder, which has the words of a grafted decoder at the end of the sweep (`sweep2_graftWords`), still
has them after the clearing (`clearGraft_graftWords`). The last merge renames the fresh host ribbon of the bare
corner, renamed by the sweep, which is no port of a grafted decoder (`tag2_graftPorts_merge`), so the grafted decoders
keep those words (`tag2Write_graftWords`). With the writer of the black leaf petal without grafts, the drawing written
at a hub of degree at least three writes the live map after the cut (`tag2WriteHub_written`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **The ribbons of a grafted decoder after the clearing of its COPY node** (Section 14): its own ribbons, the new
legs of the clearing and its wires. -/
theorem clearGraft_ribbons (B : ℕ) (ts : List (ℕ × ℕ × ℕ)) (g : GraftedDecoder) (mem : g.root ∈ ts.map (·.1)) :
    ∀ x ∈ (clearGraft B (revChain ts) g).input :: (linkLegs (clearGraft B (revChain ts) g).root
      (clearGraft B (revChain ts) g).links ++ (clearGraft B (revChain ts) g).links.flatMap fun l => [l.1,l.2.1]),
      x ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]) ∨
        x ∈ ts.map (·.2.1) ∨ x ∈ B :: ts.map (·.2.2) := by
  have mem' : g.root ∈ (revChain ts).map (·.1) := by rw [revChain_fst]; exact List.mem_reverse.mpr mem
  obtain ⟨⟨y,w',r',fr⟩,hl,e₁,e₂,m₁,m₂,m₃,-⟩ := clearLinks_lookup B (revChain ts) g.root mem'
  simp only at e₁ e₂ m₁ m₂
  subst e₁ e₂
  rw [revChain_out] at m₁ m₂
  rw [revChain_new,List.mem_reverse] at m₃
  intro x hx
  have own : ∀ z ∈ linkLegs g.root g.links ++ g.links.flatMap (fun l => [l.1,l.2.1]),
      z ∈ g.input :: (linkLegs g.root g.links ++ g.links.flatMap fun l => [l.1,l.2.1]) :=
    fun z hz => List.mem_cons_of_mem _ hz
  simp only [clearGraft,hl,Option.toList_some,List.singleton_append,linkLegs,List.flatMap_cons,List.mem_cons,
    List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | (rfl | hx) | (rfl | rfl) | hx
  · exact Or.inl List.mem_cons_self
  · exact Or.inr (Or.inl m₃)
  · exact Or.inl (own _ (List.mem_append_left _ hx))
  · exact Or.inr (Or.inr m₁)
  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ m₂))
  · exact Or.inl (own _ (List.mem_append_right _ hx))

/-- The named ribbons of the two endpoints met by the closing, among those of the end of a sweep. -/
theorem mem_sideList {a b c d e f g h x : ℕ} (hx : x ∈ [a,d,e,c,f,g]) : x ∈ [a,b,c,d,e,f,g,h] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
  tauto

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The words of the clearing of the stem of the leaf in the closing with grafts** (Section 14): from a
state of the sweep with an empty interval, the new legs of the clearing of the stem of the leaf carry the strand of the
leaf and its wires the crossing word of the strip of the leaf, in the closed drawing. -/
theorem close2_vWords (m : Macro) (s : Bool) (U : SlideSide) (V : GraftSide) (uIn w base e₀ k : ℕ)
    (X : List MacroVertex) (St : T.SweepState2 m s U V uIn w w [] base e₀ k X)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (ndOU : (U.r :: U.others).Nodup) (ndOV : V.others.Nodup) (oneV : V.others ≠ [])
    (wOU : ∀ o ∈ U.others, macroWord m o = [(T.L.strand s,false)]) :
    (∀ x ∈ (clearChain base k V.others 0).map (·.2.1),
      x ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) x = [(T.L.strand (!s),false)]) ∧
    (∀ y ∈ sweepName base k 0 :: (clearChain base k V.others 0).map (·.2.2),
      y ∈ (T.close2 m s U V uIn w base k e₀).2.1.map Prod.fst ∧
        macroWord (T.close2 m s U V uIn w base k e₀) y =
          crossWord (macroWord m) (chainCross [(V.y₁,V.y₂,V.ℓ,false)])) :=
  (T.close2_clearWords m s U V uIn w base e₀ k X St mates ndOU ndOV oneV wOU).1

/-- **The fresh host ribbon of the bare corner, renamed by the sweep, is no port of a grafted decoder** (Lemma 14.9):
before the last merge it is a port of the two-leg COPY node and of one other physical node, the corner of `ay` when no
leaf was slid to the hub and the first slid leaf otherwise. -/
theorem tag2_graftPorts_merge (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ g ∈ graftsPetal M hostIn legs root stem fringe d b, ∀ v ∈ GraftedDecoder.nodes T g, ∀ p ∈ v.2,
      p.1 ≠ tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4) := by
  set τ := tag2Track M hostIn legs root stem fringe d b with hτ
  set ay := M.rot (M.rot (M.face d)) with hay
  set hy₁ := τ (sweepName b 0 4) with hhy₁
  -- the renamed fresh host ribbon of `ay` is a port of at most one physical node before the merge
  have c₁ : (portList (T.tag2PhysPre M hostIn legs root stem fringe d b)).count hy₁ ≤ 1 :=
    T.tag2PhysPre_count M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  -- the bin of the hub and the first slid leaf
  have hbin : ∀ k', 8 ≤ k' → (tag1SideY M legs root stem d b).bin ≠ sweepName b k' 1 := fun k' hk e => by
    have := (sweepName_injective b e).1; omega
  have binIff := sweepTrackName2_bin (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) hbin
  have head := sweepSlidU2_head (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1) hbin
  -- the blocks of the physical nodes before the merge
  set Cr := cornerNode (T.L.corner (M.shore (M.face d))) (tag1SideY M legs root stem d b).r
    (tag1SideY M legs root stem d b).bin (tag1SideY M legs root stem d b).bout with hCr
  set Rs := (blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
    T.tag1StripsBY M legs root d b).map (renameNode τ) with hRs
  set Sl := (tag2SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) with hSl
  set Ot := (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
    stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
      (tag2ChainCY M hostIn legs root stem fringe d b) ++
    [copyNode T.L ((clearChain b (tag2StepY M hostIn fringe d b)
      ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1))] ++
    (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) with hOt
  have pre : T.tag2PhysPre M hostIn legs root stem fringe d b = [Cr] ++ Rs ++ Sl ++ Ot := by
    simp only [tag2PhysPre,hCr,hRs,hSl,hOt,List.append_assoc,← hτ]
  rw [pre] at c₁
  simp only [portList,List.flatMap_append,List.count_append] at c₁
  have crB : (tag1SideY M legs root stem d b).bin = sweepName b 0 4 := rfl
  -- one port `hy₁` outside the grafts
  have one : 1 ≤ ([Cr].flatMap fun v => v.2.map Prod.fst).count hy₁ +
      (Sl.flatMap fun v => v.2.map Prod.fst).count hy₁ := by
    by_cases hs : tag2SlidU M hostIn legs root stem fringe d b = []
    · have b₁ : hy₁ = sweepName b 0 4 := binIff.mpr hs
      have inCr : 1 ≤ (portList [Cr]).count hy₁ := by
        rw [b₁]
        simp [portList,hCr,cornerNode,crB]
      simp only [portList] at inCr
      omega
    · obtain ⟨g,rest,hg⟩ := List.exists_cons_of_ne_nil hs
      have hg' : sweepSlidU2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
          (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))
            b 1) = g :: rest := hg
      have hgIn : g.hostIn = hy₁ := head g (by rw [hg']; rfl)
      have inSl : 1 ≤ (Sl.flatMap fun v => v.2.map Prod.fst).count hy₁ := by
        refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨cornerNode (T.L.corner g.shore) (linkEnd g.leg g.links)
          g.hostIn g.hostOut,?_,?_⟩)
        · rw [hSl,hg]
          simp [FringeLeaf.nodes]
        · simp [cornerNode,hgIn]
      omega
  intro g hg v hv p hp e
  have inOt : 1 ≤ (Ot.flatMap fun v => v.2.map Prod.fst).count hy₁ := by
    refine List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨v,?_,?_⟩)
    · rw [hOt]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))
    · rw [← e]; exact List.mem_map_of_mem hp
  omega

/-- **The grafted decoders after the black leaf petal have the words of grafted decoders** (Section 14):
each has them at the end of the sweep, keeps them through the closing, gains the strip of the clearing of the stem of
the leaf, whose wires carry the crossing word of the strip of the leaf, and keeps them through the last merge. -/
theorem tag2Write_graftWords (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    ∀ g ∈ graftsPetal M hostIn legs root stem fringe d b,
      T.GraftWords (macroWord (T.tag2Write M hostIn legs root stem fringe d b m)) g := by
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨X',Sf,pX'⟩ := T.sweep2_physNodes (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have GW := T.sweep2_graftWords (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  obtain ⟨gs1,gs2,gs3⟩ := St.graft_safe
  obtain ⟨-,er,-,eo,-,-,-,-⟩ := sweepEnd2_sides (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
    (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
    (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
    (passIn (fringe d) (hostIn d) (hostName (M.name d)))
  obtain ⟨-,-,ndCY⟩ := T.tag2_nds M m hostIn legs physical old root stem fringe W d bl hub b hb
  have Yw := T.tag2_yWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  obtain ⟨-,-,-,-,-,-,-,wO₈⟩ := Yw
  have frame := T.sweep2_frame (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have C₈ := St.core
  have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have val := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have gp := T.tag2_graftPorts_merge M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
  dsimp only at K₀ val Dm
  obtain ⟨-,-,-,-,-,-,ndOV,oneV,-⟩ := K₀
  obtain ⟨-,wfC,-⟩ := val
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfs
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set m₈ := T.tag2Prepare M hostIn legs root stem fringe d b m with hm₈
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs m₈ U V (hostIn (M.face d)) vIn with hmS
  obtain ⟨-,-,-,vold,vbased⟩ := Sf.wordsV
  -- the other legs of the hub at the end of the sweep
  have ndOU : (E.1.r :: E.1.others).Nodup := by rw [er,eo]; exact ndCY
  have wOU : ∀ o ∈ E.1.others, macroWord mS o = [(T.L.strand se,false)] := by
    rw [eo]
    intro o ho
    rw [(frame o (C₈.othersIn T o (List.mem_append_left _ ho)) (C₈.others o (List.mem_append_left _ ho))).2]
    exact wO₈ o ho
  obtain ⟨-,keepC⟩ := T.close2_keep mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
    ndOU ndOV oneV wOU
  obtain ⟨lV,wV⟩ := T.close2_vWords mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf mates
    ndOU ndOV oneV wOU
  obtain ⟨-,-,-,keepM⟩ := T.removeHostCopy_spec _ wfC _ _ _ (List.perm_cons_erase cC) wy w₂ a₂
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  -- the decoders grafted by the sweep are physical other nodes at its end, away from the named ribbons
  have gNodes : ∀ g₀ ∈ sweepGraftsV se b n 8 fs V.y₂ vIn, ∀ v ∈ g₀.nodes T, v ∈ X' := by
    intro g₀ hg₀ v hv
    have h₁ : v ∈ T.sweepPhysX2 se b n 8 fs U V vIn (T.physOf X) :=
      (T.sweepPhysX2_perm se b n 8 fs U V vIn (T.physOf X)).symm.subset (List.mem_append_right _
        ((T.sweepGraftNodes2_perm se b n 8 fs U V vIn gs1 gs2 gs3).symm.subset (List.mem_flatMap.mpr ⟨g₀,hg₀,hv⟩)))
    exact (List.mem_filter.mp (pX'.symm.subset h₁)).1
  have away : ∀ g₀ ∈ sweepGraftsV se b n 8 fs V.y₂ vIn, ∀ x ∈ g₀.input :: (linkLegs g₀.root g₀.links ++
      g₀.links.flatMap fun l => [l.1,l.2.1]), x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro g₀ hg₀ x hx h
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (T.graftRibbons_ports g₀ x hx)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact Sf.xPorts T v (gNodes g₀ hg₀ v hv) p hp' (List.mem_append_left _ (mem_sideList h))
  -- the roots of the grafts are the other legs of the leaf
  have oV : E.2.1.others = (sweepGraftsV se b n 8 fs V.y₂ vIn).map GraftedDecoder.root := by
    rw [hE,sweepEnd2_others_grafts]; rfl
  have shV := sweepGraftsV_shore se b n 8 fs V.y₂ vIn
  intro g hg
  have hg' := hg
  unfold graftsPetal at hg'
  obtain ⟨g₀,hg₀,rfl⟩ := List.mem_map.mp hg'
  have hgC : T.GraftWords (macroWord mC) g₀ :=
    (GW g₀ hg₀).1.congr T fun x hx => (keepC x ((GW g₀ hg₀).2 x hx) (away g₀ hg₀ x hx)).2
  have mem : g₀.root ∈ (clearChain b (8 + 2 * n) E.2.1.others 0).map (·.1) := by
    rw [clearChain_fst,oV]; exact List.mem_map_of_mem hg₀
  have wordsC : T.GraftWords (macroWord mC)
      (clearGraft (sweepName b (8 + 2 * n) 0) (revChain (clearChain b (8 + 2 * n) E.2.1.others 0)) g₀) := by
    refine T.clearGraft_graftWords (macroWord mC) _ _ g₀ _ hgC mem (fun x hx => ?_) (fun y hy => (wV y hy).2) ?_ ?_
    · rw [shV g₀ hg₀]; exact (lV x hx).2
    · refine old_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact vold
    · refine pathChain_crossWord _ _ _ fun e he => ?_
      simp [chainCross,linkOuter] at he
      rw [he]; exact vbased
  have mem' : g₀.root ∈ (clearChain b (8 + 2 * n) E.2.1.others 0).map (·.1) := mem
  refine wordsC.congr T fun x hx => ?_
  have xC : x ∈ mC.2.1.map Prod.fst := by
    rcases clearGraft_ribbons _ _ g₀ mem' x hx with h | h | h
    · exact (keepC x ((GW g₀ hg₀).2 x h) (away g₀ hg₀ x h)).1
    · exact (lV x h).1
    · exact (wV x h).1
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (T.graftRibbons_ports _ x hx)
  obtain ⟨p,hp',e⟩ := List.mem_map.mp hp
  have ne := gp _ hg v hv p hp'
  rw [e] at ne
  exact (keepM x xC ne).2

/-- **The state after the black leaf petal with grafts** (Lemmas 14.9 and 14.22): the drawing written by
`tag2Write` writes the live map after the cut, with the detached COPY node of the leaf and its grafted decoders. -/
theorem tag2Write_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    WrittenGrafts T M' (T.tag2Write M hostIn legs root stem fringe d b m)
      (hostInPetal M hostIn legs root stem fringe d b) (legsPetal M hostIn legs root stem fringe d b)
      (detachedPetal M hostIn legs root stem fringe d b) (graftsPetal M hostIn legs root stem fringe d b)
      (T.physicalPetal M M' hostIn legs root stem fringe d b)
      (T.nonPhys (T.tag2Write M hostIn legs root stem fringe d b m).2.2)
      (rootPetal M hostIn legs root stem fringe d b) (stemPetal M hostIn legs root stem fringe d b)
      (fringePetal M hostIn legs root stem fringe d b) := by
  have nb : ¬ ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) := fun h' => by
    obtain ⟨f,hf,ne⟩ := graft; exact ne (h' f hf)
  have e : T.tag2WriteHub M hostIn legs root stem fringe d b m =
      T.tag2Write M hostIn legs root stem fringe d b m := by
    unfold tag2WriteHub; exact ite_eq_right_iff.mpr fun h' => absurd h' nb
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  dsimp only at K₀
  obtain ⟨-,-,-,-,-,-,ndOV,-,-⟩ := K₀
  have CW := T.tag2_closeWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates
  obtain ⟨lCY,wCY,oCY,pCY⟩ := CW
  have Sp := T.tag2_separate M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates col' step
  obtain ⟨sO,sY,sA,sL⟩ := Sp
  have wf := (T.tag2WriteHub_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
    T.q_nonzero).2.1
  have ch := T.tag2_chains M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP lCY wCY oCY pCY
    step
  have lv := T.tag2_leaves M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  have hw := T.tag2_hostWord M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  have how := T.tag2_hostOutWord M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP step
  rw [e] at wf ch lv hw how
  have nodes := T.tag2Write_nodes M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP col' step
    graft
  have roots := tag2_graftRoots M hostIn legs root stem fringe d b graft ndOV
  have hn : (T.tag2Write M hostIn legs root stem fringe d b m).2.2.Perm
      ((detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L) ++
        (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
        (M'.corners T.L (hostInPetal M hostIn legs root stem fringe d b) ++
          M'.copies T.L (legsPetal M hostIn legs root stem fringe d b) ++
          (M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k))
            (rootPetal M hostIn legs root stem fringe d b k) (stemPetal M hostIn legs root stem fringe d b k) ++
            (fringePetal M hostIn legs root stem fringe d b k).flatMap (FringeLeaf.nodes T)) ++
          T.nonPhys (T.tag2Write M hostIn legs root stem fringe d b m).2.2)) := by
    refine nodes.trans ?_
    unfold physicalPetal
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append]; omega
  exact { wf := wf
          coloured := col'
          shored := sh'
          nodes := nodes
          phys := List.Perm.refl _
          ends := T.tag2_ends M M' m hostIn legs physical old root stem fringe W d bl hub b step
          copyLegs := T.tag2_copyLegs M M' m hostIn legs physical old root stem fringe W d bl hub b hb col' step
          copy_rot := T.tag2_copyRot M M' m hostIn legs physical old root stem fringe W d bl hub b hb col' step
          paths := T.tag2_paths M M' m hostIn legs physical old root stem fringe W d bl hub b hb step
          chains := ch
          leaves := lv
          hostWord := hw
          hostOutWord := how
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL
          roots := roots
          graftWords := T.tag2Write_graftWords M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP
            graft
          graftShores := tag2_graftShores M hostIn legs root stem fringe d b
          graftLegs := T.graftLegs_of_ports _ wf _ _ _ hn roots }

/-- **The state after the black leaf petal at a hub of degree at least three** (Lemmas 14.9 and 14.22): the
drawing written by `tag2WriteHub` writes the live map after the cut, with the detached COPY node of the leaf and its
grafted decoders when a leaf of the shore of the leaf lies on the interval, and none otherwise. -/
theorem tag2WriteHub_written (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenGrafts T M' (T.tag2WriteHub M hostIn legs root stem fringe d b m)
      (hostInPetal M hostIn legs root stem fringe d b) (legsPetal M hostIn legs root stem fringe d b)
      (detachedPetal M hostIn legs root stem fringe d b) (graftsPetal M hostIn legs root stem fringe d b)
      (T.physicalPetal M M' hostIn legs root stem fringe d b)
      (T.nonPhys (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2)
      (rootPetal M hostIn legs root stem fringe d b) (stemPetal M hostIn legs root stem fringe d b)
      (fringePetal M hostIn legs root stem fringe d b) := by
  by_cases bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)
  · have e : T.tag2WriteHub M hostIn legs root stem fringe d b m =
        T.tag2WriteBare M hostIn legs root stem fringe d b m := by
      unfold tag2WriteHub; exact ite_eq_left_iff.mpr fun h' => absurd bare h'
    have hgr : graftsPetal M hostIn legs root stem fringe d b = [] := by
      unfold graftsPetal; rw [sweepGraftsV_bare _ _ _ _ _ _ _ bare,List.map_nil]
    have hdt : detachedPetal M hostIn legs root stem fringe d b = [] := by
      unfold detachedPetal; exact ite_eq_left bare
    rw [e,hgr,hdt]
    exact (T.tag2WriteBare_written M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP col'
      sh' step bare).to_grafts
  · have graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d) := by
      by_contra hc
      exact bare fun f hf => Classical.byContradiction fun hs => hc ⟨f,hf,hs⟩
    have e : T.tag2WriteHub M hostIn legs root stem fringe d b m =
        T.tag2Write M hostIn legs root stem fringe d b m := by
      unfold tag2WriteHub; exact ite_eq_right_iff.mpr fun h' => absurd h' bare
    rw [e]
    exact T.tag2Write_written M M' m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP col' sh' step
      graft

end ReplayTable

end SymPlGH.Record.Direct
