module

public import SymPlGH.Even.Direct.Leaf.LeafNextYWords

/-!
# The leaves slid to the hub by the black leaf petal

See Section 14. A leaf among the other nodes of a state of the sweep of
the black leaf petal keeps the structure of a fringe leaf to the end of the sweep, renamed along the sweep
(`sweep2_leafShape`); a leaf slid to the bare corner `ay` has that structure at its slide
(`sweepCore_afterJ_slidShape`), so all slid leaves have it at the end of the sweep (`sweep2_slidShapes`). A port of
a node among the other nodes at the end of the sweep, renamed by the merge of the host identity of `ay`, carries its
word to the written drawing (`tag2Write_endWord`, `tag2WriteBare_endWord`; without grafts no physical node there reads
the merged `Y` ribbon of the strip of the leaf, `tag2_sweepAvoid`); so the slid leaves, renamed by that merge, are
fringe leaves of the written drawing (`tag2_slidShape`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A leaf among the other nodes of a state of the sweep of the black leaf petal keeps its structure to the end of
the sweep**, renamed along the sweep. -/
theorem sweep2_leafShape (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
    (X : List MacroVertex) (len : fs.length ≤ n) (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X)
    (g : FringeLeaf) (gX : ∀ v ∈ FringeLeaf.nodes T g, v ∈ X)
    (shape : T.LeafShape (macroWord m) g ∧ PathChain T.letterPath 1 (macroWord m g.input) ∧
      macroWord m g.hostIn = [(T.L.host,false)] ∧ macroWord m g.hostOut = [(T.L.host,false)]) :
    T.LeafShape (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn))
        (g.renameAll (sweepTrackName2 s base n k fs U V)) ∧
      PathChain T.letterPath 1 (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn)
        (g.renameAll (sweepTrackName2 s base n k fs U V)).input) ∧
      macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) (g.renameAll (sweepTrackName2 s base n k fs U V)).hostIn =
        [(T.L.host,false)] ∧
      macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) (g.renameAll (sweepTrackName2 s base n k fs U V)).hostOut =
        [(T.L.host,false)] := by
  have port : ∀ v ∈ FringeLeaf.nodes T g, ∀ p ∈ v.2,
      macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) (sweepTrackName2 s base n k fs U V p.1) = macroWord m p.1 :=
    fun v hv p hp => T.sweep2_trackWord s base e₀ mates n k fs m U V uIn uOut vIn X len St v (gX v hv) p hp
  have tw : ∀ e ∈ g.input :: (linkLegs g.leg g.links ++ chainYs g.links),
      macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) (sweepTrackName2 s base n k fs U V e) = macroWord m e := by
    intro e he
    obtain ⟨v,hv,p,hp,rfl⟩ := T.leaf_port_of_mem g e he
    exact port v hv p hp
  obtain ⟨⟨vi,hvi,pi,hpi,ei⟩,⟨vo,hvo,po,hpo,eo⟩⟩ := T.leaf_hostPorts g
  have hin := port vi hvi pi hpi
  have hout := port vo hvo po hpo
  rw [ei] at hin
  rw [eo] at hout
  refine ⟨shape.1.renameAll T _ tw,?_,hin.trans shape.2.2.1,hout.trans shape.2.2.2⟩
  show PathChain T.letterPath 1 (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn)
    (sweepTrackName2 s base n k fs U V g.input))
  rw [tw g.input List.mem_cons_self]
  exact shape.2.1

/-- **The leaves slid to the hub by the sweep of the black leaf petal keep the structure of fringe leaves to its end**
(Section 14). -/
theorem sweep2_slidShapes (s : Bool) (base e₀ : ℕ) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    ∀ (n k : ℕ) (fs : List FringeLeaf) (m : Macro) (U : SlideSide) (V : GraftSide) (uIn uOut vIn : ℕ)
      (X : List MacroVertex), fs.length ≤ n → T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X →
      ∀ g ∈ sweepSlidU2 s base n k fs U V,
        T.LeafShape (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn)) g ∧
        PathChain T.letterPath 1 (macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) g.input) ∧
        macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) g.hostIn = [(T.L.host,false)] ∧
        macroWord (T.sweep2 s base e₀ n k fs m U V uIn vIn) g.hostOut = [(T.L.host,false)] := by
  intro n
  induction n with
  | zero => intro k fs m U V uIn uOut vIn X _ _ g hg; simp [sweepSlidU2] at hg
  | succ n ih =>
      intro k fs m U V uIn uOut vIn X len St g hg
      rcases fs with _ | ⟨f,rest⟩
      · simp [sweepSlidU2] at hg
      have lenRest : rest.length ≤ n := by simpa using len
      by_cases hf : f.shore = s
      · simp only [sweepSlidU2,hf,↓reduceIte,List.mem_cons] at hg
        simp only [sweep2,hf,↓reduceIte]
        have St' := T.sweepState2_afterJ_next m s U V uIn uOut vIn f rest base e₀ k X St hf
        rcases hg with rfl | hg
        · refine T.sweep2_leafShape s base e₀ mates n (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' _
            (fun v hv => List.mem_append_left _ (List.mem_append_right _ hv)) ?_
          exact T.sweepCore_afterJ_slidShape m s U _ _ _ uIn uOut vIn f rest base e₀ k X St.core
        · exact ih (k+1) rest _ _ V uIn f.hostOut vIn _ lenRest St' g hg
      · have hf' : f.shore = !s := Bool.eq_not_iff.mpr hf
        simp only [sweepSlidU2,hf,↓reduceIte] at hg
        simp only [sweep2,hf,↓reduceIte]
        by_cases ne : rest = []
        · subst ne
          have hv' : vIn = f.hostOut := St.core.path.2
          subst hv'
          have p0 : T.passOpt m (!s) (sweepPassName base k []) [] (linkEnd f.leg f.links) f.hostIn f.hostOut
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ = m := by
            simp [passOpt]
          simp only [p0,passedLeaf_nil,List.map_nil,shiftPath] at hg ⊢
          have St₁ : T.SweepState2 m s U V uIn uOut f.hostOut ([] ++ [f]) base e₀ (k+1) X := St.mono T (Nat.le_succ k)
          have St₂ := T.sweepState2_graft_next m s U V uIn uOut f.hostOut [] f base e₀ (k+1) X St₁ hf'
          exact ih (k+2) [] _ U _ uIn uOut f.hostIn _ (Nat.zero_le _) St₂ g hg
        · have p0 : T.passOpt m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ =
              T.passStep m (!s) (sweepPassName base k rest) rest (linkEnd f.leg f.links) f.hostIn vIn
              f.hostOut (sweepName base k 3) (sweepName base k 4) (sweepName base k 5) e₀ := by
            simp only [passOpt,ne,↓reduceIte]
          simp only [p0]
          have St₁ := T.sweepState2_pass_next m s U V uIn uOut vIn f rest base e₀ k X St hf' ne mates
          have St₂ := T.sweepState2_graft_next _ s U V uIn f.hostIn vIn _ _ base e₀ (k+1) _ St₁ hf'
          exact ih (k+2) _ _ U _ uIn f.hostIn _ _ (by rw [shiftPath_length,List.length_map]; exact lenRest) St₂
            g hg

/-- **No physical node at the end of the sweep reads the second `Y` ribbon of the strip of the leaf** when every leaf
of the interval has the shore of the hub (Lemma 14.9): the nodes of the prepared drawing other than the far end read
names below the base and names of steps `0`, `5` and `6`, and the slides write names of their own steps. -/
theorem tag2_sweepAvoid (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    ∀ v ∈ T.sweepPhysX2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d))) (T.physOf X),
      ∀ p ∈ v.2, p.1 ≠ sweepName b 1 2 := by
  have hry := W.tag2_hry bl hub
  have rest₈ := T.tag2Prepare_restPhys M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP X St
  have C₈ := St.core
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfsD
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  refine T.sweepPhysX2_avoid se b _ 8 fs U V vIn _ _ bare ?_ ?_ ?_ ?_ ?_
  · intro v hv p hp e
    rcases T.tag2PrepRest_ports M m hostIn legs physical old root stem fringe W d bl hub b hb v
      (rest₈.subset hv) p hp with h | h | ⟨j,h | h⟩ <;> rw [e] at h
    · have := sweepName_ge b 1 2; omega
    · have := (sweepName_injective b h).1; omega
    · have := (sweepName_injective b h).1; omega
    · have := (sweepName_injective b h).1; omega
  · intro e; have := (sweepName_injective b e).1; omega
  · intro e; have := (sweepName_injective b e).1; omega
  · intro f hf x hx e
    have nd := C₈.nd
    have yIn : V.y₂ ∈ coreNames U (graftNames V) (hostIn (M.face d)) := by simp [coreNames,graftNames]
    have hx' : x ∈ hostName (M.name (M.face d)) :: fs.flatMap leafRibbons := by
      rcases List.mem_cons.mp hx with rfl | hx
      · have hi := hostPath_ins fs _ _ C₈.path
        have : f.hostIn ∈ fs.map FringeLeaf.hostIn ++ [vIn] := List.mem_append_left _ (List.mem_map_of_mem hf)
        rw [hi] at this
        rcases List.mem_cons.mp this with h | h
        · exact h ▸ List.mem_cons_self
        · obtain ⟨g,hg,eg⟩ := List.mem_map.mp h
          rw [← eg]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g,hg,List.mem_cons_self⟩)
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
    have hz : V.y₂ = x := e.symm
    exact List.disjoint_of_nodup_append nd yIn (by rw [hz]; exact hx')
  · intro k' j hk e; have := (sweepName_injective b e).1; omega

/-- **A port of the other nodes at the end of the sweep is carried to the drawing written by the black leaf petal with
grafts** (Lemma 14.9): renamed by the merge of the host identity of `ay`, it is a ribbon of the written drawing with the
word it had at the end of the sweep. -/
theorem tag2Write_endWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) (X' : List MacroVertex)
    (Sf : T.SweepState2 (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) (M.shore (M.face d))
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1 (hostIn (M.face d))
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2 [] b m.1.length
      (8 + 2 * (tag1Interval M hostIn fringe d b).length) X') :
    ∀ v ∈ X', ∀ p ∈ v.2,
      tag2Merge M hostIn legs root stem fringe d b p.1 ∈
          (T.tag2Write M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2Write M hostIn legs root stem fringe d b m)
            (tag2Merge M hostIn legs root stem fringe d b p.1) =
          macroWord (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
            (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
            (tag1SideY M legs root stem d b)
            (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
              (sweepName b 0 2)) b 1)
            (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) p.1 := by
  intro v vX p hp
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have K₀ := T.tag2Close_keep M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft X St
  have val := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at K₀ val Dm
  obtain ⟨-,-,-,-,keepC₀,-⟩ := K₀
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
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst, x ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have outX : p.1 ∉ [E.1.n,E.2.1.n,E.2.1.ℓ,E.1.ℓ,hostIn (M.face d),E.2.2] := by
    intro h
    refine Sf.xPorts T _ vX _ hp ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h] <;>
      simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC := keepC _ (Sf.xName T _ vX _ hp) outX
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2Write M hostIn legs root stem fringe d b m = mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] :=
    rfl
  have hM : tag2Merge M hostIn legs root stem fringe d b p.1 = mergeRename [(hy,hy')] p.1 := rfl
  rw [hw,hM,mergeRename_one]
  by_cases hx : p.1 = hy'
  · rw [ite_eq_left hx]
    have hyIn : hy ∈ mC.2.1.map Prod.fst := wfC.ports _ cC (hy,false) (by simp [copyNode])
    have k := keep₂ hy hyIn a₂
    refine ⟨k.1,?_⟩
    rw [k.2,wy,← kC.2,hx,w₂]
  · rw [ite_eq_right hx]
    have k := keep₂ _ kC.1 hx
    exact ⟨k.1,k.2.trans kC.2⟩

/-- **A port of the other nodes at the end of the sweep is carried to the drawing written by the black leaf petal
without grafts** (Lemma 14.9), when it is not the second `Y` ribbon of the strip of the leaf. -/
theorem tag2WriteBare_endWord (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) (X' : List MacroVertex)
    (Sf : T.SweepState2 (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
        (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) (M.shore (M.face d))
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).1
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.1 (hostIn (M.face d))
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2
      (sweepEnd2 (M.shore (M.face d)) b (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b)
        (tag1SideY M legs root stem d b)
        (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
        (passIn (fringe d) (hostIn d) (hostName (M.name d)))).2.2 [] b m.1.length
      (8 + 2 * (tag1Interval M hostIn fringe d b).length) X') :
    ∀ v ∈ X', ∀ p ∈ v.2, p.1 ≠ sweepName b 1 2 →
      tag2Merge M hostIn legs root stem fringe d b p.1 ∈
          (T.tag2WriteBare M hostIn legs root stem fringe d b m).2.1.map Prod.fst ∧
        macroWord (T.tag2WriteBare M hostIn legs root stem fringe d b m)
            (tag2Merge M hostIn legs root stem fringe d b p.1) =
          macroWord (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
            (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
            (tag1SideY M legs root stem d b)
            (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1)
              (sweepName b 0 2)) b 1)
            (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) p.1 := by
  intro v vX p hp p12
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare
  have D := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry T.q_nonzero
    bare X St
  dsimp only at Dm D
  obtain ⟨cC,wy,w₂,a₂⟩ := Dm
  obtain ⟨-,-,-,eV,-,wfC,-,keepC₀,-⟩ := D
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
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  set τ := sweepTrackName2 se b n 8 fs U V with hτ
  set hy := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy
  set hy' := τ U.bin with hhy'
  have keepC : ∀ x ∈ mS.2.1.map Prod.fst,
      x ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] →
      x ∈ mC.2.1.map Prod.fst ∧ macroWord mC x = macroWord mS x := keepC₀
  have y₂Eq : E.2.1.y₂ = sweepName b 1 2 := by rw [eV]; rfl
  have outX : p.1 ∉ [E.2.1.n,E.2.1.ℓ,hostIn (M.face d),E.2.1.y₂,E.1.n,E.1.ℓ,E.2.2] := by
    intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h | h | h | h | h
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · rw [y₂Eq] at h; exact p12 h
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
    · refine Sf.xPorts T _ vX _ hp ?_
      rw [h]; simp only [List.mem_append,List.mem_cons,eq_self_iff_true,true_or,or_true]
  have kC := keepC _ (Sf.xName T _ vX _ hp) outX
  obtain ⟨-,-,-,keep₂⟩ := T.removeHostCopy_spec mC wfC hy hy' _ (List.perm_cons_erase cC) wy w₂ a₂
  have hw : T.tag2WriteBare M hostIn legs root stem fringe d b m =
      mC.mergeRegion [copyNode T.L [hy,hy']] [] [(hy,hy')] := rfl
  have hM : tag2Merge M hostIn legs root stem fringe d b p.1 = mergeRename [(hy,hy')] p.1 := rfl
  rw [hw,hM,mergeRename_one]
  by_cases hx : p.1 = hy'
  · rw [ite_eq_left hx]
    have hyIn : hy ∈ mC.2.1.map Prod.fst := wfC.ports _ cC (hy,false) (by simp [copyNode])
    have k := keep₂ hy hyIn a₂
    refine ⟨k.1,?_⟩
    rw [k.2,wy,← kC.2,hx,w₂]
  · rw [ite_eq_right hx]
    have k := keep₂ _ kC.1 hx
    exact ⟨k.1,k.2.trans kC.2⟩

/-- **The leaves slid to the hub are fringe leaves of the drawing written by the black leaf petal**
(Section 14): renamed by the merge of the host identity of `ay`, a slid leaf has the structure of a
fringe leaf, an input
based at the source one and the host word on its outgoing host ribbon. -/
theorem tag2_slidShape (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ g ∈ tag2SlidU M hostIn legs root stem fringe d b,
      T.LeafShape (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m))
          (g.renameAll (tag2Merge M hostIn legs root stem fringe d b)) ∧
        PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
          (g.renameAll (tag2Merge M hostIn legs root stem fringe d b)).input) ∧
        macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
          (g.renameAll (tag2Merge M hostIn legs root stem fringe d b)).hostOut = [(T.L.host,false)] := by
  intro g hg
  have hry := W.tag2_hry bl hub
  obtain ⟨-,X,St⟩ := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨X',Sf,phX'⟩ := T.sweep2_physNodes (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St
  have sh := T.sweep2_slidShapes (M.shore (M.face d)) b m.1.length mates _ 8 _ _ _ _ _ _ _ X le_rfl St g hg
  -- the nodes of the slid leaf are other nodes at the end of the sweep
  have inPhys : ∀ v ∈ FringeLeaf.nodes T g, v ∈ T.sweepPhysX2 (M.shore (M.face d)) b
      (tag1Interval M hostIn fringe d b).length 8 (tag1Interval M hostIn fringe d b) (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (passIn (fringe d) (hostIn d) (hostName (M.name d))) (T.physOf X) := fun v hv =>
    (T.sweepPhysX2_perm _ b _ 8 _ _ _ _ (T.physOf X)).symm.subset
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hv⟩)))
  have vX' : ∀ v ∈ FringeLeaf.nodes T g, v ∈ X' := fun v hv =>
    (List.mem_filter.mp (phX'.symm.subset (inPhys v hv))).1
  -- its ribbons are carried by the closing and the merge with their words
  have carriedP : ∀ v ∈ FringeLeaf.nodes T g, ∀ p ∈ v.2, ∀ e, p.1 = e →
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) (tag2Merge M hostIn legs root stem fringe d b e) =
        macroWord (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
          (tag1SideY M legs root stem d b)
          (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
          (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) e := by
    intro v hv p hp e pe
    rw [← pe]
    unfold tag2WriteHub
    split_ifs with bare
    · have av := T.tag2_sweepAvoid M m hostIn legs physical old root stem fringe W d bl hub b hb oldNP bare X St v
        (inPhys v hv) p hp
      exact (T.tag2WriteBare_endWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates bare X' Sf v
        (vX' v hv) p hp av).2
    · push Not at bare
      exact (T.tag2Write_endWord M m hostIn legs physical old root stem fringe W d bl hub b hb mates bare X' Sf v
        (vX' v hv) p hp).2
  have carried : ∀ e ∈ g.input :: (linkLegs g.leg g.links ++ chainYs g.links),
      macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m) (tag2Merge M hostIn legs root stem fringe d b e) =
        macroWord (T.sweep2 (M.shore (M.face d)) b m.1.length (tag1Interval M hostIn fringe d b).length 8
          (tag1Interval M hostIn fringe d b) (T.tag2Prepare M hostIn legs root stem fringe d b m)
          (tag1SideY M legs root stem d b)
          (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
          (hostIn (M.face d)) (passIn (fringe d) (hostIn d) (hostName (M.name d)))) e := fun e he => by
    obtain ⟨v,hv,p,hp,pe⟩ := T.leaf_port_of_mem g e he
    exact carriedP v hv p hp e pe
  obtain ⟨-,⟨vo,hvo,po,hpo,eo⟩⟩ := T.leaf_hostPorts g
  refine ⟨sh.1.renameAll T _ carried,?_,(carriedP vo hvo po hpo _ eo).trans sh.2.2.2⟩
  show PathChain T.letterPath 1 (macroWord (T.tag2WriteHub M hostIn legs root stem fringe d b m)
    (tag2Merge M hostIn legs root stem fringe d b g.input))
  rw [carried g.input List.mem_cons_self]
  exact sh.2.1

end ReplayTable

end SymPlGH.Record.Direct
