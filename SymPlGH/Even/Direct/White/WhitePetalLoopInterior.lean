module

public import SymPlGH.Even.Direct.White.WhitePetalLoopPorts
public import SymPlGH.Even.Direct.White.WhitePetalLoopOld
public import SymPlGH.Even.Direct.GatherBigonFuse
public import SymPlGH.Even.Direct.White.WhitePetalRegionNatural
public import SymPlGH.Even.Direct.Tag3.Tag3ChordPorts

/-!
# The interior of the petal in the bundled front

See Lemma 14.11. The nodes of the bundled front that are not
physical are the old nodes, renamed, and the junctions of the move (`tag4Loop_nonPhys`). The interior of the petal is
the set of those nodes joined to the outer ribbon `u` of the loop strip through such nodes (`tag4Interior`). It reads
each of its own ribbons (`tag4IO`) at both ends and `u` once, unflagged (`tag4Interior_ports`): its ribbons lie on the
petal, where a physical node reads only `u` (`tag4Loop_physSide`), and every ribbon of old letters has one end of each
flag (`tag4WriteLoop_opposite`).

* `bigonInterior_flag`, `bigonInterior_one`, `portList_count_filter`.
* `ReplayTable.tag4Interior`, `ReplayTable.tag4IO`, `ReplayTable.tag4LoopOuter_physical`,
  `ReplayTable.tag4Loop_nonPhys`, `ReplayTable.tag4Interior_ports`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A flagged port of a list of nodes on a ribbon joined to `u` through them is a port of the interior at `u`. -/
theorem bigonInterior_flag {N : List MacroVertex} {u : ℕ} {q : ℕ × Bool} (lk : NamesLinked N q.1 u)
    (h : q ∈ N.flatMap Prod.snd) : q ∈ (bigonInterior N u u).flatMap Prod.snd := by
  obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨v,mem_bigonInterior.mpr ⟨hv,q,hq,Or.inl lk⟩,hq⟩

/-- The ports of a list of nodes on a ribbon are those of the nodes passing a test and those of the others. -/
theorem portList_count_filter (L : List MacroVertex) (p : MacroVertex → Bool) (e : ℕ) :
    (portList L).count e = (portList (L.filter p)).count e + (portList (L.filter fun v => !p v)).count e := by
  have := ((List.filter_append_perm p L).flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq e
  simp only [List.flatMap_append,List.count_append] at this
  simp only [portList]
  omega

/-- **The interior at one lead** (Section 14): when a list of nodes reads every ribbon joined to `u` through
it twice, with both flags, and `u` once, unflagged, the nodes joined to `u` read their own ribbons at both ends and `u`
unflagged. -/
theorem bigonInterior_one {N : List MacroVertex} {u : ℕ}
    (cnt : ∀ e ∈ portList N, NamesLinked N e u → e ≠ u → (portList N).count e = 2)
    (cntU : (portList N).count u = 1)
    (ends : ∀ e ∈ portList N, NamesLinked N e u → e ≠ u →
      (e,false) ∈ N.flatMap Prod.snd ∧ (e,true) ∈ N.flatMap Prod.snd)
    (bd : (u,false) ∈ N.flatMap Prod.snd) :
    ((bigonInterior N u u).flatMap Prod.snd).Perm (bothEnds (bigonIO (bigonInterior N u u) u u) ++ [(u,false)]) ∧
      (bigonIO (bigonInterior N u u) u u).Nodup ∧ u ∉ bigonIO (bigonInterior N u u) u u := by
  set O := bigonInterior N u u with hO
  set IO := bigonIO O u u with hIO
  have allIn : ∀ e, NamesLinked N e u → ∀ v ∈ N, e ∈ v.2.map Prod.fst → v ∈ O := by
    intro e he v hv hev
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    exact mem_bigonInterior.mpr ⟨hv,p,hp,Or.inl he⟩
  have linked : ∀ e ∈ portList O, NamesLinked N e u ∧ e ∈ portList N := by
    intro e he
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    refine ⟨?_,List.mem_flatMap.mpr ⟨v,(mem_bigonInterior.mp hv).1,hev⟩⟩
    rcases bigonInterior_linked hv hp with h | h <;> exact h
  have bd' : (u,false) ∈ O.flatMap Prod.snd := bigonInterior_flag (q := (u,false)) Relation.ReflTransGen.refl bd
  have uIn : u ∈ portList O := by
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp bd'
    exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (f := Prod.fst) hq⟩
  have memIO : ∀ e, e ∈ IO ↔ e ∈ portList O ∧ e ≠ u := by
    intro e
    simp only [hIO,bigonIO,List.mem_dedup,List.mem_filter,decide_eq_true_eq,and_self]
  have uIO : u ∉ IO := fun h => ((memIO u).mp h).2 rfl
  have ndIO : IO.Nodup := List.nodup_dedup _
  have cntO : ∀ e ∈ portList O, (portList O).count e = if e = u then 1 else 2 := by
    intro e he
    obtain ⟨lk,hN⟩ := linked e he
    rw [bigonInterior_count (allIn e lk)]
    split_ifs with h
    · rw [h]; exact cntU
    · exact cnt e hN lk h
  have countIO : ∀ e, IO.count e = if e ∈ portList O ∧ e ≠ u then 1 else 0 := by
    intro e
    split_ifs with h
    · exact List.count_eq_one_of_mem ndIO ((memIO e).mpr h)
    · exact List.count_eq_zero.mpr fun h' => h ((memIO e).mp h')
  have Oports : (portList O).Perm (IO ++ (IO ++ [(u,false)].map Prod.fst)) := by
    rw [List.perm_iff_count]
    intro e
    simp only [List.map_cons,List.map_nil,List.count_append,countIO,List.count_cons,List.count_nil,beq_iff_eq]
    by_cases he : e ∈ portList O
    · rw [cntO e he]
      by_cases eu : e = u
      · subst eu; simp
      · simp [eu,he,Ne.symm eu]
    · have eu : e ≠ u := fun h => he (h ▸ uIn)
      simp [he,List.count_eq_zero.mpr he,eu,Ne.symm eu]
  have ioEnds : ∀ e ∈ IO, (e,false) ∈ O.flatMap Prod.snd ∧ (e,true) ∈ O.flatMap Prod.snd := by
    intro e he
    obtain ⟨hp,eu⟩ := (memIO e).mp he
    obtain ⟨lk,hN⟩ := linked e hp
    obtain ⟨f,t⟩ := ends e hN lk eu
    exact ⟨bigonInterior_flag (q := (e,false)) lk f,bigonInterior_flag (q := (e,true)) lk t⟩
  have nd : ([(u,false)].map Prod.fst ++ IO).Nodup := by
    simp only [List.map_cons,List.map_nil,List.singleton_append]
    exact List.nodup_cons.mpr ⟨uIO,ndIO⟩
  have bdAll : ∀ p ∈ [(u,false)], p ∈ O.flatMap Prod.snd := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact bd'
  refine ⟨(regionPorts_of_names Oports ioEnds bdAll nd).trans ?_,ndIO,uIO⟩
  exact (ribbonEnds_perm_bothEnds IO).append_right _

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The interior of the petal read off the bundled drawing** (Lemma 14.11): the nodes that are not physical joined to
the outer ribbon `u` of the loop through such nodes (`bigonInterior` with both leads `u`). -/
def tag4Interior (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List MacroVertex :=
  bigonInterior (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) (sweepName base 4 1)
    (sweepName base 4 1)

/-- The internal ribbons of the interior of the petal, once each. -/
def tag4IO (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List ℕ :=
  bigonIO (T.tag4Interior M hostIn legs root stem fringe d base m) (sweepName base 4 1) (sweepName base 4 1)

/-- **The material away from the move and the material of the loop passage are physical** (Lemma 14.11): corners,
COPY nodes, strips and fringe leaves. -/
theorem tag4LoopOuter_physical (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    ∀ v ∈ T.petalRestPhys M hostIn legs root stem fringe d ++ T.tag4LoopPhysical M hostIn legs root stem fringe d base,
      T.physNode v = true := by
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  have hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mL e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order nb e
      he).2.2
  have LV := T.leaves4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
    step mL hF [] (fun f hf => absurd hf List.not_mem_nil)
  have P4 := T.physical4_perm M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order step []
  have phys4 : ∀ u ∈ T.physical4 M M' hostIn legs root stem fringe d base [], T.physNode u = true := by
    intro u hu
    obtain ⟨k,hk,hu⟩ := List.mem_flatMap.mp hu
    rcases List.mem_append.mp hu with hu | hu
    · exact T.physNode_linkNodes _ _ _ u hu
    · obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
      exact T.physNode_leaf f (LV k hk f hf).1 u hu
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · unfold petalRestPhys at hv
    rcases List.mem_append.mp hv with hv | hv
    · exact phys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv))))
    · rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨i,-,rfl⟩ := List.mem_map.mp hv
          exact T.physNode_corner (M.shore i) _ _ _
        · obtain ⟨x,-,rfl⟩ := List.mem_map.mp hv
          exact T.physNode_copy _
      · exact phys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv)))
  · unfold tag4LoopPhysical petalLoopPhysical at hv
    rcases List.mem_append.mp hv with hv | hv
    · refine phys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
      rw [List.append_nil]
      unfold shifted4
      split_ifs at hv ⊢
      · exact absurd hv List.not_mem_nil
      · exact hv
    · exact phys4 v (P4.symm.subset (List.mem_append_right _ hv))

/-- The junctions written by the move of tag 4 are not physical. -/
theorem tag4Junctions_nonPhys (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) :
    ∀ x ∈ T.tag4Junctions M hostIn legs root stem fringe d base m, T.physNode x = false := by
  intro x hx
  unfold tag4Junctions petalJunctions at hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> (try split_ifs at hx) <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    rcases hx with rfl | rfl <;> simp [physNode,bundleNode,unbundleNode]

/-- **The nodes of the bundled front that are not physical are the old nodes, renamed, and the junctions of the
move** (for Lemma 14.13). -/
theorem tag4Loop_nonPhys (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2).Perm
      (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))
        ++ T.tag4Junctions M hostIn legs root stem fringe d base m) := by
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
  rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
  have hv := region.trans (List.Perm.append_left _ outer)
  have pO := T.tag4LoopOuter_physical R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb step
  have junc := T.tag4Junctions_nonPhys M hostIn legs root stem fringe d base m
  refine (hv.filter (fun v => !T.physNode v)).trans (List.Perm.of_eq ?_)
  rw [List.filter_append,List.filter_append,List.filter_eq_nil_iff.mpr ?_,List.filter_eq_nil_iff.mpr ?_,
    List.filter_append,List.filter_eq_self.mpr ?_,List.filter_eq_self.mpr ?_]
  · rfl
  · intro x hx
    rw [junc x hx]; rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [T.physNode_rename,oldNP y hy]; rfl
  · intro x hx
    rw [pO x hx]; simp
  · intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [T.physNode_copy]; simp
    · rw [T.physNode_corner]; simp
    · rw [T.physNode_strip]; simp

/-- **The interior of the petal reads its own ribbons at both ends and the outer ribbon of the loop once**
(for Lemma 14.13): the ribbons joined to `u` through the nodes that are not physical lie on the petal, where the
physical nodes read only `u` (the strip of the loop, flagged), so those nodes read each of them twice, with both flags,
and `u` once, at the bundle of the loop. -/
theorem tag4Interior_ports (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (opp : OldOpposite T.oldLetters m) :
    ((T.tag4Interior M hostIn legs root stem fringe d base m).flatMap Prod.snd).Perm
        (bothEnds (T.tag4IO M hostIn legs root stem fringe d base m) ++ [(sweepName base 4 1,false)]) ∧
      (T.tag4IO M hostIn legs root stem fringe d base m).Nodup ∧
      sweepName base 4 1 ∉ T.tag4IO M hostIn legs root stem fringe d base m := by
  have col := W.coloured
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  obtain ⟨-,wfL,typedL,nodesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  -- the nodes that are not physical read old letters, and their ports lie on one face
  have pmM := T.nonPhys_written W oldNP
  have oldPortsN : ∀ v ∈ T.nonPhys m.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters :=
    fun v hv => oldPorts v (pmM.subset hv)
  have st := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have oldL := oldPorts_of_oldSteps st typedL oldPortsN fun v hv hv' =>
    T.tag4WriteLoop_portWords R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
      nb v (List.mem_filter.mp hv).1 (oldPortsN v hv) hv'
  have pmL := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb step oldNP
  have faces : PortsOnFaces M G (T.nonPhys mL.2.2) :=
    (tag4Face_olds W w hub hbase F cB dsMem Ob₁ order oldPorts).of_perm pmL
  -- the ribbons joined to `u` lie on the petal
  have uPet : M.SameFace d (G (sweepName base 4 1)) := by
    obtain ⟨-,-,-,-,vU,-⟩ := tag4Face_values col hostIn stem fringe rf cB
    rw [hG,vU,col.pairPair d w.lt]
    exact ⟨0,rfl⟩
  have onPet : ∀ e, NamesLinked (T.nonPhys mL.2.2) e (sweepName base 4 1) → M.SameFace d (G e) := by
    intro e h
    have key : M.SameFace (G (sweepName base 4 1)) (G e) := by
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0,rfl⟩
      | head hstep _ ih =>
          obtain ⟨v,hv,h1,h2⟩ := hstep
          obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h1
          obtain ⟨p',hp',e'⟩ := List.mem_map.mp h2
          have sf := faces v hv p' hp' p hp
          rw [e'] at sf
          exact ih.trans sf
    exact uPet.trans key
  -- a physical node reads no ribbon of old letters joined to `u` but `u`
  have PS := T.tag4Loop_physSide R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb col' step F cB dsMem oldNP
  have portOld : ∀ e ∈ portList (T.nonPhys mL.2.2), ∀ a ∈ macroWord mL e, a.1 ∈ T.oldLetters := by
    intro e he
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    exact oldL v hv p hp
  have noPhys : ∀ e ∈ portList (T.nonPhys mL.2.2), NamesLinked (T.nonPhys mL.2.2) e (sweepName base 4 1) →
      e ≠ sweepName base 4 1 → ∀ v ∈ mL.2.2, T.physNode v = true → ∀ p ∈ v.2, p.1 ≠ e := by
    intro e he lk eu v hv hph p hp hpe
    subst hpe
    exact eu (PS v hv hph p hp (portOld _ he) (onPet _ lk))
  -- the counts
  have split := portList_count_filter mL.2.2 T.physNode
  have physCount : ∀ e ∈ portList (T.nonPhys mL.2.2), NamesLinked (T.nonPhys mL.2.2) e (sweepName base 4 1) →
      e ≠ sweepName base 4 1 → (portList (mL.2.2.filter T.physNode)).count e = 0 := by
    intro e he lk eu
    refine List.count_eq_zero.mpr fun h => ?_
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    obtain ⟨hv',hph⟩ := List.mem_filter.mp hv
    exact noPhys _ he lk eu v hv' hph p hp rfl
  have nameOf : ∀ e ∈ portList (T.nonPhys mL.2.2), e ∈ mL.2.1.map Prod.fst := by
    intro e he
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hev
    exact wfL.ports v (List.mem_filter.mp hv).1 p hp
  have cnt : ∀ e ∈ portList (T.nonPhys mL.2.2), NamesLinked (T.nonPhys mL.2.2) e (sweepName base 4 1) →
      e ≠ sweepName base 4 1 → (portList (T.nonPhys mL.2.2)).count e = 2 := by
    intro e he lk eu
    have t := wfL.twice e (nameOf e he)
    change (portList mL.2.2).count e = 2 at t
    rw [split e,physCount e he lk eu] at t
    simp only [portList] at t ⊢
    unfold nonPhys
    omega
  -- the bundle of the loop reads `u` unflagged, the strip of the loop reads it flagged
  have bundleIn : bundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 1)
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)) ∈ T.nonPhys mL.2.2 :=
    List.mem_filter.mpr ⟨nodesL.symm.subset (List.mem_append_right _ (List.mem_cons_self)),by
      rw [T.physNode_bundle]; rfl⟩
  have bd : (sweepName base 4 1,false) ∈ (T.nonPhys mL.2.2).flatMap Prod.snd :=
    List.mem_flatMap.mpr ⟨_,bundleIn,by simp [bundleNode]⟩
  have stripIn : stripNode (T.strip (M.shore (M.pair d))) (tag4LoopLeg M legs root stem d base) (sweepName base 4 0)
      (sweepName base 4 1) (linkEnd (tag4LoopLeg M legs root stem d base)
        (tag4LoopLinks M hostIn legs root stem fringe d base)) ∈ mL.2.2.filter T.physNode :=
    List.mem_filter.mpr ⟨nodesL.symm.subset (List.mem_append_right _ (by simp)),T.physNode_strip _ _ _ _ _⟩
  have cntU : (portList (T.nonPhys mL.2.2)).count (sweepName base 4 1) = 1 := by
    have uName : sweepName base 4 1 ∈ mL.2.1.map Prod.fst :=
      nameOf _ (List.mem_flatMap.mpr ⟨_,bundleIn,by simp [bundleNode]⟩)
    have t := wfL.twice _ uName
    change (portList mL.2.2).count _ = 2 at t
    rw [split] at t
    have p₁ : 0 < (portList (mL.2.2.filter T.physNode)).count (sweepName base 4 1) :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_,stripIn,by simp [stripNode]⟩)
    have p₂ : 0 < (portList (T.nonPhys mL.2.2)).count (sweepName base 4 1) :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_,bundleIn,by simp [bundleNode]⟩)
    unfold nonPhys at p₂ ⊢
    omega
  -- both ends of a ribbon joined to `u` are read by the nodes that are not physical
  have oppL := T.tag4WriteLoop_opposite R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb opp
  have ends : ∀ e ∈ portList (T.nonPhys mL.2.2), NamesLinked (T.nonPhys mL.2.2) e (sweepName base 4 1) →
      e ≠ sweepName base 4 1 →
      (e,false) ∈ (T.nonPhys mL.2.2).flatMap Prod.snd ∧ (e,true) ∈ (T.nonPhys mL.2.2).flatMap Prod.snd := by
    intro e he lk eu
    obtain ⟨hf,ht⟩ := oppL e (nameOf e he) (portOld e he)
    have lift : ∀ fl : Bool, (e,fl) ∈ mL.2.2.flatMap Prod.snd → (e,fl) ∈ (T.nonPhys mL.2.2).flatMap Prod.snd := by
      intro fl h
      obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp h
      refine List.mem_flatMap.mpr ⟨v,List.mem_filter.mpr ⟨hv,?_⟩,hq⟩
      cases hph : T.physNode v
      · rfl
      · exact absurd rfl (noPhys e he lk eu v hv hph (e,fl) hq)
    exact ⟨lift false hf,lift true ht⟩
  exact bigonInterior_one cnt cntU ends bd

end ReplayTable

end SymPlGH.Record.Direct
