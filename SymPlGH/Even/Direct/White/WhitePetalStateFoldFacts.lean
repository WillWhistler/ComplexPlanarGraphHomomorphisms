module

public import SymPlGH.Even.Direct.White.WhitePetalStateFold

/-!
# The facts of the fold of a white petal on a written state

Lemma 14.11.
`tag4Fold_facts`: on a written state with a white petal whose fused interior has the vacuum `ω` on the bank of the
shore of the hub, the folded drawing has the value of the state up to the scale of the fusion and `d_Q^(1/2)` of the
vacuum decoder, is typed and plane, is written by the data after the move, extends the program of the state by words of
old and physical letters, keeps every ribbon of old letters based at the source one with a port of each flag, and its
old nodes are nodes the gather writes. The ribbons of old letters of the folded drawing are those of the bundled front
outside the interior, read at both ends by the rest, the outer ribbon `vo` of the loop strip, read by the owner in place
of `u` and by the unbundling junction, and the born wire, read by the owner and by the vacuum decoder.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A name outside `[a, b, c]` and distinct from `d` and `e` is outside `[a, b, c, d, e]`. -/
theorem not_mem_of_not_mem_three {a b c d e x : ℕ} (h : x ∉ [a,b,c]) (hd : x ≠ d) (he : x ≠ e) :
    x ∉ [a,b,c,d,e] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h ⊢
  exact ⟨h.1,h.2.1,h.2.2,hd,he⟩

/-- **The fold of a white petal on a written state** (for Lemma 14.13). -/
theorem tag4Fold_facts [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word),[(X.vacLetter ω,true),(T.L.strand s',false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    {ω : ℕ} (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    macroDenote T.alphabet m = (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).2.scale * (X.vacScale ω : K) *
        macroDenote T.alphabet (T.tag4Folded X M hostIn legs root stem fringe d base m ω) ∧
      (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).2.scale ≠ 0 ∧
      TypedStep T R m (T.tag4Folded X M hostIn legs root stem fringe d base m ω) ∧
      (T.tag4Folded X M hostIn legs root stem fringe d base m ω).toMap.IsPlanar ∧
      WrittenData T M' (T.tag4Folded X M hostIn legs root stem fringe d base m ω)
          (hostIn4 M hostIn d (sweepName base 5 2))
        (legs4 M legs root stem d base)
        (T.physical4 M M' hostIn legs root stem fringe d base
          [T.vacLeaf X (M.shore (M.pair d)) ω (sweepName base 6 0) (sweepName base 5 1)
            (tag4LoopIn M hostIn stem fringe d) (sweepName base 5 2)])
        (T.tag4OldOut M hostIn legs root stem fringe old d base m ++
          [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω].map
            (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))
        (root4 M legs root stem d base) (stem4 M legs root stem d base)
        (fringe4 M hostIn stem fringe d base
          [T.vacLeaf X (M.shore (M.pair d)) ω (sweepName base 6 0) (sweepName base 5 1)
            (tag4LoopIn M hostIn stem fringe d) (sweepName base 5 2)]) ∧
      (∃ more : WordProgram, (T.tag4Folded X M hostIn legs root stem fringe d base m ω).1 = m.1 ++ more ∧
        ∀ n ∈ more, NodeLetters m.1 T.LetterOK n) ∧
      T.OldBased (T.tag4Folded X M hostIn legs root stem fringe d base m ω) ∧
      OldOpposite T.oldLetters (T.tag4Folded X M hostIn legs root stem fringe d base m ω) ∧
      ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d base m ++
          [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω].map
            (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))),
        T.GatherNode (T.tag4Folded X M hostIn legs root stem fringe d base m ω) v := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (gOld v hv).1
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hω
  have hob1 := X.petalGather_fold R FR H hω'
  obtain ⟨sc,hsc,G,keepG,planG⟩ := hob1
  have gL := T.tag4Loop_gatherNodes R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb oldNP gOld
  have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v :=
    fun v hv => (gL v (mem_bigonInterior.mp hv).1).1
  have hob2 := X.gatherOwner_facts R FR H recInt hω'
  obtain ⟨gOwn,hωv,namesG,wordsG,wrG,progG,letterW⟩ := hob2
  have hob3 := X.fuseWrite_spec
    (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m)
    (T.tag4IO M hostIn legs root stem fringe d base m) [(sweepName base 4 1,false)] H.wf H.hn H.kinds H.ports H.nodup
    H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined
  obtain ⟨-,-,-,-,-,-,-,-,ext₁,names₁,words₁,-⟩ := hob3
  have hob4 := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  obtain ⟨-,w₁L,wlaL,w₂L,waL,wbL,wuL,wvoL,oldY⟩ := hob4
  have G' := G
  rw [wuL] at G'
  have hob5 := T.tag4WriteFold_spec R Pone M m hostIn legs physical old
    root stem fringe W d w hub mates base hbase Ob₁ order nb X ω (sweepName base 6 0) []
    (T.tag4Interior M hostIn legs root stem fringe d base m)
        [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Outer M hostIn legs root stem fringe old d base m)
        (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)
    sc G'
  obtain ⟨val,-,typF,planF,nodesF,namesF,wordsF,w51,w52⟩ := hob5
  have keepRest : ∀ e ∈ portList (T.tag4Outer M hostIn legs root stem fringe old d base m),
      macroWord (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) e =
        macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e :=
    fun e he => keepG e (H.restNames e he).1 (H.restNames e he).2
  have W' := T.tag4WriteFold_written R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb X ω (sweepName base 6 0) [] (T.tag4Interior M hostIn legs root stem fringe d base m)
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
        (T.tag4Outer M hostIn legs root stem fringe old d base m)
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) sc G' keepRest (X.vacLetter_pathChain hωv true)
    (T.tag4OldOut M hostIn legs root stem fringe old d base m)
    (T.tag4Interior_split R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
      nb step oldNP) col' sh' step
  have hob6 := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  obtain ⟨⟨J,eJ,hJ⟩,moreL,hmL1,okL⟩ := hob6
  have oppL := T.tag4WriteLoop_opposite R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb opp
  have basedL := T.tag4WriteLoop_oldBased R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb based
  have otherL := T.tag4OtherLegs_notOld R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb col' step
  have hob7 := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,wfL,-,nodesL,namesL,-⟩ := hob7
  have hob8 := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesSw,-⟩ := hob8
  -- the program of the folded drawing
  have progF : (T.tag4Folded X M hostIn legs root stem fringe d base m ω).1 =
      (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).1 := rfl
  -- names and words
  have nS : ∀ (e : ℕ) (t : Bool) (mm : Macro), macroWord mm e = [(T.L.strand t,false)] →
      ¬∀ a ∈ macroWord mm e, a.1 ∈ T.oldLetters := fun e t mm h hh =>
    T.strand_notOld t (hh _ (by rw [h]; exact List.mem_singleton_self _))
  have nH : ∀ (e : ℕ) (mm : Macro), macroWord mm e = [(T.L.host,false)] →
      ¬∀ a ∈ macroWord mm e, a.1 ∈ T.oldLetters :=
    fun e mm h hh => T.host_not_old (hh _ (by rw [h]; exact List.mem_singleton_self _))
  have fiveOut : ∀ j, sweepName base 5 j ∉
      (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro j h
    rcases (namesL _).mp h with ⟨h,-⟩ | h | h
    · rcases namesSw _ h with h | ⟨k,j',hk,e⟩
      · exact sweepName_out m base hbase 5 j h
      · have := (sweepName_injective base e).1
        rcases hk with rfl | rfl <;> omega
    · have := (sweepName_injective base h).1; omega
    · have := (sweepName_injective base h).1; omega
  have namesGL : ∀ e ∈ (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.1.map Prod.fst,
      (e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst ∧
        e ∉ T.tag4IO M hostIn legs root stem fringe d base m ∧
        macroWord (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) e =
          macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e) ∨ e = sweepName base 6 0 := by
    intro e he
    rcases (namesG e).mp he with h | h
    · obtain ⟨h₁,h₂⟩ := (names₁ e).mp h
      exact Or.inl ⟨h₁,h₂,(wordsG e h).trans (words₁ e h₁ h₂)⟩
    · exact Or.inr h
  have r5 : ∀ j, sweepName base 6 0 ≠ sweepName base 5 j := fun j h => by
    have := (sweepName_injective base h).1; omega
  have notFive : ∀ e ∈ (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.1.map Prod.fst,
      ∀ j, e ≠ sweepName base 5 j := by
    intro e he j hj
    rcases namesGL e he with ⟨h,-,-⟩ | h
    · exact fiveOut j (hj ▸ h)
    · exact r5 j (h ▸ hj)
  -- the ribbons read twice by the hub region and the interior are not read by the rest
  have hubTwice : ∀ e ∈
      [linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base),
      tag4LoopLeg M legs root stem d base,sweepName base 4 1],
      e ∉ portList (T.tag4Outer M hostIn legs root stem fringe old d base m) := by
    intro e he hZ
    have nm : e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst :=
      (H.restNames e hZ).1
    have two := wfL.twice e nm
    have total := (H.before.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq e
    rw [two] at total
    simp only [List.flatMap_append,List.count_append] at total
    have cZ : 0 < (portList (T.tag4Outer M hostIn legs root stem fringe old d base m)).count e :=
      List.count_pos_iff.mpr hZ
    have uO : 0 < ((T.tag4Interior M hostIn legs root stem fringe d base m).flatMap
        fun v : MacroVertex => v.2.map Prod.fst).count (sweepName base 4 1) := by
      refine List.count_pos_iff.mpr ?_
      have hq := (H.ports.symm.subset (List.mem_append_right _ (List.mem_singleton_self _)))
      obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
      exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (f := Prod.fst) hq⟩
    simp only [portList] at cZ
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;>
      simp [petalHub,copyNode,cornerNode,stripNode,List.count_cons,List.count_append] at total <;> omega
  -- the old nodes outside the interior lie in the rest
  have outZ : ∀ v ∈ T.tag4OldOut M hostIn legs root stem fringe old d base m,
      v ∈ T.tag4Outer M hostIn legs root stem fringe old d base m ∧
        v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2 := by
    intro v hv
    obtain ⟨hv₁,hv₂⟩ := List.mem_filter.mp hv
    have pmL := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
      Ob₁ order nb step oldNP
    have vN := pmL.symm.subset hv₁
    have vOut : v ∈ T.tag4LoopOuter M hostIn legs root stem fringe old d base m := by
      have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
      rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
      exact outer.symm.subset (List.mem_append_right _ hv₁)
    refine ⟨List.mem_filter.mpr ⟨vOut,?_⟩,vN⟩
    revert hv₂
    generalize decide (∃ q ∈ v.2,
      NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1) ∨
      NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1))
        = bb
    cases bb <;> simp
  -- the hub region ports
  have hubPort : ∀ q ∈ (T.petalHub (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)).flatMap Prod.snd,
      q.1 = linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) ∨
      q.1 = tag4LoopLeg M legs root stem d base ∨ q.1 = sweepName base 4 1 ∨ q.1 = sweepName base 4 0 ∨
      ¬∀ a ∈ macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) q.1, a.1 ∈ T.oldLetters := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    have h1 : q.1 ∈ portList (T.petalHub (M.shore (M.pair d))
        (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
        (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
        (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
        (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)) :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem (f := Prod.fst) hqv⟩
    simp only [portList,petalHub,copyNode,cornerNode,stripNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_cons,List.map_nil,List.map_append,List.map_map,Function.comp_def,List.map_id',List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false] at h1
    rcases h1 with (h | h | h) | (h | h | h) | (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nS _ _ _ w₂L))))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (otherL _ h))))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nS _ _ _ w₂L))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nH _ _ waL))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; exact nH _ _ wbL))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have intPort : ∀ q ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap Prod.snd,
      q.1 ∈ T.tag4IO M hostIn legs root stem fringe d base m ∨ q.1 = sweepName base 4 1 := by
    intro q hq
    rcases List.mem_append.mp (H.ports.subset hq) with h | h
    · exact Or.inl (mem_bothEnds.mp h)
    · rw [List.mem_singleton.mp h]; exact Or.inr rfl
  have zIn : ∀ q ∈ (T.tag4Outer M hostIn legs root stem fringe old d base m).flatMap Prod.snd,
      q ∈ (T.tag4Folded X M hostIn legs root stem fringe d base m ω).2.2.flatMap Prod.snd := by
    intro q hq
    obtain ⟨v,hv,hqv⟩ := List.mem_flatMap.mp hq
    exact List.mem_flatMap.mpr ⟨v,nodesF.symm.subset (List.mem_append_left _ hv),hqv⟩
  have outIn : ∀ v ∈ T.foldOut (M.shore (M.pair d)) X ω (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
      (sweepName base 4 1) (sweepName base 4 0) (sweepName base 6 0) (sweepName base 5 1) (sweepName base 5 2)
      (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d))))
          (tag4OtherLegs M legs root stem d base) []
      [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω],
      v ∈ (T.tag4Folded X M hostIn legs root stem fringe d base m ω).2.2 :=
    fun v hv => nodesF.symm.subset (List.mem_append_right _ hv)
  have ownPorts : (sweepName base 4 1,false) ∈ (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω).2 ∧
      (sweepName base 6 0,true) ∈ (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω).2 := by
    unfold tag4FoldOwner FoldedExtraction.gatherOwner
    split <;> simp
  have rU : sweepName base 6 0 ≠ sweepName base 4 1 := fun h => by
    have := (sweepName_injective base h).1; omega
  have rVo : sweepName base 6 0 ≠ sweepName base 4 0 := fun h => by
    have := (sweepName_injective base h).1; omega
  have uVo : sweepName base 4 1 ≠ sweepName base 4 0 := fun h => by
    have := (sweepName_injective base h).2; omega
  have ownR : (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))
      (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω)) ∈
      (T.tag4Folded X M hostIn legs root stem fringe d base m ω).2.2 :=
    outIn _ (List.mem_append_left _ (List.mem_singleton_self _))
  have ownRPorts : (sweepName base 4 0,false) ∈ (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))
        (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω)).2 ∧
      (sweepName base 6 0,true) ∈ (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))
        (T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω)).2 := by
    refine ⟨List.mem_map.mpr ⟨_,ownPorts.1,by simp [loopRename]⟩,List.mem_map.mpr ⟨_,ownPorts.2,by
      simp [loopRename,rU]⟩⟩
  -- the unbundling junction of the loop lies in the rest
  have unbZ : unbundleNode m.1.length ((T.tag4WriteSwept M hostIn legs root stem fringe d base m).crossAt
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) (sweepName base 4 0)
      (chainPartner (tag4LoopLinks M hostIn legs root stem fringe d base))
      (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)) ∈
      T.tag4Outer M hostIn legs root stem fringe old d base m := by
    have hin := nodesL.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    rcases List.mem_append.mp (H.before.subset hin) with h | h
    · rcases List.mem_append.mp h with h | h
      · simp [petalHub,unbundleNode,copyNode,cornerNode,stripNode] at h
      · exfalso
        have hq : (sweepName base 4 0,true) ∈ (T.tag4Interior M hostIn legs root stem fringe d base m).flatMap
            Prod.snd := List.mem_flatMap.mpr ⟨_,h,by simp [unbundleNode]⟩
        rcases intPort _ hq with h | h
        · exact (H.clear_io_apart _ h) (by simp)
        · exact uVo h.symm
    · exact h
  refine ⟨?_,?_,typF (decTyped _ ω hωv),planF (planG (T.tag4WriteLoop_isPlanar R Pone M m hostIn legs physical old root
    stem fringe W d w hub mates base hbase Ob₁ order nb planar)),W',?_,?_,?_,?_⟩
  · rw [val,hsc]
  · rw [← hsc]; exact sc.ne_zero
  · -- the program
    refine ⟨moreL ++ (X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)] ++ unglueWords
            (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)])
        ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true)),?_,fun n hn => ?_⟩
    · rw [progF]
      show (X.gatherWrite _ _ _ _ _ _ _).1 = _
      rw [progG,ext₁,hmL1]
      simp only [List.append_assoc]
    · rcases List.mem_append.mp hn with hn | hn
      · exact okL n hn
      rcases List.mem_append.mp hn with hn | hn
      · refine X.fuseMoreOf_letters m.1 _ _ _ _ ⟨moreL,hmL1⟩ (fun e he a ha => ?_) (fun v hv q hq => ?_) n hn
        · exact (H.oldBased e (by simpa using he)).1 a ha
        · rcases intPort q (List.mem_flatMap.mpr ⟨v,hv,hq⟩) with h | h
          · exact List.mem_append_left _ h
          · rw [h]; simp
      · have lenF : m.1.length ≤ (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
            (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
            [(sweepName base 4 1,false)]).1.length := by
          rw [ext₁,hmL1]; simp
        have refY : RefLetters m.1 T.LetterOK ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
            (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
            [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true) := by
          by_cases hy : m.1.length ≤ (X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
              (T.tag4Interior M hostIn legs root stem fringe d base m)
                  (T.tag4IO M hostIn legs root stem fringe d base m)
              [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true
          · exact Or.inl hy
          · right
            intro a ha
            have e1 : m.1.word ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
                (T.tag4Interior M hostIn legs root stem fringe d base m)
                    (T.tag4IO M hostIn legs root stem fringe d base m)
                [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true) = [(X.vacLetter ω,true)] := by
              rw [← letterW,ext₁,hmL1,WordProgram.word_append _ _ (by simp; omega),
                WordProgram.word_append _ _ (by omega)]
            rw [e1,List.mem_singleton] at ha
            rw [ha]
            exact Or.inl (X.letterOld _ ω hωv)
        simp only [unglueWords,List.mem_cons,List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl | rfl
        · exact refY
        · exact ⟨Or.inl lenF,refY⟩
        · simp only [NodeLetters, unglueLetter]
          rw [letterW]
          exact Or.inl (X.letterOld _ ω hωv)
  · -- the ribbons of old letters stay based
    intro e he hold
    rcases (namesF e).mp he with ⟨heG,hex⟩ | rfl | rfl
    · have e5 : e ≠ sweepName base 5 1 ∧ e ≠ sweepName base 5 2 := ⟨notFive e heG 1,notFive e heG 2⟩
      have hw := wordsF e (not_mem_of_not_mem_three hex e5.1 e5.2)
      rw [hw] at hold ⊢
      rcases namesGL e heG with ⟨h₁,-,h₃⟩ | rfl
      · rw [h₃] at hold ⊢; exact basedL e h₁ hold
      · rw [wrG]; exact X.vacLetter_pathChain hωv true
    · exact absurd hold (nS _ _ _ w51)
    · exact absurd hold (nH _ _ w52)
  · -- the ribbons of old letters keep a port of each flag
    intro e he hold
    rcases (namesF e).mp he with ⟨heG,hex⟩ | rfl | rfl
    · have e5 : e ≠ sweepName base 5 1 ∧ e ≠ sweepName base 5 2 := ⟨notFive e heG 1,notFive e heG 2⟩
      have hw := wordsF e (not_mem_of_not_mem_three hex e5.1 e5.2)
      by_cases her : e = sweepName base 6 0
      · subst her
        refine ⟨List.mem_flatMap.mpr ⟨_,outIn (decoderNode (X.vacDecoder ω) (sweepName base 6 0) (sweepName base 5 1))
          (List.mem_append_right _ (by simp)),by simp [decoderNode]⟩,
          List.mem_flatMap.mpr ⟨_,ownR,ownRPorts.2⟩⟩
      by_cases hevo : e = sweepName base 4 0
      · subst hevo
        exact ⟨List.mem_flatMap.mpr ⟨_,ownR,ownRPorts.1⟩,
          zIn _ (List.mem_flatMap.mpr ⟨_,unbZ,by simp [unbundleNode]⟩)⟩
      rcases namesGL e heG with ⟨h₁,h₂,h₃⟩ | h
      · rw [hw,h₃] at hold
        obtain ⟨hf,ht⟩ := oppL e h₁ hold
        have lift : ∀ fl : Bool, (e,fl) ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2.flatMap
            Prod.snd → (e,fl) ∈ (T.tag4Folded X M hostIn legs root stem fringe d base m ω).2.2.flatMap Prod.snd := by
          intro fl hq
          have hq' := (H.before.flatMap_right Prod.snd).subset hq
          simp only [List.flatMap_append,List.mem_append] at hq'
          rcases hq' with (hq' | hq') | hq'
          · exfalso
            simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hex
            rcases hubPort _ hq' with h | h | h | h | h
            · exact hex.1 h
            · exact hex.2.1 h
            · exact hex.2.2 h
            · exact hevo h
            · exact h hold
          · exfalso
            rcases intPort _ hq' with h | h
            · exact h₂ h
            · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hex
              exact hex.2.2 h
          · exact zIn _ hq'
        exact ⟨lift false hf,lift true ht⟩
      · exact absurd h her
    · exact absurd hold (nS _ _ _ w51)
    · exact absurd hold (nH _ _ w52)
  · -- the old nodes are nodes the gather writes
    have extF : ∃ more : WordProgram, (T.tag4Folded X M hostIn legs root stem fringe d base m ω).1 =
        (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1 ++ more := by
      refine ⟨X.fuseMoreOf (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)] ++ unglueWords
            (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)])
        ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true),?_⟩
      rw [progF]
      show (X.gatherWrite _ _ _ _ _ _ _).1 = _
      rw [progG,ext₁,List.append_assoc]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨vZ,vN⟩ := outZ v hv
      have vL := (List.mem_filter.mp vN).1
      refine (gL v vN).keep extF (wfL.recipes v vL) fun p hp => ?_
      have hZ : p.1 ∈ portList (T.tag4Outer M hostIn legs root stem fringe old d base m) :=
        List.mem_flatMap.mpr ⟨v,vZ,List.mem_map_of_mem (f := Prod.fst) hp⟩
      have hnot : p.1 ∉ [linkEnd (tag4LoopLeg M legs root stem d base)
          (tag4LoopLinks M hostIn legs root stem fringe d base),tag4LoopLeg M legs root stem d base,sweepName base 4 1,
          sweepName base 5 1,sweepName base 5 2] := by
        intro hm
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with h | h | h | h | h
        · exact hubTwice _ (by simp [h]) (h ▸ hZ)
        · exact hubTwice _ (by simp [h]) (h ▸ hZ)
        · exact hubTwice _ (by simp [h]) (h ▸ hZ)
        · exact fiveOut 1 (h ▸ (H.restNames _ hZ).1)
        · exact fiveOut 2 (h ▸ (H.restNames _ hZ).1)
      rw [wordsF _ hnot]
      exact keepRest _ hZ
    · rw [List.mem_singleton.mp hv]
      have ownG : T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω ∈
          (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.2 :=
        G'.after.symm.subset (List.mem_append_left _ (by simp [foldRegion]))
      refine gOwn.keepRename _ ⟨[],by rw [progF,List.append_nil]⟩ (G'.wf.recipes _ ownG) ?_
      have wvo : macroWord (T.tag4Folded X M hostIn legs root stem fringe d base m ω) (sweepName base 4 0) =
          macroWord (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) (sweepName base 4 1) := by
        have vin : sweepName base 4 0 ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst :=
          (namesL _).mpr (Or.inr (Or.inl rfl))
        have uin : sweepName base 4 1 ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst :=
          (namesL _).mpr (Or.inr (Or.inr rfl))
        have voIO : sweepName base 4 0 ∉ T.tag4IO M hostIn legs root stem fringe d base m :=
          fun h => (H.clear_io_apart _ h) (by simp)
        have uIO : sweepName base 4 1 ∉ T.tag4IO M hostIn legs root stem fringe d base m :=
          fun h => (H.clear_io_apart _ h) (by simp)
        rw [wordsF _ (by
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
          refine ⟨?_,?_,uVo.symm,fun h => ?_,fun h => ?_⟩
          · intro h
            have D := H.distinct
            simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at D
            exact D.1.2.2.1 h.symm
          · intro h
            have D := H.distinct
            simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at D
            exact D.2.1.2.1 h.symm
          · have := (sweepName_injective base h).1; omega
          · have := (sweepName_injective base h).1; omega),keepG _ vin voIO,keepG _ uin uIO,wvoL,wuL]
      have wr : macroWord (T.tag4Folded X M hostIn legs root stem fringe d base m ω) (sweepName base 6 0) =
          macroWord (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) (sweepName base 6 0) := by
        refine wordsF _ ?_
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
        have D := G'.distinct
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at D
        exact ⟨fun h => D.1.2.1 h.symm,fun h => D.2.1.1 h.symm,rU,r5 1,r5 2⟩
      unfold FoldedExtraction.gatherOwner
      split <;> simp [renameNode,loopRename,rU,portWord,wvo,wr]

end ReplayTable

end SymPlGH.Record.Direct
