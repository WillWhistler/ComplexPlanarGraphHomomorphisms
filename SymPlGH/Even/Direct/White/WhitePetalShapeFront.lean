module

public import SymPlGH.Even.Direct.White.WhitePetalFrontTyped
public import SymPlGH.Even.Direct.White.WhitePetalSeparation
public import SymPlGH.Even.Direct.White.WhitePetalCut
public import SymPlGH.Even.Direct.Degree.DegreeTwoMoveA

/-!
# The front of the move of a white leaf petal on a written state

See Section 14. On a state that writes the live map (`WrittenData`),
for a white leaf petal at `d` whose hub has degree at least four, with `a = pair d`, `dv = rot d` and `b = face dv`:
the empty word is appended (the unit word of the grouping junctions), the hub COPY node is read from the root of `b`,
the stem of the corner of the leaf contracts and the loop passage is written (`tag4WriteFront`). Its value,
well-formedness, typing and nodes follow from the written data (`tag4WriteFront_spec`): the separation of the ribbons of
the region is `petal_separation`, the node layout `petal_nodes`. With the names of the sweep above the base of the state
(`tag4WriteSwept`: the step `0` for the pass, the passed old ribbons at the slots of their indices (`tag4Rename`), the
step `2` for the clearing), the fresh names hold (`tag4WriteSwept_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The front of the move of a white leaf petal on a written state** (Lemma 14.11): append the empty word, read the
hub COPY node from the root of `b = face (rot d)`, contract the stem of the corner of the leaf and write the loop
passage of `a = pair d` over the host interval of the fringes of `a` and of the corner of the leaf. -/
def tag4WriteFront (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' : ℕ)
    (m : Macro) : Macro :=
  let a := M.pair d
  let dv := M.rot d
  let b := M.face dv
  let m₁ := T.permCopy (m.extendWords [.empty]) (legs (M.vertex b))
    (root b :: (rotateAt (root b) (legs (M.vertex b))).tail)
  T.petalFront m₁ (M.shore a) (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a) (stem a) (hostIn a)
    (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b) ((rotateAt (root b) (legs (M.vertex b))).tail)
    (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length

/-- **The front of the move of a white leaf petal on a written state** (Lemma 14.11): value, well-formedness, typing
of the route, under fresh names for the pass and the clearing and the clearing chain on the other hub legs. -/
theorem tag4WriteFront_spec (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (σ : ℕ → ℕ) (g B B' : ℕ) (tb : List (ℕ × ℕ × ℕ)) (Bc Bc' : ℕ)
    (fresh : let a := M.pair d; let dv := M.rot d
      (((fringe a ++ fringe dv).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb))).Nodup)
    (freshOut : let a := M.pair d; let dv := M.rot d
      ∀ x ∈ ((fringe a ++ fringe dv).flatMap leafOld).map σ ++ [g,B,B'] ++
        (Bc :: Bc' :: (tb.map (·.2.1) ++ chainMiddles tb)), x ∉ m.2.1.map Prod.fst)
    (tbO : tb.map (·.1) = (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
    (tbOut : chainOut Bc tb = Bc')
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    macroDenote T.alphabet m =
        macroDenote T.alphabet (T.tag4WriteFront M hostIn legs root stem fringe d σ g B B' tb Bc Bc' m) ∧
      (T.tag4WriteFront M hostIn legs root stem fringe d σ g B B' tb Bc Bc' m).WellFormed ∧
      TypedStep T R m (T.tag4WriteFront M hostIn legs root stem fringe d σ g B B' tb Bc Bc' m) := by
  dsimp only at fresh freshOut
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,faceA,-,-,-,-,-,vdv,vb,va,sb,sdv⟩ := w.facts col sh
  obtain ⟨sV,sPath,sB,sX,sPhys,sYs,sFixed,rootA⟩ := petal_separation T M m W.wf hostIn legs physical old root stem
    fringe col W.nodes W.phys W.ends W.copyLegs W.paths sh W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  set a := M.pair d with ha
  set dv := M.rot d with hdv
  set b := M.face dv with hb
  set s := M.shore a with hs
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb' =>
    (M.mem_blackDarts i).mpr ⟨hi,hb'⟩
  have aB := memB a alt ab
  have dvB := memB dv dvlt dvb
  have bB := memB b blt bb
  have adv : a ≠ dv := fun e => va (by rw [e]; exact vdv)
  have bdv : b ≠ dv := fun e => va (by rw [← vb,e]; exact vdv)
  have ab' : a ≠ b := fun e => hub e.symm
  have vadv : M.vertex a ≠ M.vertex dv := by rw [vdv]; exact va
  -- the node layout
  have layout := petal_nodes T M m.2.2 hostIn legs physical old root stem fringe W.nodes W.phys dv a b
    (M.vertex dv) (M.vertex a)
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
        not_false_eq_true]
      exact ⟨⟨Ne.symm adv,Ne.symm bdv⟩,ab'⟩)
    (by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl <;> assumption)
    (by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
        not_false_eq_true]
      exact Ne.symm vadv)
    (by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact col.vertex_mem_reps _ dvlt
      · exact col.vertex_mem_reps _ alt)
  dsimp only at layout
  -- the leaf has one black dart
  have leafLegs : legs (M.vertex dv) = [root dv] := by
    have p := W.copyLegs _ (col.vertex_mem_reps _ dvlt)
    have f : (M.blackDarts.filter fun i => M.vertex i = M.vertex dv).Perm [dv] := by
      refine (List.perm_ext_iff_of_nodup (M.blackDarts_nodup.filter _) (List.nodup_singleton _)).mpr fun i => ?_
      constructor
      · intro hi
        obtain ⟨iB,vi⟩ := List.mem_filter.mp hi
        simp only [decide_eq_true_eq] at vi
        obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp iB
        rcases w.atLeaf col ilt (by rw [vi,vdv]) with h | h
        · rw [h,w.white] at ib; cases ib
        · exact List.mem_singleton.mpr h
      · intro hi
        rw [List.mem_singleton.mp hi]
        exact List.mem_filter.mpr ⟨dvB,by simp⟩
    have := p.trans (f.map root)
    exact List.perm_singleton.mp this
  -- the drawing with the empty word appended, the hub read from `b`
  have rbIn : root b ∈ legs (M.vertex b) := by
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    exact p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨bB,by simp⟩))
  have permHub : (legs (M.vertex b)).Perm (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) :=
    perm_cons_rotateAt_tail rbIn
  set m₀ := m.extendWords [.empty] with hm₀
  have wf₀ : m₀.WellFormed := m.wellFormed_extendWords W.wf _
  have v₀ : macroDenote T.alphabet m = macroDenote T.alphabet m₀ := (macroDenote_extendWords T.alphabet m W.wf _).symm
  set S := fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) with hS
  set F := fun i => (fringe i).flatMap (FringeLeaf.nodes T) with hF
  set Rest := (M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).map (M.cornerOf T.L hostIn) ++
    (M.vertexReps.filter fun v => decide (v ∉ [M.vertex dv,M.vertex a])).map (fun v => copyNode T.L (legs v)) ++
    (M.blackDarts.filter fun i => decide (i ∉ [dv,a,b])).flatMap (fun i => S i ++ F i) ++ old with hRest
  have hn₁ : m₀.2.2.Perm ([copyNode T.L (legs (M.vertex b))] ++
      ((copyNode T.L (legs (M.vertex dv)) :: (S dv ++ [M.cornerOf T.L hostIn dv])) ++
        ((M.cornerOf T.L hostIn a :: (F a ++ F dv)) ++ (S a ++ (S b ++
          ([M.cornerOf T.L hostIn b] ++ (F b ++ Rest))))))) := by
    rw [vb]
    refine layout.trans ?_
    simp only [hS,hF,hRest]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  obtain ⟨v₁,wf₁,nodes₁⟩ := T.permCopy_spec m₀ wf₀ (legs (M.vertex b)) _ permHub _ hn₁
  set m₁ := m₀.replaceRegion [copyNode T.L (legs (M.vertex b))]
    [copyNode T.L (root b :: (rotateAt (root b) (legs (M.vertex b))).tail)] [] [] with hm₁
  have wm : ∀ e, macroWord m₁ e = macroWord m e := fun e => by
    rw [hm₁,macroWord_relist,hm₀,macroWord_extendEmpty m W.wf]
  have wfun : macroWord m₁ = macroWord m := funext wm
  have names₁ : m₁.2.1 = m.2.1 := by rw [hm₁,names_relist]; rfl
  -- the node layout of `petalFront_spec`
  have eV : copyNode T.L (legs (M.vertex dv)) :: (S dv ++ [M.cornerOf T.L hostIn dv]) =
      T.stemRegion (!s) (root dv) (hostIn dv) (hostName (M.name dv)) (stem dv) := by
    simp only [stemRegion,hS,leafLegs,LiveMap.cornerOf,LiveMap.cornerLabel_eq,sdv,W.ends dv dvB]
  have eA : M.cornerOf T.L hostIn a = cornerNode (T.L.corner s) (linkEnd (root a) (stem a)) (hostIn a)
      (hostName (M.name a)) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,hs,W.ends a aB]
  have eB : M.cornerOf T.L hostIn b = cornerNode (T.L.corner s) (linkEnd (root b) (stem b)) (hostIn b)
      (hostName (M.name b)) := by
    simp only [LiveMap.cornerOf,LiveMap.cornerLabel_eq,sb,W.ends b bB]
  have eSa : S a = linkNodes (T.strip s) (root a) (stem a) := rfl
  have eSb : S b = linkNodes (T.strip s) (root b) (stem b) := by simp only [hS,sb]
  have eF : F a ++ F dv = (fringe a ++ fringe dv).flatMap (FringeLeaf.nodes T) := by
    simp only [hF,List.flatMap_append]
  have hn₂ : m₁.2.2.Perm (T.stemRegion (!s) (root dv) (hostIn dv) (hostName (M.name dv)) (stem dv) ++
      ((cornerNode (T.L.corner s) (linkEnd (root a) (stem a)) (hostIn a) (hostName (M.name a)) ::
        (fringe a ++ fringe dv).flatMap (FringeLeaf.nodes T)) ++
      (linkNodes (T.strip s) (root a) (stem a) ++
        ((copyNode T.L (root b :: (rotateAt (root b) (legs (M.vertex b))).tail) ::
            linkNodes (T.strip s) (root b) (stem b)) ++
          ([cornerNode (T.L.corner s) (linkEnd (root b) (stem b)) (hostIn b) (hostName (M.name b))] ++
            (F b ++ Rest)))))) := by
    rw [← eV,← eA,← eB,← eSa,← eSb,← eF]
    refine nodes₁.trans ?_
    simp only [hS,hF,hRest]
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append]
    omega
  -- the words of the region
  have hostIn' := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  have strandRoot : ∀ o ∈ (rotateAt (root b) (legs (M.vertex b))).tail, macroWord m o = [(T.L.strand s,false)] := by
    intro o ho
    have hoi : o ∈ legs (M.vertex b) := mem_of_mem_rotateAt_tail ho
    have p := W.copyLegs (M.vertex b) (col.vertex_mem_reps _ blt)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (p.subset hoi)
    obtain ⟨hjB,hjv⟩ := List.mem_filter.mp hj
    have hjlt := ((M.mem_blackDarts j).mp hjB).1
    have sj : M.shore j = s := by
      have hv : M.vertex j = M.vertex b := by simpa using hjv
      rw [shore_of_vertex col sh hjlt blt hv,sb]
    have := (W.chains j hjB).1 (root j) (head_mem_linkLegs _ _)
    rw [sj] at this
    exact this
  have fringeOf : ∀ f ∈ fringe a ++ fringe dv, ∃ i ∈ M.blackDarts, f ∈ fringe i := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ⟨a,aB,h⟩
    · exact ⟨dv,dvB,h⟩
  have leafShape : ∀ f ∈ fringe a ++ fringe dv, T.LeafShape (macroWord m₁) f := by
    intro f hf
    obtain ⟨i,iB,fi⟩ := fringeOf f hf
    obtain ⟨m1,m2,m3,m4,-⟩ := W.leaves i iB f fi
    rw [wfun]
    exact ⟨m1,m2,m3,m4⟩
  have pathA : HostPath (hostName (M.name a)) (fringe a) (hostIn dv) := by
    have := W.paths a aB; rwa [faceA] at this
  have chainV : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand (!s)) (root dv) (stem dv) := by
    rw [wfun,← sdv]; exact W.chains dv dvB
  have chainB : ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand s) (root b) (stem b) := by
    rw [wfun,← sb]; exact W.chains b bB
  have emptyW : m₁.1.word m.1.length = [] := by
    show (m.1 ++ [WordNode.empty]).word m.1.length = []
    rw [word_snoc]; rfl
  have helenW : m.1.length < m₁.1.length := by show m.1.length < (m.1 ++ [WordNode.empty]).length; simp
  have spec := T.petalFront_spec m₁ wf₁ s (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a) (stem a)
    (hostIn a) (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b)
    ((rotateAt (root b) (legs (M.vertex b))).tail) (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length
    (F b ++ Rest) hn₂ sV chainV (by rw [wm]; exact hostIn' dv dvB) (by rw [wm]; exact W.hostWord dv dvB) rootA
    pathA (W.paths dv dvB) sPath leafShape
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact W.hostOutWord i iB f fi)
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact (W.leaves i iB f fi).2.2.2.2)
    (by rw [wm]; exact hostIn' a aB) (by rw [wm]; exact W.hostWord a aB)
    (by rw [wm]; exact hostIn' b bB) (by rw [wm]; exact W.hostWord b bB)
    (by rw [wfun]; exact W.chains a aB) chainB
    (fun o ho => by rw [wm]; exact strandRoot o ho) sB sX sPhys sYs sFixed fresh
    (fun x hx h => freshOut x hx (by rwa [names₁] at h)) tbO tbOut emptyW helenW mates
  have typed := T.petalFront_typed R Pone m₁ wf₁ s (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a)
    (stem a) (hostIn a) (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b)
    ((rotateAt (root b) (legs (M.vertex b))).tail) (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length
    (F b ++ Rest) hn₂ sV chainV (by rw [wm]; exact hostIn' dv dvB) (by rw [wm]; exact W.hostWord dv dvB) rootA
    pathA (W.paths dv dvB) sPath leafShape
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact W.hostOutWord i iB f fi)
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact (W.leaves i iB f fi).2.2.2.2)
    (by rw [wm]; exact hostIn' a aB) (by rw [wm]; exact W.hostWord a aB)
    (by rw [wm]; exact hostIn' b bB) (by rw [wm]; exact W.hostWord b bB)
    (by rw [wfun]; exact W.chains a aB) chainB
    (fun o ho => by rw [wm]; exact strandRoot o ho) sB sX sPhys sYs sFixed fresh
    (fun x hx h => freshOut x hx (by rwa [names₁] at h)) tbO tbOut emptyW helenW mates
  have eq : T.tag4WriteFront M hostIn legs root stem fringe d σ g B B' tb Bc Bc' m =
      T.petalFront m₁ s (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a) (stem a) (hostIn a)
        (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b) ((rotateAt (root b) (legs (M.vertex b))).tail)
        (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length := rfl
  rw [eq]
  have T₀ : TypedStep T R m m₁ :=
    (typedStep_extendWords T R m W.wf _).trans T
      (typedStep_replaceRegion T R m₀ wf₀ _ _ [] [] ((List.sublist_append_left _ _).subperm.trans hn₁.symm.subperm)
        (by simp) (by simp) (fun v hv => by
          rw [List.mem_singleton] at hv
          rw [hv]; exact Pone.copy _ _))
  exact ⟨v₀.trans (v₁.trans spec.1),spec.2.1,T₀.trans T typed⟩

/-- The old ribbons of the fringe leaves of `P_i = pair d` and of the corner of the leaf `rot d`, which the loop passage
passes (Lemma 14.11). -/
def tag4Olds (M : LiveMap) (fringe : ℕ → List FringeLeaf) (d : ℕ) : List ℕ :=
  (fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld

/-- **The renaming of the passed old ribbons** (for Lemma 14.13): the old ribbon at the index `i` of
`tag4Olds` takes the
slot `3 + i` of the step `0` of the sweep, so that every name the pass writes is the base plus a quantity bounded by the
size of the move. -/
def tag4Rename (M : LiveMap) (fringe : ℕ → List FringeLeaf) (d base e : ℕ) : ℕ :=
  sweepName base 0 (3 + oldIndex (tag4Olds M fringe d) e)

/-- The tag-4 renaming is injective. -/
theorem tag4Rename_injective (M : LiveMap) (fringe : ℕ → List FringeLeaf) (d base : ℕ) :
    Function.Injective (tag4Rename M fringe d base) := by
  intro a c h
  have h' : sweepName base 0 (3 + oldIndex (tag4Olds M fringe d) a) =
      sweepName base 0 (3 + oldIndex (tag4Olds M fringe d) c) := h
  have := (sweepName_injective base h').2
  exact oldIndex_injective (tag4Olds M fringe d) (by omega)

/-- **The front of the move of a white leaf petal with the names of the sweep** (Lemma 14.11): the renamed old
ribbons of the passed leaves, the new leg and the two bundles of the pass at the step `0`, the clearing chain of the
stem of `P_j` at the step `2`. -/
def tag4WriteSwept (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Macro :=
  let b := M.face (M.rot d)
  let tb := clearChain base 2 ((rotateAt (root b) (legs (M.vertex b))).tail) 0
  T.tag4WriteFront M hostIn legs root stem fringe d (tag4Rename M fringe d base) (sweepName base 0 0)
    (sweepName base 0 1) (sweepName base 0 2) tb (sweepName base 2 0) (chainOut (sweepName base 2 0) tb) m

/-- **The front of the move of a white leaf petal with the names of the sweep** (Lemma 14.11): on a written state
whose ribbons lie below the base, value, well-formedness and typing of the route. -/
theorem tag4WriteSwept_spec (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag4WriteSwept M hostIn legs root stem fringe d base m) ∧
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).WellFormed ∧
      TypedStep T R m (T.tag4WriteSwept M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,vdv,vb,va,-,-⟩ := w.facts col sh
  obtain ⟨-,-,-,-,-,-,-,rootA⟩ := petal_separation T M m W.wf hostIn legs physical old root stem
    fringe col W.nodes W.phys W.ends W.copyLegs W.paths sh W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  set a := M.pair d with ha
  set dv := M.rot d with hdv
  set b := M.face dv with hb
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb' =>
    (M.mem_blackDarts i).mpr ⟨hi,hb'⟩
  have aB := memB a alt ab
  have dvB := memB dv dvlt dvb
  have adv : a ≠ dv := fun e => va (by rw [e]; exact vdv)
  set Ob := (rotateAt (root b) (legs (M.vertex b))).tail with hOb
  have neOb : Ob ≠ [] := fun e => by rw [e] at rootA; exact absurd rootA List.not_mem_nil
  have ndOld : ((fringe a ++ fringe dv).flatMap leafOld).Nodup := by
    have sub : [a,dv].Subperm M.blackDarts :=
      (List.nodup_cons.mpr ⟨by simp [adv],List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    obtain ⟨l,pl,sl⟩ := sub
    have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
    rw [List.flatMap_append]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
  set olds := (fringe a ++ fringe dv).flatMap leafOld with hOlds
  set tb := clearChain base 2 Ob 0 with htb
  set S := sweepName base with hS
  obtain ⟨nd₂,in₂⟩ := clearNames_props base 2 Ob neOb
  have inj : ∀ {a c e f : ℕ}, S a c = S e f → a = e ∧ c = f := fun h => sweepName_injective base h
  have nd₀ : (olds.map (tag4Rename M fringe d base) ++ [S 0 0,S 0 1,S 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨ndOld.map fun a c h => tag4Rename_injective M fringe d base h,
      (show ([0,1,2].map (S 0)).Nodup from List.Nodup.map (fun a c h => (inj h).2) (by decide)),?_⟩
    intro a ha c hc e
    subst e
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h <;> have := (inj h).2 <;> omega
  have step0 : ∀ x ∈ olds.map (tag4Rename M fringe d base) ++ [S 0 0,S 0 1,S 0 2], ∃ j, x = S 0 j := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,-,rfl⟩ := List.mem_map.mp h; exact ⟨_,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> exact ⟨_,h⟩
  have fresh : (olds.map (tag4Rename M fringe d base) ++ [S 0 0,S 0 1,S 0 2] ++
      (S 2 0 :: chainOut (S 2 0) tb :: (tb.map (·.2.1) ++ chainMiddles tb))).Nodup := by
    refine List.nodup_append.mpr ⟨nd₀,nd₂,fun a ha c hc e => ?_⟩
    subst e
    obtain ⟨j,hj⟩ := step0 a ha
    obtain ⟨j',hj'⟩ := in₂ a hc
    have := (inj (hj.symm.trans hj')).1; omega
  have freshOut : ∀ x ∈ olds.map (tag4Rename M fringe d base) ++ [S 0 0,S 0 1,S 0 2] ++
      (S 2 0 :: chainOut (S 2 0) tb :: (tb.map (·.2.1) ++ chainMiddles tb)), x ∉ m.2.1.map Prod.fst := by
    intro x hx
    have : ∃ k j, x = S k j := by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨j,hj⟩ := step0 x h; exact ⟨0,j,hj⟩
      · obtain ⟨j,hj⟩ := in₂ x h; exact ⟨2,j,hj⟩
    obtain ⟨k,j,rfl⟩ := this
    exact sweepName_out m base hbase k j
  exact T.tag4WriteFront_spec R Pone M m hostIn legs physical old root stem fringe W d w hub _ _ _ _ tb _ _ fresh
    freshOut (clearChain_fst base 2 Ob 0) rfl mates

end ReplayTable

end SymPlGH.Record.Direct
