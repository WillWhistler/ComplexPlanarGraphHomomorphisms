module

public import SymPlGH.Even.Direct.White.WhitePetalFrontHyps
public import SymPlGH.Even.Direct.White.WhitePetalShapeFront

/-!
# The data of the front of the move of a petal on a written state

See Section 14. On a state that writes the live map (`WrittenData`), for
a white leaf petal at `d` whose hub has degree at least four, the drawing with the empty word appended and the hub COPY
node read from the root of `b = face (rot d)` carries the data of the front of the move (`tag4Front_hyps`), with the
nodes outside the region of the move listed by `ReplayTable.petalRest`: the fringe leaves of `P_j`, the corners, COPY
nodes, stems and fringe leaves of the other black darts and vertices, and the old nodes.

* `ReplayTable.petalRest`, `ReplayTable.tag4Front_hyps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The nodes outside the region of the front of the move** (Lemma 14.11): the fringe leaves of
`P_j`, the corners, COPY
nodes, stems and fringe leaves of the black darts and vertices other than those of the petal, and the old nodes. -/
def petalRest (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d : ℕ) : List MacroVertex :=
  (fringe (M.face (M.rot d))).flatMap (FringeLeaf.nodes T) ++
    ((M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).map (M.cornerOf T.L hostIn) ++
      (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)])).map
        (fun v => copyNode T.L (legs v)) ++
      (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).flatMap
        (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++ (fringe i).flatMap (FringeLeaf.nodes T)) ++
      old)

/-- **The data of the front of the move on a written state** (Lemma 14.11): the drawing with the empty word appended
and the hub COPY node read from the root of `P_j` keeps the value, the words and the ribbons, is well formed, typed
from the state, and carries the data of the front of the move. -/
theorem tag4Front_hyps (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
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
    (tbOut : chainOut Bc tb = Bc') :
    let a := M.pair d
    let dv := M.rot d
    let b := M.face dv
    let m₁ := T.permCopy (m.extendWords [.empty]) (legs (M.vertex b))
      (root b :: (rotateAt (root b) (legs (M.vertex b))).tail)
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧ TypedStep T R m m₁ ∧
      macroWord m₁ = macroWord m ∧ m₁.2.1 = m.2.1 ∧ m₁.1 = m.1 ++ [.empty] ∧
      T.PetalFrontHyps m₁ (M.shore a) (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a) (stem a)
        (hostIn a) (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b)
        ((rotateAt (root b) (legs (M.vertex b))).tail) (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length
        (T.petalRest M hostIn legs root stem fringe old d) := by
  dsimp only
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
  have T₀ : TypedStep T R m m₁ :=
    (typedStep_extendWords T R m W.wf _).trans T
      (typedStep_replaceRegion T R m₀ wf₀ _ _ [] [] ((List.sublist_append_left _ _).subperm.trans hn₁.symm.subperm)
        (by simp) (by simp) (fun v hv => by
          rw [List.mem_singleton] at hv
          rw [hv]; exact Pone.copy _ _))
  have HF : T.PetalFrontHyps m₁ s (root dv) (stem dv) (hostIn dv) (hostName (M.name dv)) (root a) (stem a)
      (hostIn a) (hostName (M.name a)) (fringe a) (fringe dv) (hostIn b) (root b)
      ((rotateAt (root b) (legs (M.vertex b))).tail) (stem b) (hostName (M.name b)) σ g B B' tb Bc Bc' m.1.length
      (F b ++ Rest) :=
    ⟨wf₁,hn₂,sV,chainV,(by rw [wm]; exact hostIn' dv dvB),
    (by rw [wm]; exact W.hostWord dv dvB),rootA,pathA,W.paths dv dvB,sPath,leafShape,
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact W.hostOutWord i iB f fi),
    (fun f hf => by obtain ⟨i,iB,fi⟩ := fringeOf f hf; rw [wm]; exact (W.leaves i iB f fi).2.2.2.2),
    (by rw [wm]; exact hostIn' a aB),(by rw [wm]; exact W.hostWord a aB),
    (by rw [wm]; exact hostIn' b bB),(by rw [wm]; exact W.hostWord b bB),
    (by rw [wfun]; exact W.chains a aB),chainB,(fun o ho => by rw [wm]; exact strandRoot o ho),sB,sX,sPhys,sYs,sFixed,
    fresh,(fun x hx h => freshOut x hx (by rwa [names₁] at h)),tbO,tbOut,emptyW,helenW⟩
  exact ⟨v₀.trans v₁,wf₁,T₀,wfun,names₁,rfl,HF⟩

end ReplayTable

end SymPlGH.Record.Direct
