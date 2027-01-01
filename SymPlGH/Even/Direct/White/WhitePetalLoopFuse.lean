module

public import SymPlGH.Even.Direct.White.WhitePetalLoopInterior
public import SymPlGH.Even.Direct.White.WhitePetalLoopBased
public import SymPlGH.Even.Direct.White.WhitePetalGather
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.Typed.TypedCarried
public import SymPlGH.Even.Direct.GatherState

/-!
# The interior of the petal is a disk the fusion takes

Lemma 14.11 and Section 14. A node the fusion takes stays one
when it is renamed with the same words at its ports and the program is extended (`FuseNode.keepRename`), and a grouping
junction typed on its ports on an old word is one (`fuseNode_junction`). The ribbons of the hub region of the bundled
front are distinct (`petalHub_distinct`): every ribbon is read twice. So, on a written state, the interior of the petal
in the bundled front (`tag4Interior`) beside the hub region and the rest (`tag4Outer`) carries the inputs of the gather
of the petal (`tag4Loop_fuseHyps`): its nodes are renamed old nodes and junctions of the move, nodes the fusion takes
(`tag4Loop_kinds`), typed (`tag4Loop_typed`), with old coupons; it is a disk on the outer ribbon `u` of the loop, its
ribbons old and based.

* `ReplayTable.FoldedExtraction.FuseNode.keepRename`, `ReplayTable.FoldedExtraction.fuseNode_junction`.
* `ReplayTable.petalHub_distinct`, `ReplayTable.tag4Outer`, `ReplayTable.tag4OldOut`, `ReplayTable.tag4Interior_split`,
  `ReplayTable.tag4Loop_oldPorts`, `ReplayTable.tag4Loop_kinds`, `ReplayTable.tag4Loop_typed`,
  `ReplayTable.tag4Loop_fuseHyps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {X : T.FoldedExtraction}

/-- **A node the fusion takes stays one when it is renamed** with the same words at its ports and the program is
extended. -/
theorem FuseNode.keepRename {m m' : Macro} {v : MacroVertex} (σ : ℕ → ℕ) (h : X.FuseNode m.1 (macroWord m) v)
    (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more)
    (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (pwf : (renameNode σ v).2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m))) :
    X.FuseNode m'.1 (macroWord m') (renameNode σ v) := by
  obtain ⟨more,hm⟩ := ext
  rcases h with ⟨l,hl,n₁,n₂,nat⟩ | ⟨s,ω,r,rfl,hω,hr⟩ |
    ⟨vb,va,J₀,hv,ob,oa,cb,ca,ub,ua,src,tgt,typ,nat⟩
  · exact Or.inl ⟨l,hl,n₁,n₂,by rw [pwf]; exact nat⟩
  · refine Or.inr (Or.inl ⟨s,ω,σ r,rfl,hω,?_⟩)
    simp [renameNode,portWord] at pwf
    rw [pwf]
    exact hr
  · have w := within _ hv
    obtain ⟨⟨wb,wa⟩,wJ⟩ := w
    have form := ownerForm_append T m.1 more _ (within _ hv) ⟨vb,va,J₀,rfl,ob,oa,nat⟩
    obtain ⟨vb',va',J',eR,ob',oa',nat'⟩ := form
    simp only [Expr.comp.injEq,Expr.tensor.injEq] at eR
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eR
    have wordAt : ∀ x < m.1.length, m'.1.word x = m.1.word x := fun x hx => by
      rw [hm]; exact WordProgram.word_append _ _ hx
    have wb' := Expr.words_append m.1 more vb wb
    have wJ' := Expr.words_append m.1 more J₀ wJ
    refine Or.inr (Or.inr ⟨vb,va,J₀,hv,by rw [hm]; exact ob',by rw [hm]; exact oa',fun l x y e => ?_,
      fun l x y e => ?_,fun w' e => ?_,fun w' e => ?_,?_,?_,?_,by rw [hm]; exact nat'⟩)
    · subst e
      obtain ⟨ix,iy⟩ := wb
      rw [wordAt x ix,wordAt y iy]
      exact cb l x y rfl
    · subst e
      obtain ⟨ix,iy⟩ := wa
      rw [wordAt x ix,wordAt y iy]
      exact ca l x y rfl
    · subst e
      rw [wordAt w' wb]
      exact ub w' rfl
    · subst e
      rw [wordAt w' wa]
      exact ua w' rfl
    · rw [hm,wJ'.1,wb'.2,(Expr.words_append m.1 more va wa).2]
      exact src
    · rw [hm,wJ'.2,pwf]
      exact tgt
    · rw [hm]
      exact typed_append m.1 more J₀ wJ typ

/-- **A grouping junction typed on its ports on a word of old letters is a node the fusion takes**
(Section 14): an owner
on the empty vacuum factors whose inner map is the genuine cup of the word. -/
theorem fuseNode_junction {ws : WordProgram} {word : ℕ → Word} {v : MacroVertex} {e₀ w : ℕ}
    (hv : v.1 = .inr (junctionRecipe e₀ w)) (empty : ws.word e₀ = [])
    (old : ∀ a ∈ ws.word w, a.1 ∈ T.oldLetters)
    (typed : RecipeTyped ws (junctionRecipe e₀ w) (v.2.flatMap (portWord word))) : X.FuseNode ws word v := by
  obtain ⟨⟨⟨-,-⟩,tJ,hft⟩,-,htgt⟩ := typed
  refine Or.inr (Or.inr ⟨.identity e₀,.identity e₀,.cup w,hv,?_,?_,?_,?_,?_,?_,hft.symm,htgt,tJ,?_⟩)
  · exact Or.inl (Or.inl ⟨e₀,rfl,empty⟩)
  · exact Or.inl (Or.inl ⟨e₀,rfl,empty⟩)
  · intro _ _ _ e; cases e
  · intro _ _ _ e; cases e
  · intro _ e; cases e
  · intro _ e; cases e
  · exact fun s => T.junctionRecipe_natural ws w old T.q (T.pass s) (Or.inl ⟨s,rfl,rfl⟩)

end ReplayTable.FoldedExtraction

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

set_option linter.unusedTactic false in
/-- **The ribbons of the hub region are distinct** (Lemma 14.11): in a well-formed drawing every ribbon is read twice,
and the hub region reads each of `ℓ₁`, `la`, `ℓ₂` twice and `u`, `vo` once, which the rest reads too; the other legs of
the COPY node are not the loop. -/
theorem petalHub_distinct {m : Macro} (wf : m.WellFormed) (s : Bool) {ℓ₁ ℓ₂ la u vo a b : ℕ} {X₁ : List ℕ}
    {Z : List MacroVertex} (hn : m.2.2.Perm (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁ ++ Z))
    (hu : u ∈ portList Z) (hvo : vo ∈ portList Z) (ab : a ≠ b) :
    [ℓ₁,la,u,vo,ℓ₂,a,b].Nodup ∧ ∀ e ∈ X₁, e ∉ [ℓ₁,la,u] := by
  have hubPorts : portList (T.petalHub s ℓ₁ ℓ₂ la u vo a b X₁) = ℓ₁ :: ℓ₂ :: (X₁ ++ [la,ℓ₂,a,b,la,vo,ℓ₁,u]) := by
    simp [portList,petalHub,copyNode,cornerNode,stripNode,Function.comp_def]
  have bound : ∀ x, (ℓ₁ :: ℓ₂ :: (X₁ ++ [la,ℓ₂,a,b,la,vo,ℓ₁,u])).count x + (portList Z).count x ≤ 2 := by
    intro x
    rw [← hubPorts]
    have total := (hn.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).count_eq x
    rw [List.flatMap_append,List.count_append] at total
    by_cases hx : x ∈ m.2.1.map Prod.fst
    · have two := wf.twice x hx
      simp only [portList]
      omega
    · have z : (m.2.2.flatMap fun v => v.2.map Prod.fst).count x = 0 := List.count_eq_zero.mpr fun h => by
        obtain ⟨v,hv,hxv⟩ := List.mem_flatMap.mp h
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hxv
        exact hx (wf.ports v hv p hp)
      simp only [portList]
      omega
  have cu : 0 < (portList Z).count u := List.count_pos_iff.mpr hu
  have cv : 0 < (portList Z).count vo := List.count_pos_iff.mpr hvo
  generalize portList Z = PZ at bound cu cv
  refine ⟨?_,fun e he hm => ?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,
      not_false_eq_true]
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,ab⟩
    all_goals
      intro h
      subst h
      first
      | (have c := bound ℓ₁; simp [List.count_cons] at c; omega)
      | (have c := bound la; simp [List.count_cons] at c; omega)
      | (have c := bound u; simp [List.count_cons] at c; omega)
      | (have c := bound vo; simp [List.count_cons] at c; omega)
      | (have c := bound ℓ₂; simp [List.count_cons] at c; omega)
  · have cx : 0 < X₁.count e := List.count_pos_iff.mpr he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    all_goals
      first
      | (have c := bound ℓ₁; simp [List.count_cons] at c; omega)
      | (have c := bound la; simp [List.count_cons] at c; omega)
      | (have c := bound u; simp [List.count_cons] at c; omega)
      | (have c := bound e; simp [List.count_cons] at c; omega)

/-- **The rest of the bundled front besides the hub region and the interior of the petal.** -/
def tag4Outer (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d base : ℕ) (m : Macro) : List MacroVertex :=
  (T.tag4LoopOuter M hostIn legs root stem fringe old d base m).filter fun v =>
    !(decide (∃ q ∈ v.2,
        NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1) ∨
        NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1))
      && !T.physNode v)

/-- **The old nodes, renamed, and the junctions of the move outside the interior of the petal.** -/
def tag4OldOut (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d base : ℕ) (m : Macro) : List MacroVertex :=
  (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))
      ++ T.tag4Junctions M hostIn legs root stem fringe d base m).filter fun v =>
    !decide (∃ q ∈ v.2,
      NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1) ∨
      NamesLinked (T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2) q.1 (sweepName base 4 1))

/-- **The old nodes and the junctions of the bundled front are the interior of the petal and the others**
(Lemma 14.11). -/
theorem tag4Interior_split (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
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
    (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))
      ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm
        (T.tag4Interior M hostIn legs root stem fringe d base m ++
          T.tag4OldOut M hostIn legs root stem fringe old d base m) := by
  have pm := T.tag4Loop_nonPhys R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb step oldNP
  exact (List.filter_append_perm _ _).symm.trans (List.Perm.append_right _ (pm.symm.filter _))

/-- **The nodes of the bundled front that are not physical read old letters** (for Lemma 14.13). -/
theorem tag4Loop_oldPorts (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters) :
    ∀ v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2, ∀ p ∈ v.2,
      ∀ a ∈ macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) p.1, a.1 ∈ T.oldLetters := by
  obtain ⟨-,-,typedL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb
  have pmM := T.nonPhys_written W oldNP
  have oldPortsN : ∀ v ∈ T.nonPhys m.2.2, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters :=
    fun v hv => oldPorts v (pmM.subset hv)
  have st := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  exact oldPorts_of_oldSteps st typedL oldPortsN fun v hv hv' =>
    T.tag4WriteLoop_portWords R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
      nb v (List.mem_filter.mp hv).1 (oldPortsN v hv) hv'

/-- **The nodes of the bundled front are typed** (for Lemma 14.13): carried from the state or written at the listed
types. -/
theorem tag4Loop_typed (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v) :
    ∀ v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2,
      NodeTypedAt T R (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v := by
  obtain ⟨-,-,⟨⟨more,ext⟩,c⟩,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  intro v' hv'
  rcases c v' hv' with ⟨v,hv,hk,hw⟩ | hn
  · exact nodeTypedAt_carried T R m _ more ext v v' (typedAll v hv) hk hw (W.wf.recipes v hv)
  · exact hn.1

/-- **The nodes of the bundled front that are not physical are nodes the fusion takes** (for Lemma 14.13):
the old nodes renamed keep their kind and the words at their ports, and the junctions of the move are typed grouping
junctions on old words. -/
theorem tag4Loop_kinds (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (oldNP : ∀ v ∈ old, T.physNode v = false)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v) :
    ∀ v ∈ T.nonPhys (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2,
      X.FuseNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1
        (macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m)) v := by
  obtain ⟨-,-,-,-,-,-,-,-,⟨moreL,hmoreL⟩⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe
    W d w hub mates base hbase Ob₁ order nb
  have pmM := T.nonPhys_written W oldNP
  have typedL := T.tag4Loop_typed R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb typedAll
  obtain ⟨⟨J,eJ,hJ⟩,more,hmore,-⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W
    d w hub mates base hbase Ob₁ order nb
  have empty : (T.tag4WriteLoop M hostIn legs root stem fringe d base m).1.word m.1.length = [] := by
    rw [hmoreL,WordProgram.word_append (m.1 ++ [WordNode.empty]) moreL (by simp),word_snoc]
    rfl
  intro v hv
  have hvL := (List.mem_filter.mp hv).1
  rw [eJ] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    have um := (List.mem_filter.mp hu).1
    exact (kindsOld u (pmM.subset hu)).keepRename _ ⟨more,hmore⟩ (W.wf.recipes u um)
      (T.tag4WriteLoop_portWords R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
        order nb u um (oldPorts u (pmM.subset hu)) hvL)
  · obtain ⟨w',hw,-,wold⟩ := hJ v hv
    exact FoldedExtraction.fuseNode_junction hw empty wold (((typedL v hvL).2 _ hw).1)

/-- **The interior of the petal carries the inputs of its gather** (for Lemma 14.13): on a written
state, the bundled front reads the hub region, the interior of the petal and the rest; the interior reads its own
ribbons at both ends and `u` unflagged, its nodes are nodes the fusion takes, typed, with old coupons, it is a disk on
`u` and its ribbons carry old based words; the born wire is fresh, the ribbons of the hub region are distinct and the
other legs of the hub COPY node are not the loop. -/
theorem tag4Loop_fuseHyps (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction) (M M' : LiveMap)
    (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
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
    (recNodes : ∀ v ∈ old, T.RecordNode m v)
    (oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters)
    (opp : OldOpposite T.oldLetters m) (based : T.OldBased m) (planar : m.toMap.IsPlanar)
    (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v) :
    T.PetalFuseHyps R X (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)
      (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m)
      (T.tag4Outer M hostIn legs root stem fringe old d base m) base := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (recNodes v hv)
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  obtain ⟨-,wfL,-,nodesL,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨ports,ndIO,uIO⟩ := T.tag4Interior_ports R Pone M M' m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb col' step F cB dsMem oldNP oldPorts opp
  have oldL := T.tag4Loop_oldPorts R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb oldNP oldPorts
  have typedL := T.tag4Loop_typed R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb typedAll
  have kinds := T.tag4Loop_kinds R Pone X M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb oldNP oldPorts kindsOld typedAll
  -- the layout: the hub region, the interior and the rest
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb
  have hubPhys : (T.petalHub (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base)).filter
        (fun v => !T.physNode v) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    simp only [petalHub,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [T.physNode_copy]; simp
    · rw [T.physNode_corner]; simp
    · rw [T.physNode_strip]; simp
  simp only [petalHub] at hubPhys
  have intPerm : (T.tag4Interior M hostIn legs root stem fringe d base m).Perm
      ((T.tag4LoopOuter M hostIn legs root stem fringe old d base m).filter fun v =>
        decide (∃ q ∈ v.2, NamesLinked (T.nonPhys mL.2.2) q.1 (sweepName base 4 1) ∨
          NamesLinked (T.nonPhys mL.2.2) q.1 (sweepName base 4 1)) && !T.physNode v) := by
    have h := (region.filter fun v => !T.physNode v).filter fun v =>
      decide (∃ q ∈ v.2, NamesLinked (T.nonPhys mL.2.2) q.1 (sweepName base 4 1) ∨
        NamesLinked (T.nonPhys mL.2.2) q.1 (sweepName base 4 1))
    rw [List.filter_append,hubPhys,List.nil_append] at h
    exact h.trans (List.Perm.of_eq List.filter_filter)
  have before : mL.2.2.Perm (T.petalHub (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) ++
      T.tag4Interior M hostIn legs root stem fringe d base m ++
        T.tag4Outer M hostIn legs root stem fringe old d base m) :=
    region.trans (by
      rw [List.append_assoc]
      exact List.Perm.append_left _ ((List.filter_append_perm _ _).symm.trans
        (List.Perm.append_right _ intPerm.symm)))
  -- the bundle of the loop reads `u`, the unbundling junction reads `vo`, outside the hub region
  have outerOf : ∀ v ∈ mL.2.2, v.1 ≠ .inl T.L.copy → (∀ l, v.1 ≠ .inl (T.L.corner l)) →
      (∀ l, v.1 ≠ .inl (T.strip l)) → v ∈ T.tag4LoopOuter M hostIn legs root stem fringe old d base m := by
    intro v hv c₁ c₂ c₃
    rcases List.mem_append.mp (region.subset hv) with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl
      · exact absurd rfl c₁
      · exact absurd rfl (c₂ _)
      · exact absurd rfl (c₃ _)
    · exact h
  have bIn := nodesL.symm.subset (List.mem_append_right _ List.mem_cons_self)
  have uIn := nodesL.symm.subset (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)))
  have uZ : sweepName base 4 1 ∈ portList (T.tag4LoopOuter M hostIn legs root stem fringe old d base m) :=
    List.mem_flatMap.mpr ⟨_,outerOf _ bIn (by simp [bundleNode]) (by simp [bundleNode]) (by simp [bundleNode]),
      by simp [bundleNode]⟩
  have voZ : sweepName base 4 0 ∈ portList (T.tag4LoopOuter M hostIn legs root stem fringe old d base m) :=
    List.mem_flatMap.mpr ⟨_,outerOf _ uIn (by simp [unbundleNode]) (by simp [unbundleNode])
      (by simp [unbundleNode]),by simp [unbundleNode]⟩
  -- the host ribbons read and written by the corner of `P_j` are distinct
  have ab : tag4LoopIn M hostIn stem fringe d ≠ hostName (M.name (M.face (M.rot d))) := by
    obtain ⟨fresh,freshOut,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
    obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
      (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
      (tag4Chain M legs root d base) (sweepName base 2 0)
      (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) fresh freshOut (clearChain_fst base 2 _ 0) rfl
    obtain ⟨-,-,HC⟩ := HF.connect
    obtain ⟨-,-,disj⟩ := List.nodup_append.mp (List.Nodup.of_append_right HC.phys)
    unfold tag4LoopIn passIn
    split_ifs
    · exact disj _ List.mem_cons_self _ (List.mem_singleton_self _)
    · exact disj _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (List.mem_singleton_self _)
  obtain ⟨distinct,apart⟩ := T.petalHub_distinct wfL (M.shore (M.pair d)) region uZ voZ ab
  -- the ports of the interior
  have inN : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m, v ∈ T.nonPhys mL.2.2 :=
    fun v hv => (mem_bigonInterior.mp hv).1
  have portN : ∀ e ∈ portList (T.tag4Interior M hostIn legs root stem fringe d base m),
      e ∈ portList (T.nonPhys mL.2.2) := by
    intro e he
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨v,inN v hv,hev⟩
  have uPort : sweepName base 4 1 ∈ portList (T.tag4Interior M hostIn legs root stem fringe d base m) :=
    (portList_of_ports ports).symm.subset (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  have ioPort : ∀ e ∈ T.tag4IO M hostIn legs root stem fringe d base m,
      e ∈ portList (T.tag4Interior M hostIn legs root stem fringe d base m) := fun e he =>
    (portList_of_ports ports).symm.subset (List.mem_append_left _ he)
  refine ⟨wfL,before,fun v hv => kinds v (inN v hv),ports,ndIO,fun e he => ?_,?_,fun v hv => typedL v
    (List.mem_filter.mp (inN v hv)).1,fun v hv l hl => ?_,?_,distinct,apart⟩
  · -- the ribbons of the interior carry old based words
    have hp : e ∈ portList (T.nonPhys mL.2.2) := by
      rcases List.mem_append.mp he with h | h
      · exact portN e (ioPort e h)
      · rw [List.mem_singleton.mp h]; exact portN _ uPort
    obtain ⟨v,hv,hev⟩ := List.mem_flatMap.mp hp
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hev
    have o := oldL v hv p hp'
    exact ⟨o,T.tag4WriteLoop_oldBased R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
      Ob₁ order nb based p.1 (wfL.ports v (List.mem_filter.mp hv).1 p hp') o⟩
  · -- the interior is a disk on `u`
    have hn : mL.2.2.Perm (T.tag4Interior M hostIn legs root stem fringe d base m ++
        (T.petalHub (M.shore (M.pair d))
          (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
          (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
          (sweepName base 4 1) (sweepName base 4 0) (tag4LoopIn M hostIn stem fringe d)
          (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) ++
          T.tag4Outer M hostIn legs root stem fringe old d base m)) :=
      before.trans ((List.perm_append_comm.append_right _).trans (List.Perm.of_eq (List.append_assoc _ _ _)))
    have nd : (T.tag4IO M hostIn legs root stem fringe d base m ++ [sweepName base 4 1]).Nodup :=
      List.nodup_append.mpr ⟨ndIO,List.nodup_singleton _,fun x hx y hy e => by
        rw [List.mem_singleton.mp hy] at e; exact uIO (e ▸ hx)⟩
    refine Macro.diskOn_of_isPlanar mL wfL (T.tag4WriteLoop_isPlanar R Pone M m hostIn legs physical old root stem
      fringe W d w hub mates base hbase Ob₁ order nb planar) hn (portList_of_ports ports) nd (by simp) (fun v hv => ?_)
      (fun b hb => absurd hb List.not_mem_nil)
    obtain ⟨q,hq,h⟩ := bigonInterior_attached (T.nonPhys mL.2.2) (sweepName base 4 1) (sweepName base 4 1) v hv
    exact ⟨q,hq,h.elim id id⟩
  · -- the coupons of the interior are old
    have hv' := inN v hv
    obtain ⟨⟨J,eJ,hJ⟩,-⟩ := T.tag4WriteLoop_oldSteps R Pone M m hostIn legs physical old root stem fringe W d w hub
      mates base hbase Ob₁ order nb
    rw [eJ] at hv'
    rcases List.mem_append.mp hv' with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      have e₁ : (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
          (stem (M.rot d)))) u).1 = u.1 := rfl
      rcases recNodes u ((T.nonPhys_written W oldNP).subset hu) with ⟨l',hl',e⟩ | ⟨r,e,-⟩
      · rw [e₁,e] at hl
        cases hl
        exact hl'
      · rw [e₁,e] at hl
        cases hl
    · obtain ⟨w',hw,-⟩ := hJ v h
      rw [hw] at hl
      cases hl
  · -- the born wire is fresh
    intro h
    rcases (namesL _).mp h with ⟨h,-⟩ | h | h
    · rcases namesF _ h with h | ⟨k,j,hk,e⟩
      · exact sweepName_out m base hbase 6 0 h
      · have := (sweepName_injective base e).1
        rcases hk with rfl | rfl <;> omega
    · have := (sweepName_injective base h).1; omega
    · have := (sweepName_injective base h).1; omega

end ReplayTable

end SymPlGH.Record.Direct
