module

public import SymPlGH.Even.Direct.White.WhitePetalShapeHyps

/-!
# The chain of the loop of the swept front, bundled

Lemma 14.11 (the loop word `Y' := V Y` read on the boundary of the petal disk from
a cut immediately before `V`), Section 14 (a maximal chain of passages on one physical edge is
one strip `p_W` or `Γ_W`, with `W` the concatenation of the words). On a written state, with the
names of the sweep, the front of the
move of a petal that is not bare, its hub COPY node read from the root of `P_j` with the leg of `P_i` last, is the
chain of strips of the loop (`tag4LoopLeg`, `tag4LoopLinks`) and the rest (`tag4LoopRest`); the chain is not empty,
its ribbons are distinct and carry the words of a stem (`tag4WriteSwept_loop`). The chain becomes one strip of the
concatenated word, between a bundling and an unbundling junction (`tag4WriteLoop`, `tag4WriteLoop_spec`: value,
well-formedness, route typing, nodes and the words of the two bundles), with the names of the sweep at the step `4`.

* `ReplayTable.tag4Merged`, `ReplayTable.tag4Leaves`, `ReplayTable.tag4Chain`, `ReplayTable.tag4LoopLeg`,
  `ReplayTable.tag4LoopLinks`, `ReplayTable.tag4LoopRest`.
* `ReplayTable.tag4WriteSwept_loop`, `ReplayTable.tag4WriteLoop`, `ReplayTable.tag4WriteLoop_spec`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Data

variable (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
  (fringe : ℕ → List FringeLeaf) (old : List MacroVertex) (d base : ℕ)

/-- The drawing of the front of the move after the contraction of the stem of the leaf (Lemma 14.11). -/
def tag4Merged (m : Macro) : Macro :=
  (T.permCopy (m.extendWords [.empty]) (legs (M.vertex (M.face (M.rot d))))
    (root (M.face (M.rot d)) ::
      (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)).mergeRegion
    (T.stemRegion (!M.shore (M.pair d)) (root (M.rot d)) (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d)))
    (linkLegs (root (M.rot d)) (stem (M.rot d)))
    (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))

/-- The host interval `F` of the move: the fringe of `P_i`, then the fringe of the corner of the leaf renamed by the
contraction of its stem. -/
def tag4Leaves : List FringeLeaf :=
  fringe (M.pair d) ++ (fringe (M.rot d)).map
    (FringeLeaf.renameAll (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))))

/-- The clearing chain of the stem of `P_j` through the other hub legs, at the step `2` of the sweep. -/
def tag4Chain : List (ℕ × ℕ × ℕ) :=
  clearChain base 2 ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) 0

/-- The leg of the chain of the loop at the hub. -/
def tag4LoopLeg : ℕ := petalLoopLeg (root (M.pair d)) (stem (M.face (M.rot d))) (tag4Chain M legs root d base)

/-- The chain of strips of the loop: the cleared strip of the stem of `P_j`, the stem of `P_i`, the strip of the
pass. -/
def tag4LoopLinks : List StripLink :=
  petalLoopLinks (root (M.pair d)) (stem (M.pair d)) (tag4Leaves M hostIn stem fringe d) (stem (M.face (M.rot d)))
    (tag4Chain M legs root d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (sweepName base 2 0)

/-- The nodes of the swept front besides the chain of the loop. -/
def tag4LoopRest (m : Macro) : List MacroVertex :=
  (T.petalRest M hostIn legs root stem fringe old d).map
      (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))) ++
    T.petalLoopRest (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d))))
      (root (M.face (M.rot d))) ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
      (stem (M.face (M.rot d))) (hostName (M.name (M.face (M.rot d)))) (tag4Rename M fringe d base)
      (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (tag4Chain M legs root d base)
      (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length

end Data

/-- **The names of the sweep are fresh** (for Lemma 14.13): on a written state whose ribbons lie
below the base, the renamed old
ribbons of the passed leaves, the new leg and the two bundles of the pass at the step `0` and the clearing chain of the
stem of `P_j` at the step `2` are distinct and are no ribbons of the state; the clearing names are at the step `2`. -/
theorem tag4Swept_fresh (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) :
    (((fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld).map (tag4Rename M fringe d base) ++
        [sweepName base 0 0,sweepName base 0 1,sweepName base 0 2] ++
        (sweepName base 2 0 :: chainOut (sweepName base 2 0) (tag4Chain M legs root d base) ::
          ((tag4Chain M legs root d base).map (·.2.1) ++ chainMiddles (tag4Chain M legs root d base)))).Nodup ∧
    (∀ x ∈ ((fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld).map (tag4Rename M fringe d base) ++
        [sweepName base 0 0,sweepName base 0 1,sweepName base 0 2] ++
        (sweepName base 2 0 :: chainOut (sweepName base 2 0) (tag4Chain M legs root d base) ::
          ((tag4Chain M legs root d base).map (·.2.1) ++ chainMiddles (tag4Chain M legs root d base))),
      x ∉ m.2.1.map Prod.fst) ∧
    (∀ x ∈ sweepName base 2 0 :: chainOut (sweepName base 2 0) (tag4Chain M legs root d base) ::
        ((tag4Chain M legs root d base).map (·.2.1) ++ chainMiddles (tag4Chain M legs root d base)),
      ∃ j, x = sweepName base 2 j) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,-,ab,dvb,-,-,-,-,-,-,-,vdv,-,va,-,-⟩ := w.facts col sh
  obtain ⟨-,-,-,-,-,-,-,rootA⟩ := petal_separation T M m W.wf hostIn legs physical old root stem
    fringe col W.nodes W.phys W.ends W.copyLegs W.paths sh W.stemOld W.stemYs W.stemsApart W.leafOlds d w hub
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb' =>
    (M.mem_blackDarts i).mpr ⟨hi,hb'⟩
  have aB := memB (M.pair d) alt ab
  have dvB := memB (M.rot d) dvlt dvb
  have adv : M.pair d ≠ M.rot d := fun e => va (by rw [e]; exact vdv)
  have neOb : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail ≠ [] := fun e => by
    rw [e] at rootA; exact absurd rootA List.not_mem_nil
  have ndOld : ((fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld).Nodup := by
    have sub : [M.pair d,M.rot d].Subperm M.blackDarts :=
      (List.nodup_cons.mpr ⟨by simp [adv],List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    obtain ⟨l,pl,sl⟩ := sub
    have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
    rw [List.flatMap_append]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
  obtain ⟨nd₂,in₂⟩ := clearNames_props base 2 _ neOb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have nd₀ : (((fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld).map (tag4Rename M fringe d base) ++
      [sweepName base 0 0,sweepName base 0 1,sweepName base 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨ndOld.map fun a c h => tag4Rename_injective M fringe d base h,
      (show ([0,1,2].map (sweepName base 0)).Nodup from List.Nodup.map (fun a c h => (inj h).2) (by decide)),?_⟩
    intro a ha c hc e
    subst e
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h <;> have := (inj h).2 <;> omega
  have step0 : ∀ x ∈ ((fringe (M.pair d) ++ fringe (M.rot d)).flatMap leafOld).map (tag4Rename M fringe d base) ++
      [sweepName base 0 0,sweepName base 0 1,sweepName base 0 2], ∃ j, x = sweepName base 0 j := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,-,rfl⟩ := List.mem_map.mp h; exact ⟨_,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> exact ⟨_,h⟩
  refine ⟨List.nodup_append.mpr ⟨nd₀,nd₂,fun a ha c hc e => ?_⟩,fun x hx => ?_,in₂⟩
  · subst e
    obtain ⟨j,hj⟩ := step0 a ha
    obtain ⟨j',hj'⟩ := in₂ a hc
    have := (inj (hj.symm.trans hj')).1; omega
  · have : ∃ k j, x = sweepName base k j := by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨j,hj⟩ := step0 x h; exact ⟨0,j,hj⟩
      · obtain ⟨j,hj⟩ := in₂ x h; exact ⟨2,j,hj⟩
    obtain ⟨k,j,rfl⟩ := this
    exact sweepName_out m base hbase k j

/-- **The chain of the loop of the swept front** (Lemma 14.11): on a written state whose ribbons lie below the base, for
a petal that is not bare whose hub COPY node, read from the root of `P_j`, has the leg of `P_i` last, the swept front
is the chain of the loop and the rest; it keeps the value, is well formed and typed from the state; the chain is not
empty, its legs and `Y` ribbons are distinct, its legs carry the strand letter and every strip one old word based at
the source one; every ribbon is a ribbon of the state with its word or is named at or above the base; the word program
extends that of the state with the empty word appended. -/
theorem tag4WriteSwept_loop (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    let mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m
    macroDenote T.alphabet m = macroDenote T.alphabet mF ∧ mF.WellFormed ∧ TypedStep T R m mF ∧
      mF.2.2.Perm (linkNodes (T.strip (M.shore (M.pair d))) (tag4LoopLeg M legs root stem d base)
          (tag4LoopLinks M hostIn legs root stem fringe d base) ++
        T.tag4LoopRest M hostIn legs root stem fringe old d base m) ∧
      tag4LoopLinks M hostIn legs root stem fringe d base ≠ [] ∧
      (linkLegs (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) ++
        chainYs (tag4LoopLinks M hostIn legs root stem fringe d base)).Nodup ∧
      ChainWords (macroWord mF) T.oldLetters T.letterPath (T.L.strand (M.shore (M.pair d)))
        (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) ∧
      (∀ e ∈ mF.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ ∃ k j, (k = 0 ∨ k = 2) ∧ e = sweepName base k j) ∧
      (∃ more : WordProgram, mF.1 = m.1 ++ [.empty] ++ more) := by
  intro mF
  obtain ⟨fresh,freshOut,in₂⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨v₁,wf₁,T₁,wfun,names₁,ext₁,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d
    w hub (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh freshOut (clearChain_fst base 2 _ 0) rfl
  obtain ⟨v₂,wf₂,C⟩ := HF.connect
  have spec := T.tag4WriteSwept_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
  -- the loop passage with the leg of `P_i` last
  have eq : mF = T.petalConnect (T.tag4Merged M hostIn legs root stem d m) (M.shore (M.pair d)) (root (M.pair d))
      (stem (M.pair d)) (hostIn (M.pair d)) (hostName (M.name (M.pair d))) (tag4Leaves M hostIn stem fringe d)
      (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
        (hostIn (M.face (M.rot d)))) (root (M.face (M.rot d)))
      ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
      (stem (M.face (M.rot d))) (hostName (M.name (M.face (M.rot d)))) (tag4Rename M fringe d base)
      (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2) (tag4Chain M legs root d base)
      (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length := rfl
  have nb' : ¬PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) := by
    rintro ⟨h₁,h₂,h₃⟩
    simp only [tag4Leaves,List.append_eq_nil_iff,List.map_eq_nil_iff] at h₁
    rcases nb with h | h | h | h
    · exact h h₁.1
    · exact h h₁.2
    · exact h h₂
    · exact h h₃
  obtain ⟨nodesL,ne,nd,cw⟩ := C.loop order mates nb'
  obtain ⟨-,wv⟩ := C.words
  -- the ribbons of the front
  have names : ∀ e ∈ mF.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨
      ∃ k j, (k = 0 ∨ k = 2) ∧ e = sweepName base k j := by
    intro e he
    rw [eq] at he
    rcases wv e he with ⟨h,-⟩ | h
    · left
      have h' := ((Macro.mem_names_mergeRegion _ _ _ _ e).mp h).1
      change e ∈ (T.permCopy (m.extendWords [.empty]) _ _).2.1.map Prod.fst at h'
      rw [names₁] at h'
      exact h'
    · right
      rcases h with ⟨e',-,rfl,-⟩ | ⟨h | ⟨-,h⟩,-⟩ | ⟨h | h,-⟩ | ⟨-,h | h | h,-⟩
      · exact ⟨0,_,Or.inl rfl,rfl⟩
      · exact ⟨0,_,Or.inl rfl,h⟩
      · obtain ⟨j,hj⟩ := in₂ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        exact ⟨2,j,Or.inr rfl,hj⟩
      · exact ⟨0,_,Or.inl rfl,h⟩
      · exact ⟨0,_,Or.inl rfl,h⟩
      · exact ⟨2,_,Or.inr rfl,h⟩
      · obtain ⟨j,hj⟩ := in₂ _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨2,j,Or.inr rfl,h.trans hj⟩
      · obtain ⟨j,hj⟩ := in₂ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
        exact ⟨2,j,Or.inr rfl,hj⟩
  have extF : ∃ more : WordProgram, mF.1 = m.1 ++ [.empty] ++ more := by
    obtain ⟨⟨more,hmore⟩,-⟩ := C.typed R Pone mates
    refine ⟨more,?_⟩
    rw [eq]
    exact hmore.trans (congrArg (· ++ more) ext₁)
  refine ⟨spec.1,spec.2.1,spec.2.2,?_,ne,nd,?_,names,extF⟩
  · rw [eq]
    exact nodesL
  · rw [eq]
    exact cw

/-- **The swept front with the chain of the loop bundled** (for Lemma 14.13): the chain of the loop becomes one
strip of the concatenated word between a bundling and an unbundling junction, with the two bundles at the step `4` of
the sweep. -/
def tag4WriteLoop (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : Macro :=
  T.bundleChainStep (T.tag4WriteSwept M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
    (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base) (sweepName base 4 0)
    (sweepName base 4 1) m.1.length

/-- **The swept front with the chain of the loop bundled** (for Lemma 14.13): value, well-formedness, typing of the
route, the nodes (the rest, the bundling junction, the strip of the loop from its leg at the hub to the end leg of the
stem of `P_i`, the unbundling junction) and the concatenated word of the two bundles. -/
theorem tag4WriteLoop_spec (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ []) :
    let mF := T.tag4WriteSwept M hostIn legs root stem fringe d base m
    let mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m
    let la := tag4LoopLeg M legs root stem d base
    let links := tag4LoopLinks M hostIn legs root stem fringe d base
    macroDenote T.alphabet m = macroDenote T.alphabet mL ∧ mL.WellFormed ∧ TypedStep T R m mL ∧
      mL.2.2.Perm (T.tag4LoopRest M hostIn legs root stem fringe old d base m ++
        [bundleNode m.1.length (mF.crossAt (chainCross links)) (sweepName base 4 1) (chainCross links),
          stripNode (T.strip (M.shore (M.pair d))) la (sweepName base 4 0) (sweepName base 4 1) (linkEnd la links),
          unbundleNode m.1.length (mF.crossAt (chainCross links)) (sweepName base 4 0) (chainPartner links)
            (chainCross links)]) ∧
      (∀ e, e ∈ mL.2.1.map Prod.fst ↔ (e ∈ mF.2.1.map Prod.fst ∧ e ∉ (linkLegs la links).tail.dropLast) ∨
        e = sweepName base 4 0 ∨ e = sweepName base 4 1) ∧
      (∀ e ∈ mF.2.1.map Prod.fst, e ∉ (linkLegs la links).tail.dropLast → macroWord mL e = macroWord mF e) ∧
      macroWord mL (sweepName base 4 0) = crossWord (macroWord mF) (chainCross links) ∧
      macroWord mL (sweepName base 4 1) = crossWord (macroWord mF) (chainCross links) ∧
      (∃ more : WordProgram, mL.1 = m.1 ++ [.empty] ++ more) := by
  intro mF mL la links
  obtain ⟨v,wf,typed,nodes,ne,nd,cw,names,⟨more,hmore⟩⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old
    root stem fringe W d w hub mates base hbase Ob₁ order nb
  have out : ∀ j, sweepName base 4 j ∉ mF.2.1.map Prod.fst := by
    intro j h
    rcases names _ h with h | h
    · exact sweepName_out m base hbase 4 j h
    · obtain ⟨k,j',hk,e⟩ := h
      have := (sweepName_injective base e).1
      rcases hk with rfl | rfl <;> omega
  have BB' : sweepName base 4 0 ≠ sweepName base 4 1 := fun h => by
    have := (sweepName_injective base h).2; omega
  have empty : mF.1.word m.1.length = [] := by
    rw [hmore,WordProgram.word_append (m.1 ++ [WordNode.empty]) more (by simp),word_snoc]
    rfl
  have helen : m.1.length < mF.1.length := by rw [hmore]; simp
  have matesL : ∀ l ∈ links, T.MatesOn (macroWord mF l.1) := fun l hl => mates _ (cw.2 l hl).2.1
  obtain ⟨v',wf',nodes',⟨more',hmore'⟩,names',words',wB,wB'⟩ := T.petalBundle_spec mF wf (M.shore (M.pair d)) la links
    ne (sweepName base 4 0) (sweepName base 4 1) m.1.length _ nodes nd cw (out 0) (out 1) BB' empty helen matesL
  have typed' := T.petalBundle_typed R Pone mF wf (M.shore (M.pair d)) la links ne (sweepName base 4 0)
    (sweepName base 4 1) m.1.length _ nodes nd cw (out 0) (out 1) BB' empty helen matesL
  refine ⟨v.trans v',wf',typed.trans T typed',nodes',names',words',wB,wB',⟨more ++ more',?_⟩⟩
  show (T.bundleChainStep mF _ la links _ _ _).1 = _
  rw [hmore',hmore]
  simp

end ReplayTable

end SymPlGH.Record.Direct
