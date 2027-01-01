module

public import SymPlGH.Even.Direct.Leaf.LeafStepReplay
public import SymPlGH.Even.Direct.Leaf.LeafStemBundleRecord
public import SymPlGH.Even.Direct.White.WhitePetalStateReplayCases

/-!
# The leaf-labelled replay of the move of a white petal, without the fold

Lemmas 14.11, 14.23, 14.34 and 14.37. The events of the move of a white petal replay the
leaf-labelled ribbons of old letters of the
drawing after the move from labelled words that replay those of the state and carry the empty word at the slots of the
steps `0` to `4` of the sweep. The extension of the program, the reordered hub COPY node and the contraction of the stem
of the leaf keep every remaining ribbon with its leaf-labelled word (`leafTag4Merged_replays`), and so does the bare
petal (`leafTag4Bare_replays`); the pass of `P_i` over `F`, the clearing of the stem of `P_j` and the bundle of the
chain of the loop write their bundles and renamed ribbons by their events (`leafTag4Loop_replays`); the clear of a
transparent interior re-reads its kept ribbons at their own addresses (`Macro.leafWord_replaceRegion_self`), so it keeps
every remaining ribbon with its leaf-labelled word (`leafTag4Clear_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The lookup of a name in a list of names, each paired with its value. -/
alias lookup_map_self_of_mem := SymPlGH.Record.Direct.lookup_map_pair

/-- **A region step whose fresh ribbons are the listed ribbons at their own addresses** keeps the leaf-labelled word
of every remaining ribbon (Lemmas 14.34 and 14.37: each stored word has an immutable address). -/
theorem Macro.leafWord_replaceRegion_self (m : Macro) (R R' : List MacroVertex) (I IO : List ℕ) {e : ℕ}
    (he : e ∈ (m.replaceRegion R R' I (IO.map fun x => (x, m.address x))).2.1.map Prod.fst) :
    (m.replaceRegion R R' I (IO.map fun x => (x, m.address x))).leafWord e = m.leafWord e := by
  have hcase : e ∉ I ∨ e ∈ IO := by
    rcases (mem_names_replaceRegion m R R' I _ e).mp he with ⟨-,hI⟩ | hF
    · exact Or.inl hI
    · right
      simpa [List.map_map, Function.comp_def] using hF
  unfold Macro.leafWord Macro.replaceRegion
  simp only
  congr 1
  by_cases hIO : e ∈ IO
  · by_cases hI : e ∈ I
    · have none : (m.2.1.filter fun r => decide (r.1 ∉ I)).lookup e = none := by
        refine lookup_eq_none_of_not_mem _ e fun h => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        have keep := (List.mem_filter.mp hr).2
        simp only [decide_eq_true_eq] at keep
        exact keep hI
      rw [lookup_append_of_none _ _ e none, lookup_map_self_of_mem _ e IO hIO]
      rfl
    · have kept : (m.2.1.filter fun r => decide (r.1 ∉ I)).lookup e = m.2.1.lookup e :=
        lookup_filter_of_keep _ _ e fun v => by simp [hI]
      cases hl : m.2.1.lookup e with
      | none =>
          rw [lookup_append_of_none _ _ e (by rw [kept, hl]), lookup_map_self_of_mem _ e IO hIO]
          simp [Macro.address, hl]
      | some a =>
          rw [lookup_append_of_some _ _ e a (by rw [kept, hl])]
  · have hI : e ∉ I := hcase.resolve_right hIO
    rw [lookup_append_of_not_mem _ _ e (by simpa [List.map_map, Function.comp_def] using hIO),
      lookup_filter_of_keep _ _ e fun v => by simp [hI]]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The contracted drawing of the front keeps the leaf-labelled replay**: the extension of the program, the
reordered hub COPY node and the contraction of the stem of the leaf keep every remaining ribbon with its leaf-labelled
word. -/
theorem leafTag4Merged_replays (M : LiveMap) (m : Macro) (h : NamesOK m) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L) :
    LeafReplaysOn T.oldLetters (T.tag4Merged M hostIn legs root stem d m) L :=
  (T.leafReplaysOn_permCopy _ _ _ (rep.extendWords h _)).mergeRegion _ _ _

/-- **The leaf-labelled replay of the bare petal** (Lemma 14.11 with bare stems, Lemmas 14.23, 14.34 and 14.37): the
corner of the hub leaves the root, and every ribbon keeps its leaf-labelled word. -/
theorem leafTag4Bare_replays (M : LiveMap) (m : Macro) (h : NamesOK m) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ)
    (hb : Tag4Bare M stem fringe d) {L : ℕ → LabelledWord} (rep : LeafReplaysOn T.oldLetters m L) :
    LeafReplaysOn T.oldLetters (T.tag4WriteSwept M hostIn legs root stem fringe d base m) L := by
  have r₂ := T.leafTag4Merged_replays M m h hostIn legs root stem d rep
  have hPB : PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) :=
    ⟨by simp [tag4Leaves,hb.1,hb.2.1],hb.2.2.1,hb.2.2.2⟩
  simp only [tag4WriteSwept,tag4WriteFront,petalFront,petalConnect]
  split_ifs with h'
  · exact r₂.replaceRegion_nil _ _ _
  · exact absurd hPB h'

/-- **The leaf-labelled replay of the bundled front** (for Lemma 14.13): on labelled words that replay
the leaf-labelled ribbons of old letters of the state and carry the empty word at the slots of the steps `0` to `4`,
the replay of the events of the move replays those of the bundled front, and changes no label outside those slots. -/
theorem leafTag4Loop_replays (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : ¬Tag4Bare M stem fringe d) (L : ℕ → LabelledWord) (rep : LeafReplaysOn T.oldLetters m L)
    (fresh : ∀ k j, k ≤ 4 → L (sweepName base k j) = []) :
    LeafReplaysOn T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (replayRecord L (T.tag4Events M hostIn legs root stem fringe d base m)) ∧
      ∀ x, (∀ k j, k ≤ 4 → x ≠ sweepName base k j) →
        replayRecord L (T.tag4Events M hostIn legs root stem fringe d base m) x = L x := by
  have nb' := nb_of_not_bare nb
  obtain ⟨fresh₀,freshOut₀,in₂⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  obtain ⟨-,-,-,-,-,-,HF⟩ := T.tag4Front_hyps R Pone M m hostIn legs physical old root stem fringe W d w hub
    (tag4Rename M fringe d base) (sweepName base 0 0) (sweepName base 0 1) (sweepName base 0 2)
    (tag4Chain M legs root d base) (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base))
    fresh₀ freshOut₀ (clearChain_fst base 2 _ 0) rfl
  obtain ⟨-,wf₂,HC⟩ := HF.connect
  obtain ⟨okProgram,inRoot,rootOut,inCross,BcNew,Bc'New,BcBc',tsFresh,ndts,rootWord,oldCross,nd,inI,inOld,inℓ,ℓWord,
    oldOld⟩ := HC.passStage mates
  obtain ⟨-,wfF,-,nodesF,-,-,cwF,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb'
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have outM : ∀ k j, sweepName base k j ∉ m.2.1.map Prod.fst := fun k j => sweepName_out m base hbase k j
  have names₂ := T.tag4Merged_names M m hostIn legs root stem d
  have rep₂ := T.leafTag4Merged_replays M m (NamesOK.of_wellFormed W.wf) hostIn legs root stem d rep
  have in₂' : ∀ x ∈ sweepName base 2 0 :: (chainMiddles (tag4Chain M legs root d base) ++
      [chainOut (sweepName base 2 0) (tag4Chain M legs root d base)]), ∃ j, x = sweepName base 2 j := by
    intro x hx
    apply in₂
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hx ⊢
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl h)
  -- the pass of `P_i` over `F`
  obtain ⟨repP,offP⟩ := T.leafReplaysOn_passOpt (T.tag4Merged M hostIn legs root stem d m) (NamesOK.of_wellFormed wf₂)
    (M.shore (M.pair d)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
    (linkEnd (root (M.pair d)) (stem (M.pair d))) (hostIn (M.pair d))
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
      (hostIn (M.face (M.rot d)))) (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1)
    (sweepName base 0 2) m.1.length (fun x hx => HC.freshOut x (List.mem_append_left _ hx)) nd inI inOld inℓ ℓWord
    oldOld (fun j => sweepName base 1 (3 + j)) (fun a c h => by have := (inj h).2; omega) L rep₂
    (fun j => fresh 1 _ (by omega)) (fresh 0 1 (by omega)) (fresh 0 2 (by omega)) (fun e _ => fresh 0 _ (by omega))
    (fun j => ⟨fun h => outM 1 (3 + j) (names₂ _ h),fun h => by have := (inj h).1; omega,
      fun h => by have := (inj h).1; omega,fun e _ h => by unfold tag4Rename at h; have := (inj h).1; omega⟩)
  have off₁ := fun k j (hk : 1 < k) => offP (sweepName base k j) (fun h => by have := (inj h).1; omega)
    (fun h => by have := (inj h).1; omega)
    (fun h => by
      obtain ⟨e,-,he⟩ := List.mem_map.mp h
      unfold tag4Rename at he
      have := (inj he).1; omega)
    (fun j' h => by have := (inj h).1; omega)
  have wordsP := (T.passOpt_words (T.tag4Merged M hostIn legs root stem d m) (NamesOK.of_wellFormed wf₂)
    (M.shore (M.pair d)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
    (linkEnd (root (M.pair d)) (stem (M.pair d))) (hostIn (M.pair d))
    (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d)))
      (hostIn (M.face (M.rot d)))) (hostName (M.name (M.pair d))) (sweepName base 0 0) (sweepName base 0 1)
    (sweepName base 0 2) m.1.length (fun x hx => HC.freshOut x (List.mem_append_left _ hx)) nd inI inOld inℓ).2
  have namesP : ∀ e ∈ (T.tag4Passed M hostIn legs root stem fringe d base m).2.1.map Prod.fst,
      e < base ∨ ∃ j, e = sweepName base 0 j := by
    intro e he
    rcases wordsP e he with ⟨h,-⟩ | ⟨e',-,h,-⟩ | ⟨h,-⟩ | ⟨h,-⟩
    · exact Or.inl (hbase e (names₂ e h))
    · exact Or.inr ⟨_,h⟩
    · exact Or.inr ⟨0,h⟩
    · rcases h with h | h
      · exact Or.inr ⟨1,h⟩
      · exact Or.inr ⟨2,h⟩
  -- the clearing of the stem of `P_j`
  obtain ⟨repC,offC⟩ := T.leafReplaysOn_clearOpt (T.tag4Passed M hostIn legs root stem fringe d base m) okProgram
    (M.shore (M.pair d)) (root (M.face (M.rot d))) (stem (M.face (M.rot d))) (tag4Chain M legs root d base)
    (sweepName base 2 0) (chainOut (sweepName base 2 0) (tag4Chain M legs root d base)) m.1.length inRoot rootOut
    inCross BcNew Bc'New BcBc' tsFresh ndts rootWord oldCross
    (clearAux base 2 ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail))
    (clearAux_injective base 2 _) _ repP
    (fun j => (off₁ 2 _ (by omega)).trans (fresh 2 _ (by omega)))
    (fun x hx => by
      obtain ⟨j,rfl⟩ := in₂' x hx
      exact (off₁ 2 j (by omega)).trans (fresh 2 j (by omega)))
    (fun j => ⟨fun h => by
      rcases namesP _ h with h' | ⟨j',e⟩
      · unfold clearAux at h'
        have := sweepName_ge base 2
          (2 * ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail).length + 1 + j)
        omega
      · unfold clearAux at e
        have := (inj e).1; omega,clearAux_apart_chain base 2 _ j⟩)
  have off₂ := fun k j (hk : k ≠ 2) => offC (sweepName base k j)
    (fun h => by
      obtain ⟨j',e⟩ := in₂' _ h
      have := (inj e).1; omega)
    (fun j' h => by unfold clearAux at h; have := (inj h).1; omega)
  -- the fusion of the two corners into the loop
  have hPB : ¬PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) := by
    rintro ⟨h₁,h₂,h₃⟩
    apply nb
    simp only [tag4Leaves,List.append_eq_nil_iff,List.map_eq_nil_iff] at h₁
    exact ⟨h₁.1,h₁.2,h₂,h₃⟩
  have repF : LeafReplaysOn T.oldLetters (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
      (replayRecord (replayRecord L (if tag4Leaves M hostIn stem fringe d = [] then [] else
        passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
          (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
          (sweepName base 0 1) (sweepName base 0 2)))
        (clearStepEvents (T.tag4Passed M hostIn legs root stem fringe d base m) base 2
          ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
          (stem (M.face (M.rot d))))) := by
    have hPB' : ¬PetalBare (fringe (M.pair d) ++ (fringe (M.rot d)).map (FringeLeaf.renameAll
        (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d))) (stem (M.rot d))))))
        (stem (M.pair d)) (stem (M.face (M.rot d))) := hPB
    simp only [tag4WriteSwept,tag4WriteFront,petalFront,petalConnect]
    rw [ite_eq_right hPB']
    exact repC.replaceRegion_nil _ _ _
  -- the bundle of the chain of the loop
  have subF : (linkNodes (T.strip (M.shore (M.pair d))) (tag4LoopLeg M legs root stem d base)
      (tag4LoopLinks M hostIn legs root stem fringe d base)).Subperm
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 :=
    (List.sublist_append_left _ _).subperm.trans nodesF.symm.subperm
  have ysF : ∀ x ∈ chainYs (tag4LoopLinks M hostIn legs root stem fringe d base),
      x ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := fun x hx =>
    Macro.portList_mem _ wfF subF ((linkNodes_portList _ _ _).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hx)))
  have crossF : ∀ e ∈ (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)).map Prod.fst,
      e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,Function.comp_def,List.mem_map] at he
    obtain ⟨l,hl,rfl⟩ := he
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact ysF _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have oldCrossF : ∀ e ∈ (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)).map Prod.fst,
      ∀ a ∈ macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e, a.1 ∈ T.oldLetters := by
    intro e he x hx'
    have hc : (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)).map Prod.fst =
        (tag4LoopLinks M hostIn legs root stem fringe d base).map linkOuter := by
      simp [chainCross,Function.comp_def]
    rw [hc] at he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    obtain ⟨e₁,o₁,-⟩ := cwF.2 l hl
    rcases linkOuter_mem l with h | h <;> rw [h] at hx'
    · exact o₁ x hx'
    · rw [e₁] at hx'; exact o₁ x hx'
  have outF : ∀ j,
      sweepName base 4 j ∉ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro j h
    rcases namesF _ h with h | ⟨k,j',hk,e⟩
    · exact outM 4 j h
    · have := (inj e).1
      rcases hk with rfl | rfl <;> omega
  obtain ⟨repL,offL⟩ := T.leafReplaysOn_bundleChainStep (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
    (NamesOK.of_wellFormed wfF) (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base)
    (tag4LoopLinks M hostIn legs root stem fringe d base) (sweepName base 4 0) (sweepName base 4 1) m.1.length crossF
    (outF 0) (outF 1) (fun h => by have := (inj h).2; omega) oldCrossF (fun j => sweepName base 4 (2 + j))
    (fun a c h => by have := (inj h).2; omega) _ repF
    (fun j => ((off₂ 4 _ (by omega)).trans (off₁ 4 _ (by omega))).trans (fresh 4 _ le_rfl))
    (((off₂ 4 0 (by omega)).trans (off₁ 4 0 (by omega))).trans (fresh 4 0 le_rfl))
    (((off₂ 4 1 (by omega)).trans (off₁ 4 1 (by omega))).trans (fresh 4 1 le_rfl))
    (fun j => ⟨outF _,fun h => by have := (inj h).2; omega,fun h => by have := (inj h).2; omega⟩)
  have eE : T.tag4Events M hostIn legs root stem fringe d base m =
      ((if tag4Leaves M hostIn stem fringe d = [] then [] else
        passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
          (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
          (sweepName base 0 1) (sweepName base 0 2)) ++
        clearStepEvents (T.tag4Passed M hostIn legs root stem fringe d base m) base 2
          ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail)
          (stem (M.face (M.rot d)))) ++
      clearEvents (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e).length)
        (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) []
        (sweepName base 4 0) (sweepName base 4 1) := by
    rw [tag4Events,ite_eq_right nb]
  rw [eE,replayRecord_append,replayRecord_append]
  refine ⟨repL,fun x hx => ?_⟩
  have xC : x ∉ sweepName base 2 0 :: (chainMiddles (tag4Chain M legs root d base) ++
      [chainOut (sweepName base 2 0) (tag4Chain M legs root d base)]) := fun h => by
    obtain ⟨j,e⟩ := in₂' x h
    exact hx 2 j (by omega) e
  refine ((offL x (hx 4 0 (by omega)) (hx 4 1 (by omega)) fun j => hx 4 (2 + j) (by omega)).trans
    (offC x xC fun j => hx 2 _ (by omega))).trans
    (offP x (hx 0 1 (by omega)) (hx 0 2 (by omega)) (fun h => ?_) fun j => hx 1 (3 + j) (by omega))
  obtain ⟨e,-,he⟩ := List.mem_map.mp h
  exact hx 0 _ (by omega) he.symm

/-- **The leaf-labelled replay of the clear of a transparent interior** (for Lemma 14.13): the
loop leaves and every remaining ribbon keeps its leaf-labelled word, its kept ribbons being read at their own
addresses. -/
theorem leafTag4Clear_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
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
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m) L) :
    LeafReplaysOn T.oldLetters (T.tag4WriteClear M hostIn legs root stem fringe d base
      (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
      L := by
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = none := hω
  have C := X.petalGather_clear R FR H hω'
  obtain ⟨-,-,-,-,-,-,wuL,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  rw [wuL] at C
  obtain ⟨-,-,-,-,-,namesC,wordsC⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb (T.tag4IO M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m)
    (cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
      (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))) ::
      T.tag4Outer M hostIn legs root stem fringe old d base m) C
  intro e he hold
  obtain ⟨heL,hout⟩ := (namesC e).mp he
  rw [wordsC e hout] at hold
  refine (rep e heL hold).trans ?_
  exact (Macro.leafWord_replaceRegion_self _ _ _ _ _ he).symm

end ReplayTable

end SymPlGH.Record.Direct
