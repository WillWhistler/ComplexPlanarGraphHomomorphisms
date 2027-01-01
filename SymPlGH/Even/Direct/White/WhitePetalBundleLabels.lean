module

public import SymPlGH.Even.Direct.White.WhitePetalFrontLabels
public import SymPlGH.Even.Direct.BundleChainLabels
public import SymPlGH.Even.Direct.White.WhitePetalState

/-!
# The labels through the bundle of the loop of a white petal

Lemmas 14.11, 14.23 and 14.34. Away
from a bare petal, the events of the move of a white petal are those of the front and those of the bundle of the loop
chain at the step `4` (`ReplayTable.tag4Events_eq`). The front writes no ribbon of the step `4`
(`ReplayTable.tag4FrontEvents_off`), and the bundle carries the labels and the owner labels and keeps the replay facts
(`ReplayTable.tag4Loop_labelStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The events of the bundle of the loop chain** (for Lemma 14.13): at the step `4`, its auxiliary wires after its two
bundles, read off the swept front. -/
def tag4BundleEvents (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) : List WiringEvent :=
  clearEvents (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e).length)
    (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) []
    (sweepName base 4 0) (sweepName base 4 1)

/-- Away from a bare petal the loop of the connection is not bare. -/
theorem not_petalBare_of_not_tag4Bare {M : LiveMap} {hostIn : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {d : ℕ} (h : ¬Tag4Bare M stem fringe d) :
    ¬PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) := by
  rintro ⟨h₁,h₂,h₃⟩
  simp only [tag4Leaves,List.append_eq_nil_iff,List.map_eq_nil_iff] at h₁
  exact h ⟨h₁.1,h₁.2,h₂,h₃⟩

/-- The loop of the connection is bare at a bare petal. -/
theorem petalBare_of_tag4Bare {M : LiveMap} {hostIn : ℕ → ℕ} {stem : ℕ → List StripLink}
    {fringe : ℕ → List FringeLeaf} {d : ℕ} (h : Tag4Bare M stem fringe d) :
    PetalBare (tag4Leaves M hostIn stem fringe d) (stem (M.pair d)) (stem (M.face (M.rot d))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨?_,h₃,h₄⟩
  simp [tag4Leaves,h₁,h₂]

/-- **The events of the move of a white petal away from a bare petal** (for Lemma 14.13): those of
the front, then those of the
bundle of the loop chain. -/
theorem tag4Events_eq (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (h : ¬Tag4Bare M stem fringe d) :
    T.tag4Events M hostIn legs root stem fringe d base m =
      T.tag4FrontEvents M hostIn legs root stem fringe d base m ++
        T.tag4BundleEvents M hostIn legs root stem fringe d base m := by
  unfold tag4Events tag4FrontEvents petalConnectEvents
  rw [ite_eq_right h, ite_eq_right (not_petalBare_of_not_tag4Bare (hostIn := hostIn) h)]
  rfl

/-- **The events of the front at a bare petal are none.** -/
theorem tag4FrontEvents_bare (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (h : Tag4Bare M stem fringe d) :
    T.tag4FrontEvents M hostIn legs root stem fringe d base m = [] := by
  unfold tag4FrontEvents petalConnectEvents
  rw [ite_eq_left (petalBare_of_tag4Bare h)]

/-- The outputs of the events of a clearing at the step `k` are ribbons of the step `k`. -/
theorem clearStepEvents_outputs_at (m : Macro) (base k : ℕ) (os : List ℕ) (links : List StripLink) (one : os ≠ []) :
    ∀ ev ∈ clearStepEvents m base k os links, ∀ out ∈ ev.outputs, ∃ j, out.1 = sweepName base k j := by
  intro ev hev out hout
  unfold clearStepEvents at hev
  split_ifs at hev with hl
  · exact absurd hev List.not_mem_nil
  obtain ⟨-,-,-,-,-,tsJ,outJ⟩ := clearChain_props base k os one
  rcases clearEvents_outputs _ _ _ _ _ _ ev hev out hout with h | ⟨j,h⟩
  · rcases List.mem_cons.mp h with h | h
    · exact ⟨0,h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j,e⟩ := tsJ _ (List.mem_append_right _ h); exact ⟨j,e⟩
      · rw [List.mem_singleton] at h; obtain ⟨j,e⟩ := outJ; exact ⟨j,h.trans e⟩
  · exact ⟨_,h⟩

/-- **The front writes no ribbon of a step from `3` on** (Section 14): its events write ribbons of
the steps `0` to `2`. -/
theorem tag4FrontEvents_off (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro)
    (one : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail ≠ [])
    (L : ℕ → LabelledWord) (k j : ℕ) (hk : 3 ≤ k) :
    replayRecord L (T.tag4FrontEvents M hostIn legs root stem fringe d base m) (sweepName base k j) =
      L (sweepName base k j) := by
  refine replayRecord_off_outputs _ L _ fun ev hev iv hiv e => ?_
  unfold tag4FrontEvents petalConnectEvents at hev
  split_ifs at hev with hb hf
  · exact absurd hev List.not_mem_nil
  · rw [List.nil_append] at hev
    obtain ⟨j',e'⟩ := clearStepEvents_outputs_at _ base 2 _ _ one ev hev iv hiv
    rw [e'] at e
    have := (sweepName_injective base e).1
    omega
  · rcases List.mem_append.mp hev with hev | hev
    · rcases passEvents_outputs _ _ _ _ _ _ ev hev iv hiv with h | h | h | ⟨j',h⟩
      · rw [h] at e; have := (sweepName_injective base e).1; omega
      · rw [h] at e; have := (sweepName_injective base e).1; omega
      · obtain ⟨x,-,hx⟩ := List.mem_map.mp h
        rw [← hx] at e
        unfold tag4Rename at e
        have := (sweepName_injective base e).1; omega
      · rw [h] at e; have := (sweepName_injective base e).1; omega
    · obtain ⟨j',e'⟩ := clearStepEvents_outputs_at _ base 2 _ _ one ev hev iv hiv
      rw [e'] at e
      have := (sweepName_injective base e).1
      omega

/-- **The bundle of the loop chain carries the labels and the owner labels and keeps the replay
facts** (Lemmas 14.11, 14.23 and 14.34): at a state drawing the swept front of a written state away
from a bare petal, on replay
facts whose labelled letters are empty on the names of the step `4`. -/
theorem tag4Loop_labelStep {R : RouteTyping} (P : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ}
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d) (base : ℕ)
    (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (st : MacroState) (hst : st.1 = T.tag4WriteSwept M hostIn legs root stem fringe d base m)
    (rec : WiringWellFormed (st.wiring ++ T.tag4BundleEvents M hostIn legs root stem fringe d base m))
    {L : ℕ → LabelledWord} (lr : LabelReplay T st L) (emptyL : ∀ j, L (sweepName base 4 j) = []) :
    LabelStep T listOne tsrc st (st.afterMove (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4BundleEvents M hostIn legs root stem fringe d base m))
      (replayRecord L (T.tag4BundleEvents M hostIn legs root stem fringe d base m)) := by
  obtain ⟨dr, r⟩ := st
  obtain rfl : dr = T.tag4WriteSwept M hostIn legs root stem fringe d base m := hst
  have hSL := T.tag4WriteSwept_loop R P M m hostIn legs physical old root stem fringe W d w hub T.matesOn_old base hbase
    Ob₁ order nb
  obtain ⟨-,wfF,-,nodes,ne,nd,cw,names,⟨more,hmore⟩⟩ := hSL
  have out : ∀ j, sweepName base 4 j ∉ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro j h
    rcases names _ h with h | h
    · exact sweepName_out m base hbase 4 j h
    · obtain ⟨k,j',hk,e⟩ := h
      have := (sweepName_injective base e).1
      rcases hk with rfl | rfl <;> omega
  have BB' : sweepName base 4 0 ≠ sweepName base 4 1 := fun h => by
    have := (sweepName_injective base h).2; omega
  have empty : (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.word m.1.length = [] := by
    rw [hmore,WordProgram.word_append (m.1 ++ [WordNode.empty]) more (by simp),word_snoc]
    rfl
  have helen : m.1.length < (T.tag4WriteSwept M hostIn legs root stem fringe d base m).1.length := by
    rw [hmore]; simp
  have inj : Function.Injective fun j => sweepName base 4 (2 + j) := fun x y h => by
    have := (sweepName_injective base h).2; omega
  have tmpNe : ∀ j, sweepName base 4 (2 + j) ≠ sweepName base 4 0 ∧ sweepName base 4 (2 + j) ≠ sweepName base 4 1 :=
    fun j => ⟨fun e => by have := (sweepName_injective base e).2; omega,
      fun e => by have := (sweepName_injective base e).2; omega⟩
  have sub : (linkNodes (T.strip (M.shore (M.pair d))) (tag4LoopLeg M legs root stem d base)
      (tag4LoopLinks M hostIn legs root stem fringe d base)).Subperm
      (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.2 :=
    (List.sublist_append_left _ _).subperm.trans nodes.symm.subperm
  have inCross : ∀ e ∈ (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base)).map Prod.fst,
      e ∈ (T.tag4WriteSwept M hostIn legs root stem fringe d base m).2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    have hy := (link_outer_inner cw hl).1
    exact Macro.portList_mem _ wfF sub ((linkNodes_portList _ _ _).symm.subset
      (List.mem_append_right _ (List.mem_append_right _ hy)))
  have hRB := T.replaysOn_bundleChainStep (T.tag4WriteSwept M hostIn legs root stem fringe d base m)
    (NamesOK.of_wellFormed wfF) (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base)
    (tag4LoopLinks M hostIn legs root stem fringe d base) (sweepName base 4 0) (sweepName base 4 1) m.1.length inCross
    (out 0) (out 1) BB' (chainCross_old cw) (fun j => sweepName base 4 (2 + j)) inj L lr.replays
    (fun j => emptyL (2 + j)) (emptyL 0) (emptyL 1) fun j => ⟨out (2 + j), tmpNe j⟩
  obtain ⟨rep,-⟩ := hRB
  exact T.bundleChainStep_carriesOwners listOne tsrc (T.tag4WriteSwept M hostIn legs root stem fringe d base m, r)
    (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base)
    (sweepName base 4 0) (sweepName base 4 1) m.1.length (fun j => sweepName base 4 (2 + j)) _ wfF ne nodes nd cw
    (out 0) (out 1) BB' empty helen inj (fun j => out (2 + j)) tmpNe rec lr (fun j => emptyL (2 + j)) (emptyL 0)
    (emptyL 1) rep

end ReplayTable

end SymPlGH.Record.Direct
