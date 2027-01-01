module

public import SymPlGH.Even.Direct.White.WhitePetalStateBare

/-!
# The events of the move of a white petal are a well-formed record

See Section 14. The events of the move of a white petal (`tag4Events`) are a
well-formed record whose outputs are named at the slots of the move (`tag4Events_wf`): those of the pass of `P_i` over
`F` at the step `0` (its auxiliary wires at the step `1`) read old ribbons and ribbons of the step `0`; those of the
clearing of the stem of `P_j` at the step `2` read old ribbons; those of the bundle of the loop chain at the step `4`
read ribbons of the swept front, none of the step `4`. A petal that is not bare has a fringe leaf or a stem that is
not bare (`nb_of_not_bare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- A petal that is not bare has a fringe leaf at `P_i` or at the corner of the leaf, or a stem that is not bare. -/
theorem nb_of_not_bare {M : LiveMap} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {d : ℕ}
    (h : ¬Tag4Bare M stem fringe d) :
    fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [] := by
  by_contra hc
  simp only [not_or,ne_eq,not_not] at hc
  exact h hc

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The events of the move of a white petal are a well-formed record named at the slots of the
move** (for Lemma 14.13). -/
theorem tag4Events_wf (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (base : ℕ)
    (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)]) :
    WiringWellFormed (T.tag4Events M hostIn legs root stem fringe d base m) ∧
      OutputsFrom base 0 (T.tag4Events M hostIn legs root stem fringe d base m) := by
  have col := W.coloured
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have dvB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt,dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Events_bare M hostIn legs root stem fringe d base m hb]
    exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil⟩
  rw [tag4Events,ite_eq_right hb]
  have nb := nb_of_not_bare hb
  -- the pass
  have olds := tag4Leaves_leafOld W w hub
  obtain ⟨fresh,-,-⟩ := T.tag4Swept_fresh M m hostIn legs physical old root stem fringe W d w hub base hbase
  have ndOld : ((tag4Leaves M hostIn stem fringe d).flatMap leafOld).Nodup := by
    rw [olds]
    exact List.Nodup.of_map _ (List.nodup_append.mp (List.nodup_append.mp fresh).1).1
  have oldLt : ∀ e ∈ (tag4Leaves M hostIn stem fringe d).flatMap leafOld, e < base := by
    intro e he
    rw [olds,List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact hbase e (W.fringe_names aB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
    · obtain ⟨f,hf,he'⟩ := List.mem_flatMap.mp he
      exact hbase e (W.fringe_names dvB e (List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he'⟩))
  have hσ : PassSlots base 0 3 (tag4Rename M fringe d base) ((tag4Leaves M hostIn stem fringe d).flatMap leafOld) :=
    ⟨fun e _ => ⟨3 + oldIndex (tag4Olds M fringe d) e,by omega,rfl⟩,
      fun e _ e' _ h => tag4Rename_injective M fringe d base h⟩
  have P : WiringWellFormed (if tag4Leaves M hostIn stem fringe d = [] then [] else
        passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
          (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
          (sweepName base 0 1) (sweepName base 0 2)) ∧
      NamesBefore base 2 (if tag4Leaves M hostIn stem fringe d = [] then [] else
        passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
          (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
          (sweepName base 0 1) (sweepName base 0 2)) ∧
      OutputsFrom base 0 (if tag4Leaves M hostIn stem fringe d = [] then [] else
        passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
          (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
          (sweepName base 0 1) (sweepName base 0 2)) := by
    split_ifs
    · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
    · exact passEvents_step_wf_of _ base 0 1 2 3 _ _ (by decide) (by decide) ndOld hσ fun e he => Or.inl (oldLt e he)
  -- the clearing
  have one : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail ≠ [] := by
    rw [order]; simp
  have crossOld : ∀ p ∈ chainCross (stem (M.face (M.rot d))),
      p.1 < base ∨ ∃ k' j, k' < 2 ∧ p.1 = sweepName base k' j := by
    intro p hp
    have hp' : p.1 ∈ (chainCross (stem (M.face (M.rot d)))).map Prod.fst := List.mem_map_of_mem hp
    rw [chainCross_fst] at hp'
    obtain ⟨l,hl,e⟩ := List.mem_map.mp hp'
    refine Or.inl (hbase _ (W.stemNames bB _ (List.mem_append_right _ ?_)))
    rw [← e]
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
  have Cw := clearStepEvents_wf (T.tag4Passed M hostIn legs root stem fringe d base m) base 2 _ _ one crossOld
  have Cn := clearStepEvents_names (T.tag4Passed M hostIn legs root stem fringe d base m) base 2 _ _ one crossOld
  have Co := clearStepEvents_outputs (T.tag4Passed M hostIn legs root stem fringe d base m) base 2 _
    (stem (M.face (M.rot d))) one
  -- the bundle of the loop chain
  obtain ⟨-,wfF,-,nodesF,-,-,-,namesSw,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  have inCross := T.linkNodes_crossNames wfF (M.shore (M.pair d)) (tag4LoopLeg M legs root stem d base)
    (tag4LoopLinks M hostIn legs root stem fringe d base) fun v hv => nodesF.symm.subset (List.mem_append_left _ hv)
  have notFour : ∀ p ∈ chainCross
      (tag4LoopLinks M hostIn legs root stem fringe d base), ∀ j, p.1 ≠ sweepName base 4 j := by
    intro p hp j hj
    rcases namesSw p.1 (inCross p.1 (List.mem_map_of_mem hp)) with h | ⟨k,j',hk,e⟩
    · have := hbase _ h; have := sweepName_ge base 4 j; omega
    · rw [hj] at e
      have := (sweepName_injective base e).1
      rcases hk with rfl | rfl <;> omega
  have tinj : Function.Injective (fun j => sweepName base 4 (2 + j)) := fun a b h => by
    have := (sweepName_injective base h).2; omega
  have Bw := wiringWellFormed_clearEvents (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base
    m) e).length) (fun j => sweepName base 4 (2 + j)) tinj (tag4LoopLinks M hostIn legs root stem fringe d base) []
    (sweepName base 4 0) (sweepName base 4 1)
    (by simp only [chainMiddles,List.nil_append,List.nodup_cons,List.mem_singleton,List.not_mem_nil,
      not_false_eq_true,List.nodup_nil,and_true]; exact fun h => by have := (sweepName_injective base h).2; omega)
    (fun j => ⟨fun x hx => by
        simp only [chainMiddles,List.nil_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> exact fun h => by have := (sweepName_injective base h).2; omega,
      fun p hp h => notFour p hp (2 + j) h.symm⟩)
    (fun x hx p hp h => by
      simp only [chainMiddles,List.nil_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact notFour p hp 0 h.symm
      · exact notFour p hp 1 h.symm)
  have Bo : OutputsFrom base 4 (clearEvents (fun e => (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d
      base m) e).length) (fun j => sweepName base 4 (2 + j)) (tag4LoopLinks M hostIn legs root stem fringe d base) []
      (sweepName base 4 0) (sweepName base 4 1)) := by
    intro ev hev out hout
    rcases clearEvents_outputs _ _ _ _ _ _ ev hev out hout with h | ⟨j,h⟩
    · simp only [chainMiddles,List.nil_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h
      rcases h with h | h
      · exact ⟨4,0,le_rfl,h⟩
      · exact ⟨4,1,le_rfl,h⟩
    · exact ⟨4,2 + j,le_rfl,h⟩
  have w₁ := wiringWellFormed_append_steps base 2 _ _ P.1 Cw P.2.1 Co
  have n₁ : NamesBefore base 4 ((if tag4Leaves M hostIn stem fringe d = [] then [] else
      passEvents (fun e => (macroWord (T.tag4Merged M hostIn legs root stem d m) e).length)
        (fun j => sweepName base 1 (3 + j)) (tag4Rename M fringe d base) (tag4Leaves M hostIn stem fringe d)
        (sweepName base 0 1) (sweepName base 0 2)) ++
      clearStepEvents (T.tag4Passed M hostIn legs root stem fringe d base m) base 2
        ((rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail) (stem (M.face (M.rot d)))) :=
    (P.2.1.mono (by omega)).append (Cn.mono (by omega))
  exact ⟨wiringWellFormed_append_steps base 4 _ _ w₁ Bw n₁ Bo,
    (P.2.2.append (Co.mono (by omega))).append (Bo.mono (by omega))⟩

end ReplayTable

end SymPlGH.Record.Direct
