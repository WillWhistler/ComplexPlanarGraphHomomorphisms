module

public import SymPlGH.Even.Direct.White.WhiteBigonChordFacts

/-!
# The prepared drawing of the move on a white bigon read as one chord

Theorem 14.10 and Lemma 14.23. Before the replacement the move renames the
leg names of the corners of the segment and appends the empty word. The prepared drawing is well formed, its word at a
name is the word of the old drawing at the renamed name (`macroWord_chordPrepared`), and a region whose recipes read the
old program has the same value over the longer program (`regionValue_ws_append`). In a written state no old node
touches a slot ribbon (`WrittenData.old_ports_apart`), so the renaming fixes the ports of the old nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- **A region read over a longer word program** has the same value when its recipes read the old program. -/
theorem regionValue_ws_append {K : Type} [CommRing K] (A : Alphabet K) (ws more : WordProgram) (word : ℕ → Word)
    (I : List ℕ) (R : List MacroVertex) (c : ℕ → List ℕ)
    (inside : ∀ v ∈ R, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    regionValue A (ws ++ more) word I R c = regionValue A ws word I R c := by
  unfold regionValue
  congr 1
  funext c'
  congr 1
  refine List.map_congr_left fun v hv => ?_
  obtain ⟨k,ports⟩ := v
  cases k with
  | inl l => rfl
  | inr recipe =>
      show recipe.eval A (ws ++ more) _ [] = recipe.eval A ws _ []
      rw [Expr.eval_append A ws more recipe (inside _ hv recipe rfl)]

/-- The word of the prepared drawing at a name is the word of the drawing at the renamed name. -/
theorem macroWord_chordPrepared (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) (m : Macro)
    (wf : m.WellFormed) (inj : Function.Injective (chordRename M fringe base d))
    (invol : ∀ x, chordRename M fringe base d (chordRename M fringe base d x) = x) (e : ℕ) :
    macroWord (chordPrepared M fringe base d m) e = macroWord m (chordRename M fringe base d e) := by
  unfold chordPrepared
  rw [macroWord_extendEmpty _ (Macro.wellFormed_rename m wf _ inj)]
  conv_lhs => rw [← invol e]
  exact macroWord_rename inj m _

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **No old node of a written state touches a slot ribbon** (Section 14): a slot ribbon has both its ports on
the corners, the COPY nodes and the physical material. -/
theorem WrittenData.old_ports_apart {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    ∀ v ∈ old, ∀ p ∈ v.2, p.1 ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) := by
  intro v hv p hp hs
  have hn := W.nodes
  simp only [List.map_nil,List.append_nil] at hn
  have sk := shape_ports T M hostIn legs physical root stem fringe W.coloured W.phys W.ends W.copyLegs W.paths p.1
  have pos := List.count_pos_iff.mpr hs
  have inOld : p.1 ∈ portList old := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
  have named : p.1 ∈ m.2.1.map Prod.fst := W.wf.ports v (hn.symm.subset (List.mem_append_right _ hv)) p hp
  have two := W.wf.twice p.1 named
  have total : (m.2.2.flatMap fun v => v.2.map Prod.fst).count p.1 =
      (portList (M.corners T.L hostIn ++ M.copies T.L legs ++ physical)).count p.1 + (portList old).count p.1 := by
    have e := (hn.flatMap_right (fun v => v.2.map Prod.fst)).count_eq p.1
    simp only [List.flatMap_append,List.count_append] at e
    rw [e]
    simp only [portList,List.flatMap_append,List.count_append]
  have := List.count_pos_iff.mpr inOld
  omega

end SymPlGH.Record.Direct
