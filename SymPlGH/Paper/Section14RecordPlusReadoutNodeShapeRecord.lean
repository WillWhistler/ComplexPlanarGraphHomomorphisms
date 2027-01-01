module

public import SymPlGH.Paper.Section14RecordPlusReadoutNodeShape

/-!
# The node shape of the readout leaves of a record (Lemma 14.40)

`Record.ReadoutsNodeShape r`: every readout leaf of the trees of the record stands on a node of the shape
`ReadoutNodeShape`, in the program of the record. Like the split nodes (`Record.ReadoutsSplit`) it holds for a readout
leaf without absorbed crossings, passes to a grown program (`Record.readoutsNodeShape_append`), to trees whose readout
leaves are readout leaves of the old trees (`Record.readoutsNodeShape_of_leaves`), and through the normal form of the
trees of a record (`Record.readoutsNodeShape_normRec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **The readout leaves of the trees of a record have the node shape.** -/
def Record.ReadoutsNodeShape (r : Record) : Prop := ∀ t ∈ r.trees, t.ReadoutsNodeShape r.program

/-- A readout leaf without absorbed crossings has the node shape. -/
theorem readoutsNodeShape_readout_zero {ws : WordProgram} (key k p : ℕ) :
    (RTree.readout key k p 0).ReadoutsNodeShape ws := by
  intro o ho
  simp only [RTree.readoutLeaves, List.mem_singleton] at ho
  subst ho
  trivial

/-- A tree without readout leaves has the node shape. -/
theorem readoutsNodeShape_of_nil {ws : WordProgram} {t : RTree} (h : t.readoutLeaves = []) :
    t.ReadoutsNodeShape ws := by
  intro o ho; rw [h] at ho; simp at ho

/-- **A tree whose readout leaves are readout leaves of trees with the node shape has the node shape.** -/
theorem RTree.readoutsNodeShape_of_sub {ws : WordProgram} {t : RTree} {T : List RTree}
    (hT : ∀ u ∈ T, u.ReadoutsNodeShape ws) (h : ∀ o ∈ t.readoutLeaves, ∃ u ∈ T, o ∈ u.readoutLeaves) :
    t.ReadoutsNodeShape ws := by
  intro o ho
  obtain ⟨u, hu, hou⟩ := h o ho
  exact hT u hu o hou

theorem RTree.readoutsNodeShape_congr {ws : WordProgram} {t u : RTree} (h : t.readoutLeaves = u.readoutLeaves)
    (hu : u.ReadoutsNodeShape ws) : t.ReadoutsNodeShape ws := by
  intro o ho; rw [h] at ho; exact hu o ho

/-- **A grown program keeps the node shape of the readout leaves of a record.** -/
theorem Record.readoutsNodeShape_append {r r' : Record} (h : r.ReadoutsNodeShape) (ht : r'.trees = r.trees)
    (hp : ∃ more, r'.program = r.program ++ more) : r'.ReadoutsNodeShape := by
  obtain ⟨more, hm⟩ := hp
  intro t htr
  rw [ht] at htr
  rw [hm]
  exact RTree.readoutsNodeShape_append more (h t htr)

/-- **The trees of a record whose readout leaves are readout leaves of the trees of a record with the node shape,
over a grown program, have the node shape.** -/
theorem Record.readoutsNodeShape_of_leaves {r r' : Record} (h : r.ReadoutsNodeShape)
    (hp : ∃ more, r'.program = r.program ++ more)
    (hl : ∀ t ∈ r'.trees, ∀ o ∈ t.readoutLeaves, ∃ u ∈ r.trees, o ∈ u.readoutLeaves) : r'.ReadoutsNodeShape := by
  obtain ⟨more, hm⟩ := hp
  intro t ht
  rw [hm]
  exact RTree.readoutsNodeShape_of_sub (fun u hu => RTree.readoutsNodeShape_append more (h u hu)) (hl t ht)

/-! ## The normal form -/

/-- **The normal forms of a list of trees keep the node shape of their readout leaves**, over the program after all
of them. -/
theorem normList_readoutsNodeShape : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (∀ t ∈ ts, t.NodesBelow s.1.length) → (∀ t ∈ ts, t.ReadoutsSplit s.1) → (∀ t ∈ ts, t.ReadoutsNodeShape s.1) →
    ∀ t ∈ (normList ts s).1, t.ReadoutsNodeShape (normList ts s).2.1.1
  | [], _, _, _, _ => by intro t ht; simp [normList] at ht
  | t :: ts, s, hb, hS, h => by
    obtain ⟨m₁, h₁⟩ := RTree.norm_grow t s
    obtain ⟨m₂, h₂⟩ := normList_grow_rs ts (t.norm s).2.1
    intro u hu
    simp only [normList, List.mem_cons] at hu ⊢
    rcases hu with rfl | hu
    · rw [h₂]
      exact RTree.readoutsNodeShape_append m₂
        (RTree.readoutsNodeShape_norm t s (hb t List.mem_cons_self) (hS t List.mem_cons_self)
          (h t List.mem_cons_self))
    · refine normList_readoutsNodeShape ts _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) u hu
      · rw [h₁]; exact RTree.nodesBelow_le (by simp) v (hb v (List.mem_cons_of_mem _ hv))
      · rw [h₁]; exact RTree.readoutsSplit_append m₁ (hS v (List.mem_cons_of_mem _ hv))
      · rw [h₁]; exact RTree.readoutsNodeShape_append m₁ (h v (List.mem_cons_of_mem _ hv))

/-- **The normal form of the trees of a record keeps the node shape of their readout leaves.** -/
theorem Record.readoutsNodeShape_normRec {r : Record} (hb : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hS : r.ReadoutsSplit) (h : r.ReadoutsNodeShape) : (normRec r).ReadoutsNodeShape := by
  intro t ht
  rw [(normRec_fill r (normList_forall₂_true r.trees (r.program, r.normKey))).2.2] at ht
  exact normList_readoutsNodeShape r.trees (r.program, r.normKey) hb hS h t ht

end SymPlGH.Paper.Section14Record
