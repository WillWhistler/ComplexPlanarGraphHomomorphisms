module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesContent
public import SymPlGH.Paper.Section14RecordMoveWLPItems

/-!
# The unshaded bigon on records: facts of the state read on the record (Theorem 14.10, `The content`)

The fringe on the edge of a dart has the legs of the items of the stretch of the record on it (`fringeLegs_stretch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **Matching hanging trees have the legs of the items of the record trees.** -/
theorem fringe_legs_of_match {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {fr : List (Bool × CTree)} {gs : List (Bool × RTree)},
      List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
        CTree.Matches Kt f.1 f.2 (g.2.toCTree ws nm)) fr gs → (∀ g ∈ gs, g.2.ReadoutsFit ws) →
      fr.flatMap (fun f => f.2.legs) = readingLegs ws nm (gs.flatMap fun g => g.2.ritems)
  | [], [], .nil, _ => by simp [readingLegs]
  | f :: fr, g :: gs, .cons h hrest, hfit => by
    simp only [List.flatMap_cons]
    rw [fringe_legs_of_match hrest fun x hx => hfit x (List.mem_cons_of_mem _ hx)]
    have hl : f.2.legs = (g.2.toCTree ws nm).legs := h.2.1.legs
    rw [hl, ← RTree.readingLegs_ritems ws nm g.2 (hfit g List.mem_cons_self)]
    simp [readingLegs]

/-- **The fringe on the edge of a dart reads the legs of the items of the stretch** of the record on it. -/
theorem fringeLegs_stretch {Kt : OpenKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hF : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes d) ((r.stretches.lookup (e d).val).getD []))
    (hfit : ∀ t ∈ r.rtrees, t.ReadoutsFit r.program) (d : Dt) :
    st.deco.fringeLegs d = readingLegs r.program nm (r.stretchItems (e d).val) := by
  show (st.fringes d).flatMap _ = _
  refine fringe_legs_of_match (hF d) fun g hg => hfit g.2 ?_
  cases hl : r.stretches.lookup (e d).val with
  | none => rw [hl] at hg; simp at hg
  | some l =>
    rw [hl, Option.getD_some] at hg
    obtain ⟨l₁, l₂, eq, -⟩ := List.lookup_eq_some_iff.mp hl
    have hmem : ((e d).val, l) ∈ r.stretches := by rw [eq]; simp
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hmem, List.mem_map_of_mem hg⟩)

end SymPlGH.Paper.Section14Record
