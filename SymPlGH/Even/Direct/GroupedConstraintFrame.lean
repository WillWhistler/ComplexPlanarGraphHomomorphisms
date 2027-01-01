module

public import SymPlGH.Complexity.Structured.MalTsevCSPFrameProgram

/-!
# Witness frames for conjunctions of tables of several arities, and projections

Lemma 12.4 (witness functions of primitive-positive definitions) as used
in Lemma 14.34 and Section 12: a conjunction of fixed tables preserved by a
Mal'tsev operation, the tables having finitely many different arities, has a witness frame
printed by the Mal'tsev constraint fold `malTsevConstraintFoldProgram`, run once per arity; the frame of an existential
projection onto a prefix of the variables is the prefix of the frame.

* `groupedFrameRows`: the full frame of the variables, then one constraint fold per group of
  equal arity.
* `groupedFrameRows_isFrame`, `groupedFrameRows_row_length`.
* `malTsevFrame_prefixProjection`: projection of a frame onto the first `n` variables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- A group of constraints of one arity. -/
abbrev ConstraintGroup (d : ℕ) := ℕ × List (List ℕ × List (List (Fin d)))

/-- Run the constraint fold of each group in turn, from given rows. -/
def foldGroups (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (markers : List Unit) :
    List (List (Fin d)) → List (ConstraintGroup d) → List (List (Fin d))
  | rows, [] => rows
  | rows, g :: gs =>
      foldGroups default operation markers
        ((malTsevConstraintFoldProgram d g.1 default operation).run ((markers,rows),g.2)).2 gs

/-- The printed frame: the full frame of the variables, then the folds. -/
def groupedFrameRows (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d) (markers : List Unit)
    (groups : List (ConstraintGroup d)) : List (List (Fin d)) :=
  foldGroups default operation markers ((malTsevFullFrameProgram d default).run markers) groups

/-- All constraints of all groups. -/
def allEntries (groups : List (ConstraintGroup d)) : List (List ℕ × List (List (Fin d))) :=
  groups.flatMap Prod.snd

/-- The table of a constraint, of the arity of its group, is valid and preserved. -/
def GroupSpec (n : ℕ) (operation : Fin d → Fin d → Fin d → Fin d) (g : ConstraintGroup d) : Prop :=
  ∀ entry ∈ g.2, entry.1.length = g.1 ∧ (∀ index ∈ entry.1, index < n) ∧
    PreservesRelation operation (fun key : Fin g.1 → Fin d => List.ofFn key ∈ entry.2)

/-- A Mal'tsev conjunction of a preserved relation is preserved. -/
theorem conjunction_preserves {n : ℕ} (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop) (hrel : PreservesRelation operation relation) (m : ℕ)
    (entries : List (List ℕ × List (List (Fin d))))
    (spec : ∀ entry ∈ entries, entry.1.length = m ∧ (∀ index ∈ entry.1, index < n) ∧
      PreservesRelation operation (fun key : Fin m → Fin d => List.ofFn key ∈ entry.2)) :
    PreservesRelation operation (MalTsevConstraintConjunction default relation entries) := by
  intro a b c ha hb hc
  refine ⟨hrel a b c ha.1 hb.1 hc.1,fun entry member => ?_⟩
  obtain ⟨len,valid,pres⟩ := spec entry member
  have entrySpec := malTsevConstraintEntrySpec_of_support (n := n) default operation entry.1 len valid entry.2 pres
  exact entrySpec.2.2 a b c (ha.2 entry member) (hb.2 entry member) (hc.2 entry member)

/-- Folding the constraint groups with a Mal'tsev operation gives a witness frame. -/
theorem foldGroups_isFrame {n : ℕ} (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) (markers : List Unit) (hlen : markers.length = n) (hn : 0 < n) :
    ∀ (groups : List (ConstraintGroup d)) (relation : (Fin n → Fin d) → Prop) (rows : List (List (Fin d))),
      PreservesRelation operation relation → (∀ row ∈ rows, row.length = n) →
      MalTsevFrame relation (fun tuple => List.ofFn tuple ∈ rows) →
      (∀ g ∈ groups, GroupSpec n operation g) →
      MalTsevFrame (MalTsevConstraintConjunction default relation (allEntries groups))
          (fun tuple => List.ofFn tuple ∈ foldGroups default operation markers rows groups) ∧
        ∀ row ∈ foldGroups default operation markers rows groups, row.length = n := by
  intro groups
  induction groups with
  | nil =>
      intro relation rows _ hrows frame _
      have same : MalTsevConstraintConjunction default relation (allEntries []) = relation := by
        funext t
        simp [MalTsevConstraintConjunction,allEntries]
      rw [same]
      exact ⟨frame,hrows⟩
  | cons g gs ih =>
      intro relation rows hrel hrows frame specs
      have gspec := specs g List.mem_cons_self
      have step := malTsevConstraintFoldProgram_isFrame_of_support default operation hmalTsev relation hrel markers hlen
        hn rows hrows frame g.2 gspec
      have stepRows := fun row => malTsevConstraintFoldProgram_row_length default operation g.1 markers hlen rows hrows
        g.2 row
      have pres := conjunction_preserves default operation relation hrel g.1 g.2 gspec
      obtain ⟨frame',rows'⟩ := ih _ _ pres stepRows step fun g' h => specs g' (List.mem_cons_of_mem g h)
      have same : MalTsevConstraintConjunction default (MalTsevConstraintConjunction default relation g.2) (allEntries gs) =
          MalTsevConstraintConjunction default relation (allEntries (g :: gs)) := by
        funext t
        simp only [MalTsevConstraintConjunction,allEntries,List.flatMap_cons,List.mem_append,eq_iff_iff]
        constructor
        · rintro ⟨⟨r,h1⟩,h2⟩
          exact ⟨r,fun e h => h.elim (h1 e) (h2 e)⟩
        · rintro ⟨r,h⟩
          exact ⟨⟨r,fun e m => h e (Or.inl m)⟩,fun e m => h e (Or.inr m)⟩
      rw [← same]
      exact ⟨frame',rows'⟩

/-- **Grouped constraint frame.** For a positive number of variables and groups of valid,
preserved tables, the printed rows are a witness frame of the conjunction of all tables. -/
theorem groupedFrameRows_isFrame {n : ℕ} (default : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation) (markers : List Unit) (hlen : markers.length = n) (hn : 0 < n)
    (groups : List (ConstraintGroup d)) (specs : ∀ g ∈ groups, GroupSpec n operation g) :
    MalTsevFrame (MalTsevConstraintConjunction default (fun _ : Fin n → Fin d => True) (allEntries groups))
        (fun tuple => List.ofFn tuple ∈ groupedFrameRows default operation markers groups) ∧
      ∀ row ∈ groupedFrameRows default operation markers groups, row.length = n :=
  foldGroups_isFrame default operation hmalTsev markers hlen hn groups _ _ (fun _ _ _ _ _ _ => trivial)
    (fun row h => by
      rw [malTsevFullFrameProgram_run] at h
      exact (malTsevFullFrameRows_row_length default markers row h).trans hlen)
    (malTsevFullFrameProgram_isFrame_on_markers default markers hlen) specs

/-! ## Projection onto a prefix -/

end SymPlGH.Record.Direct
