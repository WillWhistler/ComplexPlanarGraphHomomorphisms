module

public import SymPlGH.Paper.Section14RecordPlusRunsLegLengths

/-!
# Every node with items has an expansion (Lemma 14.23)

A node of a well-typed covered record whose items are given has an expansion with markers (`Record.plusFrom_some`):
the typed expansion with plain legs exists (`PlusCatalogue.typed_fold`), and the expansions with the two kinds of legs
exist together (`plusFrom_legRel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A node with items has an expansion with markers.** -/
theorem Record.plusFrom_some (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {c : ℕ} {la : List Item × List Item}
    (h : r.exprLegs K c = some la) :
    ∃ X, (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none = some X := by
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program)
      (Cat.idLeg r.program i j o a) [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨y, hy, -⟩ := PlusCatalogue.typed_fold r K (Cat.idLeg r.program) hleg hl hold hwt r.exprs [] [] 0
    rfl rfl rfl hcov (fun j la h => by simp at h) c la h
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.idLeg r.program) K (r.exprLegs K) r.exprs 0 List.Forall₂.nil) c
  rw [hy] at hrel
  generalize (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none = X at hrel ⊢
  cases hrel with
  | some _ => exact ⟨_, rfl⟩

end SymPlGH.Paper.Section14Record
