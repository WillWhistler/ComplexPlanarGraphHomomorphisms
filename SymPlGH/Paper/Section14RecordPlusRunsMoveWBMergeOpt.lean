module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCut

/-!
# The runs, targets and markers through an optional rotation or closing

A step of the merge that has no items writes no node: the expansion is then the content itself
(`PlusCatalogue.rotO`, `PlusCatalogue.closeO` at `none`). The letters go back by the identity in that case, by
`PlusCatalogue.rotBack` or `PlusCatalogue.closeBack` otherwise (`PlusCatalogue.rotOBack`, `PlusCatalogue.closeOBack`);
a closing adds its closed pairs (`closeOCut`). `RunRep`, `MarkRep` and the targets pass through both
(`RunRep.rotO`, `RunRep.closeO`, `MarkRep.rotO`, `MarkRep.closeO`, `tgtL_rotO_back`, `tgtL_closeO_back`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

namespace PlusCatalogue

/-- The letter that a letter of an optional rotation goes back to. -/
def rotOBack : Option (List (ℕ × Bool) × List (ℕ × Bool)) → CExpr P.R.signature → ℕ × ℕ → ℕ × ℕ
  | none, _ => id
  | some YC, x => Cat.rotBack ws x YC.1 YC.2

/-- The letter that a letter of an optional closing goes back to. -/
def closeOBack : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → CExpr P.R.signature → ℕ × ℕ → ℕ × ℕ
  | none, _ => id
  | some t, x => Cat.closeBack ws x t.1 t.2.1 t.2.2

/-- The number of letters an optional rotation moves to the back. -/
def rotOLen : Option (List (ℕ × Bool) × List (ℕ × Bool)) → ℕ
  | none => 0
  | some YC => Cat.pLen ws YC.1

end PlusCatalogue

/-- The closed pairs of an optional closing, carried by `β`. -/
def closeOCut : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → CExpr P.R.signature →
    (ℕ × ℕ → WPos) → List (WPos × WPos)
  | none, _, _ => []
  | some t, x, β => RunRep.closeCut Cat ws x t.1 t.2.1 β

/-- The target of an optional closing, read on a list for the target of the content. -/
def closeOTgt {α : Type} : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) → List α → List α
  | none, l => l
  | some t, l => l.take (Cat.pLen ws t.1) ++ l.drop (Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1)

variable {Cat ws}

section Steps

variable {x : CExpr P.R.signature} {R : WPos → WPos → Prop} {Dom L : WPos → Prop} {β : ℕ × ℕ → WPos}

theorem RunRep.rotO (h : RunRep Cat ws x R Dom L β) (o : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ YC, o = some YC → runSrc (Cat.plusProgram ws) x 0 = [] ∧
      (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws YC.1 + Cat.pLen ws YC.2) :
    RunRep Cat ws (Cat.rotO ws o x) R Dom L (β ∘ Cat.rotOBack ws o x) := by
  cases o with
  | none => exact h
  | some YC =>
    obtain ⟨h1, h2⟩ := ho YC rfl
    exact h.rotE h1 h2

theorem RunRep.closeO (h : RunRep Cat ws x R Dom L β)
    (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ t, o = some t → (tgtL (Cat.plusProgram ws) x 0).length =
      Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 + Cat.pLen ws t.2.2) :
    RunRep Cat ws (Cat.closeO ws o x) (fun a b => R a b ∨ (a, b) ∈ closeOCut Cat ws o x β) Dom L
      (β ∘ Cat.closeOBack ws o x) := by
  cases o with
  | none =>
    refine h.congrRel fun a b => ?_
    simp [closeOCut]
  | some t => exact h.close (ho t rfl)

theorem MarkRep.rotO {OM : WPos → ℕ → Prop} (h : MarkRep x β OM) (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) :
    MarkRep (Cat.rotO ws o x) (β ∘ Cat.rotOBack ws o x) OM := by
  cases o with
  | none => exact h
  | some YC => exact h.rotE YC.1 YC.2

theorem MarkRep.closeO {OM : WPos → ℕ → Prop} (h : MarkRep x β OM)
    (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) :
    MarkRep (Cat.closeO ws o x) (β ∘ Cat.closeOBack ws o x) OM := by
  cases o with
  | none => exact h
  | some t => exact h.close t.1 t.2.1 t.2.2

theorem tgtL_rotO_back (o : Option (List (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ YC, o = some YC → (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws YC.1 + Cat.pLen ws YC.2) :
    (tgtL (Cat.plusProgram ws) (Cat.rotO ws o x) 0).map (β ∘ Cat.rotOBack ws o x) =
      ((tgtL (Cat.plusProgram ws) x 0).map β).rotate (Cat.rotOLen ws o) := by
  cases o with
  | none => simp [PlusCatalogue.rotO, PlusCatalogue.rotOBack, PlusCatalogue.rotOLen]
  | some YC =>
    rw [← List.map_map]
    simp only [PlusCatalogue.rotO, PlusCatalogue.rotOBack, PlusCatalogue.rotOLen]
    rw [tgtL_rotE_back Cat ws x YC.1 YC.2 (ho YC rfl), List.map_rotate]

theorem tgtL_closeO_back (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)))
    (ho : ∀ t, o = some t → (tgtL (Cat.plusProgram ws) x 0).length =
      Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 + Cat.pLen ws t.2.2) :
    (tgtL (Cat.plusProgram ws) (Cat.closeO ws o x) 0).map (β ∘ Cat.closeOBack ws o x) =
      closeOTgt Cat ws o ((tgtL (Cat.plusProgram ws) x 0).map β) := by
  cases o with
  | none => simp [PlusCatalogue.closeO, PlusCatalogue.closeOBack, closeOTgt]
  | some t =>
    rw [← List.map_map]
    simp only [PlusCatalogue.closeO, PlusCatalogue.closeOBack, closeOTgt]
    rw [tgtL_close_back Cat ws x t.1 t.2.1 t.2.2 (ho t rfl), List.map_append, List.map_take, List.map_drop]

end Steps

/-! ## Sources and lengths -/

theorem runSrc_rotO (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature)
    (hx : runSrc (Cat.plusProgram ws) x 0 = []) : runSrc (Cat.plusProgram ws) (Cat.rotO ws o x) 0 = [] := by
  cases o with
  | none => exact hx
  | some YC => exact runSrc_rotE Cat ws x YC.1 YC.2 0

theorem runSrc_closeO (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature) :
    runSrc (Cat.plusProgram ws) (Cat.closeO ws o x) 0 = runSrc (Cat.plusProgram ws) x 0 := by
  cases o <;> rfl

theorem length_tgtL_rotO (o : Option (List (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature)
    (ho : ∀ YC, o = some YC → (tgtL (Cat.plusProgram ws) x 0).length = Cat.pLen ws YC.1 + Cat.pLen ws YC.2) :
    (tgtL (Cat.plusProgram ws) (Cat.rotO ws o x) 0).length = (tgtL (Cat.plusProgram ws) x 0).length := by
  cases o with
  | none => rfl
  | some YC =>
    simp only [PlusCatalogue.rotO]
    rw [length_tgtL_rotE, ho YC rfl]; omega

theorem length_tgtL_closeO (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (x : CExpr P.R.signature)
    (ho : ∀ t, o = some t → (tgtL (Cat.plusProgram ws) x 0).length =
      Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 + Cat.pLen ws t.2.2) :
    (tgtL (Cat.plusProgram ws) (Cat.closeO ws o x) 0).length =
      (closeOTgt Cat ws o (tgtL (Cat.plusProgram ws) x 0)).length := by
  cases o with
  | none => rfl
  | some t =>
    simp only [PlusCatalogue.closeO, closeOTgt]
    rw [length_tgtL_close, List.length_append, List.length_take, List.length_drop, ho t rfl]; omega

end SymPlGH.Paper.Section14Record
