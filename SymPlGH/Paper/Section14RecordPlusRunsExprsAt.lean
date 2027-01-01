module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceSteps
public import SymPlGH.Paper.Section14RecordPlusValueNodes

/-!
# The items and the expansion of a node from the nodes before it

The items of a node of the expressions are its items read with those of the earlier nodes (`exprLegs_at`), and its
expansion with markers is its expansion read with those of the earlier nodes (`EL_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem legsFrom_eq_foldApp (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      legsFrom K ws acc es = foldApp (fun acc e => e.legs K ws fun j => acc.getD j none) acc es
  | _, [] => rfl
  | acc, e :: rest => by
      simp only [legsFrom, foldApp]
      exact legsFrom_eq_foldApp K ws _ rest

/-- **The items of a node from those of the nodes before it.** -/
theorem exprLegs_at (K : RecordKit) (r : Record) {i : ℕ} (hi : i < r.exprs.length) :
    r.exprLegs K i = r.exprs[i].legs K r.program (fun j => if j < i then r.exprLegs K j else none) := by
  unfold Record.exprLegs
  rw [legsFrom_eq_foldApp, foldApp_getD _ _ i hi]
  simp only [getD_take]

/-- **The expansion of a node from those of the nodes before it.** -/
theorem EL_at (K : RecordKit) (L : ℕ → Option (List Item × List Item)) (r : Record) {i : ℕ}
    (hi : i < r.exprs.length) :
    EL Cat K L r i = Cat.nodePlus r.program (Cat.legTag r.program) K L
      (fun j => if j < i then EL Cat K L r j else none) i r.exprs[i] := by
  have e := plusFrom_eq Cat r.program (Cat.legTag r.program) K L [] r.exprs
  simp only [List.length_nil] at e
  have hlen : ((foldApp (fun acc e => Cat.nodePlus r.program (Cat.legTag r.program) K L (fun j => acc.getD j none)
      acc.length e) [] r.exprs).take i).length = i := by
    rw [List.length_take, length_foldApp]; omega
  unfold EL
  rw [e, foldApp_getD _ _ i hi]
  simp only [getD_take, hlen]

end SymPlGH.Paper.Section14Record
