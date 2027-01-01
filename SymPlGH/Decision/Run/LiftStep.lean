module

public import SymPlGH.Decision.Run.LiftOrd
public import SymPlGH.Structure.Lift.Relabel
public import SymPlGH.Decision.Run.SupportBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code of the lift denotes the lift

Lemmas 20.5 and 45.3: at a specialized zero-free
edge passing the class tests with a power `k` meeting `LiftPower`, the code
`Lift.liftCode d k` denotes an edge that is lifted and has transfers both
ways with the edge (`sorted_step`, `ordinary_step`). The edge is the
lift (`sortedLift_atPower`, `OrdinaryLift.Input.lift`) with its
copies renumbered in the increasing order of the code; renumbering keeps the
lifted property (`liftedTable_relabel`) and both complexity properties
(`complexity_relabel`).
-/

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Structure SymPlGH.Assembly SymPlGH.GHStatement
  PlanarCounting.Statement

namespace Lift

/-! ### Renumbering transfers -/

/-- Renumbering the two shores of a sorted edge. -/
theorem sorted_relabel_transfers {l r l' r' : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (π : Fin l' ≃ Fin l) (π' : Fin r' ≃ Fin r) :
    Transfers (.sorted F B) (.sorted F fun i j => B (π i) (π' j)) := by
  let e : Fin (l' + r') ≃ Fin (l + r) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr π π').trans finSumFinEquiv)
  have he1 : ∀ a, e (Fin.castAdd r' a) = Fin.castAdd r (π a) := fun a => by simp [e]
  have he2 : ∀ b, e (Fin.natAdd l' b) = Fin.natAdd l (π' b) := fun b => by simp [e]
  have h := complexity_relabel (EdgeProblem.sorted F fun i j => B (π i) (π' j)).member.2
    (EdgeProblem.sorted F B).member.2.interaction e (fun i j => by
      change SymPlGH.TwoSorted.symmetricBlock (fun i j => B (π i) (π' j)) i j =
        SymPlGH.TwoSorted.symmetricBlock B (e i) (e j)
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
        refine Fin.addCases (fun a' => ?_) (fun b' => ?_) j <;>
        simp [he1, he2])
  exact ⟨fun fp => h.2.1 fp, fun hard => h.1.1 hard⟩

/-- Renumbering an ordinary edge. -/
theorem ordinary_relabel_transfers {q q' : ℕ} (P : Presentation q) (π : Fin q' ≃ Fin q) :
    Transfers (.ordinary P) (.ordinary ({ field := P.field, interaction :=
      ⟨fun i j => P.interaction.table (π i) (π j), fun _ _ => P.interaction.symmetric _ _⟩ } :
        Presentation q')) := by
  have h := complexity_relabel ({ field := P.field, interaction :=
      ⟨fun i j => P.interaction.table (π i) (π j), fun _ _ => P.interaction.symmetric _ _⟩ } :
        Presentation q') P.interaction π (fun _ _ => rfl)
  exact ⟨fun fp => h.2.1 fp, fun hard => h.1.1 hard⟩

/-! ### Transposed codes -/

set_option linter.unusedSimpArgs false in
/-- The transposed code has the transposed entries. -/
theorem transC_entry (c : SheetCode) {x y : ℕ} (hx : x < c.rows) (hy : y < c.cols) :
    (transC c).entry y x = c.entry x y := by
  simp [SheetCode.entry, transC, List.getD_eq_getElem?_getD, hx, hy, SheetCode.rows,
    SheetCode.cols] at *
  simp [hx, hy]

/-- The transposed modulus table at `(y, x)` is the modulus at `(x, y)`. -/
theorem modAt_transM (m : List (List (ℕ × ℕ))) {rows cols x y : ℕ} (hx : x < rows) (hy : y < cols) :
    modAt (transM m rows cols) y x = modAt m x y := by
  simp [modAt, transM, List.getD_eq_getElem?_getD, hx, hy]

/-- The transposed code describes the transposed table. -/
theorem table_transC {c : SheetCode} {L : List ℝ} {A : Fin c.rows → Fin c.cols → ℂ}
    (hT : M1.Table c L A) : M1.Table (transC c) L (transposeTable A) := fun y x => by
  rw [show (transC c).entry y x = c.entry x y from transC_entry c x.isLt y.isLt]
  exact hT x y

/-- The transposed code has the transposed moduli. -/
theorem moduli_transC {c : SheetCode} {m : List (List (ℕ × ℕ))} {A : Fin c.rows → Fin c.cols → ℂ}
    (hM : M1.Moduli c m A) : M1.Moduli (transC c) (transM m c.rows c.cols) (transposeTable A) :=
  fun y x => by
    rw [show modAt (transM m c.rows c.cols) y x = modAt m x y from modAt_transM m x.isLt y.isLt]
    exact hM x y

/-! ### The reference rows -/

/-- The reference row of a code satisfies the reference row property. -/
theorem refRow_prop {c : SheetCode} {m : List (List (ℕ × ℕ))} {L : List ℝ}
    {A : Fin c.rows → Fin c.cols → ℂ} (hL : List.Forall₂ Describes c.vars L)
    (hT : M1.Table c L A) (hM : M1.Moduli c m A) (hz : ∀ x y, A x y ≠ 0) (hc : 0 < c.cols)
    (hr : 0 < c.rows) (x : Fin c.rows)
    (hex : ∃ x' : Fin c.rows, RowsProportional A x' ⟨0, hr⟩ ∧ rowLevel A x' = rowLevel A x) :
    ∃ h : refRow c m x < c.rows, RowsProportional A ⟨refRow c m x, h⟩ ⟨0, hr⟩ ∧
      rowLevel A ⟨refRow c m x, h⟩ = rowLevel A x := by
  obtain ⟨x', hp, hl⟩ := hex
  have key : ∀ z : Fin c.rows, (M1.propB c z 0 && M1.isE c (M1.levN c m z) (M1.levN c m x)) = true ↔
      RowsProportional A z ⟨0, hr⟩ ∧ rowLevel A z = rowLevel A x := by
    intro z
    rw [Bool.and_eq_true, M1.levEq_iff hL hM]
    exact and_congr_left' (M1.propB_iff hL hT hz hc z ⟨0, hr⟩)
  obtain ⟨hlt, hspec⟩ := refRow_spec c m x ⟨x', x'.isLt, (key x').2 ⟨hp, hl⟩⟩
  exact ⟨hlt, (key ⟨refRow c m x, hlt⟩).1 hspec⟩

end Lift

end SymPlGH.Decision.Run
