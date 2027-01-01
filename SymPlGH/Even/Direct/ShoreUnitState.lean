module

public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.Native.NativeMatrixHostProduct

/-!
# The unit state of a strand

Theorem 14.1 (COPY of a physical strand and its unit `η = Σ_x e_x`), Lemma 14.20
(the constant decoder). The unmarked point of the shore `s` is a placed state on one port of the shore whose table
is `1` at every colour of the shore and `0` off it (`shoreUnitGadget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- **The unit state of the strand of the shore `s`** (Theorem 14.1): a placed state on one port of the shore, with
table `1` exactly at the colours of the shore. -/
theorem shoreUnitGadget (s : Bool) :
    ∃ (G : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0) (c0 : P.field.K),
      c0 ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c0 else 0 := by
  have charge : shoreComponent R s 0 = -(EffectiveProduct.markGrade R s [] : ZMod (R.shoreOrder s)) := by
    cases s <;> simp [shoreComponent, EffectiveProduct.markGrade] <;> rfl
  let P₀ := markedPointState R s [] 0 charge
  let point : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0 :=
    P₀.castWordsAndCurrents rfl rfl (Subsingleton.elim _ _) rfl
  refine ⟨point, 1, one_ne_zero, fun y x => ?_⟩
  have hx : x = Fin.elim0 := Subsingleton.elim _ _
  subst hx
  rw [show point.table = P₀.table from table_castWordsAndCurrents _ _ _ _ _, markedPointState_table]
  by_cases typed : shoreSide (y 0) = s
  · rw [dite_eq_left typed]
    simp only [typed, ite_true]
    rfl
  · rw [dite_eq_right typed]
    simp [typed]

end SymPlGH.Record.Direct
