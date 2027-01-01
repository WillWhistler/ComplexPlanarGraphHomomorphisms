module

public import SymPlGH.Problem.Actual.ActualCrossTorus

/-!
# Twin classes of saturated cross tables

Changing the colours of the two terminals within their
respective twin classes multiplies every literal open value
by one torsion phase. The same change is therefore invisible
to every table satisfying the saturated cross relations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement PlanarHom PlanarHom.TypedGadgetAppend
open SymPlGH
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ}
variable (D : TwinPhaseCompletionData F l r c d)

local notation "Dom" => crossDomains l r

/-- Changing the colours of the two ends within their twin classes changes an actual binary value
    by a root of unity factor. -/
theorem actualBinaryValue_twinResponse {s t : Fin 2} (A : ActualBipartiteBinary s t)
    (x x' : Dom s) (y y' : Dom t)
    (sameX : D.NativeTwins s x x') (sameY : D.NativeTwins t y y') :
    ∃ scale : F.K, IsOfFinOrder scale ∧
      D.actualBinaryValue A x.val y.val = scale * D.actualBinaryValue A x'.val y'.val := by
  obtain ⟨α, finiteA, rowX, colX⟩ := D.nativeTable_twinResponse s x x' sameX
  obtain ⟨β, finiteB, rowY, colY⟩ := D.nativeTable_twinResponse t y y' sameY
  let gauge : Bool ⊕ Fin A.privateVertices → F.K
    | .inl false => α
    | .inl true => β
    | .inr _ => 1
  let scale := ∏ e, gauge (A.graph.src e) * gauge (A.graph.dst e)
  have finiteOne : IsOfFinOrder (1 : F.K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow _⟩
  have finiteGauge (v : Bool ⊕ Fin A.privateVertices) : IsOfFinOrder (gauge v) := by
    rcases v with (b | v)
    · cases b
      · exact finiteA
      · exact finiteB
    · exact finiteOne
  have finiteScale : IsOfFinOrder scale := by
    unfold scale
    induction (Finset.univ : Finset (Fin A.edges)) using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using finiteOne
    | @insert e S outside ih =>
      rw [Finset.prod_insert outside]
      exact ((finiteGauge _).mul (finiteGauge _)).mul ih
  refine ⟨scale, finiteScale, ?_⟩
  let oldColour (η : Fin A.privateVertices → Fin (l+r)) := TwoTerminal.extend x.val y.val η
  let newColour (η : Fin A.privateVertices → Fin (l+r)) := TwoTerminal.extend x'.val y'.val η
  have row (η) (v : Bool ⊕ Fin A.privateVertices) (z : Fin (l+r)) :
      D.nativeTable (oldColour η v) z = gauge v * D.nativeTable (newColour η v) z := by
    rcases v with (b | v)
    · cases b
      · exact rowX z
      · exact rowY z
    · simp only [oldColour, newColour, TwoTerminal.extend, Sum.elim_inr, gauge, one_mul]
  have column (η) (v : Bool ⊕ Fin A.privateVertices) (z : Fin (l+r)) :
      D.nativeTable z (oldColour η v) = gauge v * D.nativeTable z (newColour η v) := by
    rcases v with (b | v)
    · cases b
      · exact colX z
      · exact colY z
    · simp only [oldColour, newColour, TwoTerminal.extend, Sum.elim_inr, gauge, one_mul]
  have edges (η : Fin A.privateVertices → Fin (l+r)) :
      (∏ e, D.nativeTable (oldColour η (A.graph.src e)) (oldColour η (A.graph.dst e))) =
        scale * ∏ e, D.nativeTable (newColour η (A.graph.src e)) (newColour η (A.graph.dst e)) := by
    unfold scale
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    first | rw [row, column, mul_assoc] | (rw [row]; dsimp only; rw [column, mul_assoc])
  unfold actualBinaryValue nativeBinaryValue coloredDomainInteraction
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [edges η]
  ring

/-- All saturated cross values descend to the physical twin quotient. -/
theorem RespectsActualCrossRelations.twin_constant {s t : Fin 2}
    {target : Dom s × Dom t → Qbarˣ} (relations : D.RespectsActualCrossRelations target)
    {x x' : Dom s} {y y' : Dom t} (sameX : D.NativeTwins s x x') (sameY : D.NativeTwins t y y') :
    target (x,y) = target (x',y') := by
  let left := (x,y)
  let right := (x',y')
  let e : Dom s × Dom t → ℤ := Pi.single left 1 - Pi.single right 1
  have read (A : Dom s × Dom t → Qbarˣ) : torusCharacter e A = A left / A right := by
    change torusCharacter (Pi.single left 1 - Pi.single right 1) A = _
    rw [torusCharacter_sub, torusCharacter_single, torusCharacter_single]
  have identity : torusCharacter e target = 1 := by
    apply relations e
    intro A
    obtain ⟨scale, finite, exactValue⟩ :=
      D.actualBinaryValue_twinResponse A.val x x' y y' sameX sameY
    rw [read]
    apply Units.isOfFinOrder_val.mp
    change IsOfFinOrder ((D.actualCrossUnitTable A left / D.actualCrossUnitTable A right : Qbarˣ) : Qbar)
    rw [Units.val_div_eq_div_val]
    change IsOfFinOrder (F.intoQbar (D.actualBinaryValue A.val x.val y.val) /
      F.intoQbar (D.actualBinaryValue A.val x'.val y'.val))
    rw [exactValue, map_mul, mul_div_cancel_right₀ _
      ((map_ne_zero F.intoQbar).mpr (A.property x' y'))]
    exact F.intoQbar.toMonoidHom.isOfFinOrder finite
  rw [read, div_eq_one] at identity
  exact identity

end SymPlGH.TwoSorted.TwinPhaseCompletionData
