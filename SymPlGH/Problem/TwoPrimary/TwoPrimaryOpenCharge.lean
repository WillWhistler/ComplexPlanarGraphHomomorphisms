module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryOpenTensor

/-!
# Transporting the charge of a two-primary boundary

The source charge is the original degree multiplied by the positive
CRT exponent. Its residue depends only on the projected charge. The
same projected charge also fixes the boundary diagonal.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

noncomputable section

theorem order_eq_if {l r : ℕ} {Q : Presentation l r} (S : ResiduePalette Q) (side : Bool) :
    S.shoreOrder side = if side then S.rightOrder else S.leftOrder := by cases side <;> rfl

/-- Abstract the selected vertex and its typing proof to read the
numeric value of the dependent charge. -/
private def degreeChargeAt {l r : ℕ} {Q : Presentation l r} (S : ResiduePalette Q)
    (g : GraphCode) (tag : Bool) (v : ShoreVertices g) (typed : shoreSide v = tag) :
    Fin (if tag then S.rightOrder else S.leftOrder) := by
  cases read : v with
  | inl x =>
    have left : tag = false := by simpa [read,shoreSide] using typed.symm
    rw [left]
    exact ⟨g.leftDegree x % S.leftOrder, Nat.mod_lt _ S.leftPositive⟩
  | inr y =>
    have right : tag = true := by simpa [read,shoreSide] using typed.symm
    rw [right]
    exact ⟨g.rightDegree y % S.rightOrder, Nat.mod_lt _ S.rightPositive⟩

private theorem degreeChargeAt_val {l r : ℕ} {Q : Presentation l r} (S : ResiduePalette Q)
    (g : GraphCode) (tag : Bool) (v : ShoreVertices g) (typed : shoreSide v = tag) :
    (degreeChargeAt S g tag v typed).val = boundaryVertexDegree g v % S.shoreOrder tag := by
  cases v <;> cases tag <;> first | rfl | cases typed

private theorem charge_val {l r t : ℕ} {Q : Presentation l r} {S : ResiduePalette Q}
    {word : Fin t → Bool} (G : ResidueBoundaryGadget S word) (i : Fin t) :
    (G.charge i).val = boundaryVertexDegree G.input.graph.val (G.ports i) % S.shoreOrder (word i) :=
  degreeChargeAt_val S G.input.graph.val (word i) (G.ports i) (G.typed i)

variable {q m n arity : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin arity → Bool} (D : TwoPrimaryMarkLift (m := m) (n := n) P R)
  (G : ResidueBoundaryGadget D.inducedGrading word)

/-- Reduce the thickened degree at the full original shore modulus. -/
def liftCharge (charge : ResidueBoundaryGadget.ChargeWord D.inducedGrading word) :
    ResidueBoundaryGadget.ChargeWord R word :=
  fun i => ⟨(D.period.power * (charge i).val) % R.shoreOrder (word i),by
    rw [← order_eq_if R]
    exact Nat.mod_lt _ (R.shoreOrder_pos (word i))⟩

/-- For unmarked terminals, the charge of the open assembly is the lifted charge of the gadget. -/
theorem assemble_charge (bare : G.UnmarkedTerminals) :
    (assemble D G).charge = liftCharge D G.charge := by
  funext i
  apply Fin.ext
  rw [charge_val,assemble_portDegree D G bare]
  change (D.period.power * boundaryVertexDegree G.input.graph.val (G.ports i)) % R.shoreOrder (word i) =
    (D.period.power * (G.charge i).val) % R.shoreOrder (word i)
  rw [charge_val]
  have order (side : Bool) : D.inducedGrading.shoreOrder side = D.projectedOrder side := by cases side <;> rfl
  rw [order]
  exact D.terminalDegree_congr (word i) (Nat.mod_modEq _ _).symm

/-- The diagonal factor of a charge word: the product of the residual gauges raised to the charges. -/
def chargeDiagonal (charge : ResidueBoundaryGadget.ChargeWord D.inducedGrading word)
    (colour : Fin arity → Fin q ⊕ Fin q) : P.field.K :=
  ∏ i, Sum.elim (fun x => residualGauge D false x ^ (charge i).val)
    (fun y => residualGauge D true y ^ (charge i).val) (colour i)

/-- The diagonal is the charge diagonal. -/
theorem diagonal_eq_charge (colour : Fin arity → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (colour i) = word i) :
    diagonal D G colour = chargeDiagonal D G.charge colour := by
  unfold diagonal chargeDiagonal
  apply Finset.prod_congr rfl
  intro i _
  have grade := charge_val G i
  have order (side : Bool) : D.inducedGrading.shoreOrder side = D.projectedOrder side := by cases side <;> rfl
  rw [order] at grade
  have same := typed i
  cases read : colour i with
  | inl x =>
    have left : word i = false := by simpa only [read,shoreSide,Sum.elim_inl] using same.symm
    have gradeAt := grade.trans
      (congrArg (fun s => boundaryVertexDegree G.input.graph.val (G.ports i) % D.projectedOrder s) left)
    change residualGauge D false x ^ boundaryVertexDegree G.input.graph.val (G.ports i) =
      residualGauge D false x ^ (G.charge i).val
    rw [gradeAt]
    exact D.gaugeRatio_pow_congr false x (Nat.mod_modEq _ _).symm
  | inr y =>
    have right : word i = true := by simpa only [read,shoreSide,Sum.elim_inr] using same.symm
    have gradeAt := grade.trans
      (congrArg (fun s => boundaryVertexDegree G.input.graph.val (G.ports i) % D.projectedOrder s) right)
    change residualGauge D true y ^ boundaryVertexDegree G.input.graph.val (G.ports i) =
      residualGauge D true y ^ (G.charge i).val
    rw [gradeAt]
    exact D.gaugeRatio_pow_congr true y (Nat.mod_modEq _ _).symm

/-- The exact tensor comparison at the fixed projected charge. -/
theorem assemble_tensor_atCharge (bare : G.UnmarkedTerminals)
    (colour : Fin arity → Fin q ⊕ Fin q) (typed : ∀ i, shoreSide (colour i) = word i) :
    (assemble D G).tensor colour =
      Mul.mul (α := P.field.K) ((scale D G : P.field.K) * chargeDiagonal D G.charge colour)
        (G.tensor (quotientColour D ∘ colour)) := by
  rw [assemble_tensor D G bare,diagonal_eq_charge D G colour typed]

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift.Open
