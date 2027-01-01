module

public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.BlackFace.BlackFaceRootWithCopy

/-!
# Native product and counit on an opposite-current matrix host

The row leg keeps the original current. The column leg carries its
negative. A product closes the inner column and row and leaves the
outer row and column in order. The same bent wire gives the counit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {side : Bool} {g : R.PortCurrent}

local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "host[" s "]" => Fin.append one[s] one[s]
local notation "degrees[" c "]" => Fin.append one[c] one[-c]

variable (wire : MarkedRectangularOperator R one[side] one[side] one[g] one[g])

/-- The actual trace on the ordered positive and negative legs. -/
def nativeGradedHostTrace : MarkedRectangularOperator R host[side] Fin.elim0 degrees[g] Fin.elim0 :=
  wire.bendInput.dualTranspose.castWordsAndCurrents
    (by funext i; fin_cases i <;> rfl)
    (funext fun i => i.elim0)
    (by
      funext i
      fin_cases i
      · exact neg_neg g
      · rfl)
    (funext fun i => i.elim0)

/-- The value of the trace reads precisely the original bent wire. -/
theorem table_nativeGradedHostTrace (a b : Fin l ⊕ Fin r) :
    wire.nativeGradedHostTrace.table Fin.elim0 ![a,b] = wire.table one[b] one[a] := by
  rw [nativeGradedHostTrace,table_castWordsAndCurrents]
  have pins : (Fin.append one[b] (one[a] ∘ Fin.rev)) ∘ Fin.rev = ![a,b] := by
    funext i
    fin_cases i <;> rfl
  have empty : (Fin.elim0 : Fin 0 → Fin l ⊕ Fin r) ∘ Fin.rev = Fin.elim0 := funext fun i => i.elim0
  rw [← pins,← empty,wire.bendInput.table_dualTranspose,wire.table_bendInput]

/-- The opposite-current cap between the two inner rails is placed
between the original outer through-wires. -/
def nativeGradedHostProduct : MarkedRectangularOperator R
    (Fin.append host[side] host[side]) host[side] (Fin.append degrees[g] degrees[g]) degrees[g] :=
  (wire.parallel ((wire.turnCheckerboardWire.nativeGradedHostTrace).parallel wire.turnCheckerboardWire)).castWordsAndCurrents
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact neg_neg g
      · rfl)
    (by funext i; fin_cases i <;> rfl)

variable {I : Type} [DecidableEq I] (colour : I ↪ (Fin l ⊕ Fin r))
    (scale : P.field.K)
    (identity : ∀ i j : I, wire.table one[colour i] one[colour j] = if i = j then scale else 0)

include identity in
/-- On the actual ordered input the multiplication tests the
inner equality and retains both exterior coordinates. -/
theorem table_nativeGradedHostProduct (i j x y z w : I) :
    wire.nativeGradedHostProduct.table (physicalChannelNumbering colour (i,j))
      (physicalMatrixProductPins colour ((x,y),(z,w))) =
        if i = x ∧ y = z ∧ j = w then scale^3 else 0 := by
  rw [nativeGradedHostProduct,table_castWordsAndCurrents]
  have input : physicalMatrixProductPins colour ((x,y),(z,w)) =
      Fin.append one[colour x] (Fin.append ![colour y,colour z] one[colour w]) := by
    funext a
    fin_cases a <;> rfl
  have output : physicalChannelNumbering colour (i,j) =
      Fin.append one[colour i] (Fin.append Fin.elim0 one[colour j]) := by
    funext a
    fin_cases a <;> rfl
  rw [input,output,table_parallel,table_parallel,table_nativeGradedHostTrace,
    table_turnCheckerboardWire,table_turnCheckerboardWire,identity,identity,identity]
  by_cases left : i = x <;> by_cases middle : y = z <;> by_cases right : j = w <;>
    simp [left,middle,right,Ne.symm,pow_succ,mul_assoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
