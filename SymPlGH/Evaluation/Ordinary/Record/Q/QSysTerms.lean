module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitTables
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitProgram
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAssembly

/-!
# Printed rows and printed phases on numbered variables

See Lemma 17.27. On the
variables `0, …, w - 1` a local row with coefficients at a list of variables is printed as a row of width `w` by adding
the coefficients at their variables (`scatter`, `rowSum_scatter`). A printed phase is a list of terms
(`QTerm`): a fourth-root coefficient times a variable, or twice the product of two variables, an absent variable
reading zero. The sum of the terms is a quadratic phase (`termsQuad`) with the sum of their polar forms
(`termsPolar`); its values at the unit vectors and its polar form at pairs of unit vectors are counted term by term
(`termsQuad_single`, `termsPolar_single`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Core
open LinearMap (BilinForm)
open scoped BigOperators

variable {w : ℕ}

/-! ## Variables -/

/-- The value of a variable, zero when absent or out of range. -/
def varVal (x : Fin w → ZMod 2) : Option ℕ → ZMod 2
  | none => 0
  | some i => if h : i < w then x ⟨i, h⟩ else 0

/-- Variable values are additive in the assignment. -/
theorem varVal_add (x y : Fin w → ZMod 2) (o : Option ℕ) : varVal (x + y) o = varVal x o + varVal y o := by
  rcases o with _ | i
  · simp [varVal]
  · by_cases h : i < w <;> simp [varVal, h]

/-- Variable values are homogeneous in the assignment. -/
theorem varVal_smul (c : ZMod 2) (x : Fin w → ZMod 2) (o : Option ℕ) : varVal (c • x) o = c * varVal x o := by
  rcases o with _ | i
  · simp [varVal]
  · by_cases h : i < w <;> simp [varVal, h]

/-- The value of a variable at a basis assignment is the indicator of that variable. -/
theorem varVal_single (i : Fin w) (o : Option ℕ) :
    varVal (Pi.single i (1 : ZMod 2)) o = if o = some (i : ℕ) then 1 else 0 := by
  rcases o with _ | j
  · simp [varVal]
  · by_cases h : j < w
    · simp only [varVal, h, ↓reduceDIte, Option.some.injEq]
      by_cases hij : j = i
      · subst hij; simp
      · have hne : (⟨j, h⟩ : Fin w) ≠ i := fun h' => hij (by rw [← h'])
        simp [hne, hij]
    · have : j ≠ (i : ℕ) := fun h' => h (h' ▸ i.isLt)
      simp [varVal, h, this]

/-! ## Printed rows -/

/-- The coefficient of a printed row at a variable: the sum of the coefficients listed at that variable. -/
def scatBit : List ℕ → List Bool → ℕ → Bool
  | i :: is, c :: cs, g => xor (c && decide (i = g)) (scatBit is cs g)
  | _, _, _ => false

/-- **A local row printed on `w` variables**: the coefficients `cs` at the variables `ids`. -/
def scatter (w : ℕ) (ids : List ℕ) (cs : List Bool) : List Bool := List.ofFn fun g : Fin w => scatBit ids cs g

/-- A scattered row has the requested width. -/
theorem length_scatter (ids : List ℕ) (cs : List Bool) : (scatter w ids cs).length = w := by simp [scatter]

/-- The bit vector of `List.ofFn f`. -/
theorem bitVec_ofFn (f : Fin w → Bool) (j : Fin w) : bitVec w (List.ofFn f) j = boolToF2 (f j) := by
  simp [bitVec, List.getD_eq_getElem?_getD]

private theorem boolToF2_xor' (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_and' (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

/-- Summing the indicator of `i` against an assignment gives its value at `i`. -/
theorem sum_indicator_mul (x : Fin w → ZMod 2) (i : ℕ) :
    ∑ j : Fin w, boolToF2 (decide (i = (j : ℕ))) * x j = varVal x (some i) := by
  by_cases h : i < w
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp [varVal, h, boolToF2]
    · intro j _ hj
      have : i ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
      simp [this, boolToF2]
    · simp
  · have : ∀ j : Fin w, i ≠ (j : ℕ) := fun j h' => h (h' ▸ j.isLt)
    simp [this, boolToF2, varVal, h]

/-- **The equation of a printed row** is the dot product of the local coefficients with the variables. -/
theorem rowSum_scatter (x : Fin w → ZMod 2) : ∀ (ids : List ℕ) (cs : List Bool),
    ∑ j, bitVec w (scatter w ids cs) j * x j = listDot cs (ids.map fun i => varVal x (some i))
  | i :: is, c :: cs => by
    have ih := rowSum_scatter x is cs
    simp only [scatter, bitVec_ofFn] at ih ⊢
    simp only [scatBit, boolToF2_xor', boolToF2_and', add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum, sum_indicator_mul, ih, List.map_cons, listDot]
  | [], cs => by simp [scatter, bitVec, scatBit, boolToF2, listDot, List.getD_eq_getElem?_getD]
  | _ :: _, [] => by simp [scatter, bitVec, scatBit, boolToF2, listDot, List.getD_eq_getElem?_getD]

/-- The row form of a scattered row is the dot product with the variable values. -/
theorem rowForm_scatter (ids : List ℕ) (cs : List Bool) (x : Fin w → ZMod 2) :
    rowForm w (scatter w ids cs) x = listDot cs (ids.map fun i => varVal x (some i)) :=
  rowSum_scatter x ids cs

/-- A scattered row holds iff the dot product with the variable values is its target. -/
theorem rowHolds_scatter (ids : List ℕ) (r : List Bool × Bool) (x : Fin w → ZMod 2) :
    RowHolds w (scatter w ids r.1, r.2) x ↔ listDot r.1 (ids.map fun i => varVal x (some i)) = boolToF2 r.2 := by
  rw [RowHolds, rowSum_scatter]

/-! ## Printed phases -/

/-- **A term of a printed phase**: a fourth-root coefficient times a variable (flag `false`), or twice the product of
two variables (flag `true`). -/
abbrev QTerm := Bool × Fin 4 × Option ℕ × Option ℕ

/-- The value of a term. -/
def termVal (x : Fin w → ZMod 2) (t : QTerm) : ZMod 4 :=
  if t.1 then evenLift (varVal x t.2.2.1 * varVal x t.2.2.2)
  else ((t.2.1.val : ℕ) : ZMod 4) * z4OfF2 (varVal x t.2.2.1)

/-- The polar form of a term. -/
def termPolar (x y : Fin w → ZMod 2) (t : QTerm) : ZMod 2 :=
  if t.1 then varVal x t.2.2.1 * varVal y t.2.2.2 + varVal y t.2.2.1 * varVal x t.2.2.2
  else ((t.2.1.val : ℕ) : ZMod 2) * (varVal x t.2.2.1 * varVal y t.2.2.1)

private theorem lin_polar (a : Fin 4) (s t : ZMod 2) :
    ((a.val : ℕ) : ZMod 4) * z4OfF2 (s + t) =
      ((a.val : ℕ) : ZMod 4) * z4OfF2 s + ((a.val : ℕ) : ZMod 4) * z4OfF2 t +
        evenLift (((a.val : ℕ) : ZMod 2) * (s * t)) := by
  revert a s t
  decide

/-- The value of a term at a sum of assignments. -/
theorem termVal_add (x y : Fin w → ZMod 2) (t : QTerm) :
    termVal (x + y) t = termVal x t + termVal y t + evenLift (termPolar x y t) := by
  obtain ⟨b, a, o, o'⟩ := t
  cases b
  · simp only [termVal, termPolar, varVal_add, Bool.false_eq_true, ↓reduceIte]
    exact lin_polar a _ _
  · simp only [termVal, termPolar, varVal_add, ↓reduceIte]
    have h : (varVal x o + varVal y o) * (varVal x o' + varVal y o') =
        varVal x o * varVal x o' + varVal y o * varVal y o' +
          (varVal x o * varVal y o' + varVal y o * varVal x o') := by ring
    rw [h, evenLift_add, evenLift_add]

/-- **The polar form of a printed phase**: the sum of the polar forms of its terms. -/
def termsPolar (ts : List QTerm) : BilinForm (ZMod 2) (Fin w → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y => (ts.map (termPolar x y)).sum)
    (fun x x' y => by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨b, a, o, o'⟩ := t
      cases b <;> simp only [termPolar, varVal_add, Bool.false_eq_true, ↓reduceIte] <;> ring)
    (fun c x y => by
      rw [List.smul_sum]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨b, a, o, o'⟩ := t
      cases b <;> simp only [Function.comp, termPolar, varVal_smul, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
        ring)
    (fun x y y' => by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨b, a, o, o'⟩ := t
      cases b <;> simp only [termPolar, varVal_add, Bool.false_eq_true, ↓reduceIte] <;> ring)
    (fun c x y => by
      rw [List.smul_sum]
      simp only [List.map_map]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      obtain ⟨b, a, o, o'⟩ := t
      cases b <;> simp only [Function.comp, termPolar, varVal_smul, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
        ring)

/-- The polar form of a list of terms is the sum of their polar forms. -/
theorem termsPolar_apply (ts : List QTerm) (x y : Fin w → ZMod 2) :
    termsPolar ts x y = (ts.map (termPolar x y)).sum := rfl

/-- The even lift of a list sum is the sum of the even lifts. -/
theorem evenLift_list_sum (l : List (ZMod 2)) : evenLift l.sum = (l.map evenLift).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [evenLift_add, ih]

/-- **A printed phase is a quadratic phase** with the sum of the polar forms of its terms. -/
def termsQuad (ts : List QTerm) : BooleanModFourQuadratic (termsPolar (w := w) ts) where
  toFun x := (ts.map (termVal x)).sum
  polar x y := by
    rw [termsPolar_apply, evenLift_list_sum, List.map_map, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    exact List.map_congr_left fun t _ => termVal_add x y t

/-- The quadratic form of a list of terms is the sum of their values. -/
theorem termsQuad_apply (ts : List QTerm) (x : Fin w → ZMod 2) :
    termsQuad ts x = (ts.map (termVal x)).sum := rfl

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
