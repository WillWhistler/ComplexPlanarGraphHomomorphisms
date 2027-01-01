module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseOdd
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseInput
public import SymPlGH.Problem.TwoSorted.TwoSortedSignedTensorComparison
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue

/-!
# Factoring the original odd interaction and the projected value

The original gauges are collected by incidence degree. The two
coordinate assignments then separate, keeping all original vertices
and all edge occurrences. A vanishing source word gives zero even
when its retained field is nonzero.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical BigOperators

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : TwoPrimaryMarkLift (m := m) (n := n) P R}

variable {O : TwoPrimaryOriginalBlock D} (F : WholeWordOddFields O)

/-- The weighted value of the graph with the odd block and the source word weights. -/
def oddGraphValue (input : FieldedInput P) : P.field.K :=
  input.graph.val.weightedBaseValue (Classical.choose input.graph.property) O.oddBlock
    (fun v a => F.weight false (input.leftMarks v) (input.graph.val.leftDegree v) a)
    (fun v a => F.weight true (input.rightMarks v) (input.graph.val.rightDegree v) a)

private theorem left_degree_law (input : ResidueInput R) (v : Fin input.val.graph.val.leftVertices) :
    EffectiveProduct.markGrade R false (input.val.leftMarks v) ≡
      input.val.graph.val.leftDegree v [MOD D.projectedOrder false] :=
  (show EffectiveProduct.markGrade R false (input.val.leftMarks v) ≡
    input.val.graph.val.leftDegree v [MOD R.shoreOrder false] from input.property.1 v).of_dvd
      (D.period.projectedOrder_dvd_source (R.shoreOrder false))

private theorem right_degree_law (input : ResidueInput R) (v : Fin input.val.graph.val.rightVertices) :
    EffectiveProduct.markGrade R true (input.val.rightMarks v) ≡
      input.val.graph.val.rightDegree v [MOD D.projectedOrder true] :=
  (show EffectiveProduct.markGrade R true (input.val.rightMarks v) ≡
    input.val.graph.val.rightDegree v [MOD R.shoreOrder true] from input.property.2 v).of_dvd
      (D.period.projectedOrder_dvd_source (R.shoreOrder true))

set_option backward.isDefEq.respectTransparency false in
/-- The exact whole-graph identity. Local odd scalars are included
in the odd word tables. -/
theorem residueValue_factor (input : ResidueInput R) :
    residueValue R input =
      Mul.mul (α := P.field.K) (oddGraphValue F input.val)
        (residueValue (P := D.inducedPalette) D.inducedGrading (D.projectInput input)) := by
  let g := input.val.graph.val
  let h := Classical.choose input.val.graph.property
  let row := (D.powered.onShore false).rowNumber
  let column := (D.powered.onShore true).rowNumber
  let base (i j : Fin q) := O.oddBlock (D.discarded false i) (D.discarded true j) *
    D.powered.core (D.retained false i) (D.retained true j)
  let left (v : Fin g.leftVertices) (i : Fin q) := sourceWordValue P false (input.val.leftMarks v) i
  let right (v : Fin g.rightVertices) (i : Fin q) := sourceWordValue P true (input.val.rightMarks v) i
  let oddL (v : Fin g.leftVertices) (a : Fin m) := F.weight false (input.val.leftMarks v) (g.leftDegree v) a
  let oddR (v : Fin g.rightVertices) (a : Fin m) := F.weight true (input.val.rightMarks v) (g.rightDegree v) a
  let even_l (v : Fin g.leftVertices) (x : Fin n) := D.projectedWordValue false (input.val.leftMarks v) x
  let even_r (v : Fin g.rightVertices) (x : Fin n) := D.projectedWordValue true (input.val.rightMarks v) x
  let gaugedL (v : Fin g.leftVertices) (x : Fin n) := even_l v x * D.phase false x ^ g.leftDegree v
  let gaugedR (v : Fin g.rightVertices) (x : Fin n) := even_r v x * D.phase true x ^ g.rightDegree v
  have source : residueValue R input = g.weightedBaseValue h P.block left right :=
    fieldedValue_eq_weightedBaseValue P input.val
  have kernel : P.block = fun i j => O.gauge false i * base i j * O.gauge true j :=
    funext fun i => funext (O.entry_read i)
  first | rw [source,kernel,GraphCode.weightedBaseValue_gauge] | (rw [source]; dsimp only; rw [kernel, GraphCode.weightedBaseValue_gauge])
  change weightedEdgeTableValue g h (fun _ => base)
    (fun v i => D.fullDatum O false (input.val.leftMarks v) (g.leftDegree v) i)
    (fun v i => D.fullDatum O true (input.val.rightMarks v) (g.rightDegree v) i) = _
  rw [← weightedEdgeTableValue_reindex g h row.symm column.symm]
  have edgeRead :
      (fun (e : Fin g.edges.length) a b => base (row.symm a) (column.symm b)) =
        fun _ a b => O.oddBlock a.1 b.1 * D.powered.core a.2 b.2 := by
    funext e a b
    simp only [base,discarded,retained,row,column,Equiv.apply_symm_apply]
  have leftRead :
      (fun v a => D.fullDatum O false (input.val.leftMarks v) (g.leftDegree v) (row.symm a)) =
        fun v a => oddL v a.1 * gaugedL v a.2 := by
    funext v a
    have read := F.datum_eq false (input.val.leftMarks v) (g.leftDegree v) (row.symm a)
      (left_degree_law (D := D) input v)
    simpa only [discarded,retained,row,Equiv.apply_symm_apply] using read
  have rightRead :
      (fun v a => D.fullDatum O true (input.val.rightMarks v) (g.rightDegree v) (column.symm a)) =
        fun v a => oddR v a.1 * gaugedR v a.2 := by
    funext v a
    have read := F.datum_eq true (input.val.rightMarks v) (g.rightDegree v) (column.symm a)
      (right_degree_law (D := D) input v)
    simpa only [discarded,retained,column,Equiv.apply_symm_apply] using read
  rw [edgeRead,leftRead,rightRead,weightedEdgeTableValue_tensor]
  change Mul.mul (α := P.field.K) (oddGraphValue F input.val)
    (g.weightedBaseValue h D.powered.core gaugedL gaugedR) = _
  have retained :
      residueValue D.inducedGrading (D.projectInput input) =
        g.weightedBaseValue h D.projectedBlock even_l even_r := by
    rw [residueValue,fieldedValue_eq_weightedBaseValue]
    exact congrArg₂ (g.weightedBaseValue h D.projectedBlock)
      (funext fun v => funext (D.projectedWord_read false (input.val.leftMarks v)))
      (funext fun v => funext (D.projectedWord_read true (input.val.rightMarks v)))
  rw [retained]
  change _ = Mul.mul (α := P.field.K) (oddGraphValue F input.val)
    (g.weightedBaseValue h (fun x y => D.phase false x * D.powered.core x y * D.phase true y) even_l even_r)
  rw [GraphCode.weightedBaseValue_gauge]

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
