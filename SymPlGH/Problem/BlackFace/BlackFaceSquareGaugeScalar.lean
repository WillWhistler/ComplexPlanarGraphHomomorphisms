module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalTrace
public import SymPlGH.Problem.BlackFace.BlackFaceSignedDegree

/-!
# Exact square-gauge normalization of the checkerboard value

Each negative edge receives both of its shore phases. The square
gauge then cancels its dual overlap, giving the original interaction.
The common normalization occurs once per original edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.TwoSorted
open scoped BigOperators Classical

variable {l r d : ℕ} {P : Presentation l r} (source : FieldedInput P)
abbrev BlackFaceSquareGaugeScalar.graph := source.graph
open BlackFaceSquareGaugeScalar
private abbrev Edge := Fin source.graph.val.edges.length
abbrev Assignment_blackFaceSquareGaugeScalar := PublicBlockAssignment source.graph l r
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (publicBlockFaceMap source.graph))).1 = true)
private abbrev Signed := PublicNegativeEdge source.graph success
local notation "negative" => computedPublicNegativeEdge source.graph success
variable (sigma : Record.Assignment_blackFaceSquareGaugeScalar source)

private def leftEnd (e : Edge source) : Fin source.graph.val.leftVertices :=
  ⟨(source.graph.val.edges.get e).1,((Classical.choose source.graph.property) e).1⟩

private def rightEnd (e : Edge source) : Fin source.graph.val.rightVertices :=
  ⟨(source.graph.val.edges.get e).2,((Classical.choose source.graph.property) e).2⟩

private def leftMark (v : Fin source.graph.val.leftVertices) : P.field.K :=
  ((source.leftMarks v).map (fun i => P.leftFields.get i (sigma.1 v))).prod

private def rightMark (v : Fin source.graph.val.rightVertices) : P.field.K :=
  ((source.rightMarks v).map (fun i => P.rightFields.get i (sigma.2 v))).prod

variable (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
variable (signed : Fin l → Fin r → P.field.K)

private def squareEntry (e : Edge source) : P.field.K :=
  let x := sigma.1 (leftEnd source e)
  let y := sigma.2 (rightEnd source e)
  leftPhase x * rightPhase y * signed x y

attribute [local irreducible] publicExteriorRawShapeProgram numberedCheckerboardProgram
  MapCode.orbitPortList otherBlackFaceRoots

private theorem leftPhase_product :
    (∏ v : Fin source.graph.val.leftVertices, leftPhase (sigma.1 v) ^ (source.graph.val.leftDegree v / 2)) =
      ∏ e : Signed source success, leftPhase (sigma.1 (leftEnd source e.val)) := by
  let endpoint (e : Signed source success) := leftEnd source e.val
  have count (v : Fin source.graph.val.leftVertices) :
      (@Finset.filter (Signed source success) (fun e => endpoint e = v) (fun _ => Classical.propDecidable _) Finset.univ).card =
        source.graph.val.leftDegree v / 2 := by
    refine Eq.trans (congrArg Finset.card ?_) (checkerboardSignedDegree_eq_half source.graph success (.inl v))
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨congrArg Sum.inl,Sum.inl.inj⟩
  simpa only [count,Function.comp_apply] using prod_weight_pow_fibreCount endpoint (leftPhase ∘ sigma.1)

private theorem rightPhase_product :
    (∏ v : Fin source.graph.val.rightVertices, rightPhase (sigma.2 v) ^ (source.graph.val.rightDegree v / 2)) =
      ∏ e : Signed source success, rightPhase (sigma.2 (rightEnd source e.val)) := by
  let endpoint (e : Signed source success) := rightEnd source e.val
  have count (v : Fin source.graph.val.rightVertices) :
      (@Finset.filter (Signed source success) (fun e => endpoint e = v) (fun _ => Classical.propDecidable _) Finset.univ).card =
        source.graph.val.rightDegree v / 2 := by
    refine Eq.trans (congrArg Finset.card ?_) (checkerboardSignedDegree_eq_half source.graph success (.inr v))
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨congrArg Sum.inr,Sum.inr.inj⟩
  simpa only [count,Function.comp_apply] using prod_weight_pow_fibreCount endpoint (rightPhase ∘ sigma.2)

private theorem signedSquare_product :
    (∏ v, checkerboardPublicMoment source leftPhase rightPhase sigma v) *
      (∏ e : Signed source success, checkerboardNegativeEdgeValue source negative signed sigma e) =
      (∏ v, leftMark source sigma v) * (∏ v, rightMark source sigma v) *
      ∏ e : Edge source, if negative e then squareEntry source sigma leftPhase rightPhase signed e else 1 := by
  rw [Fintype.prod_sum_type]
  simp only [checkerboardPublicMoment,Sum.elim_inl,Sum.elim_inr,Finset.prod_mul_distrib,
    leftPhase_product source success sigma leftPhase,rightPhase_product source success sigma rightPhase]
  have signedPart : (∏ e : Edge source, if negative e then squareEntry source sigma leftPhase rightPhase signed e else 1) =
      ∏ e : Signed source success, squareEntry source sigma leftPhase rightPhase signed e.val := by
    rw [← Finset.prod_subtype (Finset.univ.filter (fun e : Edge source => negative e = true))
      (by intro e; simp) (squareEntry source sigma leftPhase rightPhase signed)]
    exact (Finset.prod_filter (s := Finset.univ) (fun e : Edge source => negative e = true) _).symm
  rw [signedPart]
  simp only [squareEntry,Finset.prod_mul_distrib]
  change _ = (∏ v, leftMark source sigma v) * (∏ v, rightMark source sigma v) *
    (((∏ e : Signed source success, leftPhase (sigma.1 (leftEnd source e.val))) *
      (∏ e : Signed source success, rightPhase (sigma.2 (rightEnd source e.val)))) *
      ∏ e : Signed source success, checkerboardNegativeEdgeValue source negative signed sigma e)
  unfold leftMark rightMark
  ac_rfl

variable (primal dual : Fin l → Fin r → P.field.K) (normalizer : P.field.K)
variable (primalRead : ∀ x y, normalizer * primal x y = P.block x y)
variable (dualRead : ∀ x y, normalizer * dual x y * P.block x y = 1)
variable (squareGauge : ∀ x y, leftPhase x * rightPhase y * signed x y = P.block x y ^ 2)

include primalRead dualRead squareGauge in
private theorem normalized_overlap (e : Edge source) :
    normalizer * (if negative e then squareEntry source sigma leftPhase rightPhase signed e else 1) *
      checkerboardEdgeOverlap source success primal dual sigma e = P.block (sigma.1 (leftEnd source e)) (sigma.2 (rightEnd source e)) := by
  let x := sigma.1 (leftEnd source e)
  let y := sigma.2 (rightEnd source e)
  change normalizer * (if negative e then leftPhase x * rightPhase y * signed x y else 1) *
    (if negative e then dual x y else primal x y) = P.block x y
  cases sign : negative e
  · simp only [Bool.false_eq_true,ite_false,mul_one,primalRead]
  · simp only [ite_true,squareGauge,pow_two]
    calc
      _ = (normalizer * dual x y * P.block x y) * P.block x y := by ac_rfl
      _ = _ := by rw [dualRead,one_mul]

include primalRead dualRead squareGauge in
/-- Once the normalized primal and dual columns and the square
gauge are supplied in the input field, the closed written value
recovers the original marked bipartite counting value. -/
theorem checkerboardPlacedClosedScalar_normalize (seed : PublicBlackDart source.graph)
    (basis : Domain d ≃ Fin l × Fin l) :
    normalizer ^ source.graph.val.edges.length *
      checkerboardPlacedClosedScalar source success seed basis primal dual leftPhase rightPhase signed
        (checkerboardUnopenedTrace source.graph basis seed) (checkerboardSelectedTrace source.graph success basis seed) =
      fieldedValue P source := by
  rw [checkerboardPlacedClosedScalar_eq_edgeOverlaps, Finset.mul_sum]
  let weight (sigma : Record.Assignment_blackFaceSquareGaugeScalar source) :=
    (∏ e : Edge source, P.block (sigma.1 (leftEnd source e)) (sigma.2 (rightEnd source e))) *
      (∏ v, leftMark source sigma v) * (∏ v, rightMark source sigma v)
  change _ = ∑ a : Fin source.graph.val.leftVertices → Fin l,
    ∑ b : Fin source.graph.val.rightVertices → Fin r, weight (a,b)
  rw [← Fintype.sum_prod_type weight]
  apply Finset.sum_congr rfl
  intro sigma _
  rw [signedSquare_product source success sigma leftPhase rightPhase signed]
  calc
    _ = (∏ e : Edge source, normalizer * (if negative e then squareEntry source sigma leftPhase rightPhase signed e else 1) *
        checkerboardEdgeOverlap source success primal dual sigma e) *
      (∏ v, leftMark source sigma v) * (∏ v, rightMark source sigma v) := by
      let left := ∏ v, leftMark source sigma v
      let right := ∏ v, rightMark source sigma v
      let square (e : Edge source) := if negative e then squareEntry source sigma leftPhase rightPhase signed e else 1
      let overlap := checkerboardEdgeOverlap source success primal dual sigma
      change normalizer ^ source.graph.val.edges.length * ((left * right * ∏ e, square e) * ∏ e, overlap e) =
        (∏ e, normalizer * square e * overlap e) * left * right
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      have reorder (scale a b s o : P.field.K) : scale * (a * b * s * o) = scale * s * o * a * b := by ac_rfl
      exact reorder _ _ _ _ _
    _ = _ := by
      simp only [normalized_overlap source success sigma leftPhase rightPhase signed primal dual normalizer
        primalRead dualRead squareGauge]
      rfl

end SymPlGH.Record
