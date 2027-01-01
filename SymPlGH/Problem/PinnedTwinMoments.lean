module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.Local.LocalPeriodOpenGraph

/-!
# Twin moments at pinned vertices

Summing each unpinned colour fibre gives its class moment. A pinned
fibre retains its prescribed class and its one physical phase to the
verbatim incidence degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F]

/-- Contracting class fibres keeps the weighted base value. -/
theorem GraphCode.weightedBaseValue_contractClassFibres
    {L R C D : Type*} [Fintype L] [Fintype R] [Fintype C] [Fintype D]
    [DecidableEq C] [DecidableEq D] (g : GraphCode) (valid : g.Valid)
    (leftClass : L → C) (rightClass : R → D) (core : C → D → F)
    (leftWeight : Fin g.leftVertices → L → F) (rightWeight : Fin g.rightVertices → R → F) :
    g.weightedBaseValue valid (fun x y => core (leftClass x) (rightClass y)) leftWeight rightWeight =
      g.weightedBaseValue valid core
        (fun v i => ∑ a : L, if leftClass a = i then leftWeight v a else 0)
        (fun v j => ∑ b : R, if rightClass b = j then rightWeight v b else 0) := by
  let edges (a : Fin g.leftVertices → C) (b : Fin g.rightVertices → D) :=
    ∏ e : Fin g.edges.length, core (a ⟨(g.edges.get e).1,(valid e).1⟩)
      (b ⟨(g.edges.get e).2,(valid e).2⟩)
  let leftMoment (u : Fin g.leftVertices) (i : C) :=
    ∑ a, if leftClass a = i then leftWeight u a else 0
  let rightMoment (v : Fin g.rightVertices) (j : D) :=
    ∑ b, if rightClass b = j then rightWeight v b else 0
  change (∑ a : Fin g.leftVertices → L, ∑ b : Fin g.rightVertices → R,
    edges (leftClass ∘ a) (rightClass ∘ b) *
      (∏ u, leftWeight u (a u)) * (∏ v, rightWeight v (b v))) = _
  calc
    _ = ∑ a : Fin g.leftVertices → L, ∑ b : Fin g.rightVertices → D,
        edges (leftClass ∘ a) b * (∏ u, leftWeight u (a u)) *
          (∏ v, rightMoment v (b v)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact sum_class_fibres rightClass rightWeight
        (fun b => edges (leftClass ∘ a) b * ∏ u, leftWeight u (a u))
    _ = ∑ b : Fin g.rightVertices → D, ∑ a : Fin g.leftVertices → L,
        (edges (leftClass ∘ a) b * ∏ v, rightMoment v (b v)) *
          ∏ u, leftWeight u (a u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_congr rfl (fun a _ => mul_right_comm _ _ _)
    _ = ∑ b : Fin g.rightVertices → D, ∑ a : Fin g.leftVertices → C,
        (edges a b * ∏ v, rightMoment v (b v)) *
          ∏ u, leftMoment u (a u) := by
      apply Finset.sum_congr rfl
      intro b _
      exact sum_class_fibres leftClass leftWeight (fun a => edges a b * ∏ v, rightMoment v (b v))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact mul_right_comm _ _ _

/-- An absent pin allows all colours. A present pin is an exact
equality constraint at the prescribed colour. -/
def pinIndicator {X : Type*} [DecidableEq X] (pin : Option X) (x : X) : F :=
  match pin with
  | none => 1
  | some a => if x = a then 1 else 0

/-- The phase at a pinned site contributes its actual degree power. -/
def pinnedPhase {X : Type*} (phase : X → F) (degree : ℕ) (pin : Option X) : F :=
  (pin.map (fun x => phase x ^ degree)).getD 1

/-- The quotient weight is a moment at a private vertex and a
single class indicator at an exposed vertex. -/
def pinnedClassWeight {L C : Type*} [Fintype L] [DecidableEq C]
    (classOf : L → C) (phase : L → F) (degree : ℕ) (pin : Option L) (i : C) : F :=
  match pin with
  | none => ∑ a : L, if classOf a = i then phase a ^ degree else 0
  | some a => pinIndicator (some (classOf a)) i

private theorem sum_pinnedPhase_fibre {L C : Type*} [Fintype L] [DecidableEq L] [DecidableEq C]
    (classOf : L → C) (phase : L → F) (degree : ℕ) (pin : Option L) (i : C) :
    (∑ a : L, if classOf a = i then pinIndicator pin a * phase a ^ degree else 0) =
      pinnedPhase phase degree pin * pinnedClassWeight classOf phase degree pin i := by
  cases pin with
  | none => simp [pinIndicator,pinnedPhase,pinnedClassWeight]
  | some a =>
    rw [Finset.sum_eq_single a]
    · by_cases same : classOf a = i
      · simp [pinIndicator,pinnedPhase,pinnedClassWeight,same]
      · simp [pinIndicator,pinnedPhase,pinnedClassWeight,same,Ne.symm same]
    · intro b _ different
      simp [pinIndicator,different]
    · simp

set_option backward.isDefEq.respectTransparency false in
/-- The pin factor commutes with reading the existing word of
vertex marks. -/
theorem FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator
    {l r : ℕ} {P : Presentation l r} (input : FieldedInput P)
    (leftPin : Fin input.graph.val.leftVertices → Option (Fin l))
    (rightPin : Fin input.graph.val.rightVertices → Option (Fin r)) :
    input.pinnedValue leftPin rightPin =
      input.graph.val.weightedBaseValue (Classical.choose input.graph.property) P.block
        (fun v x => ((input.leftMarks v).map (fun mark => P.leftFields.get mark x)).prod *
          pinIndicator (leftPin v) x)
        (fun v y => ((input.rightMarks v).map (fun mark => P.rightFields.get mark y)).prod *
          pinIndicator (rightPin v) y) := by
  unfold FieldedInput.pinnedValue
  change input.graph.val.weightedBaseValue (Classical.choose input.graph.property) P.block _ _ = _
  congr 1
  · funext v x
    cases leftPin v <;> simp [pinnedMarkWeight,pinIndicator,mul_ite]
  · funext v y
    cases rightPin v <;> simp [pinnedMarkWeight,pinIndicator,mul_ite]

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

set_option backward.isDefEq.respectTransparency false in
/-- Exact pinned evaluation of the bare phased block. All phases at
the pinned sites factor out. All private colour fibres, including
isolated private sites and zero moments, are summed. -/
theorem noFieldsInput_pinnedValue_eq_classMoments (g : PlaneInput)
    (leftPin : Fin g.val.leftVertices → Option (Fin l))
    (rightPin : Fin g.val.rightVertices → Option (Fin r)) :
    (noFieldsInput D.originalPresentation g).pinnedValue leftPin rightPin =
      ((∏ v, pinnedPhase D.leftPhase (g.val.leftDegree v) (leftPin v)) *
        ∏ v, pinnedPhase D.rightPhase (g.val.rightDegree v) (rightPin v)) *
      g.val.weightedBaseValue (Classical.choose g.property) D.core
        (fun v => pinnedClassWeight D.leftClass D.leftPhase (g.val.leftDegree v) (leftPin v))
        (fun v => pinnedClassWeight D.rightClass D.rightPhase (g.val.rightDegree v) (rightPin v)) := by
  rw [FieldedInput.pinnedValue_eq_weightedBaseValue_pinIndicator (noFieldsInput D.originalPresentation g)]
  change g.val.weightedBaseValue _
    (fun a b => D.leftPhase a * D.core (D.leftClass a) (D.rightClass b) * D.rightPhase b)
    (fun v x => 1 * pinIndicator (leftPin v) x) (fun v y => 1 * pinIndicator (rightPin v) y) = _
  simp only [one_mul]
  rw [GraphCode.weightedBaseValue_gauge, GraphCode.weightedBaseValue_contractClassFibres]
  simp_rw [sum_pinnedPhase_fibre]
  unfold GraphCode.weightedBaseValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
