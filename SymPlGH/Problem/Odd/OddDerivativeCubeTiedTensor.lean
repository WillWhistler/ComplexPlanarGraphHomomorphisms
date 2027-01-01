module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedResidue
public import SymPlGH.Problem.Odd.OddDerivativeCubeTensor
public import SymPlGH.Problem.Odd.OddDerivativeCubeTieValue

/-!
# Exact tensor of the tied derivative cube

At a fixed corner assignment, the old faces and the ten new
centres all sum independently. The pair of new centres at each
selected edge gives the exact retained-colour equality read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace)
open SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

private def numberCentres : Face ⊕ (Tie × Fin 2) ≃ Centre :=
  ((Equiv.refl Face).sumCongr finProdFinEquiv).trans finSumFinEquiv

private theorem number_oldFace (v : Face) : numberCentres (.inl v) = oldFace v := by rfl
private theorem number_centre (t : Tie) (p : Fin 2) : numberCentres (.inr (t,p)) = centre t p := by
  apply Fin.ext
  change 6+(p.val+2*t.val) = 6+2*t.val+p.val
  omega

variable {l r : ℕ} {P : Presentation l r}
variable (period : ℕ) (mark : Axis → ℕ) (count : ℕ)

/-- The independent sum over one of the two new left centres. -/
def centreTable (P : Presentation l r) (period count : ℕ) (y : Corner → Fin r)
    (t : Tie) (p : Fin 2) : P.field.K :=
  ∑ x : Fin l, ∏ j : Fin 2, P.block x (y (ends t j)) ^ tieCopies period count p j

private theorem edgeProduct (x : Centre → Fin l) (y : Corner → Fin r) :
    (∏ e : Fin code.edges.length,
      P.block (x ⟨(code.edges.get e).1,(code_valid e).1⟩)
        (y ⟨(code.edges.get e).2,(code_valid e).2⟩) ^ copies period mark count e) =
      (∏ e : Arm, P.block (x (oldFace (armFace e.1 e.2))) (y e.1) ^
        DerivativeCube.copiesAt period mark e.1 e.2) *
      (∏ t : Tie, ∏ p : Fin 2, ∏ j : Fin 2,
        P.block (x (centre t p)) (y (ends t j)) ^ tieCopies period count p j) := by
  calc
    _ = ∏ e : Edge, P.block (x (source e)) (y (target e)) ^ edgeCopies period mark count e := by
      apply Fintype.prod_equiv edgeNumber.symm
      intro e
      obtain ⟨f,rfl⟩ := edgeNumber.surjective e
      have left : (⟨(code.edges.get (edgeNumber f)).1,(code_valid (edgeNumber f)).1⟩ : Centre) = source f :=
        Fin.ext (congrArg Prod.fst (code_get f))
      have right : (⟨(code.edges.get (edgeNumber f)).2,(code_valid (edgeNumber f)).2⟩ : Corner) = target f :=
        Fin.ext (congrArg Prod.snd (code_get f))
      simp only [left,right,copies,Equiv.symm_apply_apply]
    _ = _ := by simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,source,target,edgeCopies]

private theorem summed_old_faces (y : Corner → Fin r) :
    (∑ x : Face → Fin l, ∏ e : Arm, P.block (x (armFace e.1 e.2)) (y e.1) ^
      DerivativeCube.copiesAt period mark e.1 e.2) =
      ∏ v : Face, DerivativeCube.faceTable P period mark v y := by
  rw [show (∏ v : Face, DerivativeCube.faceTable P period mark v y) =
      ∑ f : Face → Fin l, ∏ v : Face, ∏ e ∈ (Finset.univ.filter fun e : Arm => armFace e.1 e.2 = v),
        P.block (f v) (y e.1) ^ DerivativeCube.copiesAt period mark e.1 e.2 from
      Fintype.prod_sum _]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.prod_fiberwise Finset.univ (fun e : Arm => armFace e.1 e.2)]
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro e h
  rw [(Finset.mem_filter.mp h).2]

private theorem summed_centres (y : Corner → Fin r) :
    (∑ x : Tie × Fin 2 → Fin l, ∏ t : Tie, ∏ p : Fin 2, ∏ j : Fin 2,
      P.block (x (t,p)) (y (ends t j)) ^ tieCopies period count p j) =
      ∏ t : Tie, ∏ p : Fin 2, centreTable P period count y t p := by
  simp_rw [← Fintype.prod_prod_type (f := fun pair : Tie × Fin 2 => centreTable P period count y pair.1 pair.2)]
  unfold centreTable
  rw [Fintype.prod_sum]
  simp_rw [Fintype.prod_prod_type]

/-- The actual tensor retains the old face factors, the new centre
factors and the exact original private marks. -/
theorem tensor_eq_sum_centres (R : ResiduePalette P)
    (markBounds : ∀ a, mark a ≤ period) (tieBound : count ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (pos neg : List (Fin P.rightFields.length))
    (posLaw : (pos.map R.right_grade).sum ≡ ∑ a : Axis, mark a [MOD R.rightOrder])
    (negLaw : (neg.map R.right_grade).sum ≡ ∑ a : Axis, (period-mark a) [MOD R.rightOrder])
    (colour : Fin 2 → Fin r) :
    (residueGadget period mark count R markBounds tieBound leftPeriod rightPeriod pos neg posLaw negLaw).tensor
      (fun i => .inr (colour i)) =
      ∑ y : Corner → Fin r, (∏ v : Face, DerivativeCube.faceTable P period mark v y) *
        (∏ t : Tie, ∏ p : Fin 2, centreTable P period count y t p) *
        ∏ c : Corner, pinnedMarkWeight P.rightFields.get
          (DerivativeCube.cornerMarks pos neg c) (DerivativeCube.pinCorners colour c) (y c) := by
  let G := residueGadget period mark count R markBounds tieBound leftPeriod rightPeriod pos neg posLaw negLaw
  have pins : G.tensor (fun i => .inr (colour i)) =
      G.input.pinnedValue (fun _ => none) (DerivativeCube.pinCorners colour) := by
    apply G.tensor_inr_eq_of_rightPins colour (DerivativeCube.pinCorners colour)
    · intro i v h
      change Corner at v
      change ports i = Sum.inr v at h
      fin_cases i
      · have read : v = 0 := (Sum.inr.inj h).symm
        simp [DerivativeCube.pinCorners,read]
      · have read : v = 4 := (Sum.inr.inj h).symm
        simp [DerivativeCube.pinCorners,read]
    · intro v miss
      change Corner at v
      change Sum.inr v ∉ Set.range ports at miss
      have v0 : v ≠ 0 := fun h => miss ⟨0,congrArg Sum.inr h.symm⟩
      have v4 : v ≠ 4 := fun h => miss ⟨1,congrArg Sum.inr h.symm⟩
      simp [DerivativeCube.pinCorners,v0,v4]
  let weight (v : Corner) := pinnedMarkWeight P.rightFields.get
    (DerivativeCube.cornerMarks pos neg v) (DerivativeCube.pinCorners colour v)
  refine pins.trans ?_
  change weightedEdgeTableValue (plane period mark count).val (Classical.choose (plane period mark count).property)
    (fun _ => P.block) (fun _ _ => 1) weight = _
  refine (weightedEdgeTableValue_replicateEdgeOccurrences frame (copies period mark count)
    P.block (fun _ _ => 1) weight).trans ?_
  unfold weightedEdgeTableValue
  simp only [Finset.prod_const_one,mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  change Corner → Fin r at y
  rw [← Finset.sum_mul]
  apply congrArg (· * ∏ c, weight c (y c))
  refine (Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (x : Centre → Fin l) _ => edgeProduct (P := P) period mark count x y)).trans ?_
  let pair := (numberCentres.symm.arrowCongr (Equiv.refl (Fin l))).trans
    (Equiv.sumArrowEquivProdArrow Face (Tie × Fin 2) (Fin l))
  let old (x : Face → Fin l) := ∏ e : Arm, P.block (x (armFace e.1 e.2)) (y e.1) ^
    DerivativeCube.copiesAt period mark e.1 e.2
  let new (x : Tie × Fin 2 → Fin l) := ∏ t : Tie, ∏ p : Fin 2, ∏ j : Fin 2,
    P.block (x (t,p)) (y (ends t j)) ^ tieCopies period count p j
  have eq : (∑ x : Centre → Fin l, old (pair x).1 * new (pair x).2) =
      ∑ x : (Face → Fin l) × (Tie × Fin 2 → Fin l), old x.1 * new x.2 := pair.sum_comp (fun (p : (Face → Fin l) × (Tie × Fin 2 → Fin l)) => old p.1 * new p.2)
  have old_read (x : Centre → Fin l) (v : Face) : (pair x).1 v = x (oldFace v) := by
    change x (numberCentres (.inl v)) = _
    rw [number_oldFace]
  have newRead (x : Centre → Fin l) (t : Tie) (p : Fin 2) : (pair x).2 (t,p) = x (centre t p) := by
    change x (numberCentres (.inr (t,p))) = _
    rw [number_centre]
  simp only [old,new,old_read,newRead] at eq
  refine eq.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  exact congrArg₂ (· * ·) (summed_old_faces (P := P) period mark y) (summed_centres (P := P) period count y)

end SymPlGH.TwoSorted.DerivativeCube.Tied
