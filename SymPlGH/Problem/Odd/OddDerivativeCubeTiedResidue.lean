module

public import SymPlGH.Problem.Odd.OddDerivativeCubeTiedFrame
public import SymPlGH.Problem.Odd.OddDerivativeCubeResidue

/-!
# The full-period degree law of the tied cube

The two bundles at a new centre sum to the common period. At a
private corner the two mirror paths for one tie add one period.
The original marks and both terminal degrees are preserved.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.DerivativeCube.Tied

open SymPlGH.TwoSorted.StarCube (Face Corner Axis Arm armFace evenCorner)
open scoped Classical BigOperators

variable (period : ℕ) (mark : Axis → ℕ) (count : ℕ)

/-- The number of copies on a tie path at a port: the count on the matching port and the complement
    to the period otherwise. -/
def tieCopies (path port : Fin 2) : ℕ := if path = port then count else period-count

/-- The number of copies on an edge of the tied cube. -/
def edgeCopies : Edge → ℕ
  | .inl (c,a) => DerivativeCube.copiesAt period mark c a
  | .inr (_,p,j) => tieCopies period count p j

/-- The number of copies on an edge of the tied cube, indexed through its graph code. -/
def copies (e : Fin code.edges.length) : ℕ := edgeCopies period mark count (edgeNumber.symm e)

/-- Replicate each original arm and each new tie arm by its own
natural multiplicity. -/
def plane : PlaneInput := frame.replicateEdgeOccurrences (copies period mark count)

private theorem left_sum (v : Centre) : (plane period mark count).val.leftDegree v =
    ∑ e : Edge, if source e = v then edgeCopies period mark count e else 0 := by
  refine (code.leftDegree_replicateEdgeOccurrences (copies period mark count) v).trans ?_
  rw [Finset.sum_filter,← edgeNumber.sum_comp]
  simp only [code_get,copies,Equiv.symm_apply_apply,Fin.val_inj]

private theorem right_sum (v : Corner) : (plane period mark count).val.rightDegree v =
    ∑ e : Edge, if target e = v then edgeCopies period mark count e else 0 := by
  refine (code.rightDegree_replicateEdgeOccurrences (copies period mark count) v).trans ?_
  rw [Finset.sum_filter,← edgeNumber.sum_comp]
  simp only [code_get,copies,Equiv.symm_apply_apply,Fin.val_inj]

private theorem old_left_sum (v : Face) : (DerivativeCube.plane period mark).val.leftDegree v =
    ∑ e : Arm, if armFace e.1 e.2 = v then DerivativeCube.copiesAt period mark e.1 e.2 else 0 := by
  refine (StarCube.frameCode.leftDegree_replicateEdgeOccurrences (DerivativeCube.copies period mark) v).trans ?_
  rw [Finset.sum_filter,← StarCube.edgeNumber.sum_comp]
  simp only [StarCube.frameCode_get,DerivativeCube.copies,Equiv.symm_apply_apply,Fin.val_inj]

private theorem old_right_sum (v : Corner) : (DerivativeCube.plane period mark).val.rightDegree v =
    ∑ e : Arm, if e.1 = v then DerivativeCube.copiesAt period mark e.1 e.2 else 0 := by
  refine (StarCube.frameCode.rightDegree_replicateEdgeOccurrences (DerivativeCube.copies period mark) v).trans ?_
  rw [Finset.sum_filter,← StarCube.edgeNumber.sum_comp]
  simp only [StarCube.frameCode_get,DerivativeCube.copies,Equiv.symm_apply_apply,Fin.val_inj]

private theorem oldFace_ne_centre (v : Face) (t : Tie) (p : Fin 2) : oldFace v ≠ centre t p := by
  intro h
  have read := congrArg Fin.val h
  change v.val = 6+2*t.val+p.val at read
  omega

private theorem centre_eq (t u : Tie) (p s : Fin 2) : centre t p = centre u s ↔ t = u ∧ p = s := by
  constructor
  · intro h
    have vals := congrArg Fin.val h
    change 6+2*t.val+p.val = 6+2*u.val+s.val at vals
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem centre_cases (v : Centre) : (∃ face, v = oldFace face) ∨ ∃ t p, v = centre t p := by
  by_cases h : v.val < 6
  · exact Or.inl ⟨⟨v.val,h⟩,Fin.ext rfl⟩
  · have ge := Nat.le_of_not_lt h
    let t : Tie := ⟨(v.val-6)/2,by omega⟩
    let p : Fin 2 := ⟨(v.val-6)%2,by omega⟩
    exact Or.inr ⟨t,p,Fin.ext (by change v.val = 6+2*((v.val-6)/2)+(v.val-6)%2; omega)⟩

private theorem tie_row_sum (bounds : count ≤ period) (p : Fin 2) :
    ∑ j : Fin 2, tieCopies period count p j = period := by
  fin_cases p <;> simp [Fin.sum_univ_two,tieCopies] <;> omega

private theorem tie_column_sum (bounds : count ≤ period) (j : Fin 2) :
    ∑ p : Fin 2, tieCopies period count p j = period := by
  simpa only [tieCopies,eq_comm] using tie_row_sum period count bounds j

/-- An original face retains its exact original degree. -/
theorem oldFace_degree (v : Face) : (plane period mark count).val.leftDegree (oldFace v) =
    (DerivativeCube.plane period mark).val.leftDegree v := by
  rw [left_sum,old_left_sum,Fintype.sum_sum_type]
  have oneToOne : Function.Injective oldFace := fun _ _ h => Fin.ext (congrArg (fun c : Centre => c.val) h)
  have miss (x : Tie × Fin 2 × Fin 2) : centre x.1 x.2.1 ≠ oldFace v := (oldFace_ne_centre v _ _).symm
  simp only [source,edgeCopies,oneToOne.eq_iff,miss,↓reduceIte,Finset.sum_const_zero,add_zero]

/-- A new centre is neutral at the full period. -/
theorem centre_degree (bounds : count ≤ period) (t : Tie) (p : Fin 2) :
    (plane period mark count).val.leftDegree (centre t p) = period := by
  rw [left_sum,Fintype.sum_sum_type]
  simp only [source,edgeCopies,oldFace_ne_centre,ite_false,Finset.sum_const_zero,zero_add,
    centre_eq,Fintype.sum_prod_type]
  have split (other : Tie) (path : Fin 2) :
      (∑ j : Fin 2, if other = t ∧ path = p then tieCopies period count path j else 0) =
        if other = t then if path = p then period else 0 else 0 := by
    by_cases h : other = t <;> by_cases k : path = p <;> simp [h,k,tie_row_sum period count bounds]
  simp_rw [split]
  classical
  rw [Finset.sum_eq_single t]
  · simp only [ite_true]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  · intro other _ diff
    exact Finset.sum_eq_zero (fun _ _ => ite_eq_right diff)
  · simp

/-- The number of selected primal edges meeting one original corner. -/
def tiesAt (v : Corner) : ℕ := ∑ t : Tie, ∑ j : Fin 2, if ends t j = v then 1 else 0

/-- The right degree of a corner in the tied cube plane is its degree in the untied plane plus the
    period times the number of ties at that corner. -/
theorem corner_degree (bounds : count ≤ period) (v : Corner) :
    (plane period mark count).val.rightDegree v =
      (DerivativeCube.plane period mark).val.rightDegree v + period * tiesAt v := by
  rw [right_sum,old_right_sum,Fintype.sum_sum_type]
  simp only [target,edgeCopies,Fintype.sum_prod_type]
  congr 1
  rw [tiesAt,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ends t j = v
  · simpa only [h,ite_true,mul_one] using tie_column_sum period count bounds j
  · simp [h]

/-- No tie ends at corner 0 or corner 4. -/
theorem ends_private : ∀ (t : Tie) (j : Fin 2), ends t j ≠ 0 ∧ ends t j ≠ 4 := by decide

/-- Inserting all five doubled ties keeps every original mark word
legal and leaves the two exposed positions in their ordered drawing. -/
def residueGadget {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (markBounds : ∀ a, mark a ≤ period) (tieBound : count ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (positive negative : List (Fin P.rightFields.length))
    (positiveLaw : (positive.map R.right_grade).sum ≡ ∑ a : Axis, mark a [MOD R.rightOrder])
    (negativeLaw : (negative.map R.right_grade).sum ≡ ∑ a : Axis, (period-mark a) [MOD R.rightOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin 2 => true) where
  input := ⟨plane period mark count,fun _ => [],DerivativeCube.cornerMarks positive negative⟩
  ports := ports
  typed := fun _ => rfl
  ordered := frame_ordered.replicateEdgeOccurrences frame (copies period mark count)
  legal := by
    constructor
    · intro v _
      change Centre at v
      change (0 : ℕ) % R.leftOrder = (plane period mark count).val.leftDegree v % R.leftOrder
      rcases centre_cases v with ⟨i,rfl⟩ | ⟨t,p,rfl⟩
      · rw [oldFace_degree,DerivativeCube.face_degree period mark i markBounds,
          Nat.zero_mod,Nat.mod_eq_zero_of_dvd (leftPeriod.trans (dvd_mul_left _ _))]
      · rw [centre_degree period mark count tieBound,Nat.zero_mod,Nat.mod_eq_zero_of_dvd leftPeriod]
    · intro v off
      change Corner at v
      let base := DerivativeCube.residueGadget period mark R markBounds leftPeriod
        positive negative positiveLaw negativeLaw
      have outside : Sum.inr v ∉ Set.range DerivativeCube.ports := by
        rintro ⟨i,hi⟩
        exact off ⟨i,congrArg Sum.inr (Sum.inr.inj hi)⟩
      have initial : ((DerivativeCube.cornerMarks positive negative v).map R.right_grade).sum ≡
          (DerivativeCube.plane period mark).val.rightDegree v [MOD R.rightOrder] := base.legal.2 v outside
      change ((DerivativeCube.cornerMarks positive negative v).map R.right_grade).sum ≡
          (plane period mark count).val.rightDegree v [MOD R.rightOrder]
      rw [corner_degree period mark count tieBound]
      have neutral : period * tiesAt v ≡ 0 [MOD R.rightOrder] :=
        Nat.modEq_zero_iff_dvd.mpr (rightPeriod.trans (dvd_mul_right _ _))
      exact initial.trans (by simpa only [add_zero] using (Nat.ModEq.refl _).add neutral.symm)

end SymPlGH.TwoSorted.DerivativeCube.Tied
