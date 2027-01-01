module

public import SymPlGH.Bridge.RotationWheelComponents
public import PlanarHom.FinitePermutationArrowSubdivision

/-!
# Faces of the wheel decoration

Every old face is subdivided by one rim dart per old occurrence.
An inward oriented rim dart belongs to a new triangular face
whose other two darts are its consecutive spokes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.FinitePermutationCycles
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

private def faceSlots : Dart (Edge E) ≃ (((Dart E) ⊕ (Dart E)) ⊕ ((Dart E) × Fin 3)) where
  toFun
    | (.inl e,b) => .inl (.inl (e,b))
    | (.inr (.inl a),true) => .inl (.inr (reversePerm E a))
    | (.inr (.inl a),false) => .inr (R.rotation a,0)
    | (.inr (.inr a),false) => .inr (R.rotation a,1)
    | (.inr (.inr a),true) => .inr (a,2)
  invFun
    | .inl (.inl a) => connector a
    | .inl (.inr a) => rimNext (reversePerm E a)
    | .inr (a,i) => ![rimPrev R a,spokeRim (R.rotation.symm a),spokeCenter a] i
  left_inv := by
    rintro ⟨(e | (a | a)),b⟩
    · rfl
    · cases b
      · change rimPrev R (R.rotation a) = _
        simp only [rimPrev,Equiv.symm_apply_apply]
      · rcases a with ⟨e,c⟩
        cases c <;> rfl
    · cases b
      · change spokeRim (R.rotation.symm (R.rotation a)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      · rfl
  right_inv := by
    rintro (((a | a)) | ⟨a,i⟩)
    · cases a
      rfl
    · rcases a with ⟨e,b⟩
      cases b <;> rfl
    · fin_cases i
      · change Sum.inr (R.rotation (R.rotation.symm a),0) = _
        rw [Equiv.apply_symm_apply]
        rfl
      · change Sum.inr (R.rotation (R.rotation.symm a),1) = _
        rw [Equiv.apply_symm_apply]
        rfl
      · rfl

private theorem faceSlots_connector (a : (Dart E)) :
    faceSlots R (connector a) = .inl (.inl a) := by cases a; rfl
private theorem faceSlots_rimNext (a : (Dart E)) :
    faceSlots R (rimNext a) = .inl (.inr (reversePerm E a)) := rfl
private theorem faceSlots_rimPrev (a : (Dart E)) :
    faceSlots R (rimPrev R a) = .inr (a,0) := by
  change Sum.inr (R.rotation (R.rotation.symm a),0) = _
  rw [Equiv.apply_symm_apply]
private theorem faceSlots_spokeRim (a : (Dart E)) :
    faceSlots R (spokeRim a) = .inr (R.rotation a,1) := rfl
private theorem faceSlots_spokeCenter (a : (Dart E)) :
    faceSlots R (spokeCenter a) = .inr (a,2) := rfl

private def triangleFaces (E : Type) : Equiv.Perm ((Dart E) × Fin 3) :=
  (Equiv.refl (Dart E)).prodCongr (finRotate 3)

omit [DecidableEq (Dart E)] in
private theorem triangleFaces_sameCycle [Finite E] (a b : (Dart E) × Fin 3) :
    (triangleFaces E).SameCycle a b ↔ a.1 = b.1 := by
  constructor
  · intro same
    obtain ⟨j,read⟩ := same.exists_nat_pow_eq
    have preserve (j : ℕ) : (((triangleFaces E) ^ j) a).1 = a.1 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ih
    exact (preserve j).symm.trans (congrArg Prod.fst read)
  · rcases a with ⟨a,i⟩
    rcases b with ⟨b,j⟩
    intro same
    change a = b at same
    subst b
    have around (k : Fin 3) : (triangleFaces E).SameCycle (a,0) (a,k) := by
      fin_cases k
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ (a,0))
      · exact Equiv.Perm.sameCycle_apply_right.mpr
          (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ (a,0)))
    exact (around i).symm.trans (around j)

variable [Fintype V] [Fintype E]

omit [DecidableEq (Dart E)] [Fintype E] in
private theorem reverse_twice (a : (Dart E)) : reversePerm E (reversePerm E a) = a := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

omit [Fintype V] [Fintype E] in
private theorem faceSlots_conjugacy (d : Dart (Edge E)) :
    faceSlots R ((rows R).facePerm d) =
      (Equiv.sumCongr (subdivideArrows R.facePerm) (triangleFaces E)) (faceSlots R d) := by
  change faceSlots R ((rows R).rotation (reversePerm (Edge E) d)) = _
  rcases d with ⟨(e | (a | a)),b⟩
  · change _ = (Equiv.sumCongr (subdivideArrows R.facePerm) (triangleFaces E))
      (faceSlots R (connector (e,b)))
    change faceSlots R ((rows R).rotation (reversePerm (Edge E) (connector (e,b)))) = _
    rw [reverse_connector,rotate_connector,faceSlots_connector,faceSlots_rimNext,reverse_twice]
    rfl
  · cases b
    · have repr : ((.inr (.inl a),false) : Dart (Edge E)) = rimPrev R (R.rotation a) :=
        reverse_rimNext R a
      rw [repr,reverse_rimPrev,Equiv.symm_apply_apply,rotate_rimNext,faceSlots_rimPrev,faceSlots_spokeRim]
      rfl
    · change faceSlots R ((rows R).rotation (reversePerm (Edge E) (rimNext a))) =
        (Equiv.sumCongr (subdivideArrows R.facePerm) (triangleFaces E)) (faceSlots R (rimNext a))
      rw [reverse_rimNext,rotate_rimPrev,faceSlots_rimNext,faceSlots_connector]
      change Sum.inl (Sum.inl (R.rotation a)) = Sum.inl (Sum.inl (R.facePerm (reversePerm E a)))
      change Sum.inl (Sum.inl (R.rotation a)) =
        Sum.inl (Sum.inl (R.rotation (reversePerm E (reversePerm E a))))
      rw [reverse_twice]
  · cases b
    · change faceSlots R ((rows R).rotation (reversePerm (Edge E) (spokeRim a))) =
        (Equiv.sumCongr (subdivideArrows R.facePerm) (triangleFaces E)) (faceSlots R (spokeRim a))
      rw [reverse_spokeRim,rotate_spokeCenter,faceSlots_spokeCenter,faceSlots_spokeRim]
      rfl
    · change faceSlots R ((rows R).rotation (reversePerm (Edge E) (spokeCenter a))) =
        (Equiv.sumCongr (subdivideArrows R.facePerm) (triangleFaces E)) (faceSlots R (spokeCenter a))
      rw [reverse_spokeCenter,rotate_spokeRim,faceSlots_rimPrev,faceSlots_spokeCenter]
      rfl

omit [Fintype V] in
/-- The old faces and exactly one inner triangle per rim vertex
account for every actual face of the expanded rotation. -/
theorem face_count :
    count (rows R).facePerm = count R.facePerm + Fintype.card (Dart E) := by
  have triangles : count (triangleFaces E) = Fintype.card (Dart E) :=
    count_eq_card_of_label _ Prod.fst (fun a => ⟨(a,0),rfl⟩) triangleFaces_sameCycle
  rw [count_semiconj _ _ (faceSlots R) (faceSlots_conjugacy R),count_sumCongr,count_subdivideArrows,triangles]

end SymPlGH.Bridge.RotationWheel
