module

public import SymPlGH.Problem.SubdividedCouponRows
public import SymPlGH.Problem.ParallelMeasuredRestriction
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler

/-!
# The planar rotation on the two directed halves of every edge

The geometric midpoint introduces a two-port row, including on an
original loop. The permutation subdivision preserves the
Euler measure of these exact rows.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization
open PlanarHom.MultiGraph.PlaneDrawing (midpointOutgoing)
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour

variable {V E : Type} {G : MultiGraph V E}

private abbrev selectAll (E : Type) : Dart E → Bool := fun _ => true

private theorem reverse_involutive (E : Type) : Function.Involutive (reversePerm E) := by
  rintro ⟨e,b⟩
  cases b <;> rfl

private theorem reverse_ne (a : Dart E) : reversePerm E a ≠ a := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [reversePerm]

private def splitDarts : SubdividedDart (selectAll E) ≃ Dart (E × Bool) where
  toFun
    | .inl a => subdivideOriginalArm a
    | .inr a => midpointOutgoing a.val.1 (!a.val.2)
  invFun
    | ((e,false),false) => .inr ⟨(e,true),rfl⟩
    | ((e,false),true) => .inl (e,true)
    | ((e,true),false) => .inl (e,false)
    | ((e,true),true) => .inr ⟨(e,false),rfl⟩
  left_inv := by
    rintro (⟨e,b⟩ | ⟨⟨e,b⟩,_⟩) <;> cases b <;> rfl
  right_inv := by
    rintro ⟨⟨e,b⟩,c⟩
    cases b <;> cases c <;> rfl

variable [DecidableEq (Dart E)] [DecidableEq (Dart (E × Bool))] (R : RotationRows G)

/-- The subdivided rotation acts on original arms as the original rotation. -/
theorem subdivideRotation_atOriginal (a : Dart E) :
    (G.subdivideRows R).rotation (subdivideOriginalArm a) =
      subdivideOriginalArm (R.rotation a) := by
  rw [RotationRows.rotation_apply,subdivideOriginalArm_tail,R.rotation_apply]
  exact map_formPerm_apply subdivideOriginalArm subdivideOriginalArm_injective
    (R.row (G.dartPair a).1) (R.nodup _) ((R.mem _ _).mpr rfl)

private theorem subdivideRotation_atMidpoint (e : E) (b : Bool) :
    (G.subdivideRows R).rotation (midpointOutgoing e b) = midpointOutgoing e (!b) := by
  have host : (G.subdivide.dartPair (midpointOutgoing e b)).1 = .inr e := by
    cases b <;> rfl
  rw [RotationRows.rotation_apply,host]
  change [midpointOutgoing e false,midpointOutgoing e true].formPerm (midpointOutgoing e b) = _
  cases b <;> simp [List.formPerm,midpointOutgoing]

private abbrev keptRotation := selectedSubdivisionRotation (selectAll E) (reversePerm E) (fun _ => rfl) R.rotation
private abbrev keptMate := selectedSubdivisionMate (selectAll E) (reversePerm E) (fun _ => rfl) (reverse_involutive E)

private def splitSystem :
    (eulerComponentSystem (keptRotation R) (keptMate (E := E))).Isomorphism
      (rotationSystem (G.subdivideRows R)) where
  pointEquiv := splitDarts
  left_commutes a := by
    rcases a with a | ⟨⟨e,b⟩,p⟩
    · exact (subdivideRotation_atOriginal R a).symm
    · change _ = (G.subdivideRows R).rotation (midpointOutgoing e (!b))
      rw [subdivideRotation_atMidpoint]
      cases b <;> rfl
  right_commutes := by
    rintro (⟨e,b⟩ | ⟨⟨e,b⟩,p⟩)
    · change splitDarts (keptMate (.inl (e,b))) = reversePerm _ (splitDarts (.inl (e,b)))
      rw [selectedSubdivisionMate_old,dite_eq_left rfl]
      cases b <;> rfl
    · change splitDarts (keptMate (.inr ⟨(e,b),p⟩)) = reversePerm _ (splitDarts (.inr ⟨(e,b),p⟩))
      rw [selectedSubdivisionMate_new]
      cases b <;> rfl

variable [Fintype E]

/-- Subdividing every occurrence once preserves the planar Euler
measure of the actual named rotation. -/
theorem subdivideRows_planarEulerMeasure :
    (rotationSystem (G.subdivideRows R)).planarEulerMeasure =
      (rotationSystem R).planarEulerMeasure := by
  classical
  refine (splitSystem R).planarEulerMeasure_eq.symm.trans ?_
  have components := Nat.card_congr (selectedSubdivisionComponentEquiv (selectAll E)
    (reversePerm E) (fun _ => rfl) (reverse_involutive E) R.rotation)
  have euler := selectedSubdivision_euler (selectAll E) (reversePerm E)
    (fun _ => rfl) (reverse_involutive E) R.rotation reverse_ne
  change 2 * Int.ofNat (eulerComponentSystem (keptRotation R) (keptMate (E := E))).componentCount -
      (orbitCount (keptRotation R) : ℤ) - (orbitCount (keptRotation R * keptMate) : ℤ) +
      (Fintype.card (SubdividedDart (selectAll E)) / 2 : ℕ) =
    2 * Int.ofNat (rotationSystem R).componentCount -
      (orbitCount R.rotation : ℤ) - (orbitCount (R.rotation * reversePerm E) : ℤ) +
      (Fintype.card (Dart E) / 2 : ℕ)
  change (eulerComponentSystem (keptRotation R) (keptMate (E := E))).componentCount =
    (rotationSystem R).componentCount at components
  rw [components]
  linarith

omit [DecidableEq (Dart E)] [DecidableEq (Dart (E × Bool))] in
private theorem subdivide_connected (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∀ u v, G.subdivide.componentSetoid Finset.univ u v := by
  classical
  let C := G.subdivide.componentSetoid Finset.univ
  have left (e : E) : C (.inl (G.src e)) (.inr e) :=
    Relation.EqvGen.rel _ _ ⟨(e,false),Finset.mem_univ _,rfl,rfl⟩
  have right (e : E) : C (.inr e) (.inl (G.dst e)) :=
    Relation.EqvGen.rel _ _ ⟨(e,true),Finset.mem_univ _,rfl,rfl⟩
  have originals (u v : V) : C (.inl u) (.inl v) := by
    have h := connected u v
    induction h with
    | rel u v edge =>
      obtain ⟨e,_,rfl,rfl⟩ := edge
      exact C.trans (left e) (right e)
    | refl _ => exact C.refl _
    | symm _ _ _ ih => exact C.symm ih
    | trans _ _ _ _ _ first second => exact C.trans first second
  rintro (u | e) (v | f)
  · exact originals u v
  · exact C.trans (originals u (G.src f)) (left f)
  · exact C.trans (C.symm (left e)) (originals (G.src e) v)
  · exact C.trans (C.symm (left e)) (C.trans (originals (G.src e) (G.src f)) (left f))

omit [Fintype E] [DecidableEq (Dart E)] [DecidableEq (Dart (E × Bool))] in
/-- The subdivided graph has no loops. -/
theorem subdivide_nonloop (e : E × Bool) : G.subdivide.src e ≠ G.subdivide.dst e := by
  rcases e with ⟨e,b⟩
  cases b <;> simp [MultiGraph.subdivide]

variable [Fintype V] [Nonempty E]

/-- The actual two half-edges of each old occurrence have one
coherent forward measurement at every old and new vertex. -/
theorem exists_forwardMeasuredSubdivision (plane : (rotationSystem R).planarEulerMeasure = 0)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v) :
    ∃ M : MeasuredPlaneDrawing (G.subdivideRows R), ∀ v, (M.row v).Forward := by
  classical
  apply exists_forwardMeasuredDrawing_of_connected_nonloop
  · rintro (v | e)
    · obtain ⟨a,read⟩ := Fisher.incident_of_connected connected v
      exact ⟨subdivideOriginalArm a,(subdivideOriginalArm_tail G a).trans (congrArg Sum.inl read)⟩
    · exact ⟨midpointOutgoing e false,rfl⟩
  · exact (subdivideRows_planarEulerMeasure R).trans plane
  · exact subdivide_nonloop
  · exact subdivide_connected connected

end SymPlGH.Bridge.RotationWheel
