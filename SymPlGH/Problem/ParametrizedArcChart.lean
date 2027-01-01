module

public import SymPlGH.Problem.AccessibleArcAmbientChart

/-!
# Straighten a parametrized route with an exact complementary return

Matching the completed Jordan curves preserves every parameter
of the outgoing route and both of its named ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

abbrev ParametrizedArcChart.model := euclideanCoordinates.toHomeomorph
open ParametrizedArcChart

variable {x y : Plane}

def pathInModel (P : Path x y) (t : ℝ) : Schoenflies.Plane :=
  model (P (projIcc 0 1 zero_le_one t))

@[simp] theorem pathInModel_at (P : Path x y) (t : I) :
    pathInModel P t.val = model (P t) := by
  change model (P (projIcc 0 1 zero_le_one t.val)) = _
  rw [show projIcc 0 1 zero_le_one t.val = t from projIcc_of_mem zero_le_one t.property]

private theorem pathInModel_continuous (P : Path x y) : Continuous (pathInModel P) :=
  model.continuous.comp (P.continuous.comp continuous_projIcc)

private theorem pathInModel_injOn (P : Path x y) (simple : Function.Injective P) :
    Set.InjOn (pathInModel P) I := by
  intro t ht s hs same
  have equal : (⟨t,ht⟩ : I) = ⟨s,hs⟩ := simple (model.injective (by
    simpa only [pathInModel_at P ⟨t,ht⟩,pathInModel_at P ⟨s,hs⟩] using same))
  exact congrArg Subtype.val equal

private theorem pathInModel_image (P : Path x y) :
    pathInModel P '' I = model '' Set.range P := by
  ext point
  constructor
  · rintro ⟨t,ht,rfl⟩
    have atT := pathInModel_at P ⟨t,ht⟩
    exact ⟨P ⟨t,ht⟩,⟨⟨t,ht⟩,rfl⟩,atT.symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t.val,t.property,pathInModel_at P t⟩

/-- A simple parametrized native arc remains a simple arc in
the Euclidean plane used by Jordan–Schoenflies. -/
theorem path_isArcBetween_in_model (P : Path x y) (simple : Function.Injective P) :
    Schoenflies.IsArcBetween (model '' Set.range P) (model x) (model y) := by
  refine ⟨pathInModel P,(pathInModel_continuous P).continuousOn,
    pathInModel_injOn P simple,pathInModel_image P,?_,?_⟩
  · exact (pathInModel_at P 0).trans (congrArg model P.source)
  · exact (pathInModel_at P 1).trans (congrArg model P.target)

private def straightForward (t : ℝ) : Schoenflies.Plane := model (t,0)
private def straightReturn (t : ℝ) : Schoenflies.Plane := model (1-t,t*(1-t))

private theorem straight_loop :
    Schoenflies.IsLoop (Schoenflies.concatenate straightForward straightReturn) := by
  apply Schoenflies.IsLoop.concatenate
  · exact (model.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (t,(0 : ℝ))))).continuousOn
  · intro t _ s _ equal
    exact congrArg Prod.fst (model.injective equal)
  · have continuous : Continuous (fun t : ℝ => (1-t,t*(1-t))) := by fun_prop
    exact (model.continuous.comp continuous).continuousOn
  · intro t _ s _ equal
    have same := congrArg Prod.fst (model.injective equal)
    change 1-t = 1-s at same
    linarith
  · simp [straightForward,straightReturn]
  · simp [straightForward,straightReturn]
  · intro p forward back
    obtain ⟨t,_,rfl⟩ := forward
    obtain ⟨s,hs,matchPoint⟩ := back
    have same := model.injective matchPoint
    have height : s*(1-s) = 0 := congrArg Prod.snd same
    rcases mul_eq_zero.mp height with atStart | atFinish
    · right
      rw [atStart] at matchPoint
      simpa [straightReturn,straightForward] using matchPoint.symm
    · have atOne : s = 1 := by linarith
      left
      rw [atOne] at matchPoint
      simpa [straightReturn,straightForward] using matchPoint.symm

/-- An exact simple return meeting the route only at its endpoints
gives an ambient horizontal chart for the original parametrization. -/
theorem exists_parametrizedArcChart_of_return (P : Path x y) (B : Path y x)
    (simple : Function.Injective P) (returnSimple : Function.Injective B)
    (meet : ∀ z ∈ Set.range P, z ∈ Set.range B → z = x ∨ z = y) :
    ∃ H : Plane ≃ₜ Plane, ∀ t : I, H (t,0) = P t := by
  let f := pathInModel P
  let g := pathInModel B
  have f0 : f 0 = model x := (pathInModel_at P 0).trans (congrArg model P.source)
  have f1 : f 1 = model y := (pathInModel_at P 1).trans (congrArg model P.target)
  have g0 : g 0 = model y := (pathInModel_at B 0).trans (congrArg model B.source)
  have g1 : g 1 = model x := (pathInModel_at B 1).trans (congrArg model B.target)
  have loop : Schoenflies.IsLoop (Schoenflies.concatenate f g) := by
    apply Schoenflies.IsLoop.concatenate (pathInModel_continuous P).continuousOn (pathInModel_injOn P simple)
      (pathInModel_continuous B).continuousOn (pathInModel_injOn B returnSimple) (f1.trans g0.symm) (g1.trans f0.symm)
    intro z onP onB
    change z ∈ pathInModel P '' I at onP
    change z ∈ pathInModel B '' I at onB
    rw [pathInModel_image] at onP onB
    obtain ⟨v,fwd,rfl⟩ := onP
    obtain ⟨w,back,read⟩ := onB
    have atReturn : v ∈ Set.range B := model.injective read ▸ back
    rcases meet v fwd atReturn with rfl | rfl
    · exact Or.inl f0.symm
    · exact Or.inr f1.symm
  obtain ⟨h,agrees⟩ := straight_loop.exists_homeomorph loop
  obtain ⟨F,extend⟩ := Schoenflies.jordan_schoenflies_of_homeomorph_unconditional
    ⟨_,straight_loop,rfl⟩ ⟨_,loop,rfl⟩ h
  let H := (model.trans F).trans model.symm
  refine ⟨H,?_⟩
  intro t
  let s := (t : ℝ)/2
  have inInterval : s ∈ I := ⟨by dsimp [s]; linarith [t.property.1],by dsimp [s]; linarith [t.property.2]⟩
  have inHalf : s ≤ 1/2 := by dsimp [s]; linarith [t.property.2]
  have twice : 2*s = (t : ℝ) := by dsimp [s]; ring
  have atFirst : Schoenflies.concatenate straightForward straightReturn s = model (t,0) := by
    rw [Schoenflies.concatenate_of_le inHalf,twice]
    rfl
  have atSecond : Schoenflies.concatenate f g s = model (P t) := by
    rw [Schoenflies.concatenate_of_le inHalf,twice]
    exact pathInModel_at P t
  have action := (extend ⟨_,Set.mem_image_of_mem _ inInterval⟩).trans (agrees s inInterval)
  change F (Schoenflies.concatenate straightForward straightReturn s) = Schoenflies.concatenate f g s at action
  rw [atFirst,atSecond] at action
  change model.symm (F (model (t,0))) = _
  rw [action,model.symm_apply_apply]

end PlanarHom.MultiGraph
