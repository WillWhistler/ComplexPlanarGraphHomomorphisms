module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireNames
public import SymPlGH.Source.VariableRibbonSystems
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# Planar ribbons of the physical checkerboard skeleton

Signed strands remain single. Each black visit receives two
parallel matrix rails, in opposite local orders at the two ends.
The doubled skeleton has the same planar Euler measure as the
certified checkerboard skeleton.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run
  (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
abbrev BlackFaceNativeRibbon.old := PublicCheckerboardWire input success
open BlackFaceNativeRibbon
abbrev BlackFaceNativeRibbon.native := CheckerboardNativeWire input success
abbrev BlackFaceNativeRibbon.chart := publicCheckerboardWireChart input success

/-- The original checkerboard rotation in its occurrence names. -/
def checkerboardRailBaseRotation : Equiv.Perm (old input success × Bool) :=
  (chart input success).trans ((publicCheckerboardRotation input success).trans (chart input success).symm)

private def baseIso :
    (ribbonBaseSystem (checkerboardRailBaseRotation input success)).Isomorphism
      (eulerComponentSystem (publicCheckerboardRotation input success) (publicCheckerboardPair input success)) where
  pointEquiv := chart input success
  left_commutes := by
    intro d
    change chart input success ((chart input success).symm (publicCheckerboardRotation input success (chart input success d))) = _
    rw [Equiv.apply_symm_apply]
    rfl
  right_commutes := by
    rintro ⟨w,b⟩
    exact (publicCheckerboardPair_wire input success w b).symm

/-- The added lane of each original matrix wire, and no extra signed lanes. -/
def checkerboardNativeRibbonExtra : old input success → ℕ
  | .inl _ => 0
  | .inr _ => 1

abbrev BlackFaceNativeRibbon.width := checkerboardNativeRibbonExtra input success

/-- The ribbon system of the checkerboard skeleton. -/
def checkerboardNativeRibbonSystem : PermutationSystem (VariableRibbonDart (width input success)) :=
  variableRibbonSystem (checkerboardRailBaseRotation input success) (width input success)

/-- The physical lane at an end of a doubled spoke names its
actual black occurrence and its rail. -/
def checkerboardRibbonWires :
    ((w : old input success) × Fin (width input success w+1)) ≃ native input success where
  toFun
    | ⟨.inl e,_⟩ => .inl e
    | ⟨.inr e,k⟩ => .inr ((publicBlackDartEquiv input success).symm e,k.rev)
  invFun
    | .inl e => ⟨.inl e,0⟩
    | .inr (d,k) => ⟨.inr (publicBlackDartEquiv input success d),k.rev⟩
  left_inv := by
    rintro ⟨(e|e),i⟩
    · have zero : (0 : Fin 1) = i := (Fin.eq_zero (show Fin 1 from i)).symm
      exact congrArg (fun j : Fin 1 => (⟨.inl e,j⟩ : (w : old input success) × Fin (width input success w+1))) zero
    · change (⟨.inr (publicBlackDartEquiv input success ((publicBlackDartEquiv input success).symm e)),i.rev.rev⟩ :
        (w : old input success) × Fin (width input success w+1)) = _
      rw [Fin.rev_rev]
      have key : publicBlackDartEquiv input success ((publicBlackDartEquiv input success).symm e) = e :=
        (publicBlackDartEquiv input success).apply_symm_apply e
      exact congrArg (fun v => (⟨.inr v,i⟩ : (w : old input success) × Fin (width input success w+1))) key
  right_inv := by
    rintro (e | ⟨d,i⟩)
    · rfl
    · change Sum.inr ((publicBlackDartEquiv input success).symm (publicBlackDartEquiv input success d),i.rev.rev) = _
      rw [Equiv.symm_apply_apply,Fin.rev_rev]

/-- Each dart of the plane doubled skeleton names one of the two
actual coupon sockets of its common rail. -/
def checkerboardRibbonDart :
    VariableRibbonDart (width input success) ≃ native input success × Bool :=
  (variableRibbonOccurrence (width input success)).trans
    ((checkerboardRibbonWires input success).prodCongr (Equiv.refl Bool))

/-- The ribbon dart of the mate of `d` has the same first component as that of `d` and the opposite
    Boolean. -/
theorem checkerboardRibbonDart_mate (d : VariableRibbonDart (width input success)) :
    checkerboardRibbonDart input success ((checkerboardNativeRibbonSystem input success).right d) =
      ((checkerboardRibbonDart input success d).1,!(checkerboardRibbonDart input success d).2) := by
  unfold checkerboardRibbonDart
  simp only [Equiv.trans_apply,checkerboardNativeRibbonSystem,variableRibbonSystem,
    variableRibbonOccurrence_pairing,Equiv.prodCongr_apply]
  rfl

/-- Matrix rails use row-column order at the site in the printed
inverse rotation, and its reverse at the trace end. -/
theorem checkerboardRibbonDart_matrix (d : PublicBlackDart input) (centre : Bool) (localRail : Fin 2) :
    checkerboardRibbonDart input success
      ⟨(.inr (publicBlackDartEquiv input success d),centre),localRail⟩ =
        (.inr (d,if centre then localRail else localRail.rev),centre) := by
  cases centre
  · change (Sum.inr ((publicBlackDartEquiv input success).symm (publicBlackDartEquiv input success d),localRail.rev),false) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change (Sum.inr ((publicBlackDartEquiv input success).symm (publicBlackDartEquiv input success d),localRail.rev.rev),true) = _
    rw [Equiv.symm_apply_apply,Fin.rev_rev]
    rfl

/-- One matrix step along the native ribbon. -/
theorem checkerboardNativeRibbon_matrix_step (d : PublicBlackDart input) (centre : Bool) :
    (checkerboardNativeRibbonSystem input success).left.symm
        ⟨(.inr (publicBlackDartEquiv input success d),centre),(1 : Fin 2)⟩ =
      ⟨(.inr (publicBlackDartEquiv input success d),centre),(0 : Fin 2)⟩ := by
  apply (checkerboardNativeRibbonSystem input success).left.injective
  rw [Equiv.apply_symm_apply]
  rfl

private theorem euler_zero {v f e c : ℤ} (h : v+f-e = 2*c) : 2*c-v-f+e = 0 := by
  omega

/-- Doubling the host wires retains the exact planar Euler
certificate of the original checkerboard on every component. -/
theorem checkerboardNativeRibbon_planar :
    (checkerboardNativeRibbonSystem input success).planarEulerMeasure = 0 := by
  have base : (eulerComponentSystem (publicCheckerboardRotation input success)
    (publicCheckerboardPair input success)).planarEulerMeasure = 0 := by
    have old := publicCheckerboard_euler input success
    dsimp only at old
    unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
    exact euler_zero old
  calc
    _ = (ribbonBaseSystem (checkerboardRailBaseRotation input success)).planarEulerMeasure := by
      let turn := checkerboardRailBaseRotation input success
      let extra := width input success
      change (variableRibbonSystem turn extra).planarEulerMeasure = (ribbonBaseSystem turn).planarEulerMeasure
      convert variableRibbonSystem_planarEulerMeasure turn extra using 1 <;>
        apply PermutationSystem.planarEulerMeasure_eq_of_instances
    _ = _ := (baseIso input success).planarEulerMeasure_eq.trans base

end SymPlGH.Record
