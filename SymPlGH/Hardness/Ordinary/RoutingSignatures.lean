module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardScaledSwap
public import SymPlGH.Bridge.Group.GroupCopyConstantSwapRouting
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Routing resources from listed signatures

The crossed test (`crossedTest`) needs, in a plane Holant palette, an
actual seed of the binary `N` and an actual weighted swap
(`FixedActualCSPRoutingResources`). Both are obtained from listed
signatures: a right crossing `[a₀ = a₂][a₁ = a₃]`, a right seed
`[a₀ = a₃][a₁ = a₂] N(a₀, a₁)` and a left binary equality. Two left
equality collars bend a right four-port signature into the standard
two-input, two-output operator without changing its value
(`allRightFourToRectangular`, the construction of
`caiFuScaledAllRightFourToRectangular` on any domain); the crossing then
reads as the unit swap and the seed as the diagonal of `N`.
-/

@[expose] public section

namespace SymPlGH.Hardness.Ordinary.Routing

open SymPlGH SymPlGH.Statement SymPlGH.Diagram SymPlGH.Bridge
open SymPlGH.Problem SymPlGH.Problem.GraphMatrix
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ} {palette : Palette F d}

theorem RoutingSignatures.firstWord :
    Fin.snoc (Fin.init (fun _ : Fin 4 => false))
      (!(fun _ : Fin 4 => false) (Fin.last 3)) =
      ![false, false, false, true] := by
  funext port
  fin_cases port <;> decide
open RoutingSignatures

theorem RoutingSignatures.rotatedWord :
    rotateBoundaryColour ![false, false, false, true] =
      ![true, false, false, false] := by
  funext port
  fin_cases port <;> decide

theorem RoutingSignatures.secondWord :
    Fin.snoc (Fin.init ![true, false, false, false])
      (!((![true, false, false, false] : Fin 4 → Bool) (Fin.last 3))) =
      ![true, false, false, true] := by
  funext port
  fin_cases port <;> decide

theorem RoutingSignatures.finalWord :
    rotateBoundaryColour
      (rotateBoundaryColour
        (rotateBoundaryColour ![true, false, false, true])) =
      PaletteFlagGadget.standardColour 2 2 := by
  funext port
  fin_cases port <;> decide

/-- Bend two ordered right legs through the same left binary equality:
the standard two-input, two-output operator of a right four-port
diagram. -/
noncomputable def allRightFourToRectangular
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (PaletteFlagGadget.standardColour 2 2) :=
  let first := (source.turnLastByCap leftEq).relabelColour firstWord
  let moved := first.rotate.relabelColour rotatedWord
  let second := (moved.turnLastByCap leftEq).relabelColour secondWord
  (second.rotate.rotate.rotate).relabelColour finalWord

/-- The rectangular gadget built from an all-right quaternary boundary has the value of the source. -/
theorem allRightFourToRectangular_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (heq : leftEq.sourceValue = fun bits : Fin 2 → Fin d => if bits 0 = bits 1 then (1 : F) else 0) :
    (allRightFourToRectangular source leftEq).sourceValue = source.sourceValue := by
  let first := (source.turnLastByCap leftEq).relabelColour firstWord
  let moved := first.rotate.relabelColour rotatedWord
  let second := (moved.turnLastByCap leftEq).relabelColour secondWord
  have hfirst : first.sourceValue = (1 : F) • source.sourceValue := by
    dsimp only [first]
    rw [PaletteFormalBoundary.sourceValue_relabelColour]
    exact PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap source leftEq 1 heq
  have hmoved : moved.sourceValue = rotateBoundaryTensorLinear 4 first.sourceValue := by
    dsimp only [moved]
    rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotate]
  have hsecond : second.sourceValue = (1 : F) • moved.sourceValue := by
    dsimp only [second]
    rw [PaletteFormalBoundary.sourceValue_relabelColour]
    exact PaletteFormalBoundary.sourceValue_turnLastByScaledEqualityCap moved leftEq 1 heq
  change ((second.rotate.rotate.rotate).relabelColour finalWord).sourceValue = _
  rw [PaletteFormalBoundary.sourceValue_relabelColour, PaletteFormalBoundary.sourceValue_rotate,
    PaletteFormalBoundary.sourceValue_rotate, PaletteFormalBoundary.sourceValue_rotate, hsecond, hmoved,
    hfirst]
  simp only [one_smul]
  have hrotate := rotateBoundaryTensor_iterate_width 4 source.sourceValue
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq] at hrotate
  exact hrotate

/-- The rectangular gadget built from an all-right quaternary boundary is an allowed actual gadget. -/
theorem allRightFourToRectangular_actual
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftEq : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    (allRightFourToRectangular source leftEq).gadget ∈
      (paletteRectangularGadgetClass palette).allowed 2 2 := by
  let child := allRightFourToRectangular source leftEq
  exact ⟨child.planar, ⟨child.cert, child.word⟩⟩

/-- **Routing resources from three listed signatures**: a right crossing,
a right seed of `N` and a left binary equality give the routing resources
of the binary relation `N`. -/
noncomputable def routingOfSignatures (N : Fin d → Fin d → F)
    (cross : Fin palette.right.length) (hcross : (palette.right.get cross).arity = 4)
    (crossTable : ∀ a : Fin 4 → Fin d, (palette.right.get cross).table (a ∘ Fin.cast hcross) =
      if a 0 = a 2 ∧ a 1 = a 3 then 1 else 0)
    (seed : Fin palette.right.length) (hseed : (palette.right.get seed).arity = 4)
    (seedTable : ∀ a : Fin 4 → Fin d, (palette.right.get seed).table (a ∘ Fin.cast hseed) =
      if a 0 = a 3 ∧ a 1 = a 2 then N (a 0) (a 1) else 0)
    (eq : Fin palette.left.length) (heq : (palette.left.get eq).arity = 2)
    (eqTable : ∀ a : Fin 2 → Fin d, (palette.left.get eq).table (a ∘ Fin.cast heq) =
      if a 0 = a 1 then 1 else 0) :
    FixedActualCSPRoutingResources palette (matrixLanguage N) := by
  let leftEq := PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette false eq 2 heq
  have leftEqValue : leftEq.sourceValue = fun bits : Fin 2 → Fin d =>
      if bits 0 = bits 1 then (1 : F) else 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue_eq palette false eq 2 heq _ eqTable
  let crossing := PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette true cross 4 hcross
  let seeding := PaletteFormalBoundary.paletteCorollaBoundaryAtArity palette true seed 4 hseed
  let swap := allRightFourToRectangular crossing leftEq
  let diag := allRightFourToRectangular seeding leftEq
  have swapMatrix : swap.gadget.operatorMatrix = weightedSwapMatrix (fun _ _ => ((1 : Fˣ) : F)) := by
    ext output input
    change swap.sourceValue (operatorAssignment 2 output input) = _
    rw [allRightFourToRectangular_value crossing leftEq leftEqValue,
      PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue_eq palette true cross 4 hcross _
        crossTable]
    simp only [weightedSwapMatrix]
    have iff : (operatorAssignment 2 output input 0 = operatorAssignment 2 output input 2 ∧
        operatorAssignment 2 output input 1 = operatorAssignment 2 output input 3) ↔
        output = input ∘ Fin.revPerm := by
      constructor
      · rintro ⟨hzero, hone⟩
        change input 0 = output 1 at hzero
        change input 1 = output 0 at hone
        funext port
        fin_cases port
        · exact hone.symm
        · exact hzero.symm
      · intro h
        exact ⟨(congrFun h 1).symm, (congrFun h 0).symm⟩
    by_cases h : output = input ∘ Fin.revPerm
    · rw [ite_eq_left (iff.mpr h), ite_eq_left h, Units.val_one]
    · rw [ite_eq_right (fun hh => h (iff.mp hh)), ite_eq_right h]
  let label₀ : Fin (matrixLanguage N).signatureCount := ⟨0, by simp [matrixLanguage]⟩
  have diagMatrix : diag.gadget.operatorMatrix =
      Matrix.diagonal ((matrixLanguage N).signature label₀) := by
    ext output input
    change diag.sourceValue (operatorAssignment 2 output input) = _
    rw [allRightFourToRectangular_value seeding leftEq leftEqValue,
      PaletteFormalBoundary.paletteCorollaBoundaryAtArity_sourceValue_eq palette true seed 4 hseed _
        seedTable]
    have iff : (operatorAssignment 2 output input 0 = operatorAssignment 2 output input 3 ∧
        operatorAssignment 2 output input 1 = operatorAssignment 2 output input 2) ↔
        output = input := by
      constructor
      · rintro ⟨hzero, hone⟩
        change input 0 = output 0 at hzero
        change input 1 = output 1 at hone
        funext port
        fin_cases port
        · exact hzero.symm
        · exact hone.symm
      · intro h
        subst h
        exact ⟨rfl, rfl⟩
    beta_reduce
    by_cases h : output = input
    · subst h
      rw [ite_eq_left (iff.mpr rfl)]
      change _ = (if output = output then N (output 0) (output 1) else 0)
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right (fun hh => h (iff.mp hh))]
      change (0 : F) = (if output = input then N (output 0) (output 1) else 0)
      rw [ite_eq_right h]
  let seedRes : FixedActualCSPSeedResources palette (matrixLanguage N) :=
    { seed := fun _ => ⟨diag.gadget, allRightFourToRectangular_actual seeding leftEq⟩
      seedMatrix := fun label => by
        have : label = label₀ := Fin.ext (by
          have := label.isLt
          simp [matrixLanguage] at this
          simp [label₀, this])
        subst this
        exact diagMatrix }
  exact FixedActualCSPRoutingResources.ofExactSeedAndConstantSwap palette (matrixLanguage N) seedRes 1
    ⟨swap.gadget, allRightFourToRectangular_actual crossing leftEq⟩ swapMatrix

end SymPlGH.Hardness.Ordinary.Routing
