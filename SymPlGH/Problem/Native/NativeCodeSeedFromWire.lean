module

public import SymPlGH.Problem.Native.NativeCodeProductSeed
public import SymPlGH.Problem.Native.NativeCodeVacuumSeed

/-!
# Placement of the literal code seed on the original shore

The common atom chart supplies the projector and its normalized
algebra maps. The exchange is a placed operator on two pairs in
that same chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount

/-- A neutral identity and the placed exchange complete the seed
palettes on the native two-site code chart. -/
theorem exists_nativeCodeDiagramPlacement_of_neutralWire_withChart
    (anchor : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) (unitRead : CodeDiagramWord.UnitRead S)
    (vacuumRead : CodeDiagramWord.VacuumRead S (fun _ => anchor))
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = anchor then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : UniformNeutralMarkedOperator R side 1 1) (s : P.field.K) (sLive : s ≠ 0)
    (identity : ∀ i j : I, wire.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0)
    (exchange : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 2)
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 2) S.exchange) :
    ∃ L : NativeCodeDiagramPlacement R side 2 embed S,
      (L.inclusion 1).submatrix id (Equiv.funUnique (Fin 1) Atom).symm = C.physicalCodeAtomProbeChart anchor := by
  obtain ⟨projector⟩ := C.exists_nativeCodePairProjector complete anchor
  obtain ⟨mul⟩ := C.exists_nativeCodePairProduct anchor S copyRead complete wire s sLive identity
  obtain ⟨vacuum⟩ := C.exists_nativeCodePairVacuum anchor S vacuumRead line typed complete
  let unit := C.codePairUnitOfNeutralWire anchor S unitRead complete wire s sLive identity
  let J := C.physicalCodeAtomProbeChart anchor
  let L := NativeCodeDiagramPlacement.ofPairInclusion J
    (C.physicalCodeAtomProbeChart_isometry anchor) projector mul unit vacuum exchange
  refine ⟨L,?_⟩
  change Matrix.submatrix (codePairInclusion J 1) id (Equiv.funUnique (Fin 1) Atom).symm = J
  rw [codePairInclusion_one]
  rfl

end SymPlGH.TwoSorted.NativeUniformCodeModel
