module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAffinePolarRepresented
public import SymPlGH.Complexity.Structured.BooleanFullPhaseAffinePacket
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.Pi

/-!
# Representation of a physical affine phase packet

The physical generator words determine a linear map over `ZMod 2`.
The phase at the offset, translated unary tags and polar cells printed
by the costed machine represent the quadratic phase pulled back along
that map. Width hypotheses refer only to the physically framed words.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) representedAffinePacketFieldGroup :
    AddCommGroup (ZMod 2) :=
  (inferInstance : Field (ZMod 2)).toDivisionRing.toRing.toAddCommGroup
local instance (priority := high) representedAffinePacketPiAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  Pi.addCommMonoid
local instance (priority := high) representedAffinePacketPiModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

/-- Linear field-two map denoted by a physically supplied generator
list. Missing generator coordinates read as zero. -/
noncomputable def booleanWordGeneratorLinearMap
    (n : ℕ) (generators : List (List Bool)) :
    (Fin generators.length → ZMod 2) →ₗ[ZMod 2]
      (Fin n → ZMod 2) where
  toFun free :=
    ∑ coordinate : Fin generators.length,
      free coordinate •
        booleanWordVector n generators[coordinate.val]
  map_add' first second := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' scalar free := by
    simp only [Pi.smul_apply, Finset.smul_sum, smul_smul]
    rfl

/-- The generator linear map sends a basis vector to the corresponding generator. -/
@[simp] theorem booleanWordGeneratorLinearMap_single
    (n : ℕ) (generators : List (List Bool))
    (coordinate : Fin generators.length) :
    booleanWordGeneratorLinearMap n generators
      (Pi.single coordinate 1) =
      booleanWordVector n generators[coordinate.val] := by
  simp [booleanWordGeneratorLinearMap,
    Pi.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem phaseFin4_natCast (tag : Fin 4) :
    phaseFin4 (tag.val : ZMod 4) = tag := by
  fin_cases tag <;> decide

/-- The complete physical output represents the quadratic phase
pulled back along the supplied affine generator map. -/
theorem booleanFullPhaseAffinePacketProgram_represented
    {n : ℕ}
    (C : BilinForm (ZMod 2) (Fin n → ZMod 2))
    (Q : BooleanModFourQuadratic C)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j,
      boolToF2 (matrix i j) =
        C (Pi.single i 1) (Pi.single j 1))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (Pi.single i 1))
    (offset : List Bool)
    (generators : List (List Bool))
    (hoffset : offset.length = n)
    (hgenerators : ∀ generator ∈ generators,
      generator.length = n) :
    ∃ (pulledMatrix : Fin generators.length →
        Fin generators.length → Bool)
      (pulledPhases : Fin generators.length → Fin 4),
      (booleanFullPhaseAffinePacketProgram.run
        ((booleanMatrixOfFn matrix, List.ofFn phases),
          (offset, generators))).1 =
        phaseFin4 (Q (booleanWordVector n offset)) ∧
      (booleanFullPhaseAffinePacketProgram.run
        ((booleanMatrixOfFn matrix, List.ofFn phases),
          (offset, generators))).2 =
        (booleanMatrixOfFn pulledMatrix,
          List.ofFn pulledPhases) ∧
      (∀ i j, boolToF2 (pulledMatrix i j) =
        (BooleanModFourQuadratic.pullbackPolar C
          (booleanWordGeneratorLinearMap n generators))
            (Pi.single i 1) (Pi.single j 1)) ∧
      (∀ i, ((pulledPhases i).val : ZMod 4) =
        (Q.affinePullback (booleanWordVector n offset)
          (booleanWordGeneratorLinearMap n generators))
          (Pi.single i 1)) := by
  let packet : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  let pulledMatrix : Fin generators.length →
      Fin generators.length → Bool :=
    fun i j => booleanFullPhaseAffinePolar
      ((packet, generators[i.val]), generators[j.val])
  let pulledPhases : Fin generators.length → Fin 4 :=
    fun i => booleanFullPhaseAffineUnary
      ((packet, offset), generators[i.val])
  refine ⟨pulledMatrix, pulledPhases, ?_, ?_, ?_, ?_⟩
  · have hbase := booleanFullPhaseAtProgram_represented_list
      C Q matrix phases hmatrix hphases offset hoffset
    rw [booleanFullPhaseAtProgram_run] at hbase
    rw [booleanFullPhaseAffinePacketProgram_run]
    change booleanFullPhaseAt packet offset =
      phaseFin4 (Q (booleanWordVector n offset))
    calc
      booleanFullPhaseAt packet offset =
          phaseFin4
            (((booleanFullPhaseAt packet offset).val : ZMod 4)) :=
        (phaseFin4_natCast _).symm
      _ = _ := congrArg phaseFin4 hbase
  · rw [booleanFullPhaseAffinePacketProgram_run]
    change ((generators.map fun first =>
        generators.map fun second =>
          booleanFullPhaseAffinePolar ((packet, first), second)),
      generators.map fun generator =>
        booleanFullPhaseAffineUnary ((packet, offset), generator)) = _
    apply Prod.ext
    · simp [booleanMatrixOfFn, pulledMatrix,
        ← List.ofFn_getElem_eq_map]
    · simp [pulledPhases, ← List.ofFn_getElem_eq_map]
  · intro i j
    have hi := hgenerators generators[i.val]
      (List.getElem_mem i.isLt)
    have hj := hgenerators generators[j.val]
      (List.getElem_mem j.isLt)
    have h := booleanFullPhaseAffinePolarProgram_represented
      C Q matrix phases hmatrix hphases
      generators[i.val] generators[j.val] hi hj
    rw [booleanFullPhaseAffinePolarProgram_run] at h
    change boolToF2 (booleanFullPhaseAffinePolar
      ((packet, generators[i.val]), generators[j.val])) = _
    rw [h, boolToF2_boolOfF2]
    simp [BooleanModFourQuadratic.pullbackPolar,
      booleanWordGeneratorLinearMap_single]
  · intro i
    have h := booleanFullPhaseAffineUnaryProgram_represented
      C Q matrix phases hmatrix hphases
      offset generators[i.val] hoffset
    rw [booleanFullPhaseAffineUnaryProgram_run] at h
    change ((booleanFullPhaseAffineUnary
      ((packet, offset), generators[i.val])).val : ZMod 4) = _
    rw [h, BooleanModFourQuadratic.affinePullback_apply,
      booleanWordGeneratorLinearMap_single]

end SymPlGH.Bridge
