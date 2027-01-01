module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseAffinePacketRepresented
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseFixedFieldEvaluator
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportPulledBackValue
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseCanonicalPacket
public import Mathlib.Algebra.Module.Pi

/-!
# The value of a printed affine phase packet at any presentation

See Lemma 17.27. The physical affine packet has a constant phase and a represented quadratic packet
on its generator coordinates; the Gaussian evaluator of any presented field sums the latter (`qAffinePacket_value`).
The record fields are presentations of their own index, so the value is stated at every presentation.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Statement SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Bridge
open LinearMap (BilinForm)
open scoped Classical BigOperators

local instance (priority := high) qPacketValueFieldGroup :
    AddCommGroup (ZMod 2) :=
  (inferInstance : Field (ZMod 2)).toDivisionRing.toRing.toAddCommGroup
local instance (priority := high) qPacketValuePiAdd (n : ℕ) :
    AddCommMonoid (Fin n → ZMod 2) :=
  Pi.addCommMonoid
local instance (priority := high) qPacketValuePiModule (n : ℕ) :
    Module (ZMod 2) (Fin n → ZMod 2) :=
  Pi.Function.module (Fin n) (ZMod 2) (ZMod 2)

private theorem coordinateValue_standard_eq_field'
    {K : Type*} [CommRing K]
    {n : ℕ}
    {C : BilinForm (ZMod 2) (Fin n → ZMod 2)}
    (Q : BooleanModFourQuadratic C) (ι : K) :
    BooleanModFourQuadratic.coordinateValue Q ι
      (affineCanonicalBasis n) =
    ∑ free : Fin n → ZMod 2, fourthPhase ι (Q free) := by
  unfold BooleanModFourQuadratic.coordinateValue
  let e : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
    Equiv.piCongrRight fun _ => boolZModTwoEquiv
  apply Fintype.sum_equiv e
  intro bits
  apply congrArg (fun value => fourthPhase ι (Q value))
  have hsum :
      (∑ i, boolToF2 (bits i) • affineCanonicalBasis n i) =
        fun i => boolToF2 (bits i) := by
    funext i
    simp [affineCanonicalBasis, Pi.single_apply]
  rw [hsum]
  funext coordinate
  rfl

/-- **The constant tag and the Gaussian evaluator of the pulled-back packet** at any presentation equal the phase
sum over its printed affine coset. -/
theorem qAffinePacket_value
    {q : ℕ} (P : Presentation q)
    (ι : P.K) (hι : ι ^ 2 = -1)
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
    (offset : List Bool) (generators : List (List Bool))
    (hoffset : offset.length = n)
    (hgenerators : ∀ generator ∈ generators,
      generator.length = n) :
    let output := booleanFullPhaseAffinePacket
      ((booleanMatrixOfFn matrix, List.ofFn phases),
        (offset, generators))
    fourthPhase ι (output.1.val : ZMod 4) *
      SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator
        P ι output.2 =
      ∑ free : Fin generators.length → ZMod 2,
        fourthPhase ι
          (Q (booleanWordVector n offset +
            booleanWordGeneratorLinearMap n generators free)) := by
  obtain ⟨pulledMatrix, pulledPhases, hconstant, hpacket,
      hpulledMatrix, hpulledPhases⟩ :=
    booleanFullPhaseAffinePacketProgram_represented
      C Q matrix phases hmatrix hphases offset generators
        hoffset hgenerators
  rw [booleanFullPhaseAffinePacketProgram_run] at hconstant hpacket
  let pulled := Q.affinePullback
    (booleanWordVector n offset)
    (booleanWordGeneratorLinearMap n generators)
  have hevaluator :=
    SymPlGH.Bridge.Presentation.booleanFullPhaseEvaluator_correct
      P pulled ι hι (affineCanonicalBasis generators.length)
      pulledMatrix pulledPhases
      (by simpa [affineCanonicalBasis, pulled] using hpulledMatrix)
      (by simpa [affineCanonicalBasis, pulled] using hpulledPhases)
  rw [← hpacket] at hevaluator
  dsimp only
  rw [hconstant, phaseFin4_cast, hevaluator,
    coordinateValue_standard_eq_field']
  exact (Q.affinePullback_sum
    (booleanWordVector n offset)
    (booleanWordGeneratorLinearMap n generators)
    ι hι).symm

end SymPlGH.Evaluation.Ordinary
