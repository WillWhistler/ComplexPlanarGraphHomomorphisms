module

public import SymPlGH.Evaluation.Structural.AtomLibrary
public import SymPlGH.Evaluation.Structural.OpenedPointCopy
public import SymPlGH.Evaluation.Structural.OpenedFusionOff

/-!
# The fusion table of the code of the atoms

Lemma 17.15 for the code of the atoms: on every unit component of
the first opening of a code opening datum over the atoms, with as many points as atoms, the opened
projectors satisfy the fusion table `off` with the vacuum label as right unit
(`atom_exists_off`). The readings are those of the atoms (Theorem 17.5), the finite type is the
finite raw type of the code alphabet, and the coproduct copies each opened point.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Tensor.Opening SymPlGH.CompactOpening
open scoped Matrix

/-- The code opening input of the atoms, typed over the passage of the typed family of the atoms. -/
abbrev atomKin {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C)) :
    Structural.CodeOpeningInput (atomFamily D C braidRight braidLeft rays).passage :=
  atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}
    {braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four)}
    {braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ())}
    {rays : CodeTransportRays D C} {coef : EndRailCoefficients D C}
    {transpose : ∀ a, (C.P a)ᵀ ∈ C.code} {ft : Frames.DiagonalFiniteType (codeSelfR D C)}
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))
    (K : CodeOpeningData (atomFamily D C braidRight braidLeft rays)
      (atomKin D C braidRight braidLeft rays coef transpose ft))

/-- The monoidal structure on `K.Opened₁`. -/
local instance afInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance afInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance afInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance afInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

attribute [local instance] strandPairingC

/-- **The fusion table on a unit component of the code of the atoms** (Lemma 17.15). -/
theorem atom_exists_off (h : C.FlatInput)
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      ((codeAlphabet D (codePK C)).read' (X := X) (Y := Y))).Finite)
    (hcard : Fintype.card K.Point = C.s) :
    ∃ out : K.Point → K.Point → K.Point,
      (∀ a b c, c ≠ out a b →
        K.projC χ C.d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ C.d a ⊗ₘ K.projC χ C.d b)) = 0) ∧
      (∀ a, out a K.vac = a) ∧
      (∀ a b, K.projC χ C.d (out a b) ≫ (K.copyC χ copy_mem ≫
        (K.projC χ C.d a ⊗ₘ K.projC χ C.d b)) ≠ 0) ∧
      ∀ c a b, gramRead (K.componentClosedRead χ).toPositiveRead (K.projC χ C.d) (K.copyC χ copy_mem) (c, a, b) =
        if c = out a b then (C.d : ℂ) * ((Fintype.card K.Point : ℂ))⁻¹ else 0 := by
  have hsd : ((Real.sqrt C.d : ℝ) : ℂ) ≠ 0 := sqrt_d_ne_zero C
  have hs : ((C.s : ℕ) : ℂ) = (Fintype.card K.Point : ℂ) := by rw [hcard]
  refine K.exists_off χ (atomCodeLibrary D C braidRight braidLeft rays coef transpose ft copy_mem frt)
    (K.pointCopy χ) (atom_capReading D C braidRight braidLeft rays coef transpose ft) C.d C.d_pos
    (readerAction_of K C.d C.d_pos (atom_readerActionKin D C braidRight braidLeft rays coef transpose ft))
    (unitReading_of K C.d (atom_unitReadingKin D C braidRight braidLeft rays coef transpose ft))
    (openedClosure_of K χ C.d ((Real.sqrt C.d : ℝ) : ℂ) (sqrt_mul_sqrt C.d)
      (atom_closureReading D C braidRight braidLeft rays coef transpose ft))
    (exposedRow_of K χ copy_mem C.d (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹) _
      (by rw [← mul_assoc, mul_inv_cancel₀ hsd, one_mul, hs])
      (atom_exposedReading D C braidRight braidLeft rays coef transpose ft h copy_mem))
    (hcard ▸ atom_vacuumRowReading D C braidRight braidLeft rays coef transpose ft copy_mem h)
    (atom_cupVacuumReading D C braidRight braidLeft rays coef transpose ft h)
    (atom_frobeniusReading D C braidRight braidLeft rays copy_mem)
    (((Real.sqrt C.d : ℝ) : ℂ)⁻¹ * (C.s : ℂ)⁻¹)
    (by rw [← mul_assoc, mul_inv_cancel₀ hsd, one_mul, hs])
    (atom_bentRowReading D C braidRight braidLeft rays coef transpose ft copy_mem h)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
