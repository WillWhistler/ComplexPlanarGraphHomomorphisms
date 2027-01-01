module

public import SymPlGH.Evaluation.Structural.RangeLibrary
public import SymPlGH.Evaluation.Structural.AtomFusionReadings
public import SymPlGH.Evaluation.Ordinary.WordCrossing

@[expose] public section

attribute [local simp] Function.swap

/-!
# The library of the code of the atoms

Section 17 for the code of the atoms. The cabled crossing of any two
words is actual (`actual_crossing`, by the hexagons, from actual letter crossings); the reader,
the product of the code, COPY and the native cup are actual composites of the generators. So
finite raw type of the code alphabet gives the library of 5.2 (`atomCodeLibrary`); for the code
alphabet of a lift it is `liftCode_finiteRawType`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {L : Type} (F : Alphabet L)
  (χ : ∀ ℓ ℓ' : L, Word.Mat F.dim (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)))
  (hχ : ∀ ℓ ℓ', F.Actual (χ ℓ ℓ'))

include hχ in
/-- The crossing of a letter past every word is actual. -/
theorem actual_crossing_letter (ℓ : L) : ∀ Y : Word L, F.Actual (crossing F χ (.letter ℓ) Y)
  | .empty => by
    rw [crossing_letter_empty]
    exact (Alphabet.actual_unitR _).comp (Alphabet.actual_unitL _).adjoint
  | .letter ℓ' => hχ ℓ ℓ'
  | .tensor Y Z => by
    rw [crossing_tensor_right_eq]
    have h := (Alphabet.actual_assoc (.letter ℓ) Y Z).adjoint.comp
      (((actual_crossing_letter ℓ Y).tensor (Alphabet.actual_one Z)).comp
        ((Alphabet.actual_assoc Y (.letter ℓ) Z).comp
          (((Alphabet.actual_one Y).tensor (actual_crossing_letter ℓ Z)).comp
            (Alphabet.actual_assoc Y Z (.letter ℓ)).adjoint)))
    simpa only [Matrix.mul_assoc] using h

include hχ in
/-- **The cabled crossing of two words is actual.** -/
theorem actual_crossing : ∀ X Y : Word L, F.Actual (crossing F χ X Y)
  | .empty, Y => by
    rw [crossing_empty_eq]
    exact (Alphabet.actual_unitL _).comp (Alphabet.actual_unitR _).adjoint
  | .letter ℓ, Y => actual_crossing_letter F χ hχ ℓ Y
  | .tensor X₁ X₂, Y => by
    rw [crossing_tensor_left_eq, ← ofEquiv_adj]
    have h := (Alphabet.actual_assoc X₁ X₂ Y).comp
      (((Alphabet.actual_one X₁).tensor (actual_crossing X₂ Y)).comp
        ((Alphabet.actual_assoc X₁ Y X₂).adjoint.comp
          (((actual_crossing X₁ Y).tensor (Alphabet.actual_one X₂)).comp
            (Alphabet.actual_assoc Y X₁ X₂))))
    simpa only [Matrix.mul_assoc] using h

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

local notation "Fc" => codeAlphabet D (codePK C)

/-- The copy of the code of the atoms is actual. -/
theorem atom_actual_copy :
    (Fc).Actual (X := strand) (Y := .tensor strand strand) (Frames.copyMatrix (Fin n)) :=
  Alphabet.actual_gen (F := Fc) (Sum.inl StructuralGen.copy)

/-- The unit of the code of the atoms is actual. -/
theorem atom_actual_unit : (Fc).Actual (X := .empty) (Y := strand) (unitMatrix (n := n)) :=
  Alphabet.actual_gen (F := Fc) (Sum.inl StructuralGen.unit)

/-- The code projection is actual. -/
theorem atom_actual_code : (Fc).Actual (X := pair) (Y := pair) (codePK C) :=
  Alphabet.actual_gen (F := Fc) (Sum.inr CodeGen.code)

/-- The cup of the code of the atoms is actual. -/
theorem atom_actual_cup :
    (Fc).Actual (X := .empty) (Y := .tensor strand strand) (coevM (Equiv.refl (Fin n))) := by
  have h := (atom_actual_unit D C).comp (atom_actual_copy D C)
  have e := coev_eq (n := n)
  exact e ▸ h

/-- The cap of the code of the atoms is actual. -/
theorem atom_actual_cap :
    (Fc).Actual (X := .tensor strand strand) (Y := .empty) (evM (Equiv.refl (Fin n))) := by
  have h := (atom_actual_copy D C).adjoint.comp (atom_actual_unit D C).adjoint
  have e := ev_eq (n := n)
  exact e ▸ h

/-- The full reader is actual. -/
theorem atom_actual_readerFull :
    (Fc).Actual (X := .tensor pair strand) (Y := strand)
      (readerFull : Matrix (Fin n) ((Fin n × Fin n) × Fin n) ℂ) := by
  rw [readerFull_eq]
  exact (Alphabet.actual_assoc strand strand strand).comp
    (((Alphabet.actual_one strand).tensor (atom_actual_cap D C)).comp (Alphabet.actual_unitR strand))

/-- The code reader is actual. -/
theorem atom_actual_reader : (Fc).Actual (X := .tensor pair strand) (Y := strand) (codeReader C) := by
  unfold codeReader
  exact ((atom_actual_code D C).tensor (Alphabet.actual_one strand)).comp (atom_actual_readerFull D C)

/-- The matrix product on the pair is actual. -/
theorem atom_actual_matProd :
    (Fc).Actual (X := .tensor pair pair) (Y := pair)
      (matProd : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ) := by
  have h := (Alphabet.actual_assoc strand strand pair).comp
    (((Alphabet.actual_one strand).tensor (Alphabet.actual_assoc strand strand strand).adjoint).comp
      (((Alphabet.actual_one strand).tensor ((atom_actual_cap D C).tensor (Alphabet.actual_one strand))).comp
        ((Alphabet.actual_one strand).tensor (Alphabet.actual_unitL strand))))
  have e := matProd_eq (n := n)
  rw [← ofEquiv_adj] at e
  simp only [Matrix.mul_assoc] at e h
  exact e ▸ h

/-- The multiplication of the code of the atoms is actual. -/
theorem atom_actual_mul : (Fc).Actual (X := .tensor pair pair) (Y := pair) (basisMul (codeIso C)) := by
  have h := (((atom_actual_code D C).tensor (atom_actual_code D C)).comp (atom_actual_matProd D C)).smul
    ((Real.sqrt C.d : ℂ))
  have e := basisMul_eq C
  exact e ▸ h

/-- The crossings of words are actual. -/
theorem atom_actual_crossing (X Y : Word Unit) :
    (Fc).Actual (crossing (Fc) (codeCross D (codePK C)) X Y) :=
  actual_crossing (Fc) (codeCross D (codePK C))
    (fun _ _ => Alphabet.actual_gen (F := Fc) (Sum.inl StructuralGen.four)) X Y

end SymPlGH.Evaluation.Structural

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (rays : CodeTransportRays D C) (coef : EndRailCoefficients D C)
    (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) (ft : Frames.DiagonalFiniteType (codeSelfR D C))
    (copy_mem : Frames.copyMatrix (Fin ((codeAlphabet D (codePK C)).dim ())) ∈
      (codeAlphabet D (codePK C)).homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- **The library of 5.2 for the code of the atoms**, from finite raw type of the code alphabet. -/
def atomCodeLibrary
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range
      ((codeAlphabet D (codePK C)).read' (X := X) (Y := Y))).Finite) :
    CodeLibrary (atomFamily D C braidRight braidLeft rays)
      (atomCodeOpeningInput D C braidRight braidLeft rays coef transpose ft) copy_mem :=
  codeLibraryOfActual frt (atom_actual_reader D C) (atom_actual_mul D C) (atom_actual_copy D C)
    (atom_actual_cup D C) (fun X Y => atom_actual_crossing D C X Y)

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
