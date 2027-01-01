module

public import SymPlGH.Evaluation.Frames.CodeStrandReader
public import SymPlGH.Evaluation.Frames.KinWords
public import SymPlGH.Evaluation.Odd.Fine.FineVacuumSlot
public import SymPlGH.Evaluation.Odd.Fine.VacuumPointPass
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Structural.FlatAtoms

/-!
# The passage of the code through the colour wire is natural for its copy and counit (Lemma 17.6)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

section Laws

variable {X U : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]

/-- **Naturality for the product of the carrier is the carrier column law.** -/
theorem carrierMagic_of_mulNatural (P : Matrix (X × U) (U × X) ℂ)
    (h : P * ((1 : Matrix U U ℂ) ⊗ₖ (copyMatrix X)ᴴ) =
      ((copyMatrix X)ᴴ ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage P P) :
    CarrierMagic P := by
  intro u w x a c
  have e := congrFun (congrFun h (x, w)) (u, (a, c))
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, copyMatrix, successiveCarrierPassage_apply] at e
  simp only [passageBlock]
  rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)] at e
  by_cases hac : a = c
  · subst hac
    simpa using e.symm
  · simpa [hac, Ne.symm hac] using e.symm

/-- **Naturality for the counit of the carrier is the row unit.** -/
theorem carrierRowUnit_of_counitNatural (P : Matrix (X × U) (U × X) ℂ)
    (h : ((Matrix.of fun (_ : Unit) (_ : X) => (1 : ℂ)) ⊗ₖ (1 : Matrix U U ℂ)) * P =
      (Matrix.of fun (uw : Unit × U) (vx : U × Unit) => if uw.2 = vx.1 then (1 : ℂ) else 0) *
        ((1 : Matrix U U ℂ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : X) => (1 : ℂ)))) :
    CarrierRowUnit P := by
  intro u w a
  have e := congrFun (congrFun h ((), w)) (u, a)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply] at e
  simp only [passageBlock]
  rw [e]
  by_cases hwu : w = u
  · simp [hwu]
  · simp [hwu, Ne.symm hwu]

/-- Compressing the crossing with the empty word by an isometry. -/
theorem compress_unitSwap {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]
    (ι : Matrix Y K ℂ) (h : ιᴴ * ι = 1) :
    ((1 : Matrix Unit Unit ℂ) ⊗ₖ ιᴴ) *
        (Matrix.of fun (ux : Unit × Y) (xu : Y × Unit) => if ux.2 = xu.1 then (1 : ℂ) else 0) *
        (ι ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      Matrix.of fun (uw : Unit × K) (vx : K × Unit) => if uw.2 = vx.1 then (1 : ℂ) else 0 := by
  ext ⟨u, a⟩ ⟨b, v⟩
  have hi := congrFun (congrFun h a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, RCLike.star_def] at hi
  simpa [Matrix.mul_apply, Fintype.sum_prod_type] using hi

end Laws

namespace CodeOpeningCoordinates

namespace CopyCoordinates

variable {F : Alphabet Unit} {T : Passage F} {Kin : CodeOpeningInput T} (B : CopyCoordinates Kin)

local notation "Ip" => Index F.dim pair
local notation "Is" => Index F.dim strand

/-- Compressing the code legs of the successive passage through two words. -/
theorem compress_successive_words (W₁ W₂ : Word Unit) :
    ((1 : Matrix (Index F.dim W₁ × Index F.dim W₂) (Index F.dim W₁ × Index F.dim W₂) ℂ) ⊗ₖ B.iotaᴴ) *
        successiveCarrierPassage (T.c pair W₁) (T.c pair W₂) *
        (B.iota ⊗ₖ (1 : Matrix (Index F.dim W₁ × Index F.dim W₂) (Index F.dim W₁ × Index F.dim W₂) ℂ)) =
      successiveCarrierPassage (B.wordPass W₁) (B.wordPass W₂) := by
  have nat := MatrixPassNatural.successiveCarrier (B.wordPass_natural W₁) (B.wordPass_natural W₂)
  unfold MatrixPassNatural at nat
  rw [Matrix.mul_assoc, nat, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    B.iota_isometry, Matrix.one_kronecker_one, Matrix.one_mul]

/-- **The passage of the code through the strand is natural for the product of the strand**, when
COPY of the strand is generated. -/
theorem strand_mulNatural
    (hcopy : copyMatrix (Fin (F.dim ())) ∈ F.homSpan strand (.tensor strand strand)) :
    B.wordPass strand * ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ (copyMatrix (Fin (F.dim ())))ᴴ) =
      ((copyMatrix (Fin (F.dim ())))ᴴ ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) *
        successiveCarrierPassage (B.wordPass strand) (B.wordPass strand) := by
  have nat := T.natural_right pair (F.adjoint_mem hcopy)
  rw [successiveCarrier_of_hexForward _ _ _ (T.hexagon_forward pair strand strand)] at nat
  rw [← B.compress_successive_words strand strand]
  unfold wordPass
  calc ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) * T.c pair strand * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ (copyMatrix (Fin (F.dim ())))ᴴ)
      = ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) *
          (T.c pair strand * ((1 : Matrix Ip Ip ℂ) ⊗ₖ (copyMatrix (Fin (F.dim ())))ᴴ)) *
          (B.iota ⊗ₖ (1 : Matrix (Is × Is) (Is × Is) ℂ)) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) *
          (((copyMatrix (Fin (F.dim ())))ᴴ ⊗ₖ (1 : Matrix Ip Ip ℂ)) *
            successiveCarrierPassage (T.c pair strand) (T.c pair strand)) *
          (B.iota ⊗ₖ (1 : Matrix (Is × Is) (Is × Is) ℂ)) := by rw [nat]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]

/-- **The passage of the code through the strand is natural for the counit of the strand**, when
the unit of the strand is generated. -/
theorem strand_counitNatural
    (hunit : (fun (_ : Fin (F.dim ())) (_ : Unit) => (1 : ℂ)) ∈ F.homSpan .empty strand) :
    ((Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ)) ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) *
        B.wordPass strand =
      (Matrix.of fun (uw : Unit × Fin B.k) (vx : Fin B.k × Unit) => if uw.2 = vx.1 then (1 : ℂ) else 0) *
        ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ))) := by
  have hε : (Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ)) ∈ F.homSpan strand .empty := by
    have := F.adjoint_mem hunit
    convert this using 1
    ext u x
    change (1 : ℂ) = star (1 : ℂ)
    simp
  have nat := T.natural_right pair hε
  have hc : T.c pair .empty = Matrix.of fun (ux : Unit × Ip) (xu : Ip × Unit) =>
      if ux.2 = xu.1 then (1 : ℂ) else 0 := by
    ext ⟨u, x⟩ ⟨x', u'⟩
    exact Passage.c_empty_right T pair x x'
  have hJ : ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaᴴ) * T.c pair .empty *
      (B.iota ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      Matrix.of fun (uw : Unit × Fin B.k) (vx : Fin B.k × Unit) => if uw.2 = vx.1 then (1 : ℂ) else 0 := by
    rw [hc]
    exact compress_unitSwap B.iota B.iota_isometry
  unfold wordPass
  calc ((Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ)) ⊗ₖ (1 : Matrix (Fin B.k) (Fin B.k) ℂ)) *
        (((1 : Matrix Is Is ℂ) ⊗ₖ B.iotaᴴ) * T.c pair strand * (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)))
      = ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaᴴ) *
          (((Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ)) ⊗ₖ (1 : Matrix Ip Ip ℂ)) * T.c pair strand) *
          (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)) := by
        simp only [← Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]
    _ = ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaᴴ) *
          (T.c pair .empty * ((1 : Matrix Ip Ip ℂ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ)))) *
          (B.iota ⊗ₖ (1 : Matrix Is Is ℂ)) := by rw [nat]
    _ = (((1 : Matrix Unit Unit ℂ) ⊗ₖ B.iotaᴴ) * T.c pair .empty *
          (B.iota ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
          ((1 : Matrix (Fin B.k) (Fin B.k) ℂ) ⊗ₖ (Matrix.of fun (_ : Unit) (_ : Is) => (1 : ℂ))) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [hJ]

end CopyCoordinates

end CodeOpeningCoordinates

section Atoms

open CodeOpeningCoordinates CodeOpeningCoordinates.CopyCoordinates SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))
  (T : Passage (codeAlphabet D (codePK C))) (laws : CodeSelfLaws D C T)

/-- **The passage of the code of the atoms through the strand has the carrier column law.** -/
theorem atom_strandCarrier_magic (t : Unit) :
    CarrierMagic ((atomCopyCoordinates D C T laws).strandCarrier.pass t) :=
  carrierMagic_of_mulNatural _ ((atomCopyCoordinates D C T laws).strand_mulNatural
    ((codeAlphabet D (codePK C)).gen_mem (Sum.inl StructuralGen.copy)))

/-- **The passage of the code of the atoms through the strand has the row unit.** -/
theorem atom_strandCarrier_rowUnit (t : Unit) :
    CarrierRowUnit ((atomCopyCoordinates D C T laws).strandCarrier.pass t) :=
  carrierRowUnit_of_counitNatural _ ((atomCopyCoordinates D C T laws).strand_counitNatural
    ((codeAlphabet D (codePK C)).gen_mem (Sum.inl StructuralGen.unit)))

end Atoms

end SymPlGH.Evaluation.Frames
