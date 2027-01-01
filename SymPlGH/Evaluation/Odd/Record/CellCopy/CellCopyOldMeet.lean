module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRangeCmp
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedProjMeet
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable through a word whose range projection is a meet (Section 15)

See Section 15.

* `copyOld_absorb_left`, `copyOld_absorb_right`: the old cable absorbs the transports of the identity of its word;
* `copyOld_meet`: **for words `w ⊆ w'` whose range projection is the meet of those of `w'` and `u`, the old cable
  through `w` is the old cable through `w'` compressed by the transported projection of `u`**:
  `copyOld w = ((Π_u e′) ⊗ 1) copyOld w' (1 ⊗ (e Π_u))`, `Π_u` the range projection of `u` read on the realization
  word of `w` and `e` the identification of the realization words (`copyOld_rangeIn`, `projMeet_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


section MatrixMeet

variable {K Bw Bw' Lx : Type} [Fintype K] [DecidableEq K] [Fintype Bw] [DecidableEq Bw] [Fintype Bw']
  [DecidableEq Bw'] [Fintype Lx] [DecidableEq Lx]

/-- A matrix sandwiched by an idempotent absorbs it on both sides. -/
theorem absorb_of_sandwich {Ow : Matrix ((K × Bw) × Lx) (Lx × (K × Bw)) ℂ} {A : Matrix (K × Bw) (K × Bw) ℂ}
    (s : Ow = (A ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow * ((1 : Matrix Lx Lx ℂ) ⊗ₖ A)) (hA : A * A = A) :
    (A ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow = Ow ∧ Ow * ((1 : Matrix Lx Lx ℂ) ⊗ₖ A) = Ow := by
  constructor
  · conv_lhs => rw [s]
    simp only [← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul, hA]
    exact s.symm
  · conv_lhs => rw [s]
    rw [Matrix.mul_assoc _ ((1 : Matrix Lx Lx ℂ) ⊗ₖ A), ← mul_kronecker_mul, Matrix.one_mul, hA]
    exact s.symm

/-- **The compression of a matrix through a meet of two projections**, at the level of matrices. -/
theorem compress_meet {Ow : Matrix ((K × Bw) × Lx) (Lx × (K × Bw)) ℂ}
    {Ow' : Matrix ((K × Bw') × Lx) (Lx × (K × Bw')) ℂ} {Cmp : Matrix (K × Bw') (K × Bw) ℂ}
    {Cmp' : Matrix (K × Bw) (K × Bw') ℂ} {Tw PA Pu Pw' : Matrix (K × Bw) (K × Bw) ℂ}
    {E : Matrix (K × Bw') (K × Bw) ℂ} {E' : Matrix (K × Bw) (K × Bw') ℂ} {Pm A : Matrix (K × Bw') (K × Bw') ℂ}
    (h0 : Ow = (Cmp' ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ Cmp))
    (h1 : Cmp = E * Tw) (h2 : Cmp' = Tw * E') (q1 : Tw = PA) (qm : PA = Pu * Pw') (qs : PA = Pw' * Pu)
    (q4 : Pw' = E' * Pm * E) (qA : A = Pm) (hEE : E * E' = 1)
    (absL : (A ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow' = Ow') (absR : Ow' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ A) = Ow') :
    Ow = ((Pu * E') ⊗ₖ (1 : Matrix Lx Lx ℂ)) * Ow' * ((1 : Matrix Lx Lx ℂ) ⊗ₖ (E * Pu)) := by
  subst qA
  have r : Cmp = A * (E * Pu) := by
    rw [h1, q1, qs, q4, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul,
      Matrix.mul_assoc]
  have l : Cmp' = (Pu * E') * A := by
    rw [h2, q1, qm, q4, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hEE,
      Matrix.mul_one, ← Matrix.mul_assoc]
  rw [h0, r, l]
  have kr : ((1 : Matrix Lx Lx ℂ) ⊗ₖ (A * (E * Pu))) =
      ((1 : Matrix Lx Lx ℂ) ⊗ₖ A) * ((1 : Matrix Lx Lx ℂ) ⊗ₖ (E * Pu)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have kl : (((Pu * E') * A) ⊗ₖ (1 : Matrix Lx Lx ℂ)) =
      ((Pu * E') ⊗ₖ (1 : Matrix Lx Lx ℂ)) * (A ⊗ₖ (1 : Matrix Lx Lx ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [kr, kl, Matrix.mul_assoc _ _ Ow', absL, ← Matrix.mul_assoc, Matrix.mul_assoc _ Ow', absR]

end MatrixMeet

/-- A passage is its own conjugate by the identities. -/
theorem pass_id_sandwich {Cm : Type*} [Category Cm] [MonoidalCategory Cm] (X U : Cm) (p : X ⊗ U ⟶ U ⊗ X) :
    p = (X ◁ 𝟙 U) ≫ p ≫ (𝟙 U ▷ X) := by
  simp

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.EDagY_cellCopy

/-- The transport of the identity of a word is the transport of the range projection of its realization. -/
theorem copyTransport_id_eq (w : Detectors.Alpha.AWords (FObjY)) :
    (FCTY) (𝟙 w) = copyTransportE Y ((FAlphY).rproj w) :=
  (show copyTransport Y (𝟙 w) = copyTransportE Y ((FAlphY).realize (InducedCategory.Hom.hom (𝟙 w))) from rfl).trans
    (congrArg (copyTransportE Y) ((FAlphY).realize_id w))

/-- **The old cable through a word whose range projection is the meet of those of a word `w'` with a larger range
and a word `u` is the old cable through `w'` compressed by the transported projection of `u`.** -/
theorem strandCopyOld_meet (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (w w' u : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
    (h' : (FAlphY).rword w = (FAlphY).rword u) (hl : (FAlphY).RangeIn w w' h)
    (m : (FAlphY).ProjMeet w w' u h h')
    (hp : p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫
      (rwordCmp Y w' w h.symm ▷ Z)) :
    strandCopyOld Y Z p w =
      ((copyTransportE Y ((FAlphY).projAt w u h') * copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h).symm)) ⊗ₖ
          (1 : Matrix FYw[Z] FYw[Z] ℂ)) * strandCopyOld Y Z p w' *
        ((1 : Matrix FYw[Z] FYw[Z] ℂ) ⊗ₖ
          (copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h)) * copyTransportE Y ((FAlphY).projAt w u h'))) := by
  have h0 := strandCopyOld_rangeIn Y Z p w w' h hl hp
  have h1 := copyTransport_rwordCmp_rangeIn Y w w' h hl
  have h2 := copyTransport_rwordCmp_symm_rangeIn Y w w' h hl
  have q1 := copyTransport_id_eq Y w
  have qm := (congrArg (copyTransportE Y) m).trans (copyTransportE_comp Y ((FAlphY).projAt w w' h)
    ((FAlphY).projAt w u h'))
  have qs := (congrArg (copyTransportE Y) ((FAlphY).projMeet_swap m)).trans
    (copyTransportE_comp Y ((FAlphY).projAt w u h') ((FAlphY).projAt w w' h))
  have q4 := (copyTransportE_comp Y (eqToHom (congrArg (FExtY).wordObj h))
    (((EDagY).adjoint ((FAlphY).rincl w') ≫ (FAlphY).rincl w') ≫ eqToHom (congrArg (FExtY).wordObj h).symm)).trans
    (congrArg (· * copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h)))
      (copyTransportE_comp Y ((EDagY).adjoint ((FAlphY).rincl w') ≫ (FAlphY).rincl w')
        (eqToHom (congrArg (FExtY).wordObj h).symm)))
  have hEE := (copyTransportE_comp Y (eqToHom (congrArg (FExtY).wordObj h).symm)
    (eqToHom (congrArg (FExtY).wordObj h))).symm.trans
    ((congrArg (copyTransportE Y) (eqToHom_trans _ _)).trans
      ((congrArg (copyTransportE Y) (eqToHom_refl _ _)).trans (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))))
  have s := strandCopyOld_sandwich Y Z p (𝟙 w') (𝟙 w') (pass_id_sandwich _ _ (p w'))
  have qA := copyTransport_id_eq Y w'
  rw [qA] at s
  have hidem := (copyTransportE_comp Y ((FAlphY).rproj w') ((FAlphY).rproj w')).symm.trans
    (congrArg (copyTransportE Y) ((FAlphY).rproj_idem w'))
  have ab := absorb_of_sandwich s hidem
  exact compress_meet h0 h1 h2 q1 qm qs q4 rfl hEE ab.1 ab.2

/-- **The old cable through a word whose range projection is the meet of those of a word `w'` with a larger range
and a word `u` is the old cable through `w'` compressed by the transported projection of `u`.** -/
theorem copyOld_meet (x : Bool) (w w' u : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
    (h' : (FAlphY).rword w = (FAlphY).rword u) (hl : (FAlphY).RangeIn w w' h)
    (m : (FAlphY).ProjMeet w w' u h h') :
    copyOld Y x w =
      ((copyTransportE Y ((FAlphY).projAt w u h') * copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h).symm)) ⊗ₖ
          (1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ)) * copyOld Y x w' *
        ((1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ) ⊗ₖ
          (copyTransportE Y (eqToHom (congrArg (FExtY).wordObj h)) * copyTransportE Y ((FAlphY).projAt w u h'))) :=
  by kernel_exact strandCopyOld_meet (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (w := w) (w' := w') (u := u) (h := h) (h' := h') (hl := hl) (m := m) (hp := copyStrandPassF_rangeIn Y x w w' h hl) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
