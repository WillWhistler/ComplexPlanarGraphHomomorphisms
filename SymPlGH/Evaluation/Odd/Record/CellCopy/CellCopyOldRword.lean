module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNatural
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandRword
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable through a word as the old cable through its ambient word of wires (Section 15)

See Section 15.

* `copyOldPass_sandwich`: at an abstract reading, **for passages with `p U = (Z ◁ f) ≫ p U' ≫ (f' ▷ Z)`, the lift
  passing the frame and then the word `U` is `(T f' ⊗ 1)` after the same through `U'`, after `(1 ⊗ T f)`**;
* `copyOld_sandwich`, `copyOld_rword`: **the old cable of the vacuum lift `x` through a word `w` is the old cable
  through a word `w'` with the same realization word and a unitary realization, compressed by the transports of the
  comparisons**: `copyOld w = (T(w' → w) ⊗ 1) copyOld w' (1 ⊗ T(w → w'))` (`copyStrandPassF_rword`).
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

section Generic

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type)
  [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)] (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) → Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (Lt : ∀ (W : Detectors.Alpha.AWords fa) {u v : Wd}, Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ →
    Matrix (Fin k × (Yt (bw W) × Yt v)) (Fin k × (Yt (bw W) × Yt u)) ℂ)
  (Rt : ∀ (W : Detectors.Alpha.AWords fa) {u v : Wd}, Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ →
    Matrix (Fin k × (Yt v × Yt (bw W))) (Fin k × (Yt u × Yt (bw W))) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W), T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) = Lt A' (T h) * Rt B (T g))
  (hten' : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) = Rt B' (T g) * Lt A (T h))
  (hLmul : ∀ (W : Detectors.Alpha.AWords fa) {u v w : Wd} (g : Matrix (Fin k × Yt v) (Fin k × Yt u) ℂ)
    (h : Matrix (Fin k × Yt w) (Fin k × Yt v) ℂ), Lt W h * Lt W g = Lt W (h * g))


include hcomp hten hten' hLmul in
/-- **The old cable of a lift through a word, for passages factoring through a second word**: for
`p U = (Z ◁ f) ≫ p U' ≫ (f' ▷ Z)`, the lift passing the frame and then the transported passage through `U` is
`(T f' ⊗ 1)` after the same through `U'`, after `(1 ⊗ T f)`. -/
theorem copyOldPass_sandwich (Z : Detectors.Alpha.AWords fa) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (Pf : ∀ U, Matrix (Fin k × (Yt (bw Z) × Yt (bw U))) (Yt (bw Z) × (Fin k × Yt (bw U))) ℂ)
    (hPf : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      Pf U' * ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ M) = Lt Z M * Pf U)
    (hRa : ∀ {U U' : Detectors.Alpha.AWords fa} (M : Matrix (Fin k × Yt (bw U')) (Fin k × Yt (bw U)) ℂ),
      (Rt Z M).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) = M ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ))
    {U U' : Detectors.Alpha.AWords fa} (f : U ⟶ U') (f' : U' ⟶ U) (hs : p U = (Z ◁ f) ≫ p U' ≫ (f' ▷ Z)) :
    pairsLetterPass Yt bw T ae Z p U * Pf U =
      (T f' ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) * (pairsLetterPass Yt bw T ae Z p U' * Pf U') *
        ((1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ) ⊗ₖ T f) := by
  have tcomp : ∀ {A B A' B' A'' B'' : Detectors.Alpha.AWords fa} (a : A ⊗ B ⟶ A' ⊗ B') (b : A' ⊗ B' ⟶ A'' ⊗ B''),
      (T (a ≫ b)).submatrix (Prod.map id (ae A'' B'').symm) (Prod.map id (ae A B).symm) =
        (T b).submatrix (Prod.map id (ae A'' B'').symm) (Prod.map id (ae A' B').symm) *
          (T a).submatrix (Prod.map id (ae A' B').symm) (Prod.map id (ae A B).symm) := by
    intro A B A' B' A'' B'' a b
    rw [hcomp]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm) _).symm
  have idm : ∀ {V V' : Detectors.Alpha.AWords fa} (h : V ⟶ V'), T (𝟙 V') * T h = T h := fun h => by
    rw [← hcomp, Category.comp_id]
  have hw : (T (Z ◁ f)).submatrix (Prod.map id (ae Z U').symm) (Prod.map id (ae Z U).symm) =
      Rt U' (T (𝟙 Z)) * Lt Z (T f) := by
    rw [← MonoidalCategory.id_tensorHom, hten']
  have hfz : (T (f' ▷ Z)).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae U' Z).symm) =
      Rt Z (T f') * Lt U' (T (𝟙 Z)) := by
    rw [← MonoidalCategory.tensorHom_id, hten']
  have hentry : (T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) *
      (Rt U' (T (𝟙 Z)) * Lt Z (T (𝟙 U'))) =
        (T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) := by
    rw [← hten', ← tcomp, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have hexit : Lt U' (T (𝟙 Z)) * Rt Z (T (𝟙 U')) *
      (T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) =
        (T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) := by
    rw [← hten, ← tcomp, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  set G' := (T (p U')).submatrix (Prod.map id (ae U' Z).symm) (Prod.map id (ae Z U').symm) with hG'
  have hLg : Lt U' (T (𝟙 Z)) * G' = G' :=
    calc Lt U' (T (𝟙 Z)) * G' = Lt U' (T (𝟙 Z)) * (Lt U' (T (𝟙 Z)) * Rt Z (T (𝟙 U')) * G') := by rw [hexit]
      _ = Lt U' (T (𝟙 Z) * T (𝟙 Z)) * Rt Z (T (𝟙 U')) * G' := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLmul]
      _ = G' := by rw [idm, hexit]
  have hGf : G' * Lt Z (T f) = G' * (Rt U' (T (𝟙 Z)) * Lt Z (T f)) :=
    calc G' * Lt Z (T f) = G' * (Rt U' (T (𝟙 Z)) * Lt Z (T (𝟙 U'))) * Lt Z (T f) := by rw [hentry]
      _ = G' * (Rt U' (T (𝟙 Z)) * Lt Z (T f)) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hLmul, idm]
  have hG : (T (p U)).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm) =
      Rt Z (T f') * G' * Lt Z (T f) :=
    calc (T (p U)).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae Z U).symm)
        = (T (f' ▷ Z)).submatrix (Prod.map id (ae U Z).symm) (Prod.map id (ae U' Z).symm) * G' *
            (T (Z ◁ f)).submatrix (Prod.map id (ae Z U').symm) (Prod.map id (ae Z U).symm) := by
          rw [hs, tcomp, tcomp]
      _ = Rt Z (T f') * (Lt U' (T (𝟙 Z)) * G') * (Rt U' (T (𝟙 Z)) * Lt Z (T f)) := by
          rw [hw, hfz, Matrix.mul_assoc (Rt Z (T f'))]
      _ = Rt Z (T f') * G' * Lt Z (T f) := by
          rw [hLg, Matrix.mul_assoc, ← hGf, ← Matrix.mul_assoc]
  have e : ∀ V : Detectors.Alpha.AWords fa, pairsLetterPass Yt bw T ae Z p V =
      ((T (p V)).submatrix (Prod.map id (ae V Z).symm) (Prod.map id (ae Z V).symm)).submatrix
        (Equiv.prodAssoc _ _ _) id := fun _ => rfl
  rw [e, e, hG, ← hG']
  have s1 := Matrix.submatrix_mul_equiv (Rt Z (T f')) (G' * Lt Z (T f)) (⇑(Equiv.prodAssoc _ _ _))
    (Equiv.prodAssoc _ _ _) id
  have s2 := Matrix.submatrix_mul_equiv G' (Lt Z (T f)) (⇑(Equiv.prodAssoc _ _ _)) (Equiv.refl _) id
  rw [Matrix.mul_assoc (Rt Z (T f')), ← s1, hRa, ← s2]
  show (T f' ⊗ₖ (1 : Matrix (Yt (bw Z)) (Yt (bw Z)) ℂ)) *
      (G'.submatrix (Equiv.prodAssoc _ _ _) id * Lt Z (T f)) * Pf U = _
  rw [Matrix.mul_assoc _ _ (Pf U), Matrix.mul_assoc (G'.submatrix _ _), ← hPf, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (G'.submatrix _ _) (Pf U')]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.EDagY_cellCopy

/-- **The old cable of a strand through a word, for passages factoring through a second word**:
`copyOld U = (T f' ⊗ 1) copyOld U' (1 ⊗ T f)` when the passage of the strand through `U` is
`(X ◁ f) ≫ (passage through U') ≫ (f' ▷ X)`. -/
theorem strandCopyOld_sandwich (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U') (f' : U' ⟶ U)
    (hs : p U = (Z ◁ f) ≫ p U' ≫ (f' ▷ Z)) :
    strandCopyOld Y Z p U = ((FCTY) f' ⊗ₖ (1 : Matrix FYw[Z] FYw[Z] ℂ)) * strandCopyOld Y Z p U' *
      ((1 : Matrix FYw[Z] FYw[Z] ℂ) ⊗ₖ (FCTY) f) := by
  unfold strandCopyOld strandCopyLetterPass
  exact copyOldPass_sandwich (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (copyLTensor Y) (copyRTensor Y) (copyTransport_comp Y) (copyTransport_realize_tensorHom Y)
    (copyTransport_realize_tensorHom' Y) (copyLTensor_mul Y) Z (p)
    (fun U => strandCopyFramePassW Y Z U) (fun M => strandCopyFramePassW_mul_one_kronecker Y Z M)
    (fun M => copyRTensor_submatrix_prodAssoc Y Z M) f f' hs

/-- **The old cable of the vacuum lift through a word, for passages factoring through a second word**:
`copyOld U = (T f' ⊗ 1) copyOld U' (1 ⊗ T f)` when the passage of the strand through `U` is
`(X ◁ f) ≫ (passage through U') ≫ (f' ▷ X)`. -/
theorem copyOld_sandwich (x : Bool) {U U' : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U') (f' : U' ⟶ U)
    (hs : copyStrandPassF Y x U = (FXl[x] ◁ f) ≫ copyStrandPassF Y x U' ≫ (f' ▷ FXl[x])) :
    copyOld Y x U = ((FCTY) f' ⊗ₖ (1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ)) * copyOld Y x U' *
      ((1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ) ⊗ₖ (FCTY) f) :=
  by kernel_exact strandCopyOld_sandwich (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (f := f) (f' := f') (hs := hs) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
