module

public import SymPlGH.Paper.Section15Lemma1572CellClosings

/-!
# The closed diagrams of the lifts in Lemma 15.71

A map from the empty word to itself is a linear combination of realisable
maps of the lifts. Scalarity of their central elements on the cut is
equivalent to scalarity of the empty-word maps of the cut calculus.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps
open SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CL" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

local notation "LL" => liftL M xfer roots conj keep positive d hpc k
local notation "IW" => IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
local notation "A" => frobRegAlg R

/-- The printed condition on the central elements whose multiplications are maps of the lifts. -/
def ClosedLiftDiagramsScalarOn (e : Fin k → ℂ) : Prop :=
  ∀ z : Fin k → ℂ, RegAlgCentral A z →
    Lf [] z ∈ Submodule.span ℂ {g : Matrix (LL []) (LL []) ℂ | IW g} →
    ∃ c : ℂ, regAlgProd A e z = c • e

local notation "CLS" => ClosedLiftDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc hper R

/-- A realisable generator on the empty word is central multiplication. -/
theorem closedLift_eq_wordLeft {g : Matrix (LL []) (LL []) ℂ} (hg : IW g) :
    ∃ z, RegAlgCentral A z ∧ g = Lf [] z := by
  set T := closedOp M xfer roots conj keep positive d hpc g
  have hTL : ∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T := fun a =>
    closedOp_comm M xfer roots conj keep positive d hpc (hg.2.1 a)
  have hTR : ∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T := fun a => by
    have h2 := hg.2.2.1 a
    rw [wordRight_nil_eq] at h2
    exact closedOp_comm M xfer roots conj keep positive d hpc h2
  obtain ⟨hl, hr⟩ := eq_leftMulR_of_comm (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) hTL hTR
  refine ⟨T *ᵥ (A).unit, hl.symm.trans hr, ?_⟩
  unfold wordLeft
  rw [eq_closedOp_kron M xfer roots conj keep positive d hpc g, ← hl]

/-- Scalarity of the printed closed diagrams gives scalarity in the cut calculus. -/
theorem cutLiftCalc_closedScalars_of_printed {e : Fin k → ℂ} (hdiag : CLS e) :
    ∀ h ∈ (CL e).maps [] [], ∃ c : ℂ, h = c • Lf [] e := by
  intro h hh
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨z, hz, hgz⟩ := closedLift_eq_wordLeft M xfer roots conj keep positive d lxfer hpc hper R hg
    obtain ⟨c, hc⟩ := hdiag z hz (hgz ▸ Submodule.subset_span (s := {g : Matrix (LL []) (LL []) ℂ | IW g}) hg)
    refine ⟨c, ?_⟩
    rw [hgz]
    unfold wordLeft
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R),
      hc, leftMulR_smul', Matrix.smul_kronecker]
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a * c, by rw [smul_smul]⟩

/-- Scalarity of the closed diagrams before and after cutting are equivalent. -/
theorem closedLiftDiagramsScalarOn_iff (e : Fin k → ℂ) :
    CLS e ↔ ∀ h ∈ (CL e).maps [] [], ∃ c : ℂ, h = c • Lf [] e := by
  refine ⟨cutLiftCalc_closedScalars_of_printed M xfer roots conj keep positive d lxfer hpc hper R, ?_⟩
  intro h z _ hz
  have hmem : ∀ g ∈ Submodule.span ℂ {g : Matrix (LL []) (LL []) ℂ | IW g},
      Lf [] e * g ∈ (CL e).maps [] [] := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c ha
  obtain ⟨c, hc⟩ := h _ (hmem _ hz)
  unfold wordLeft at hc
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R)] at hc
  have ht : leftMulR A (regAlgProd A e z) = c • leftMulR A e := by
    ext a b
    simpa [Matrix.kroneckerMap_apply] using congrFun (congrFun hc (a, ())) (b, ())
  have hu := congrArg (fun T => T *ᵥ (A).unit) ht
  rw [Matrix.smul_mulVec, eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R),
    eq_leftMulR_mulVec_unit (frobRegAlg_mul_unit R)] at hu
  exact ⟨c, hu⟩

/-- The two-letter scalar test suffices for the printed closed diagrams. -/
theorem closedLiftDiagramsScalarOn_of_diag (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (hdiag : ClosedDiagramsScalarOn M xfer roots conj keep positive d lxfer hpc R E.e) : CLS E.e :=
  (closedLiftDiagramsScalarOn_iff M xfer roots conj keep positive d lxfer hpc hper R E.e).mpr
    (cutLiftCalc_closedScalars_of_diag M xfer roots conj keep positive d lxfer hpc hper R E hdiag)

/-- Signed coordinates of the cut calculus from the printed closed-diagram condition. -/
def cutSignedCoords_of_printed_closed (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)
    (hdiag : CLS E.e) (hne : E.e ≠ 0) : CutSignedCoords (CL E.e) :=
  let hscalar := cutLiftCalc_closedScalars_of_printed M xfer roots conj keep positive d lxfer hpc hper R hdiag
  (genIsometries M xfer roots conj keep positive d lxfer hpc hper R E).transferCoordsL
    (wordLiftDuals (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E))
    (exists_unitarySuperFibre_genBundle M xfer roots conj keep positive d lxfer hpc hper R E
      (liftDuals_genBundle M xfer roots conj keep positive d lxfer hpc hper R E) hne
      hscalar).choose
    (wordLiftCalc_closedScalars M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc)
      hscalar)
    (wordLiftCalc_e_ne M xfer roots conj keep positive d lxfer hpc hper R E
      (genBundle M xfer roots conj keep positive d hpc) hne)
    (letterClosures_genBundle M xfer roots conj keep positive d lxfer hpc hper R E)

end SymPlGH.Paper.Section15Steps
