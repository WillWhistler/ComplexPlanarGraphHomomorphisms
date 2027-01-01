module

public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreSelector
public import SymPlGH.Evaluation.Odd.Record.PositionCopairLines
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReader

/-!
# Lemma 15.17(b): the centre selector of the further cut

For an action `ρ` of a code `J` and a map `f` from the coordinates of `J` to those of a code `Z`, the action of `Z`
read through `f` has the slices `r_z = Σ_b f(b, z) ρ_b`. At a place `x` of `Z` and a place `j` of `J`, the one-leg
selector `g_(x,j) = m((γ_(J,j) ⊗ γ_(Z,x))(1 ⊗ f^*) cup_J)` (`centreJointSelector`) reads the projection of the label `x`
of `Z` on the range of the projection `Θ_j` of the label `j` of `J`: `P_x Θ_j = (g_(x,j) ⊗ 1) Θ_j`, with `g` acting by
right multiplication (`centreLabel_selector_eq_of`). For codes on their whole spaces and `f` intertwining the passages
of every code through the lines of `J` and `Z`, `g_(x,j)` is central, `L(g) = R(g)` (`centreJointSelector_central_of`).

At the family of (5c), with `Z` the centre acting through the lift of its left insertion into `J` (CA5), both hold
(`centreJointSelector_central`, `centreLabel_selector_eq`): the lift intertwines the passages of every code through the
lines of the two bundles (Lemma 15.57), and the marginal `r_z = Σ_b f(b, z) ρ_b` holds by the definition of the action
of the centre.

Paper: Lemma 15.17(b); Lemma 13.19; Lemma 15.57; (CA5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural actionReader)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The one-leg selector of a family -/

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cs : F.Coords} {k : ℕ}
  (R : Cs.FrameResolution k)

/-- **The one-leg selector** at a place `x` of `Z` and a place `j` of `J`:
`g_(x,j) = m((γ_(J,j) ⊗ γ_(Z,x))(1 ⊗ f^*) cup_J)` for a map `f` from the coordinates of `J` to those of `Z`. -/
def centreJointSelector {sJ sZ : σ} (f : Matrix (F.code sJ).H (F.code sZ).H ℂ) (x : Cs.X sZ) (j : Cs.X sJ) :
    Fin k → ℂ :=
  CentreSelector.g R (Fintype.equivFin (Cs.X sJ) j) (Fintype.equivFin (Cs.X sZ) x) f

/-- **A map intertwining the passages through the lines intertwines the crossings with every code, adjointed**: for
codes on their whole spaces, `T_(t,J)(1 ⊗ f) = (f ⊗ 1) T_(t,Z)` block by block gives
`T_(Z,t)(f^* ⊗ 1) = (1 ⊗ f^*) T_(J,t)`. -/
theorem passNatural_adjoint_of_lineBlocks (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ}
    (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    (h : ∀ t (a c : (F.code t).H), passageBlock (F.T t sJ) a c * f = f * passageBlock (F.T t sZ) a c) (t : σ) :
    MatrixPassNatural (F.T sJ t) (F.T sZ t) fᴴ := by
  have hm : F.T t sJ * ((1 : Matrix (F.code t).H (F.code t).H ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (F.code t).H (F.code t).H ℂ)) * F.T t sZ := by
    ext ⟨y, a⟩ ⟨c, x⟩
    have e := congrFun (congrFun (h t a c) y) x
    simp only [Matrix.mul_apply, passageBlock] at e
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero fun z _ => by
      simp [Matrix.kroneckerMap_apply, hc']) (by simp)]
    rw [Finset.sum_comm, Finset.sum_eq_single a (fun a' _ ha' => Finset.sum_eq_zero fun w _ => by
      simp [Matrix.kroneckerMap_apply, Ne.symm ha']) (by simp)]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one]
    exact e
  have ha := congrArg Matrix.conjTranspose hm
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at ha
  unfold MatrixPassNatural
  rw [T_eq_conjTranspose_of_full hP t sJ, T_eq_conjTranspose_of_full hP t sZ]
  exact ha.symm

/-- **The one-leg selector is central** (Lemmas 15.17 and 13.19): for codes on their whole spaces and a map `f`
intertwining the passages of every code through the lines of `J` and `Z`, `L(g_(x,j)) = R(g_(x,j))`. -/
theorem centreJointSelector_central_of (hP : ∀ s, (F.code s).P = 1) {sJ sZ : σ}
    (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    (h : ∀ t (a c : (F.code t).H), passageBlock (F.T t sJ) a c * f = f * passageBlock (F.T t sZ) a c)
    (x : Cs.X sZ) (j : Cs.X sJ) :
    leftMulM R.toSlotFrame.mul (centreJointSelector R f x j) =
      rightMulM R.toSlotFrame.mul (centreJointSelector R f x j) :=
  CentreSelector.slot_central R _ _ hP f (passNatural_adjoint_of_lineBlocks hP f h)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The selector identity** (Lemma 15.17(b)): for an action `ρ` of `J` and the action of `Z` read through `f`, the
projection of a label `x` of `Z` reads on the range of the projection of a label `j` of `J` as the right multiplication
by the one-leg selector, `P_x Θ_j = (R(g_(x,j)) ⊗ 1) Θ_j`. -/
theorem centreLabel_selector_eq_of {sJ sZ : σ} (f : Matrix (F.code sJ).H (F.code sZ).H ℂ)
    {ρ : Matrix Y ((F.code sJ).H × Y) ℂ} (hρ : (F.code sJ).PlaceAction ρ)
    (hZ : (F.code sZ).PlaceAction (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ))
    (x : Cs.X sZ) (j : Cs.X sJ) :
    R.openedProj sZ (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ) x * R.openedProj sJ ρ j =
      (rightMulM R.toSlotFrame.mul (centreJointSelector R f x j) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        R.openedProj sJ ρ j := by
  have ex : x = (Fintype.equivFin (Cs.X sZ)).symm (Fintype.equivFin (Cs.X sZ) x) := by simp
  have ej : j = (Fintype.equivFin (Cs.X sJ)).symm (Fintype.equivFin (Cs.X sJ) j) := by simp
  have hx := R.openedProj_eq_actionReader hZ (Fintype.equivFin (Cs.X sZ) x)
  have hj := R.openedProj_eq_actionReader hρ (Fintype.equivFin (Cs.X sJ) j)
  rw [← ex] at hx
  rw [← ej] at hj
  rw [hx, hj]
  exact CentreSelector.slot_selector R (Fintype.equivFin (Cs.X sJ) j) (Fintype.equivFin (Cs.X sZ) x) f ρ hρ
    (fun z => placeSlice (actionThrough (K := F.code sZ) (K' := F.code sJ) f ρ) z)
    (fun z => placeSlice_actionThrough f ρ z)

end Generic

/-! ### At the family of (5c): the centre acting through its insertion into `J` -/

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fZ" => centreJLift M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "ρZ" => actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
  (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
  (centreJLift M xfer roots conj keep positive d hpc) ρJ

/-- **The lift of the insertion of the centre into `J`, as a map between the codes of the family.** -/
def centreJLiftJ (lxfer : LocalToFine D period M.X hl hr) :
    Matrix ((Fp).code (Sum.inr (Sum.inr (Sum.inr true)))).H ((Fp).code (Sum.inr (Sum.inr (Sum.inl ())))).H ℂ :=
  fZ

/-- **The selector of the centre is central** (Lemma 15.17(b)): at every numbering of the family of (5c), the one-leg
selector `g_(x,j) = m((γ_(J,j) ⊗ γ_(Z,x))(1 ⊗ f̲^*) cup_J)` of the lift `f̲` of the insertion of the centre into `J`
satisfies `L(g_(x,j)) = R(g_(x,j))`. -/
theorem centreJointSelector_central (lxfer : LocalToFine D period M.X hl hr) (Cs : (Fp).Coords) {k : ℕ}
    (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    leftMulM R.toSlotFrame.mul (centreJointSelector R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) x j) =
      rightMulM R.toSlotFrame.mul
        (centreJointSelector R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) x j) :=
  centreJointSelector_central_of R (partC_code_P M xfer roots conj keep positive d hpc lxfer)
    (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
    (joint_lift_line_natural M xfer roots conj keep positive d lxfer (partCFamily M xfer roots conj keep positive d hpc)
      (Sum.inr (Sum.inl ())) (Sum.inr (Sum.inr true))
      (centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc)) (centreJLiftJ M xfer roots conj keep positive d hpc lxfer)
      (centreJLift_isLift M xfer roots conj keep positive d hpc)) x j

/-- **The selector identity of the centre** (Lemma 15.17(b)): at every numbering of the family of (5c), for a dagger
action `ρ_J` of `J` and the centre acting through it read through the lift of its insertion, the projection `P_x` of a
label of the centre reads on the range of the projection `Θ_j` of a label of `J` as the right multiplication by the
one-leg selector: `P_x Θ_j = (R(g_(x,j)) ⊗ 1) Θ_j`. -/
theorem centreLabel_selector_eq (lxfer : LocalToFine D period M.X hl hr) {Y : Type} [Fintype Y] [DecidableEq Y]
    {ρJ : Matrix Y ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H × Y) ℂ}
    (hJ : (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.PlaceAction ρJ)
    (Cs : (Fp).Coords) {k : ℕ} (R : Cs.FrameResolution k) (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ()))))
    (j : Cs.X (Sum.inr (Sum.inr (Sum.inr true)))) :
    R.openedProj (Sum.inr (Sum.inr (Sum.inl ()))) (ρZ) x * R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ j =
      (rightMulM R.toSlotFrame.mul
          (centreJointSelector R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) x j) ⊗ₖ
            (1 : Matrix Y Y ℂ)) *
        R.openedProj (Sum.inr (Sum.inr (Sum.inr true))) ρJ j :=
  centreLabel_selector_eq_of R (centreJLiftJ M xfer roots conj keep positive d hpc lxfer) hJ
    (bundleCode_placeAction_through hJ (centreJLift_isLift M xfer roots conj keep positive d hpc)
      centreLeftMap_mul centreLeftMap_unit centreLeftMap_frob) x j

end SymPlGH.Paper.Section15Steps
