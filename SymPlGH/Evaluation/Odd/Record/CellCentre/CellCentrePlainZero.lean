module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCodeRowPass
public import SymPlGH.Evaluation.Odd.Record.PlainMarginalFactor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushDiag
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The plain first marginal of the centre on the first shore at the cell (Lemma 15.17)

Lemma 15.17 (the first position map kept by the comparison code), Lemma 15.17 (the turned
action of the centre), Lemma 15.17 (A).

The turned action of the centre, read on the code of the centre, factors through its first passage
(`centreTurnAct_passWc`: `Σ_w E_Z(w, z) A_w = Σ_k N_k S_Z(k, z)`, `N_k = κ Σ_b E_Z((t₀, b), k) X_b`), and the
first position map acts on the scaled legs by the same columns (`jzCutPos_column_legs_cut`), with `κ = λ c_S c` for
`λ = b_J / b_Z` and the scale `c = jScale n / c_S²` of the action of the comparison code. With the passage square of
the normalized marginal `f(y, z) = λ conj(M(z, y))` (`M` the push-forward on a sub-code containing its image), the
host action of the centre is the plain combination of the passed slices of the comparison code:
`(Σ_w E_Z(w, z) A_w) ⊗ 1 = Σ_y f(y, z) Σ_k Q_k (S_J(k, y) ⊗ 1)` (`centre_plain_zero`, by `plain_of_factor`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open ComplexRecordData (codeBlock)
open scoped Kronecker

/-- **The middle of the push-forward on a sub-code containing the image**: for `v vᴴ F = F`,
`Σ_j (λ conj((vᴴ F)ᴴ(k, j))) Σ_w (E v)(w, j) P_w = λ Σ_y F(y, k) Σ_w E(w, y) P_w`. -/
theorem mid_of_push {W H J Z m : Type} [Fintype W] [Fintype H] [Fintype J] (E : Matrix W H ℂ) (v : Matrix H J ℂ)
    (F : Matrix H Z ℂ) (P : W → Matrix m m ℂ) (lam : ℂ) (hvF : v * (vᴴ * F) = F) (k : Z) :
    ∑ j, (lam * star ((vᴴ * F)ᴴ k j)) • ∑ w, (E * v) w j • P w = lam • ∑ y, F y k • ∑ w, E w y • P w := by
  have hEF : ∀ w, ∑ j, (E * v) w j * (vᴴ * F) j k = ∑ y, E w y * F y k := fun w => by
    have e : E * v * (vᴴ * F) = E * F := by rw [Matrix.mul_assoc, hvF]
    have e2 := congrFun (congrFun e w) k
    simp only [Matrix.mul_apply] at e2
    exact e2
  have hL : ∑ j, (lam * star ((vᴴ * F)ᴴ k j)) • ∑ w, (E * v) w j • P w =
      ∑ w, (lam * ∑ j, (E * v) w j * (vᴴ * F) j k) • P w := by
    simp only [Matrix.conjTranspose_apply, star_star, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, Finset.mul_sum]
    refine congrArg (fun t => t • _) ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hR : lam • ∑ y, F y k • ∑ w, E w y • P w = ∑ w, (lam * ∑ y, E w y * F y k) • P w := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul, Finset.mul_sum]
    refine congrArg (fun t => t • _) ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun w _ => by rw [hEF w]

/-- A sum of products beside the identity is the sum of the products of the factors beside the identity. -/
theorem sum_mul_kron_one {ι n m : Type} [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A B : ι → Matrix n n ℂ) :
    (∑ k, A k * B k) ⊗ₖ (1 : Matrix m m ℂ) = ∑ k, (A k ⊗ₖ (1 : Matrix m m ℂ)) * (B k ⊗ₖ (1 : Matrix m m ℂ)) := by
  have e : ∀ k, (A k ⊗ₖ (1 : Matrix m m ℂ)) * (B k ⊗ₖ (1 : Matrix m m ℂ)) = (A k * B k) ⊗ₖ (1 : Matrix m m ℂ) :=
    fun k => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [Finset.sum_congr rfl fun k _ => e k]
  ext a b
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- A scalar factored out beside the identity. -/
theorem smul_kron_scale {n m : Type} [Fintype m] [DecidableEq m] (V : Matrix n n ℂ) (κ l a : ℂ) (h : κ = l * a) :
    (κ • V) ⊗ₖ (1 : Matrix m m ℂ) = l • ((a • V) ⊗ₖ (1 : Matrix m m ℂ)) := by
  rw [h, Matrix.smul_kronecker, Matrix.smul_kronecker, smul_smul]

/-- The scale of the turned action is the scale of the normalized marginal times the scale of the legs. -/
theorem kappa_eq_marginal_scale (κ bZ bJ cS jS : ℂ) (hκ : κ * bZ * cS = 1) (hbJ : bJ = jS⁻¹) (hj : jS ≠ 0) :
    κ = bJ / bZ * (cS * (jS * (cS ^ 2)⁻¹)) := by
  have hbZ : bZ ≠ 0 := fun h0 => by rw [h0] at hκ; simp at hκ
  have hc : cS ≠ 0 := fun h0 => by rw [h0] at hκ; simp at hκ
  rw [hbJ]
  field_simp
  linear_combination hκ

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY

/-- **The plain first marginal of the centre on the first shore at the cell** (Lemma 15.17): for a
sub-code `v` of the comparison code on the cut range containing the image of the first position
map and a passage `S_J` of the sub-code with the square of the normalized marginal `f(y, z) = λ conj(M(z, y))`,
`(Σ_w E_Z(w, z) A_w) ⊗ 1 = Σ_y f(y, z) Σ_k Q_k (S_J(k, y) ⊗ 1)`, `A` the turned action of the centre and `Q` the
action of the sub-code by the scaled legs. -/
theorem centre_plain_zero (hper : 2 < period) (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) {k : ℕ}
    (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)
    (hvF : HMul.hMul (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
      (HMul.hMul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))) =
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (SJ : Matrix (Fin q × Fin k) (Fin k × Fin q) ℂ)
    (hsq : ∀ hJ z, ∑ l, ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b *
        star (Y.cellJZCutPushD Dm n h hs hE Dd l hJ)) •
        codeBlock (passWc Y (zWordCode Y) (centreLetterPasses Y) (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false))) l z =
      ∑ y, ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b * star (Y.cellJZCutPushD Dm n h hs hE Dd z y)) •
        codeBlock SJ hJ y)
    (z : (zWordCode Y).codeR.H) :
    (∑ w, (zWordCode Y).embR w z • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      ∑ y, ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b * star (Y.cellJZCutPushD Dm n h hs hE Dd z y)) •
        ∑ k', (∑ w, (HMul.hMul (Y.jCutWordCode Dm n h hs).embR
          (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)) w k' • ((Y.jScale n * ((cSY) ^ 2)⁻¹) •
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w))) *
          (codeBlock SJ k' y ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  have hj : Y.jScale n ≠ 0 := hs.elim fun t ht => by
    rw [← ht.2]; exact (map_ne_zero _).mpr ht.1
  have hκ := kappa_eq_marginal_scale (centreKappa Y) (zWordCode Y).b (Y.jCutWordCode Dm n h hs).b (cSY)
    (Y.jScale n) (centreKappa_unit Y) rfl hj
  have hr0 : ∀ z', (∑ w, (zWordCode Y).embR w z' • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      ∑ k, ((centreKappa Y • ∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
          cellLegRChart Y (hostChartU Y) b) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (codeBlock (passWc Y (zWordCode Y) (centreLetterPasses Y) (Charged.keptGradeOf period (Charged.chargeOf period
          (Charged.dletter period false Degree.negOne)) (Charged.isKeptD_pairDeg period false))) k z' ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := fun z' =>
    (congrArg (fun M => M ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
      (Y.centreTurnAct_passWc hper (centreKappa Y) z')).trans
      (sum_mul_kron_one _ _)
  have hmid : ∀ kz, (centreKappa Y •
      ∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) kz •
      cellLegRChart Y (hostChartU Y) b) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      ∑ y, ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b * star (Y.cellJZCutPushD Dm n h hs hE Dd kz y)) •
        ∑ w, (HMul.hMul (Y.jCutWordCode Dm n h hs).embR
          (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)) w y • ((Y.jScale n * ((cSY) ^ 2)⁻¹) •
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w)) := by
    intro kz
    have e1 := mid_of_push (Y.jCutWordCode Dm n h hs).embR
      (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))
      (fun w => (Y.jScale n * ((cSY) ^ 2)⁻¹) •
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w))
      ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) hvF kz
    have e2 := Y.jzCutPos_column_legs_cut Dm n h hs hr hm hw (Y.jScale n * ((cSY) ^ 2)⁻¹) kz
    have e3 := e1.trans (congrArg (fun M => ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) • M) e2)
    kernel_exact (smul_kron_scale
      (∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) kz •
      cellLegRChart Y (hostChartU Y) b) (centreKappa Y) ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b)
      ((cSY) * (Y.jScale n * ((cSY) ^ 2)⁻¹)) hκ).trans e3.symm
  kernel_exact plain_of_factor _ SJ _ _ _ _ hr0 hmid hsq z

end RNatCell

end SymPlGH.Evaluation.Odd.Record
