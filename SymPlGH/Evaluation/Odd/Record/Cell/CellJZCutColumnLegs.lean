module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFreeColumn
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJSupportLegChart
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreChartIncl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMap
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The first position map acts on the comparison legs by the chart of the twisted vacuum (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second; the two legs act by the right action on `Sᵛ` and the left action on `S` at the matching cut),
Lemma 15.17 (the chart of the twisted vacuum).

When the cut range fixes the included centre beside the unit of the second host letter (the (0g) form of the first
position map, `jzCutPosHom = e_Z ρ⁻¹ ((ι ⊗ ι) ⊗ η)`), the position map is `ρ⁻¹ ((e_Z ι) ⊗ η)` as a map of words
(`jzCutPos_eq_free`), and the column `k` of its compressed reading acts on the scaled legs of the chart of the host
letters by the chart of the twisted vacuum read against the column `k` of the code of the centre at the copied pair:
`Σ_y f(y, k) Σ_w E_J(w, y) (s P(w)) = ((c_S s) Σ_b E_Z((t₀, b), k) X_b) ⊗ 1` (`jzCutPos_column_legs`). The free first factor is read at the copied pair (`CellWordCode.embR_codeReadR_freePair`); the cut of the points
returning past the wire twin fixes it (`probeLetters_passBlock_fix`); the moved right leg is the chart
(`supportLeg_jHostChartW`); the inclusion of the vacua carries the chart on the wire twin to the chart of the twisted
vacuum (`hostChartU_leg_eq`); the projection of the code of the centre is absorbed by its isometry.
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
open scoped Kronecker

/-- A centre projection before the right unitor and a tensor with a unit moves into the first factor. -/
theorem rightUnitor_inv_free {C : Type*} [Category C] [MonoidalCategory C] {H P Q : C} (e : H ⟶ H) (ι : H ⟶ P)
    (η : 𝟙_ C ⟶ Q) : e ≫ (ρ_ H).inv ≫ (ι ⊗ₘ η) = (ρ_ H).inv ≫ ((e ≫ ι) ⊗ₘ η) := by
  simp only [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc, comp_whiskerRight, Category.assoc]

/-- **The column of a free first factor through the chart, as the chart of the included vacua** (generic
form): with `A = I Pe`, a cut `B` fixing the columns `Σ_w A(·, w) E(w)`, `R_a = Y_a`,
`X_v = Σ_a I(a, v) Y_a` and `Σ_w Pe(v, w) E(w) = E'(v)`,
`Σ_a (c Σ_a' B(a, a') Σ_w A(a', w) E(w)) (s R_a) = (c s) Σ_v E'(v) X_v`. -/
theorem sum_col_chart {α ν ω m : Type} [Fintype α] [Fintype ν] [Fintype ω] (A : α → ω → ℂ) (I : α → ν → ℂ)
    (Pe : ν → ω → ℂ) (E : ω → ℂ) (E' : ν → ℂ) (B : α → α → ℂ) (R Ya : α → Matrix m m ℂ) (X : ν → Matrix m m ℂ)
    (c s : ℂ) (hB : ∀ a, ∑ a', B a a' * ∑ w, A a' w * E w = ∑ w, A a w * E w) (hA : ∀ a w, A a w = ∑ v, I a v * Pe v w)
    (hR : ∀ a, R a = Ya a) (hX : ∀ v, X v = ∑ a, I a v • Ya a) (hE : ∀ v, ∑ w, Pe v w * E w = E' v) :
    ∑ a, (c * ∑ a', B a a' * ∑ w, A a' w * E w) • (s • R a) = (c * s) • ∑ v, E' v • X v := by
  have h1 : ∀ a, (c * ∑ a', B a a' * ∑ w, A a' w * E w) • (s • R a) = ∑ v, (c * s * (I a v * E' v)) • Ya a := by
    intro a
    rw [hB a, hR a, smul_smul, ← Finset.sum_smul]
    refine congrArg (fun t => t • _) ?_
    simp only [hA, ← hE, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hX v, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- A sum of products with a nonzero scale moved from one factor to the other. -/
theorem sum_scale_split {ι : Type} [Fintype ι] (c : ℂ) (hc : c ≠ 0) (F L : ι → ℂ) :
    ∑ x, F x * L x = ∑ x, (c * F x) * (c⁻¹ * L x) :=
  Finset.sum_congr rfl fun x _ => by rw [mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

/-- A column fixed by a cut, against a common vector. -/
theorem sum_fix_col {α ω : Type} [Fintype α] [Fintype ω] (B : α → α → ℂ) (P : α → ω → ℂ) (E : ω → ℂ) (a : α)
    (hfix : ∀ w, ∑ a', B a a' * P a' w = P a w) :
    ∑ a', B a a' * ∑ w, P a' w * E w = ∑ w, P a w * E w := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_mul, hfix w]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP

/-- **The first position map in the (0g) form is a free input beside the unit** (Lemma 15.17): when the cut range
fixes the included centre beside the unit of the second host letter, `jzCutPos = ρ⁻¹ ((e_Z ι) ⊗ η)`. -/
theorem jzCutPos_eq_free (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (h0g : Y.jzCutPosHom Dm n h = (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫
      (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY)) :
    Y.jzCutPos Dm n h = (ρ_ (HostY).obj).inv ≫ (((zWordCode Y).eOf ≫ (ιP)) ⊗ₘ hostLetterUnit (Y := Y)) := by
  refine InducedCategory.hom_ext ?_
  refine h0g.trans ?_
  kernel_exact rightUnitor_inv_free (zWordCode Y).eOf.hom ((VacY true).ι ⊗ₘ (VacY false).ι) etaY

/-- **The column of the first position map read at the copied pair** (Lemma 15.17): in the (0g)
form, the column `k` of the compressed position map carried by the isometry of the cut range, at the copied pair and
the coordinates `(a, b)` of the two host letters, is
`Σ_x (c_S Σ_a' B_(x t₀)(a, a') Σ_w (e_Z ι)(t₀, a' | t₀, w) E_Z((t₀, w), k)) (c_S⁻¹ η(x)(b))`. -/
theorem jzCutPos_column_t0 (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (h0g : Y.jzCutPosHom Dm n h = (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫
      (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (k : (zWordCode Y).codeR.H)
    (a b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ y, (Y.jCutWordCode Dm n h hs).embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y *
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) y k =
      ∑ x, ((cSY) * ∑ a', passageBlock (cellPairPassMat Y (probeLetters)) x (cellPairPt S) a a' *
        ∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a') (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k) *
        ((cSY)⁻¹ * unitLegL Y (hostLetterUnit (Y := Y)) x b) := by
  have hc : (cSY) ≠ 0 := hostChartScale_ne_zero Y
  have hιP : (ιP).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hg : ((zWordCode Y).eOf ≫ (ιP)).hom ∈ (EActY).actual := (EActY).comp_mem (zWordCode Y).he hιP
  have hη : (hostLetterUnit (Y := Y)).hom ∈ (EActY).actual := hostLetterUnit_actual
  have hf0 := Y.jzCutPos_eq_free Dm n h h0g
  have hef : Y.jzCutPos Dm n h ≫ (Y.jCutCode Dm n h).e = Y.jzCutPos Dm n h :=
    InducedCategory.hom_ext (Y.jzCutPosHom_absorb_right Dm n h)
  have hr : (cellPinProdE Y hw).symm (cellPairPt S, (a, b)) =
      ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b) := by
    rw [Equiv.eq_symm_apply]
    exact jWord_prodE_coord Y hw (cellPairPt S) a b
  have hr' : ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
      (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b) = (cellPairPt S, (cellKeptEquiv Y ((probeLetters) ⊗
        (probeLetters))).symm ((cellAppendEquiv Y (probeLetters) (probeLetters)).symm (a, b))) := rfl
  refine (congrArg (fun x => ∑ y, (Y.jCutWordCode Dm n h hs).embR x y *
    codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) y k) (hr.trans hr')).trans ?_
  have e2 := CellWordCode.embR_codeReadR_freePair (Y.jCutWordCode Dm n h hs) (zWordCode Y) hg hη hf0 hef
    (cellPairPt S) a b k
  kernel_exact e2.trans (sum_scale_split (cSY) hc
    (fun x => ∑ a', passageBlock (cellPairPassMat Y (probeLetters)) x (cellPairPt S) a a' *
      ∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a') (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
        (zWordCode Y).embR (cellPairPt S, w) k)
    (fun x => unitLegL Y (hostLetterUnit (Y := Y)) x b))

/-- **The first position map acts on the scaled legs by the chart of the twisted vacuum**
(Lemma 15.17): in the (0g) form, the column `k` of the compressed position map `f` gives
`Σ_y f(y, k) Σ_w E_J(w, y) (s P(w)) = ((c_S s) Σ_b E_Z((t₀, b), k) X_b) ⊗ 1`, `X` the chart of the twisted vacuum. -/
theorem jzCutPos_column_legs (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (h0g : Y.jzCutPosHom Dm n h = (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫
      (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (s : ℂ) (k : (zWordCode Y).codeR.H) :
    ∑ y, codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) y k •
        ∑ w, (Y.jCutWordCode Dm n h hs).embR w y • (s • cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w)) =
      (((cSY) * s) • ∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
        cellLegRChart Y (hostChartU Y) b) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hιP : (ιP).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hg : ((zWordCode Y).eOf ≫ (ιP)).hom ∈ (EActY).actual := (EActY).comp_mem (zWordCode Y).he hιP
  have hcol := jWordCode_column_legs (Y.jCutWordCode Dm n h hs) hw s
    (fun y => codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) y k)
    (fun x a => (cSY) * ∑ a', passageBlock (cellPairPassMat Y (probeLetters)) x (cellPairPt S) a a' *
        ∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a') (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k) (Y.jzCutPos_column_t0 Dm n h hs h0g hw k)
  have hsum := sum_col_chart
    (fun a w => pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a)
      (cellPairPt S, cellKeptEquiv Y (HostY).obj w))
    (fun a v => pairReadAll Y (ιP) (cellPairPt S, a) (cellPairPt S, v))
    (fun v w => pairReadAll Y (zWordCode Y).eOf (cellPairPt S, v) (cellPairPt S, cellKeptEquiv Y (HostY).obj w))
    (fun w => (zWordCode Y).embR (cellPairPt S, w) k)
    (fun v => (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) k)
    (fun a a' => passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a')
    (fun a => supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)
    (fun a => cellLegRChart Y Y.jHostChartW a) (fun v => cellLegRChart Y (hostChartU Y) v) (cSY) s
    (fun a => sum_fix_col
      (fun a a' => passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a')
      (fun a' w => pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a')
        (cellPairPt S, cellKeptEquiv Y (HostY).obj w))
      (fun w => (zWordCode Y).embR (cellPairPt S, w) k) a
      (fun w => probeLetters_passBlock_fix Y hg a (cellKeptEquiv Y (HostY).obj w)))
    (fun a w => pairReadAll_comp_pin Y (zWordCode Y).he hιP (cellPairPt S) a (cellKeptEquiv Y (HostY).obj w))
    (fun a => supportLeg_jHostChartW Y a)
    (fun v => (hostChartU_leg_eq Y v).trans (Finset.sum_congr rfl fun a _ =>
      congrArg (· • cellLegRChart Y Y.jHostChartW a)
        (congrFun (congrFun (pairReadAll_comp_probeIncl Y hιP) (cellPairPt S, a)) (cellPairPt S, v))))
    (fun v => (zWordCode Y).embR_proj_col (cellPairPt S) v k)
  kernel_exact hcol.trans (congrArg (fun M => M ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) hsum)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
