module

public import SymPlGH.Evaluation.Odd.Record.PairTraceTransport
public import SymPlGH.Evaluation.Odd.Codes.CoordGramPlanar
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarR
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPinUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The point actions of a code at the copied pin are coisometric (Lemma 15.17)

Lemma 15.17 (the positive partial trace of the projection onto `J` is `κ` times the pair of
units), Lemma 15.17 (the points act by orthogonal projections, `S` a `*`-representation), Section 15 (the probes
realized isometrically in their wire twin), Lemma 15.17.

Let `J` be a map of the word of two host letters with `z = (μ_C ⊗ μ_C)(C ◁ J ▷ C)(ĉ ⊗ ĉ) = κ (η_C ⊗ η_C)` (the
partial trace through two host cups, `hS3`). On the wire twin `X` of the probes:

* `cellJ_wire_sideCups`: the realization `ι` of the probes carries the cup, intertwines the products (`μ_X` is
  `c_S μ_C` on the range) and the conjugate `J_X = (ι ⊗ ι)† J (ι ⊗ ι)`, so the partial trace of `J_X` through the cups
  `ĉ_X = ĉ (ι ⊗ ι)` is `c_S² κ (η_X ⊗ η_X)`;
* the cups, the product and the unit of `X` have their outputs in the range of the probes, which the return cut of
  the copied pair fixes, so this identity read at the copied pair is the planar contraction of the readings
  (`cellJ_planar`): **`Σ ĉ(u₁, a) ĉ(x₂', v₂) J_X(x₁ x₂ | a x₂') μ(g | u₁, x₁) μ(h | x₂, v₂) = c_S² κ η(g) η(h)`**;
* `cellJ_pointAct_coisometry`: hence, for a code acting at the copied pin by the legs `R̂_a ⊗ L_b` of the chart of the
  host letters, with its range block at the pin the reading of `J_X` and its rows fixed by the pin passage `Q`,
  **`Σ_y Q_y Q_yᴴ = c_S⁴ κ 1`**: the Gram coefficients are the planar contraction (`Q` absorbed by the code), and the
  pair of units acts as `c_S²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {L P A : Type} [Fintype L] [DecidableEq L] [Fintype P] [DecidableEq P]

/-- **The moved right leg of a chart has the adjoint law of the chart**: if `X_aᴴ = Σ_a' c(a, a') X_a'` and the blocks
of the passage are Hermitian, then `R̂_aᴴ = Σ_a' c(a, a') R̂_a'`. -/
theorem supportLeg_conjTranspose (B : Matrix (L × P) (P × L) ℂ) (hmag : CheckerboardBlockProjections B) (t₀ : P)
    (X : A → Matrix L L ℂ) [Fintype A] (c : A → A → ℂ) (hX : ∀ a, (X a)ᴴ = ∑ a', c a a' • X a') (a : A) :
    (supportLeg B t₀ X a)ᴴ = ∑ a', c a a' • supportLeg B t₀ X a' := by
  unfold supportLeg
  rw [Matrix.conjTranspose_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hB : (passageBlock B t₀ s)ᴴ = passageBlock B t₀ s := hmag.hermitian t₀ s
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB, hX a, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- The pair of units of two legs, each acting as `1`, acts as `1` on the product. -/
theorem sum_kron_unit {A₁ A₂ Y₁ Y₂ : Type} [Fintype A₁] [Fintype A₂] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
    [DecidableEq Y₂] (R : A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (u : A₁ → ℂ) (v : A₂ → ℂ)
    (hu : ∑ a, u a • R a = 1) (hv : ∑ b, v b • L b = 1) :
    ∑ z : A₁ × A₂, (u z.1 * v z.2) • (R z.1 ⊗ₖ L z.2) = 1 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ a b, (u a * v b) • (R a ⊗ₖ L b) = (u a • R a) ⊗ₖ (v b • L b) := fun a b => by
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  simp only [e]
  have e2 : ∀ a, ∑ b, (u a • R a) ⊗ₖ (v b • L b) = (u a • R a) ⊗ₖ ∑ b, v b • L b := fun a =>
    (kronecker_sum_coordMid _ _ _).symm
  simp only [e2, hv]
  rw [← sum_kronecker_coordMid, hu, Matrix.one_kronecker_one]

/-- Six sums reordered: `Σ p q r s t w = Σ s p t r q w`. -/
theorem sum_six_cups_reorder {α β γ δ ε ζ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε]
    [Fintype ζ] [AddCommMonoid M] (F : α → β → γ → δ → ε → ζ → M) :
    ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ w, F p q r s t w = ∑ s, ∑ p, ∑ t, ∑ r, ∑ q, ∑ w, F p q r s t w := by
  calc ∑ p, ∑ q, ∑ r, ∑ s, ∑ t, ∑ w, F p q r s t w
      = ∑ p, ∑ q, ∑ s, ∑ r, ∑ t, ∑ w, F p q r s t w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p, ∑ s, ∑ q, ∑ r, ∑ t, ∑ w, F p q r s t w := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ p, ∑ q, ∑ r, ∑ t, ∑ w, F p q r s t w := Finset.sum_comm
    _ = ∑ s, ∑ p, ∑ q, ∑ t, ∑ r, ∑ w, F p q r s t w := Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ p, ∑ t, ∑ q, ∑ r, ∑ w, F p q r s t w := Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ p, ∑ t, ∑ r, ∑ q, ∑ w, F p q r s t w := Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF

/-- **The host product on the two probe letters**, as a map of words. -/
abbrev cellJMulL : (probeLetters) ⊗ (probeLetters) ⟶ (probeLetters) := InducedCategory.homMk (MuCY)

/-- The realization of the probes intertwines the product of the wire twin with `c_S` times the host product. -/
theorem jHostMulW_probeIncl :
    (probeIncl Y ⊗ₘ probeIncl Y) ≫ Y.jHostMulW = ((cSY) • Y.cellJMulL) ≫ probeIncl Y := by
  have a := incl_conj_comp (inclTF) (adjTF) (probeIncl_adjS Y) ((cSY) • (MuCY)) (inclTF)
  have b := congrArg (fun f => ((inclTF) ⊗ₘ (inclTF)) ≫ f) (jHostMulW_hom Y)
  exact InducedCategory.hom_ext (b.trans a)

/-- **The partial trace through the host cups on the two probe letters is the partial trace of the host**: an identity
`z = κ (η_C ⊗ η_C)` of the host letters (`cJCutRange_partialTrace_cell`) is the premise `hS3` of `cellJ_planar`. -/
theorem cellJ_partialTrace_lift (J : Y.jWord ⟶ Y.jWord) (κ : ℂ)
    (h : pairPartialTrace (Fine.twistedUnit (ExtCY).Q (ExtCY).P ≫ (EDagY).adjoint (MuCY)) (MuCY) J.hom =
      κ • ((λ_ (𝟙_ _)).inv ≫ (Fine.twistedUnit (ExtCY).Q (ExtCY).P ⊗ₘ Fine.twistedUnit (ExtCY).Q (ExtCY).P))) :
    pairPartialTrace Y.cellJCupL Y.cellJMulL J =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y))) :=
  InducedCategory.hom_ext h

/-- The realization of the probes intertwines the conjugate of a map of the word of two host letters with the map. -/
theorem probeConj_probeIncl (J : Y.jWord ⟶ Y.jWord) :
    (probeIncl Y ⊗ₘ probeIncl Y) ≫ probeConj Y J = J ≫ (probeIncl Y ⊗ₘ probeIncl Y) :=
  incl_conj_comp (probeIncl Y) ((AWY).adjoint (probeIncl Y)) (probeIncl_iso Y) J (probeIncl Y ⊗ₘ probeIncl Y)

/-- The cup of the wire twin has both legs in the range of the probes. -/
theorem cellJCupW_range : Y.cellJCupW ≫ (probeRange Y ⊗ₘ probeRange Y) = Y.cellJCupW :=
  incl_tensor_range (probeIncl Y) ((AWY).adjoint (probeIncl Y)) (probeIncl_iso Y) Y.cellJCupL

/-- The unit of the wire twin is in the range of the probes. -/
theorem hostWireUnit_range : hostWireUnit Y ≫ probeRange Y = hostWireUnit Y :=
  incl_comp_range (probeIncl Y) ((AWY).adjoint (probeIncl Y)) (probeIncl_iso Y) (hostLetterUnit (Y := Y))

/-- **The partial trace on the wire twin** (Section 15): the realization of the probes carries the partial
trace of `J` through the host cups to the partial trace of its conjugate `J_X` through the cups of the wire twin, with
the product `c_S μ_C`; without the unitor of the unit, `sideCupsBody ĉ_X μ_X J_X = c_S² κ sideUnits η_X`. -/
theorem cellJ_wire_sideCups (J : Y.jWord ⟶ Y.jWord) (κ : ℂ)
    (hS3 : pairPartialTrace Y.cellJCupL Y.cellJMulL J =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)))) :
    sideCupsBody Y.cellJCupW Y.jHostMulW (probeConj Y J) = ((cSY) * (cSY) * κ) • sideUnits (hostWireUnit Y) :=
  sideCupsBody_transport_unit (probeIncl Y) Y.cellJCupL Y.cellJMulL J Y.jHostMulW (probeConj Y J) (cSY) κ
    (hostLetterUnit (Y := Y)) (jHostMulW_probeIncl Y) (probeConj_probeIncl Y J) hS3

set_option maxHeartbeats 800000 in
/-- **The partial trace of `J_X` read at the copied pair is the planar contraction of the readings**
(Lemma 15.17): `Σ μ(h | x₂, v₂) μ(g | u₁, x₁) J_X(x₁ x₂ | a x₂') ĉ(x₂', v₂) ĉ(u₁, a) = c_S² κ η(h) η(g)`. -/
theorem cellJ_planar (J : Y.jWord ⟶ Y.jWord) (hJ : J.hom ∈ (EActY).actual) (κ : ℂ)
    (hS3 : pairPartialTrace Y.cellJCupL Y.cellJMulL J =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y))))
    (g h : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ x₂, ∑ v₂, ∑ u₁, ∑ x₁, ∑ a, ∑ x₂', jHostMulRd Y h (x₂, v₂) * (jHostMulRd Y g (u₁, x₁) *
      ((cellPtRead Y).rd (probeConj Y J) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) x₁ x₂)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a x₂') * Y.cellJCupWRead x₂' v₂ * Y.cellJCupWRead u₁ a)) =
      ((cSY) * (cSY) * κ) * (pairStateBlock Y (hostWireUnit Y) h * pairStateBlock Y (hostWireUnit Y) g) := by
  have hX : (cellPtRead Y).wire (XW) := xw_wire Y
  have h1 : (cellPtRead Y).wire (𝟙_ (Detectors.Alpha.AWords (LObjY))) := trivial
  have hp : ((cellPtRead Y).pass (XW))ᴴ * (cellPtRead Y).pass (XW) = 1 := cellPairPassMat_unitary' Y (XW)
  have hc : (cellPtRead Y).act Y.cellJCupW := cellJCupW_actual Y
  have hm : (cellPtRead Y).act Y.jHostMulW := jHostMulW_actual Y
  have hE : (cellPtRead Y).act (probeConj Y J) := probeConj_actual Y hJ
  have hη : (cellPtRead Y).act (hostWireUnit Y) := hostWireUnit_actual Y
  have hR : (cellPtRead Y).act (probeRange Y) := probeRange_actual Y
  have hc₁ := fun a b => (cellPtRead Y).rd_fix_of_tensor_fix_left hX hX hR hR hc (cellJCupW_range Y) hp
    (cellPairPt S) (probeRange_cut_fix Y) a b ()
  have hc₂ := fun a b => (cellPtRead Y).rd_fix_of_tensor_fix hX hX hR hR hc (cellJCupW_range Y) hp
    (cellPairPt S) (probeRange_cut_fix Y) (probeRange_cut_fix Y) a b ()
  have hmf := jHostMulW_cut_fix Y
  have hηf := fun a => (cellPtRead Y).rd_fix_of_comp_fix hη hR (hostWireUnit_range Y) (cellPairPt S)
    (probeRange_cut_fix Y) a ()
  have hb := cellJ_wire_sideCups Y J κ hS3
  have hbA : (cellPtRead Y).act (sideCupsBody Y.cellJCupW Y.jHostMulW (probeConj Y J)) := by
    have hcr := (cellPtRead Y).act_whiskerRight h1 hc
    have ha1 := (cellPtRead Y).act_assoc_hom hX hX h1
    have hT : (cellPtRead Y).act ((α_ (XW) (XW) (XW)).inv ≫ (probeConj Y J ▷ (XW)) ≫ (α_ (XW) (XW) (XW)).hom) :=
      (cellPtRead Y).act_comp ((cellPtRead Y).act_assoc_inv hX hX hX)
        ((cellPtRead Y).act_comp ((cellPtRead Y).act_whiskerRight hX hE) ((cellPtRead Y).act_assoc_hom hX hX hX))
    have hin := (cellPtRead Y).act_comp ((cellPtRead Y).act_whiskerLeft hX hc) hT
    exact (cellPtRead Y).act_comp hcr ((cellPtRead Y).act_comp ha1 ((cellPtRead Y).act_comp
      ((cellPtRead Y).act_whiskerLeft hX hin) ((cellPtRead Y).act_comp
        ((cellPtRead Y).act_assoc_inv hX hX ((cellPtRead Y).wire_tensor hX hX))
        ((cellPtRead Y).act_comp ((cellPtRead Y).act_whiskerRight ((cellPtRead Y).wire_tensor hX hX) hm)
          ((cellPtRead Y).act_whiskerLeft hX hm)))))
  have hU : (cellPtRead Y).act (sideUnits (hostWireUnit Y)) :=
    (cellPtRead Y).act_comp ((cellPtRead Y).act_whiskerRight h1 hη) ((cellPtRead Y).act_whiskerLeft hX hη)
  have hsU : ((((cSY) * (cSY) * κ) • sideUnits (hostWireUnit Y)).hom ∈ (EActY).actual) := hb ▸ hbA
  have e1 := (cellPtRead Y).rd_sideCupsBody hX h1 hp (cellPairPt S) () (fun _ => rfl) hc hm hE hc₁ hc₂ hmf g h
  have e2 := (cellPtRead Y).rd_sideUnits hX h1 hp (cellPairPt S) () (fun _ => rfl) hη hηf g h
  have e3 := pairReadAll_smul Y hU hsU (cellPairPt S, (cellPtRead Y).pt (XW) (XW) g h)
    (cellPairPt S, (cellPtRead Y).pt (𝟙_ (Detectors.Alpha.AWords (LObjY))) (𝟙_ (Detectors.Alpha.AWords (LObjY))) () ())
  have e4 := congrArg (fun f => (cellPtRead Y).rd f (cellPairPt S, (cellPtRead Y).pt (XW) (XW) g h)
    (cellPairPt S, (cellPtRead Y).pt (𝟙_ (Detectors.Alpha.AWords (LObjY))) (𝟙_ (Detectors.Alpha.AWords (LObjY))) () ())) hb
  exact e1.symm.trans (e4.trans (e3.trans (congrArg (fun t => ((cSY) * (cSY) * κ) * t) e2)))

/-- **The unit of the legs at the copied pin** (the premise `hυ` of `coordPointAct_herm_of_gram`): the pair of units
`c_S⁻¹ η ⊗ c_S⁻¹ η` acts on `R̂ ⊗ L` as `1`. -/
theorem cellJLegs_unit :
    ∑ z : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)),
      (((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) z.1) * ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) z.2)) •
        (supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) z.1 ⊗ₖ
          cellMidL Y (cellLegL Y Y.jHostChartW) z.2) = 1 :=
  sum_kron_unit (fun a => supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)
    (fun b => cellMidL Y (cellLegL Y Y.jHostChartW) b) (fun a => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) a)
    (fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) (jHostChartW_supportLeg_unit Y (jHostChartW_actual Y))
    (jHostChartW_legL_unit Y (jHostChartW_actual Y))

/-- The cut of the passage of the copied pair through the wire twin is Hermitian. -/
theorem wireTwin_passCut_star (b b' : Fine.wordTy (YB) ((CBaseY) (XW))) :
    star ((cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b b') =
      (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b' b := by
  simp only [PtRead.passCut, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The point actions of a code at the copied pin are coisometric** (Lemma 15.17): for a code acting at the pin
`t₀` by the legs `R̂_a ⊗ L_b` of the chart of the host letters, whose range block at the pin is the reading of the
conjugate `J_X` of a map `J` with partial trace `κ (η_C ⊗ η_C)` and whose rows at the pin are fixed by the pin passage,
`Σ_y Q_y Q_yᴴ = c_S⁴ κ 1`. -/
theorem cellJ_pointAct_coisometry {W H P' : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]
    [Fintype P'] [DecidableEq P'] (J : Y.jWord ⟶ Y.jWord) (hJ : J.hom ∈ (EActY).actual) (κ : ℂ)
    (hS3 : pairPartialTrace Y.cellJCupL Y.cellJMulL J =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y))))
    (i : Matrix W H ℂ) (e : W ≃ (P' × Fine.wordTy (YB) ((CBaseY) (XW))) × Fine.wordTy (YB) ((CBaseY) (XW)))
    (t₀ : P') (A : W → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then
      supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) (e w).1.2 ⊗ₖ
        cellMidL Y (cellLegL Y Y.jHostChartW) (e w).2 else 0)
    (hQi : ∀ a b₁ y, ∑ b, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b₁ b *
      i (e.symm ((t₀, a), b)) y = i (e.symm ((t₀, a), b₁)) y)
    (hEi : ∀ x₁ x₂ a b, ∑ y, i (e.symm ((t₀, x₁), x₂)) y * star (i (e.symm ((t₀, a), b)) y) =
      (cellPtRead Y).rd (probeConj Y J) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) x₁ x₂)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b)) :
    ∑ y, coordPointAct i A y * (coordPointAct i A y)ᴴ =
      ((cSY) * (cSY) * κ * ((cSY) * (cSY))) • (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) := by
  have hc : (cSY) ≠ 0 := left_ne_zero_of_mul (chartScale_sq_ne_zero Y)
  have hχ := jHostChartW_actual Y
  have hμ := jHostMulW_actual Y
  have hR : ∀ a, (supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)ᴴ =
      ∑ a', Y.cellJCupWRead a' a • supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a' :=
    supportLeg_conjTranspose (cellWvB Y) (cellWvB_magic Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW)
      (fun a a' => Y.cellJCupWRead a' a) (cellLegRChart_jHostChartW_adjoint Y)
  have hAd := kronecker_conjTranspose_of_legs
    (fun a => supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)
    (fun b => cellMidL Y (cellLegL Y Y.jHostChartW) b) (fun a a' => Y.cellJCupWRead a' a)
    (fun b b' => ∑ b₁, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b b₁ * Y.cellJCupWRead b₁ b')
    hR (Y.cellMidL_jHostChartW_adjoint)
  have hpl : ∀ g h, ∑ x₁, ∑ x₂, ∑ a, ∑ u₁, ∑ v₂, ∑ x₂', jHostMulRd Y h (x₂, v₂) * (jHostMulRd Y g (u₁, x₁) *
      ((cellPtRead Y).rd (probeConj Y J) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) x₁ x₂)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a x₂') * Y.cellJCupWRead x₂' v₂ * Y.cellJCupWRead u₁ a)) =
      ((cSY) * (cSY) * κ * ((cSY) * (cSY))) * (((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) g) *
        ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) h)) := by
    intro g h
    refine (sum_six_cups_reorder (fun x₂ v₂ u₁ x₁ a x₂' => jHostMulRd Y h (x₂, v₂) * (jHostMulRd Y g (u₁, x₁) *
      ((cellPtRead Y).rd (probeConj Y J) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) x₁ x₂)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a x₂') * Y.cellJCupWRead x₂' v₂ * Y.cellJCupWRead u₁ a)))).symm.trans
      ((cellJ_planar Y J hJ κ hS3 g h).trans ?_)
    have hi : (cSY) * (cSY)⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (-((cSY) * (cSY) * κ * (pairStateBlock Y (hostWireUnit Y) g *
      pairStateBlock Y (hostWireUnit Y) h)) * ((cSY) * (cSY)⁻¹ + 1)) * hi
  exact coordPointAct_coisometry_of_planar i e t₀
    (fun a => supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) a)
    (fun b => cellMidL Y (cellLegL Y Y.jHostChartW) b) A hA Y.cellJCupWRead Y.cellJCupWRead
    (fun b₁ b => (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b₁ b) hAd
    (fun c x y => jHostMulRd Y c (x, y)) (fun d b b' => jHostMulRd Y d (b, b'))
    (fun a a' => jHostChartW_supportLeg_mul Y hχ hμ a' a) (fun b b' => jHostChartW_cellMidL_mul_twisted Y hχ hμ b b')
    (wireTwin_passCut_star Y) hQi
    (fun x₁ x₂ a b => (cellPtRead Y).rd (probeConj Y J) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) x₁ x₂)
      (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b)) hEi _
    (fun a => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) a) (fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b)
    hpl (cellJLegs_unit Y)

set_option maxHeartbeats 500000 in
/-- **The point actions of a code of the word of two host letters at the copied pin are coisometric**
(Lemma 15.17): the rows of the code at the pin are fixed by the pin passage (`jWordCode_pin_fix`) and its range
block there is the reading of the conjugate of its range (`jWord_embR_range_prodE`), so with the partial trace
`κ (η_C ⊗ η_C)` of the range, `Σ_y Q_y Q_yᴴ = c_S⁴ κ 1`. -/
theorem cellJWordCode_pointAct_coisometry {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ _ ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u) (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (κ : ℂ) (hS3 : pairPartialTrace Y.cellJCupL Y.cellJMulL e =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y))))
    (A : oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : ∀ w, A w = if w.1 = cellPairPt S then
      supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW) w.2.1 ⊗ₖ
        cellMidL Y (cellLegL Y Y.jHostChartW) w.2.2 else 0) :
    ∑ y, coordPointAct (K.embR.submatrix (cellPinProdE Y hw).symm id) A y *
        (coordPointAct (K.embR.submatrix (cellPinProdE Y hw).symm id) A y)ᴴ =
      ((cSY) * (cSY) * κ * ((cSY) * (cSY))) • (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) := by
  refine cellJ_pointAct_coisometry Y e K.he κ hS3 (K.embR.submatrix (cellPinProdE Y hw).symm id)
    (Equiv.prodAssoc _ _ _).symm (cellPairPt S) A hA (fun a b₁ y => jWordCode_pin_fix Y K hw a b₁ y) ?_
  intro x₁ x₂ a b
  have h := jWord_embR_range_prodE Y K hw (cellPairPt S) (cellPairPt S) (x₁, x₂) (a, b)
  rw [Matrix.mul_apply] at h
  simp only [Equiv.symm_symm, Equiv.prodAssoc_apply]
  simpa only [Matrix.conjTranspose_apply] using h

/-- **The point actions of a code of the word of two host letters, acting by the legs of the chart of the host
letters at its opened word, are coisometric** (Lemma 15.17): `Σ_y Q_y Q_yᴴ = c_S⁴ κ 1` for
`Q_y = Σ_w embR(w, y) A_w`, `A_w` the action of the legs at the pin (`cellPinAct`). -/
theorem cellJWordCode_pinAct_coisometry {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ _ ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u) (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (κ : ℂ) (hS3 : pairPartialTrace Y.cellJCupL Y.cellJMulL e =
      κ • ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ hostLetterUnit (Y := Y)))) :
    ∑ y, coordPointAct K.embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (Equiv.cast (congrArg (openedIdx S) hw) w)) y *
        (coordPointAct K.embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) hw) w)) y)ᴴ =
      ((cSY) * (cSY) * κ * ((cSY) * (cSY))) • (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) := by
  have hχ := jHostChartW_actual Y
  have hre : ∀ y, coordPointAct K.embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
      (Equiv.cast (congrArg (openedIdx S) hw) w)) y =
      coordPointAct (K.embR.submatrix (cellPinProdE Y hw).symm id) (fun x => cellPinAct Y (cellLegR Y Y.jHostChartW)
        (cellLegL Y Y.jHostChartW) (Equiv.cast (congrArg (openedIdx S) hw) ((cellPinProdE Y hw).symm x))) y :=
    fun y => Fintype.sum_equiv (cellPinProdE Y hw) _ _ (fun w => by
      simp only [Matrix.submatrix_apply, id, Equiv.symm_apply_apply])
  simp only [hre]
  exact cellJWordCode_pointAct_coisometry Y K hw κ hS3 _ (fun x =>
    cellPinAct_prodE_of_legSupport Y hw (jRealWord_pair_wire Y) (jRealWord_pair_wire Y)
      (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) (cellLegL_cut Y Y.jHostChartW) (cellLegRChart Y Y.jHostChartW)
      (cellMidR_legR_jHostChartW Y hχ) x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
