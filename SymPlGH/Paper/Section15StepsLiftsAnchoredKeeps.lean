module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeeps
public import SymPlGH.Paper.Section15StepsStringsTransferIota

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.43 (Q3): realisable projections with a fixed vector passing unchanged

A realisable orthogonal projection `e` on a string of fine classes that fixes a nonzero vector `x₀` which every padded
string passes unchanged commutes with the passages of the string through every padded string: by the mirror form of
the range lemma, applied to the passage compressed to the range of the cut, with the two anchors `x₀` and the seed.

* `keeps_of_anchor_bank`: (Q3) at a wire of any palette, for a unitary passage with the anchor `x₀`;
* `keeps_padded_anchor`: (Q3) at the padded strings, for the cut passages.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section AnchorBank

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)
  {Pr : Presentation q q} (R : ResiduePalette Pr)
  {Tw : Type} [Fintype Tw] [DecidableEq Tw] {len : ℕ} (word : Fin len → Bool) (cur : Fin len → R.PortCurrent)
  (H : Matrix (Fin len → Fin q ⊕ Fin q) Tw ℂ)

/-- **(Q3) at a wire of the palette `R`**: a unitary passage of a string through the wire, realisable in `R`,
passing a nonzero vector `t₀` and a nonzero vector `x₀` of the string unchanged, commutes with a realisable
orthogonal projection on the string that fixes `x₀`. -/
theorem keeps_of_anchor_bank (Mi : BankAdjointData R) (iso : Hᴴ * H = 1)
    (wire : (1 : Matrix Tw Tw ℂ) ∈ R.currentCodeMapBank word word cur cur H H)
    (L : List FineLetter) (finite : (ResidueBoundaryGadget.rays R (operatorContour (stringWord d L) (stringWord d L))).Finite)
    (Cs : Matrix (Tw × stringWire d L) (stringWire d L × Tw) ℂ) (hU : Csᴴ * Cs = 1 ∧ Cs * Csᴴ = 1)
    {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0) (hanc : ∀ s, Cs *ᵥ tensorVec x₀ s = tensorVec s x₀) {t₀ : Tw → ℂ} (ht₀ : t₀ ≠ 0) (htr : Transparent Cs t₀)
    (hmem : Cs ∈ R.currentCodeMapBank (Fin.append (stringWord d L) word) (Fin.append word (stringWord d L))
      (Fin.append 0 cur) (Fin.append cur 0) (orderedProductChart (stringChart d L) H) (orderedProductChart H (stringChart d L)))
    {P : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pᴴ = P) (hPi : P * P = P)
    (hPr : P ∈ R.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hP1 : P *ᵥ x₀ = x₀) : KeepsPart P Cs := by
  have : Nonempty Tw := by
    obtain ⟨t, -⟩ := Function.ne_iff.mp ht₀
    exact ⟨t⟩
  have htr' := passage_transparent_anchor htr
  have back : ∀ v w, Cs *ᵥ v = w → Csᴴ *ᵥ w = v := fun v w h => by
    rw [← h, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]
  have TR : RangeTransport Csᴴ x₀ x₀ P :=
    { unitaryLeft := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.2
      unitaryRight := by rw [Matrix.conjTranspose_conjTranspose]; exact hU.1
      anchor := fun x => back _ _ (hanc x)
      projection := ⟨hPi, hPh⟩
      fixed := hP1 }
  have hmem' := Mi.adjoint_mem hmem
  have fin := finitePowerRays_transportedProjection_of_passage Mi iso (stringChart_isometry d L)
    (stringChart_isometry d L) finite hmem' wire hPr
  have hrange := TR.range_eq_kronecker hx₀ fin
  have hP' := RangeTransport.projection_eq_of_anchor TR hx₀ fin ht₀ (fun a => back _ _ (htr' a))
  rw [hP'] at hrange
  unfold transportedRange at hrange
  rw [Matrix.conjTranspose_conjTranspose] at hrange
  unfold KeepsPart
  calc Cs * (P ⊗ₖ (1 : Matrix Tw Tw ℂ)) = Cs * (Csᴴ * ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs) := by rw [hrange]
    _ = (Cs * Csᴴ) * ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs := by simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Tw Tw ℂ) ⊗ₖ P) * Cs := by rw [hU.2, Matrix.one_mul]

end AnchorBank

section Padded

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LP" => FramedCyclicPresentation.localPalette D period

theorem keeps_padded_anchor (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (L : List FineLetter) {e : Matrix (stringWire d L) (stringWire d L) ℂ} (hr : StringRealisable M d L L e)
    (heh : eᴴ = e) (hei : e * e = e) {x₀ : stringWire d L → ℂ} (hx₀ : x₀ ≠ 0) (hfix : e *ᵥ x₀ = x₀)
    (hpu : PassesUnchanged (stringPass d (finePassOf W) L) (returning (shoreKindCharts M) sort pc (padded T)) x₀) :
    ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ e) *
        (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc (padded T))) =
      (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
          returning (shoreKindCharts M) sort pc (padded T))) *
        (e ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := by
  obtain ⟨Mi⟩ := SymPlGH.Evaluation.Odd.Typed.exists_localComplexMirror C
  let Ad : BankAdjointData LP := ⟨Mi.placement, Mi.edge, Mi.left, Mi.right, conj, keep⟩
  have hc : ∀ b, PassageOnRange (returning (shoreKindCharts M) sort pc (padded T)) (finePassOf W b) :=
    finePassOf_onRange W
  have hQ : (returning (shoreKindCharts M) sort pc (padded T))ᴴ = returning (shoreKindCharts M) sort pc (padded T) ∧
      returning (shoreKindCharts M) sort pc (padded T) * returning (shoreKindCharts M) sort pc (padded T) =
        returning (shoreKindCharts M) sort pc (padded T) := by
    haveI : Nonempty (fineWire d false) := FineCodeData.nonempty d false
    exact (hc false).proj
  have hJ := SymPlGH.Decision.Spaces.Pair.isoMat_spec hQ.1 hQ.2
  set J := SymPlGH.Decision.Spaces.Pair.isoMat (returning (shoreKindCharts M) sort pc (padded T)) with hJdef
  refine keeps_cut_of_compressed d hJ (finePassOf W) hc L ?_
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOf W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := paddedChart M sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (by rw [hJ.2]; exact returning_mem Ad W)
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b) (d.F.chart b) :=
    fun b => SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (d.F.wire b)
  have hempty := SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (emptyWire_mem d)
  have hletter : ∀ b : Bool, u b ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (Fin.append (fun _ : Fin 1 => d.F.shore b) Wc.side)
      (Fin.append Wc.side (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 Wc.current) (Fin.append Wc.current 0)
      (orderedProductChart (d.F.chart b) (Wc.chart * J)) (orderedProductChart (Wc.chart * J) (d.F.chart b)) := by
    intro b
    refine bank_of_table LP (paddedFinePass_mem Ad W b) ?_
    have core : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * u b *
        ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) = finePassOf W b := by
      rw [hu]
      unfold rangeCompressPass
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) * ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
          (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      calc (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
            ((Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) * finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J)) *
            ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ)
          = (returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
              finePassOf W b *
              ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T)) := by
            rw [← e1, ← e2]; simp only [Matrix.mul_assoc]
        _ = finePassOf W b := by
            refine compress_passage_ext fun a a' => ?_
            rw [passageBlock_mul_cut, passageBlock_cut_mul, ((hc b).2.2.1 a a').2, ((hc b).2.2.1 a a').1]
    rw [orderedProductChart_mul_right, orderedProductChart_mul_left, conjTranspose_mul, conjTranspose_kronecker,
      conjTranspose_one, ← core]
    simp only [Matrix.mul_assoc]
    rfl
  have hseed : ∀ b, Transparent (u b) (Jᴴ *ᵥ W.seed) := fun b =>
    compressPass_transparent hJ (hc b) W.seed_mem (finePassOf_seed W b)
  have ht0 : Jᴴ *ᵥ W.seed ≠ 0 := by
    intro h0
    apply W.seed_ne
    rw [← W.seed_mem, ← hJ.2, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hanc : ∀ s, stringPass d u L *ᵥ tensorVec x₀ s = tensorVec s x₀ := by
    intro s
    have hcut := stringPass_cut_eq d hJ (finePassOf W) hc L
    have hQt : returning (shoreKindCharts M) sort pc (padded T) *ᵥ (J *ᵥ s) = J *ᵥ s := by
      calc returning (shoreKindCharts M) sort pc (padded T) *ᵥ (J *ᵥ s) = (J * Jᴴ) *ᵥ (J *ᵥ s) := by rw [hJ.2]
        _ = J *ᵥ s := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hJ.1, Matrix.mul_one]
    have e1 := congrArg (· *ᵥ tensorVec x₀ (J *ᵥ s)) hcut
    simp only at e1
    have hp : stringPass d (finePassOf W) L *ᵥ tensorVec x₀ (J *ᵥ s) = tensorVec (J *ᵥ s) x₀ := hpu _ hQt
    rw [← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, hQt, hp,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      Matrix.mulVec_mulVec s Jᴴ J, hJ.1, Matrix.one_mulVec] at e1

    have hJJ : (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, hJ.1, Matrix.one_mul, Matrix.one_kronecker_one]
    calc stringPass d u L *ᵥ tensorVec x₀ s
        = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ ((J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ
            (stringPass d u L *ᵥ tensorVec x₀ s)) := by rw [Matrix.mulVec_mulVec, hJJ, Matrix.one_mulVec]
      _ = (Jᴴ ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *ᵥ tensorVec (J *ᵥ s) x₀ := by rw [e1]
      _ = tensorVec s x₀ := by
          rw [kronecker_mulVec_tensorVec', Matrix.one_mulVec, Matrix.mulVec_mulVec, hJ.1, Matrix.one_mulVec]
  exact keeps_of_anchor_bank d LP Wc.side Wc.current (Wc.chart * J) Ad isoH wire L
    (C.finite_markedRays_of_rawType finite _) (stringPass d u L)
    (stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L) hx₀ hanc ht0
    (stringPass_transparent_of d u hh hseed L)
    (stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L)
    heh hei hr hfix

end Padded

end SymPlGH.Paper.Section15Steps
