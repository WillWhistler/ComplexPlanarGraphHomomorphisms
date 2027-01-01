module

public import SymPlGH.Paper.Section15StepsSingleLiftsStatements
public import SymPlGH.Paper.Section15StepsLiftsAnchoredKeeps
public import SymPlGH.Paper.Section15StepsLiftsHostUnitGenerates
public import SymPlGH.Paper.Section15StepsLiftsConcatRules
public import SymPlGH.Paper.Section15StepsLiftsPlacesShore
public import SymPlGH.Paper.Section15StepsLiftsPadConj
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeed
public import SymPlGH.Paper.Section15StepsListBanksRange
public import SymPlGH.Paper.Section15StepsLiftsOfMaps
public import SymPlGH.Paper.Section15StepsLiftsPassageOfColumns
public import SymPlGH.Paper.Section15StepsReaderCurrents

/-!
# Section 15.11, Lemma 15.53 ((10i)): the range rule for a single wire, padded

The proof of (15.rangerule) at the padded strings.

* `padA3Het`, `padA3_mul_het`, `het_mul_padA3`, `padGen_anchor`: the padding of a passage carries a map
  `f : 𝒩 ⊗ T → 𝒩 ⊗ T'` that the passages respect.
* `padded_anchor_of_lift`: **the padded form of (15.anchor)**: if `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}` for a map
  `f` that commutes with the two actions, then `c_{X,T'⁺} (1 ⊗ f⁺) = (f⁺ ⊗ 1) c_{X,T⁺}` with
  `f⁺ = C_{T'} (M ⊗ f ⊗ H) C_T^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Ut₀ Lt Ht Xo Tp : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Ut₀] [DecidableEq Ut₀] [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo] [Fintype Tp] [DecidableEq Tp]

/-- `1 ⊗ Z ⊗ 1 : M L U₀ H → M U L H`, for a map `Z : L ⊗ U₀ → U ⊗ L` between two strings. -/
def padA3Het (Z : Matrix (Ut × Lt) (Lt × Ut₀) ℂ) :
    Matrix (Mt × (Ut × (Lt × Ht))) (((Mt × Lt) × Ut₀) × Ht) ℂ :=
  (((1 : Matrix Mt Mt ℂ) ⊗ₖ Z) ⊗ₖ (1 : Matrix Ht Ht ℂ)).submatrix
    ((Equiv.prodCongr (Equiv.refl Mt) (Equiv.prodAssoc Ut Lt Ht)).symm.trans
      (Equiv.prodAssoc Mt (Ut × Lt) Ht).symm)
    (Equiv.prodCongr (Equiv.prodAssoc Mt Lt Ut₀) (Equiv.refl Ht))

theorem padA3_mul_het (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (f : Matrix Ut Ut₀ ℂ) :
    padA3 (Mt := Mt) (Ht := Ht) Y * (((1 : Matrix (Mt × Lt) (Mt × Lt) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ)) =
      padA3Het (Mt := Mt) (Ht := Ht) (Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ f)) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, padA3Het, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]

theorem het_mul_padA3 (Y₀ : Matrix (Ut₀ × Lt) (Lt × Ut₀) ℂ) (f : Matrix Ut Ut₀ ℂ) :
    ((1 : Matrix Mt Mt ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (Lt × Ht) (Lt × Ht) ℂ))) * padA3 (Mt := Mt) (Ht := Ht) Y₀ =
      padA3Het (Mt := Mt) (Ht := Ht) ((f ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y₀) := by
  ext ⟨m, ⟨u, ⟨l, h⟩⟩⟩ ⟨⟨⟨m', l'⟩, u'⟩, h'⟩
  simp only [padA3, padA3Het, Matrix.submatrix_apply, kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.trans_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
    Equiv.refl_apply, Prod.map, Equiv.coe_refl, id, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]

/-- **The padding carries a map that the passages respect**: if `Y (1 ⊗ f) = (f ⊗ 1) Y₀`, then
`padGen C Y (1 ⊗ (1 ⊗ f ⊗ 1)) = padGen (C (1 ⊗ f ⊗ 1)) Y₀`. -/
theorem padGen_anchor (C : Matrix Tp ((Mt × Ut) × Ht) ℂ) (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ)
    (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ) (Y : Matrix (Ut × Lt) (Lt × Ut) ℂ) (Y₀ : Matrix (Ut₀ × Lt) (Lt × Ut₀) ℂ)
    (f : Matrix Ut Ut₀ ℂ) (h : Y * ((1 : Matrix Lt Lt ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Lt Lt ℂ)) * Y₀) :
    padGen C ψ φ Y * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      padGen (C * (((1 : Matrix Mt Mt ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix Ht Ht ℂ))) ψ φ Y₀ := by
  unfold padGen
  rw [Matrix.mul_assoc _ (padA4 φ), ← kron_padA4_hetero]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (padA3 Y), padA3_mul_het, h, ← het_mul_padA3]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (padA2 ψ), padA2_kron_hetero, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

end Generic

section Lift

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : F.Tup sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((F.Tup sort × strType q (padded T)) × Xo) (Xo × (F.Tup sort × strType q (padded T))) ℂ}

/-- **The padded form of (15.anchor) from (15.anchor)**: if `R_{X,T'} (1 ⊗ f) = (f ⊗ 1) R_{X,T}` for a map `f` that
commutes with the two actions, at a place whose legs are idempotent, then the passages of `X` through the padded
strings carry `f⁺ = C_{T'} (M ⊗ f ⊗ H) C_T^*`. -/
theorem padded_anchor_of_lift (Λ : LiftAt K sort pc Xo cX)
    (hMi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hHi : legHs K sort pc * legHs K sort pc = legHs K sort pc) {T T' : List Bool}
    {Rm : Matrix ((F.Tup sort × strType q T) × Λ.L) (Λ.L × (F.Tup sort × strType q T)) ℂ}
    {Rm' : Matrix ((F.Tup sort × strType q T') × Λ.L) (Λ.L × (F.Tup sort × strType q T')) ℂ}
    (hR : IsLiftPassage Λ T Rm) (hR' : IsLiftPassage Λ T' Rm')
    (f : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T) ℂ)
    (hl : ∀ η, f * adjLeft F sort η = adjLeft F sort η * f)
    (hr : ∀ η, f * adjRight F sort (K.strCarrier T) η = adjRight F sort (K.strCarrier T') η * f)
    (hf : Rm' * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ f) = (f ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm) :
    cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ
        (padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * (padConc K sort T)ᴴ)) =
      ((padConc K sort T' * ((legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc) * (padConc K sort T)ᴴ) ⊗ₖ
        (1 : Matrix Xo Xo ℂ)) * cX T := by
  obtain ⟨hφL, hφR, hψL, hψR⟩ := lift_legs Λ hMi hHi
  set C := padConc K sort T with hC
  set C' := padConc K sort T' with hC'
  set W := (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs K sort pc with hW
  set Fk := ((1 : Matrix (F.Tup sort × strType q [true]) (F.Tup sort × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
    (1 : Matrix (F.Tup sort × strType q [false]) (F.Tup sort × strType q [false]) ℂ) with hFk
  set Pl := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T) (F.Tup sort × strType q T) ℂ)) ⊗ₖ
    legHs K sort pc with hPl
  set Pl' := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (F.Tup sort × strType q T') (F.Tup sort × strType q T') ℂ)) ⊗ₖ
    legHs K sort pc with hPl'
  have hPF : Pl' * Fk = W := by
    simp only [hPl', hFk, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hFP : Fk * Pl = W := by
    simp only [hPl, hFk, hW, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hWP : W * Pl = W := by
    simp only [hPl, hW, ← mul_kronecker_mul, Matrix.mul_one, hMi, hHi]
  have hgram := padConc_gram_mul K pc f hl hr
  have hcoi : C' * C'ᴴ = 1 := padConc_coisometry (K := K) (sort := sort) T'
  have hcoi0 : C * Cᴴ = 1 := padConc_coisometry (K := K) (sort := sort) T
  have K1 : C' * W = (C' * W * Cᴴ) * (C * Pl) := by
    calc C' * W = C' * W * Pl := by rw [Matrix.mul_assoc, hWP]
      _ = C' * (C'ᴴ * C' * W) * Pl := by
          rw [← Matrix.mul_assoc C' (C'ᴴ * C'), ← Matrix.mul_assoc C' C'ᴴ, hcoi, Matrix.one_mul]
      _ = C' * (W * (Cᴴ * C)) * Pl := by rw [hgram]
      _ = (C' * W * Cᴴ) * (C * Pl) := by simp only [Matrix.mul_assoc]
  have hpadT := isLiftPassage_padGen Λ hR
  have hpadT' := isLiftPassage_padGen Λ hR'
  have hsrc := padGen_src_legs C' Λ.ψ Λ.φ Rm' (legMs (q := q) sort pc) (legHs K sort pc) hφR hψR
  have hanc := padGen_anchor C' Λ.ψ Λ.φ Rm' Rm f hf
  have main : cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (C' * W)) =
      ((C' * W * Cᴴ) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cX T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ C)) := by
    calc cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (C' * W))
        = cX T' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ C') * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Pl') *
            ((1 : Matrix Xo Xo ℂ) ⊗ₖ Fk) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, oneKron_mul_oneKron_pad, oneKron_mul_oneKron_pad, hPF]
      _ = padGen C' Λ.ψ Λ.φ Rm' * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Fk) := by rw [← hpadT', hsrc]
      _ = padGen (C' * Fk) Λ.ψ Λ.φ Rm := hanc
      _ = padGen (C' * Fk * Pl) Λ.ψ Λ.φ Rm :=
          (padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL).symm
      _ = padGen ((C' * W * Cᴴ) * (C * Pl)) Λ.ψ Λ.φ Rm := by rw [Matrix.mul_assoc C', hFP, ← K1]
      _ = ((C' * W * Cᴴ) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * padGen C Λ.ψ Λ.φ Rm := by
          rw [padGen_mul_conc, padGen_conc_legs _ Λ.ψ Λ.φ Rm (legMs (q := q) sort pc) (legHs K sort pc) hφL hψL]
      _ = _ := by rw [hpadT]
  have e := congrArg (fun A => A * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cᴴ)) main
  simp only [Matrix.mul_assoc, oneKron_mul_oneKron_pad, hcoi0, Matrix.one_kronecker_one, Matrix.mul_one] at e
  rw [Matrix.mul_assoc C']
  exact e

end Lift

section Intertwine

variable {X X₀ D : Type} [Fintype X] [DecidableEq X] [Fintype X₀] [DecidableEq X₀] [Fintype D] [DecidableEq D]

/-- **A map that intertwines two passages carries a transparent vector to a transparent vector.** -/
theorem transparent_of_intertwine (c : Matrix (X × D) (D × X) ℂ) (c₀ : Matrix (X₀ × D) (D × X₀) ℂ)
    (F : Matrix X X₀ ℂ) (h : c * ((1 : Matrix D D ℂ) ⊗ₖ F) = (F ⊗ₖ (1 : Matrix D D ℂ)) * c₀) {v : X₀ → ℂ}
    (hv : Transparent c₀ v) : Transparent c (F *ᵥ v) := by
  intro a a'
  have e : passageBlock c a a' * F = F * passageBlock c₀ a a' := by
    ext t t'
    have k := congrFun (congrFun h (t, a)) (a', t')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] at k
    simpa only [passageBlock, Matrix.mul_apply, Matrix.of_apply] using k
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, hv a a']
  split_ifs <;> simp

end Intertwine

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

/-- **The range lemma at a padded string** (Lemma 13.3): the passage of a string of fine classes through `T⁺`,
cut to the range of `Q`, commutes with a realisable orthogonal projection `E` of `T⁺` below `Q` that fixes a nonzero
vector of the range of `Q` transparent for the passage; the vector `𝟙` of the string is carried across. -/
theorem cutString_comm_of_transparent (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {T : List Bool} (W : FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T))
    (L : List FineLetter) {Ep : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ}
    (hEr : (shoreKindCharts M).Realisable sort (padded T) (padded T) Ep) (hEh : Epᴴ = Ep) (hEE : Ep * Ep = Ep)
    (hQE : returning (shoreKindCharts M) sort pc (padded T) * Ep = Ep) {t : G × strType q (padded T) → ℂ}
    (ht0 : t ≠ 0) (hQt : returning (shoreKindCharts M) sort pc (padded T) *ᵥ t = t) (hEt : Ep *ᵥ t = t)
    (htr : Transparent (stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
      returning (shoreKindCharts M) sort pc (padded T))) t) :
    stringPass d (finePassOf W) L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ
        returning (shoreKindCharts M) sort pc (padded T)) * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Ep) =
      (Ep ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * (stringPass d (finePassOf W) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded T))) := by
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
  set u : ∀ b : Bool, Matrix (_ × fineWire d b) (fineWire d b × _) ℂ := fun b => rangeCompressPass J (finePassOf W b)
    with hu
  have hh : ∀ (b : Bool) (a a' : fineWire d b), (passageBlock (u b) a a')ᴴ = passageBlock (u b) a a' :=
    fun b => compressPass_herm hJ (hc b)
  set Wc := paddedChart M sort T with hWc
  have isoH : (Wc.chart * J)ᴴ * (Wc.chart * J) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wc.chartᴴ, Wc.iso, Matrix.one_mul, hJ.1]
  have projJ : J * Jᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current Wc.chart Wc.chart := by
    rw [hJ.2]; exact returning_mem Ad W
  have wire : (1 : Matrix _ _ ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current
      (Wc.chart * J) (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire projJ
  have hfine : ∀ b : Bool, (1 : Matrix (fineWire d b) (fineWire d b) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (fun _ : Fin 1 => d.F.shore b) (fun _ : Fin 1 => d.F.shore b) 0 0 (d.F.chart b)
        (d.F.chart b) :=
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
      have e1 : (J ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) *
          (Jᴴ ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ)) =
          returning (shoreKindCharts M) sort pc (padded T) ⊗ₖ (1 : Matrix (fineWire d b) (fineWire d b) ℂ) := by
        rw [← Matrix.mul_kronecker_mul, hJ.2, Matrix.one_mul]
      have e2 : ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ J) *
          ((1 : Matrix (fineWire d b) (fineWire d b) ℂ) ⊗ₖ Jᴴ) =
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
  haveI := stringWire_nonempty d L
  set h := stringPass d u L with hhdef
  have hU := stringPass_unitary_of d u hh (fun b => compressPass_unitary hJ (hc b)) L
  have hmem := stringPass_mem_bank d LP Wc.side Wc.current (Wc.chart * J) u hh isoH wire hfine hempty hletter L
  have hcut := stringPass_cut_eq d hJ (finePassOf W) hc L
  -- the compressed vector is transparent
  have hJt : J *ᵥ (Jᴴ *ᵥ t) = t := by rw [Matrix.mulVec_mulVec, hJ.2, hQt]
  have htrh : Transparent h (Jᴴ *ᵥ t) := by
    intro a a'
    have k := htr a a'
    rw [hcut, passageBlock_conjPass] at k
    calc passageBlock h a a' *ᵥ (Jᴴ *ᵥ t) = Jᴴ *ᵥ (J *ᵥ (passageBlock h a a' *ᵥ (Jᴴ *ᵥ t))) := by
          simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hJ.1, Matrix.one_mul]
      _ = Jᴴ *ᵥ ((J * passageBlock h a a' * Jᴴ) *ᵥ t) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by rw [k]; split_ifs <;> first | rfl | exact Matrix.mulVec_zero _ | simp
  -- the unit law
  have hrow := stringPass_rowSum_of d u hh (fun b a => compressPass_rowSum hJ (hc b) a) L
  have second : ∀ a, h *ᵥ tensorVec (fun _ => (1 : ℂ)) a = tensorVec a (fun _ => (1 : ℂ)) := by
    intro a
    have k := passage_unit h hrow a
    show h *ᵥ (fun ij => 1 * a ij.2) = fun ij => a ij.1 * 1
    simp only [one_mul, mul_one]
    exact k
  -- the compressed projection
  have hEQ : Ep * returning (shoreKindCharts M) sort pc (padded T) = Ep := by
    have k := congrArg conjTranspose hQE
    rwa [conjTranspose_mul, hEh, hQ.1] at k
  have hJE : Jᴴ * Ep = Jᴴ * Ep * J * Jᴴ := by rw [Matrix.mul_assoc (Jᴴ * Ep) J Jᴴ, hJ.2, Matrix.mul_assoc, hEQ]
  have hEJ : J * (Jᴴ * Ep * J) = Ep * J := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ.2, hQE]
  have hPi : Jᴴ * Ep * J * (Jᴴ * Ep * J) = Jᴴ * Ep * J := by
    calc Jᴴ * Ep * J * (Jᴴ * Ep * J) = (Jᴴ * Ep * J * Jᴴ) * Ep * J := by simp only [Matrix.mul_assoc]
      _ = Jᴴ * Ep * J := by rw [← hJE, Matrix.mul_assoc Jᴴ Ep Ep, hEE]
  have hPh : (Jᴴ * Ep * J)ᴴ = Jᴴ * Ep * J := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc]
  have hfix : (Jᴴ * Ep * J) *ᵥ (Jᴴ *ᵥ t) = Jᴴ *ᵥ t := by
    rw [Matrix.mulVec_mulVec, ← hJE, ← Matrix.mulVec_mulVec, hEt]
  have TR : RangeTransport h (Jᴴ *ᵥ t) (Jᴴ *ᵥ t) (Jᴴ * Ep * J) :=
    { unitaryLeft := hU.1
      unitaryRight := hU.2
      anchor := fun x => passage_transparent_anchor htrh x
      projection := ⟨hPi, hPh⟩
      fixed := hfix }
  have hη : Jᴴ *ᵥ t ≠ 0 := by
    intro h0; apply ht0; rw [← hJt, h0, Matrix.mulVec_zero]
  have hξ : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := by
    obtain ⟨w⟩ := stringWire_nonempty d L
    intro h0; have := congrFun h0 w; simp at this
  have hQP : Jᴴ * Ep * J ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank Wc.side Wc.side Wc.current Wc.current (Wc.chart * J)
      (Wc.chart * J) :=
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_compress Wc.iso Wc.iso projJ hEr projJ
  have fin := finitePowerRays_transportedProjection_of_passage Ad (stringChart_isometry d L) isoH isoH
    (C.finite_markedRays_of_rawType finite _) hmem (stringWire_one_mem_bank d LP u hfine hempty L) hQP
  have hrange := TR.range_eq_kronecker hη fin
  have hP' := RangeTransport.projection_eq_of_anchor TR hη fin hξ second
  rw [hP'] at hrange
  unfold transportedRange at hrange
  have hcomm : h * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (Jᴴ * Ep * J)) =
      ((Jᴴ * Ep * J) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * h := by
    calc h * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (Jᴴ * Ep * J))
        = h * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (Jᴴ * Ep * J)) * (hᴴ * h) := by
          rw [hU.1, Matrix.mul_one]
      _ = _ := by rw [← hrange]; simp only [Matrix.mul_assoc]
  have e1 : ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Ep) =
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (Jᴴ * Ep * J)) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by
    rw [oneKron_mul_oneKron_pad, oneKron_mul_oneKron_pad]
    exact congrArg (fun X => (1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ X) hJE
  have e2 : (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
      ((Jᴴ * Ep * J) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) =
      (Ep ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hEJ, Matrix.one_mul]
  rw [hcut]
  calc (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * h *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Ep)
      = (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
          (h * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ (Jᴴ * Ep * J))) *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by
        rw [Matrix.mul_assoc _ ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ), e1]
        simp only [Matrix.mul_assoc]
    _ = (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
          (((Jᴴ * Ep * J) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * h) *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by rw [hcomm]
    _ = ((Ep ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
          (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ))) * h *
          ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ Jᴴ) := by
        rw [← Matrix.mul_assoc (J ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)), e2]
    _ = _ := by simp only [Matrix.mul_assoc]; rfl

end Padded

section Assembly

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {n : ℕ} {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **(15.rangerule) from the padding of the projection** (Lemma 15.53, proof): at a place, with the unit `u_E` of the
host transparent for the fine classes (7d), the lift of a single wire satisfies the range rule for `J` and `g`, once
the padding `J⁺ = C (M ⊗ J ⊗ H) C^*` is a realisable idempotent of `T⁺` below `Q`. The vector `𝔱 = g⁺(u_E)` is
transparent for the passage through `T⁺` (the padded form of the hypothesis on `g`), fixed by `J⁺`, and not zero
(`u_E` generates the host); the range lemma gives the padded rule. -/
theorem relRule_of_padded_range (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (hpc : IsPlace M sort pc)
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (hhost : ∀ b : Bool, Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    {b : Bool} (Pw : LiftedString (FP := FP) [(b, false)]) {T : List Bool}
    {J : Matrix (G × strType q T) (G × strType q T) ℂ} {g : Matrix (G × strType q T) G ℂ}
    (hJh : Jᴴ = J) (hJc : ActsCommute M sort T T J) (hg0 : g ≠ 0)
    (hgl : ∀ η, g * listLeft (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * g)
    (hgr : ∀ η, g * listRight (shoreFamily M) sort η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * g)
    (hJg : J * g = g) (hpass : LiftPassesUnchanged Pw T g)
    (hEr : (shoreKindCharts M).Realisable sort (padded T) (padded T)
      (padIdem (K := shoreKindCharts M) (pc := pc) T J))
    (hEE : padIdem (K := shoreKindCharts M) (pc := pc) T J * padIdem (K := shoreKindCharts M) (pc := pc) T J =
      padIdem (K := shoreKindCharts M) (pc := pc) T J)
    (hQE : returning (shoreKindCharts M) sort pc (padded T) * padIdem (K := shoreKindCharts M) (pc := pc) T J =
      padIdem (K := shoreKindCharts M) (pc := pc) T J) :
    relRule Pw T J := by
  obtain ⟨hMi, hHi, hM, hH, -⟩ := isPlace_legs hpc
  obtain ⟨-, -, hHh, -, hMh, -⟩ := isPlace_letterFacts M sort pc hpc
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have hR0 : liftPassage_empty_statement Pw := by
    obtain ⟨lnum, rnum, hsl, hsr, a, b', ha, hb, rfl⟩ := hpc
    exact liftPassage_empty_shore M hsl hsr ha hb Pw
  set e₀ := emptyIns (M := M) (sort := sort) (q := q) with he₀
  set f := g * e₀ᴴ with hf
  have hanc : anchorRule Pw [] T f := anchor_of_passes Pw hR0 g hgl hpass
  have hfl : ∀ η, f * adjLeft (Y := strType q []) (shoreFamily M) sort η = adjLeft (shoreFamily M) sort η * f :=
    fun η => by
      rw [hf, Matrix.mul_assoc, he₀, emptyIns_adjoint_adjLeft, ← Matrix.mul_assoc, hgl, Matrix.mul_assoc]
  have hfr : ∀ η, f * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η =
      adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier T) η * f := fun η => by
    rw [hf, Matrix.mul_assoc, he₀, emptyInsAdj_adjRight, ← Matrix.mul_assoc, hgr, Matrix.mul_assoc]
  have hpad := padded_anchor_of_lift Pw.Λ hMi hHi (Pw.isPass []) (Pw.isPass T) f hfl hfr hanc
  have hgram := padConc_gram_mul (shoreKindCharts M) pc f hfl hfr
  have hcoi0 : padConc (shoreKindCharts M) sort [] * (padConc (shoreKindCharts M) sort [])ᴴ = 1 :=
    padConc_coisometry (K := shoreKindCharts M) (sort := sort) []
  set C₁ := padConc (shoreKindCharts M) sort T with hC₁
  set C₀ := padConc (shoreKindCharts M) sort [] with hC₀
  set W := (legMs (q := q) sort pc ⊗ₖ f) ⊗ₖ legHs (shoreKindCharts M) sort pc with hW
  set fp := C₁ * W * C₀ᴴ with hfp
  set t := fp *ᵥ hostUnit M sort pc with ht
  -- `𝔱` is transparent
  have htr : Transparent (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) T [(b, false)]) t :=
    transparent_of_intertwine _ _ fp hpad (cutLetter_host_transparent hpc b (hhost b))
  -- `𝔱` lies in the range of `Q`
  have hQt : returning (shoreKindCharts M) sort pc (padded T) *ᵥ t = t := by
    rw [ht, Matrix.mulVec_mulVec, hfp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hC₁, returning_padConc,
      Matrix.mul_assoc (padConc (shoreKindCharts M) sort T), hW, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, hMi, hHi, Matrix.one_mul]
  -- `𝔱` is fixed by `J⁺`
  have hXW : ((legMs (q := q) sort pc ⊗ₖ J) ⊗ₖ legHs (shoreKindCharts M) sort pc) * W = W := by
    rw [hW, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hMi, hHi, hf, ← Matrix.mul_assoc, hJg]
  have hEt : padIdem (K := shoreKindCharts M) (pc := pc) T J *ᵥ t = t := by
    rw [ht, Matrix.mulVec_mulVec]
    congr 1
    unfold padIdem
    calc C₁ * ((legMs (q := q) sort pc ⊗ₖ J) ⊗ₖ legHs (shoreKindCharts M) sort pc) * C₁ᴴ * fp
        = C₁ * ((legMs (q := q) sort pc ⊗ₖ J) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (C₁ᴴ * C₁ * W) * C₀ᴴ := by
          simp only [hfp, Matrix.mul_assoc]
      _ = C₁ * ((legMs (q := q) sort pc ⊗ₖ J) ⊗ₖ legHs (shoreKindCharts M) sort pc) * (W * (C₀ᴴ * C₀)) * C₀ᴴ := by
          rw [hgram]
      _ = C₁ * (((legMs (q := q) sort pc ⊗ₖ J) ⊗ₖ legHs (shoreKindCharts M) sort pc) * W) * (C₀ᴴ * (C₀ * C₀ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = fp := by rw [hcoi0, Matrix.mul_one, hXW, hfp, Matrix.mul_assoc]
  -- `𝔱` is not zero
  have ht0 : t ≠ 0 := by
    intro h0
    have k : ((C₁)ᴴ * fp) *ᵥ hostUnit M sort pc = 0 := by
      rw [← Matrix.mulVec_mulVec, ← ht, h0, Matrix.mulVec_zero]
    have e : (C₁)ᴴ * fp = W * C₀ᴴ := by
      rw [hfp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram]
      simp only [Matrix.mul_assoc]
      rw [hcoi0, Matrix.mul_one]
    have hWF : W = (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ
          legHs (shoreKindCharts M) sort pc) := by
      rw [hW]; simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hCQ : C₀ᴴ * returning (shoreKindCharts M) sort pc (padded []) =
        ((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ
          legHs (shoreKindCharts M) sort pc) * C₀ᴴ := by
      have k := congrArg conjTranspose (returning_padConc (shoreKindCharts M) sort pc [])
      simpa only [conjTranspose_mul, returning_herm_of hpc, conjTranspose_kronecker, conjTranspose_one, hMh, hHh]
        using k
    have h0' : (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *ᵥ (C₀ᴴ *ᵥ hostUnit M sort pc) = 0 := by
      calc (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
            (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *ᵥ (C₀ᴴ *ᵥ hostUnit M sort pc)
          = (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ f) ⊗ₖ
              (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *ᵥ
              ((C₀ᴴ * returning (shoreKindCharts M) sort pc (padded [])) *ᵥ hostUnit M sort pc) := by
            rw [← Matrix.mulVec_mulVec, returning_hostUnit hpc]
        _ = ((C₁)ᴴ * fp) *ᵥ hostUnit M sort pc := by
            rw [hCQ, e, hWF]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := k
    exact hg0 (hostUnit_padded_faithful M hpc _ _ g (fun η => ⟨hgl η, hgr η⟩) h0')
  have hEh : (padIdem (K := shoreKindCharts M) (pc := pc) T J)ᴴ = padIdem (K := shoreKindCharts M) (pc := pc) T J := by
    unfold padIdem
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_kronecker, hMh, hJh, hHh, Matrix.mul_assoc]
  have hcore := cutString_comm_of_transparent xfer conj keep (FP T) [(b, false)] hEr hEh hEE hQE ht0 hQt hEt htr
  exact liftPassage_relRule_of_padIdem Pw.Λ (legSize M) (legSize M) (mul_ne_zero hm hm) hM hH hMi hHi T
    (Pw.isPass T) J (fun η => (hJc η).1) (fun η => (hJc η).2) hcore

end Assembly

end SymPlGH.Paper.Section15Steps
