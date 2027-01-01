module

public import SymPlGH.Paper.Section15SecondWireConjHatRealisable
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableRange
public import SymPlGH.Paper.Section15StepsLiftsCrossRealisableSorts

/-!
# Lemma 15.68 for `J′ = J̄`: the action of a bundle on `V Vᵛ` between strings of legs is realisable

Lemma 15.17(a); Lemma 15.68 with the two legs in the other order; Lemmas 15.43 ((L3)), 15.46 ((60b), (60c)).

The lift of a bundle carried past the letter `V` and cut at the place, read on the realisation `ρ = J A` of the
bundle, is `Ψ′ = (1 ⊗ ι) ψ′ (ρ^* ⊗ 1)`, `ψ′ = (1 ⊗ w^*) R_{X,V}` with `w` the insertion of the object at the place
(rule (L3)). By (60b) the passage read through the two encodings `A`, `B` of the lift is the sandwich,
`S_V = (1 ⊗ B) R_{X,V} (A^* ⊗ 1)`, and `B^* B = λ₀`; so `Ψ′ = λ₀⁻¹ (1 ⊗ ι (B w)^*) S_V (J^* ⊗ 1)`. At the place the
second encoding of the object inserted in its lift is the passage of the object through `(Vᵛ)^c` contracted with the
cup `Ω` of the leg (rule (L3)), a realisable map. Hence `Ψ′` is realisable, and so is the action
`υ̌′ (Ψ′ ⊗ 1) s′` of the conjugate pairs after it.

* `liftR_mul_realAdj`: `R_T (ρ^* ⊗ 1) = λ₀⁻¹ (1 ⊗ B^*) S_T (J^* ⊗ 1)`;
* `liftEncodingR_mul_of_corner`: `B w` is the passage of the object through `(Vᵛ)^c` contracted with `Ω`;
* `secondSplitConcat_realisable`, `secondPsiZConj_realisable`, **`secondActRawConj_realisable`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
open WordChart
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Encodings

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The passage of a lift read on a realisation through the sandwich** ((60b)): for `ρ = J A`,
`R_T (ρ^* ⊗ 1) = λ₀⁻¹ (1 ⊗ B^*) S_T (J^* ⊗ 1)`. -/
theorem liftR_mul_realAdj (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) bundleSort pc * legMs (q := q) bundleSort pc = legMs (q := q) bundleSort pc)
    (hQ : legHs (shoreKindCharts M) bundleSort pc * legHs (shoreKindCharts M) bundleSort pc =
      legHs (shoreKindCharts M) bundleSort pc)
    (T : List Bool) {Zt : Type} [Fintype Zt] [DecidableEq Zt]
    (Jm : Matrix Zt ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ) :
    Y.R T * ((Jm * liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      lam⁻¹ • (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (liftEncodingR Y)ᴴ) *
        stringSandwich (M := M) (pc := pc) (liftStringPass (M := M) (sort := bundleSort) cX T) *
        (Jmᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) := by
  rw [stringSandwich_liftStringPass Y hP T]
  have e : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (liftEncodingR Y)ᴴ) *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y) = lam • 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, liftEncodingR_gram Y lam hgram hQ, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
  rw [Matrix.conjTranspose_mul, mul_kron_one]
  have e2 : ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ (liftEncodingR Y)ᴴ) *
      (((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ liftEncodingR Y) * Y.R T *
        ((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ))) *
        (Jmᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) =
      lam • (Y.R T * (((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)) *
        (Jmᴴ ⊗ₖ (1 : Matrix (G × strType q T) (G × strType q T) ℂ)))) := by
    simp only [← Matrix.mul_assoc]
    rw [e, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [e2, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- **The second encoding of the object inserted in its lift at the place** (rule (L3)): for `w` in the range of the
right action of the place, with `ψ (w ⊗ 1) (1 ⊗ Q_W) = (Q_W ⊗ 1) c`, `B w` is the passage `c` cut by `Q_W` and
contracted with the cup `Ω` of the leg. -/
theorem liftEncodingR_mul_of_corner (hpc : IsPlace M bundleSort pc)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) (v : Matrix Y.Λ.L Xo ℂ)
    (cpf : Matrix ((G × strType q [false]) × Xo) (Xo × (G × strType q [false])) ℂ)
    (hv : Y.Λ.bim.r pc * v = v)
    (hcor : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false]) =
      (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cpf) :
    liftEncodingR Y * v = Matrix.of fun a x => ∑ h : G × strType q [false],
      ((returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cpf) (a.1, a.2.1) (x, h) *
        capVec M bundleSort pc (h, a.2.2) := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  obtain ⟨-, hQi, -⟩ := isPlace_legs hpc
  have hQh := ((isPlace_facts hpc).2.1 _ ((shoreKindCharts M).strCarrier [false])).2
  have hψc := Y.Λ.psi_cut_right hQh hQi
  have hψB := psi_balance hpc Y
  have hr := Y.Λ.bim.isRightActionOf
  have hBv : balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
      (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := by
    have hrc : Y.Λ.bim.r pc = Y.Λ.bim.r (bpt c₀) := congrArg _ hc₀
    have hv' : Y.Λ.bim.r (bpt c₀) * v = v := by rw [← hrc]; exact hv
    have hlc : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (bpt c₀) := congrArg _ hc₀
    rw [balanceWith_bundle hM, Matrix.sum_mul, Finset.sum_eq_single c₀]
    · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hv', hlc, Matrix.mul_one]
    · intro g _ hg
      rw [← Matrix.mul_kronecker_mul, ← hv', ← Matrix.mul_assoc, rightAct_single_mul hM hr g c₀, if_neg hg,
        Matrix.zero_mul, Matrix.zero_kronecker]
    · simp
  have hcut : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ returning (shoreKindCharts M) bundleSort pc [false]) := by
    have hQW : returning (shoreKindCharts M) bundleSort pc [false] =
        adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc * legHs (shoreKindCharts M) bundleSort pc := rfl
    have e1 : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
        Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc) := by
      conv_lhs => rw [← hψB, Matrix.mul_assoc, hBv]
      rw [Matrix.mul_assoc]
    have e2 : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
        Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ legHs (shoreKindCharts M) bundleSort pc) := by
      conv_lhs => rw [← hψc]
      rw [Matrix.mul_assoc, ← kronOne_comm_oneKron, ← Matrix.mul_assoc]
    rw [hQW, oneKron_mul, ← Matrix.mul_assoc, ← e1, ← e2]
  have key : Y.Λ.ψ * (v ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cpf := by
    rw [hcut, hcor]
  ext ⟨h', x', m⟩ x
  rw [Matrix.of_apply, ← key]
  simp only [liftEncodingR, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The insertion of the object at the place lies in the range of the right action of the place. -/
theorem placeCutV_fix_of {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {W : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) bundleSort × Xo) ℂ}
    (hW1 : Wᴴ * W = listLeft (shoreFamily M) bundleSort pc ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (hW2 : W * Wᴴ = Y.Λ.bim.l pc) (hlr : Y.Λ.bim.l pc = Y.Λ.bim.r pc)
    (hidem : listLeft (shoreFamily M) bundleSort pc * listLeft (shoreFamily M) bundleSort pc =
      listLeft (shoreFamily M) bundleSort pc) :
    Y.Λ.bim.r pc * placeCutV Y W = placeCutV Y W := by
  have hi : (Wᴴ * W) * (Wᴴ * W) = Wᴴ * W := by
    rw [hW1, ← Matrix.mul_kronecker_mul, hidem, Matrix.one_mul]
  have hWWW : W * Wᴴ * W = W := fixed_of_partialIsometry W hi
  rw [← hlr, ← hW2, placeCutV, ← Matrix.mul_assoc, hWWW]

end Encodings

section Bundle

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  (ι : Matrix (stringWire d (pairWord true)) B.X.Xo ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Xc" => rangeChart (stringWC M (d := d) B.X.word) B.X.incl B.X.iso

include xfer roots conj keep positive hpc in
/-- **The cut passage through `Vᵛ` contracted with the cup of the leg is realisable**: from an object `X` to
`H ⊗ X ⊗ M`, `x ↦ Σ_h c(x ⊗ h) ⊗ Ω(h, ·)`. -/
theorem capContract_realisable {Xo : Type} [Fintype Xo] [DecidableEq Xo] {Xw : WordChart LP Xo}
    (hX : Xw.Realisable Xw 1)
    (cpq : Matrix ((G × strType q [false]) × Xo) (Xo × (G × strType q [false])) ℂ)
    (hc : (Xw.tensor ((LC).tensor (Ls [false]))).Realisable (((LC).tensor (Ls [false])).tensor Xw) cpq) :
    Xw.Realisable (((LC).tensor (Ls [false])).tensor (Xw.tensor ((LC).tensor (Ls [true]))))
      (Matrix.of fun (a : (G × strType q [false]) × (Xo × (G × strType q [true]))) (x : Xo) =>
        ∑ h : G × strType q [false], cpq (a.1, a.2.1) (x, h) * capVec M bundleSort pc (h, a.2.2)) := by
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hMw := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hΩ := capVec_realisable M xfer conj keep bundleSort (unitRealisable_kinds M xfer roots bundleSort)
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) positive pc
    (legHs_realisable M xfer roots conj keep bundleSort positive hpc)
    (legMs_realisable M xfer roots conj keep bundleSort positive hpc)
  have s1 := hX.unitRight C conj keep
  have s2 := hX.tensor hΩ
  have s3 := Realisable.assocL hX hH hMw
  have s4 := hc.tensor hMw
  have s5 := Realisable.assocR hH hX hMw
  refine ((((s1.comp s2).comp s3).comp s4).comp s5).of_eq ?_
  ext ⟨h', x', m⟩ x
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply,
    Prod.mk.injEq, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel,
    Fintype.univ_punit, Finset.sum_singleton]

include xfer roots conj keep positive in
/-- **The splitting of `𝒪 ⊗ T V Vᵛ` over `𝒪` is realisable.** -/
theorem secondSplitConcat_realisable (T : List Bool) :
    ((LC).tensor (Ls (T ++ [true, false]))).Realisable
      ((((LC).tensor (Ls T)).tensor ((LC).tensor (Ls [true]))).tensor ((LC).tensor (Ls [false])))
      (secondSplitConcat M T) := by
  have hc := concatsRealisable_kinds M xfer roots conj keep bundleSort positive
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hH := hLC.tensor_one (legString_wire (M := M) C positive [false])
  have e1 := (strConcatTo_realisable M conj keep bundleSort hc (T ++ [true]) [false] (T ++ [true, false])
    (by simp)).adjoint C conj keep
  have e2 := ((hc T [true]).adjoint C conj keep).tensor hH
  exact (e1.comp e2).of_eq rfl

/-- The readout of the string of the object, beside the inclusion: `ρ = J A`. -/
abbrev bundleReadJ :
    Matrix (G × strType q (realPow (wordLen B.X.word))) ((G × strType q [false]) × (B.X.Xo × (G × strType q [true]))) ℂ :=
  placeReadout M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc) B.X.word *
    ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      (B.X.incl ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)))

theorem bundleRho_eq_readJ : bundleRho M B = bundleReadJ M xfer roots conj keep positive d hpc B * liftEncoding B.base :=
  rfl

include xfer roots conj keep positive in
theorem bundleReadJ_realisable :
    (((LC).tensor (Ls [false])).tensor ((Xc).tensor ((LC).tensor (Ls [true])))).Realisable
      ((LC).tensor (Ls (realPow (wordLen B.X.word)))) (bundleReadJ M xfer roots conj keep positive d hpc B) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d bundleSort B.X
  have hι := rangeChart_incl B.X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  exact (hH.tensor (hι.tensor hM)).comp
    ((Corner.bothSides_realisations_realisable_sort M xfer roots conj keep positive d hpc).2.1 B.X.word)

include xfer roots conj keep positive in
/-- **The passage of the object through `V⁺` is realisable**, read on the range chart of the object. -/
theorem bundlePassT_realisable (T : List Bool) :
    ((Xc).tensor ((LC).tensor (Ls (padded T)))).Realisable (((LC).tensor (Ls (padded T))).tensor Xc) (B.X.pass T) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d bundleSort B.X
  have hX := rangeChart_wire B.X.iso hPr
  have hι := rangeChart_incl B.X.iso hPr
  have hιa := rangeChart_incl_adjoint B.X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive (padded T))
  have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep bundleSort positive hpc (padded T))
  have r2 := hι.tensor hY
  have r3 := stringThrough_realisable M xfer conj keep d bundleSort positive
    (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) T B.X.word
  have r4 := hY.tensor hιa
  exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold GradeZeroRange.pass; simp only [Matrix.mul_assoc])

include xfer roots conj keep positive in
/-- **The cut passage of the object through `Vᵛ` is realisable**, read on the range chart of the object. -/
theorem bundleCutPassF_realisable :
    ((Xc).tensor ((LC).tensor (Ls [false]))).Realisable (((LC).tensor (Ls [false])).tensor Xc)
      (bundleCutPass M xfer roots conj keep positive d hpc B [false]) := by
  have hPr := GradeZeroRange.inclProj_realisable M xfer d bundleSort B.X
  have hX := rangeChart_wire B.X.iso hPr
  have hι := rangeChart_incl B.X.iso hPr
  have hιa := rangeChart_incl_adjoint B.X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hY := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have r1 := hX.tensor (kindList_returning_realisable M xfer roots conj keep bundleSort positive hpc [false])
  have r2 := hι.tensor hY
  have r3 := stringPass_realisable_of M xfer conj keep d hY
    (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc [false]))
    (finePassOf_blocks_herm M d bundleSort pc (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc [false]))
    (finePassOf_realisable M conj keep d bundleSort (Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc [false]))
    B.X.word
  have r4 := hY.tensor hιa
  exact (((r1.comp r2).comp r3).comp r4).of_eq (by unfold bundleCutPass cutComp; simp only [Matrix.mul_assoc])

/-- The second encoding of the object inserted at the place, read as the cut passage through `Vᵛ` contracted with
the cup of the leg. -/
abbrev bundleCapContract :
    Matrix ((G × strType q [false]) × (B.X.Xo × (G × strType q [true]))) B.X.Xo ℂ :=
  Matrix.of fun a x => ∑ h : G × strType q [false],
    ((returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) *
      bundleCutPass M xfer roots conj keep positive d hpc B [false]) (a.1, a.2.1) (x, h) *
      capVec M bundleSort pc (h, a.2.2)

include lxfer in
theorem liftEncodingR_mul_placeCutV :
    liftEncodingR B.base * placeCutV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B) =
      bundleCapContract M xfer roots conj keep positive d hpc B :=
  liftEncodingR_mul_of_corner hpc B.base _ _
    (placeCutV_fix_of (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).1
      (bundlePlaceW_spec M xfer roots conj keep positive d lxfer hpc B).2.1
      (bundle_ruleL3 M xfer roots conj keep positive d lxfer hpc B).2.2.1 (secondListLeft_place_idem M hpc))
    (bundlePlaceW_psi M xfer roots conj keep positive d hpc B)

include lxfer in
/-- **`ψ′` read on the realisation through the sandwich**: `ψ′ (ρ^* ⊗ 1) = λ₀⁻¹ (1 ⊗ (B w)^*) S_V (J^* ⊗ 1)`. -/
theorem bundlePsiV_realAdj (lam : ℂ) (hlam : lam ≠ 0)
    (hgram : legCap (shoreKindCharts M) bundleSort pc * (legCap (shoreKindCharts M) bundleSort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) bundleSort pc * legMs (q := q) bundleSort pc = legMs (q := q) bundleSort pc)
    (hQ : legHs (shoreKindCharts M) bundleSort pc * legHs (shoreKindCharts M) bundleSort pc =
      legHs (shoreKindCharts M) bundleSort pc) :
    HMul.hMul (α := Matrix ((G × strType q [true]) × B.X.Xo) (B.base.Λ.L × (G × strType q [true])) ℂ)
      (β := Matrix (B.base.Λ.L × (G × strType q [true]))
        ((G × strType q (realPow (wordLen B.X.word))) × (G × strType q [true])) ℂ)
      (psiV B.base (bundlePlaceW M xfer roots conj keep positive d hpc B))
      ((bundleRho M B)ᴴ ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      lam⁻¹ • (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ
          (bundleCapContract M xfer roots conj keep positive d hpc B)ᴴ) *
        stringSandwich (M := M) (pc := pc) (liftStringPass (M := M) (sort := bundleSort) B.X.pass [true]) *
        ((bundleReadJ M xfer roots conj keep positive d hpc B)ᴴ ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))) := by
  rw [bundleRho_eq_readJ]
  unfold psiV
  rw [Matrix.mul_assoc, liftR_mul_realAdj B.base lam hlam hgram hP hQ [true], Matrix.mul_smul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.conjTranspose_mul,
    liftEncodingR_mul_placeCutV M xfer roots conj keep positive d lxfer hpc B]

include xfer roots conj keep positive lxfer in
/-- **The lift of a bundle carried past `V` and cut at the place, read on the realisation and in the string `𝖢 𝖢`,
is realisable** (Lemma 15.68 for `J′ = J̄`, Lemma 15.46), when the inclusion `ι` is. -/
theorem secondPsiZConj_realisable
    (hι : (Xc).Realisable (stringWC M (d := d) (pairWord true)) ι) :
    (((LC).tensor (Ls (realPow (wordLen B.X.word)))).tensor ((LC).tensor (Ls [true]))).Realisable
      (((LC).tensor (Ls [true])).tensor (stringWC M (d := d) (pairWord true)))
      (secondPsiZConj M xfer roots conj keep positive d hpc B ι) := by
  obtain ⟨hP, hPh, hQ, lam, hlam, hgram, t, ht⟩ := place_leg_facts M bundleSort hpc
  have hPr := GradeZeroRange.inclProj_realisable M xfer d bundleSort B.X
  have hX := rangeChart_wire B.X.iso hPr
  have hLC := listChart_wire (M := M) xfer positive bundleSort
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have a := ((bundleReadJ_realisable M xfer roots conj keep positive d hpc B).adjoint C conj keep).tensor hM
  have b := stringSandwich_realisable M xfer conj keep bundleSort (unitRealisable_kinds M xfer roots bundleSort)
    (concatsRealisable_kinds M xfer roots conj keep bundleSort positive) positive hX
    (legHs_realisable M xfer roots conj keep bundleSort positive hpc)
    (legMs_realisable M xfer roots conj keep bundleSort positive hpc) [true]
    (bundlePassT_realisable M xfer roots conj keep positive d hpc B [true])
  have hcq : ((Xc).tensor ((LC).tensor (Ls [false]))).Realisable (((LC).tensor (Ls [false])).tensor Xc)
      ((returning (shoreKindCharts M) bundleSort pc [false] ⊗ₖ (1 : Matrix B.X.Xo B.X.Xo ℂ)) *
        bundleCutPass M xfer roots conj keep positive d hpc B [false]) :=
    (bundleCutPassF_realisable M xfer roots conj keep positive d hpc B).comp
      ((kindList_returning_realisable M xfer roots conj keep bundleSort positive hpc [false]).tensor hX)
  have hBC := capContract_realisable M xfer roots conj keep positive hpc hX _ hcq
  have c := hM.tensor (hBC.adjoint C conj keep)
  have e := hM.tensor hι
  have ht0 : t⁻¹ ≠ 0 := by
    intro h0
    rw [inv_eq_zero] at h0
    rw [h0, map_zero] at ht
    exact hlam ht.symm
  have total := (((a.comp b).comp c).comp e).smul ht0
  refine total.of_eq ?_
  unfold secondPsiZConj
  rw [bundlePsiV_realAdj M xfer roots conj keep positive d lxfer hpc B lam hlam hgram hP hQ, map_inv₀, ht,
    Matrix.mul_smul]
  congr 1
  simp only [Matrix.mul_assoc]

include xfer roots conj keep positive lxfer in
/-- **Lemma 15.68 for `J′ = J̄`: the action of a bundle on `V Vᵛ` through the conjugate hats, between strings of
legs and before its scale, is realisable**, when the inclusion `ι` of the object into `𝖢 𝖢` is. -/
theorem secondActRawConj_realisable
    (hι : (Xc).Realisable (stringWC M (d := d) (pairWord true)) ι) :
    (shoreKindCharts M).Realisable bundleSort (realPow (wordLen B.X.word) ++ [true, false]) [true, false]
      (secondActRawConj M xfer roots conj keep positive d hpc B ι) :=
  (secondSplitConcat_realisable M xfer roots conj keep positive _).comp
    (secondActLegsConj_kron_realisable M xfer roots conj keep positive d hpc true _
      (secondPsiZConj_cut M xfer roots conj keep positive d lxfer hpc B ι)
      (secondPsiZConj_realisable M xfer roots conj keep positive d lxfer hpc B ι hι))

end Bundle

end SymPlGH.Paper.Section15Steps
