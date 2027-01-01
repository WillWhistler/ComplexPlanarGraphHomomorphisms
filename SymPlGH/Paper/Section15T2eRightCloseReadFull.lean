module

public import SymPlGH.Paper.Section15T2eRightInsertTail

/-!
# Lemma 15.75 (T2e): the closure from the right is read as the partial trace

For isometric readings of two consecutive runs `T₁` at `e` and `T′` at `ẽ = f`, with the physical reading of the
whole string at `e`, the operator left on `eT₁` by the closure of the letters of `T′` from the right has as matrix the
partial trace over the factor of `T′` of the Koszul reading of the operator on `eT`:

* `chart_right_close_dot`: pairing against the domain of `T₁`, the closed operator is `δ′` times the contraction with
  the unit of `T′` carried to `e`;
* `chart_right_close_exact`: hence it is that contraction, scaled by `δ′`;
* `rightCloseRead_holds`, `rightCloseRead_all`: **`RightCloseRead`**.

Paper: Lemma 15.75 (T2e), *the rest of a string*.
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Even.Record (PassReaderNatural)

set_option linter.unusedSectionVars false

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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "DP" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Kc" => cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "PA" => Cs.X centreSortJ × Cs.X centreSortJ

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cp" => IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "NC" => InNumberedC M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Za" => zw_append (M := M) (xfer := xfer) (roots := roots) (conj := conj)
  (keep := keep) (positive := positive) (d := d) (lxfer := lxfer) (hpc := hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ka" => fun xs ys : List (Cs.X pieceSort) => Equiv.cast (congrArg (LL k) (Za xs ys))

set_option quotPrecheck false in
set_option hygiene false in
local notation "VC" => vecCol M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uv" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uvec" => unitVecNil M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dmn" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ot" => oneTensorStr M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dw" => fun n : ℕ => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wh" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "W₁" => zw xs.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "V₁" => zw ys.length

set_option quotPrecheck false in
set_option hygiene false in
local notation "T₁" => zw (xs ++ ys).length

set_option quotPrecheck false in
set_option hygiene false in
local notation "insT" => fun b : Matrix (LL k V₁) (LL k []) ℂ =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix ((Dw) (xs ++ ys).length) ((Dw) (xs ++ ys).length) ℂ)) *
    PS (xs ++ ys) * Ot ys xs (Ch f ys (Uv b)) * PS (xs ++ ys)


set_option quotPrecheck false in
set_option hygiene false in
local notation "LA" => leftMulR (frobRegAlg R)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R


set_option quotPrecheck false in
set_option hygiene false in
local notation "Met" => ChartDualMetric M xfer roots conj keep positive d lxfer hpc hper R


set_option quotPrecheck false in
set_option hygiene false in
local notation "DRead" => ChartDualReading M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Krd" => koszulRead (splitT M xfer roots conj keep positive d lxfer hpc hper R e ω xs ys) (ω.par V₁) par₁ Ξ₁ Ξ'

set_option quotPrecheck false in
set_option hygiene false in
local notation "GG" => pieceProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LE" => leftEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RE" => rightEndProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CP" => R.carrierPass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WC" => WordChain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PathG" => ChartClosePath M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "CU" => IsNumberedCutUnder M xfer roots conj keep positive d lxfer Wc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "TSe" => T2Setting M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PL₀" => chartProductLift_exists M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "μ₀" => ((PL₀).choose_spec.choose * (PL₀).chooseᴴ)

set_option quotPrecheck false in
set_option hygiene false in
local notation "fl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose

set_option quotPrecheck false in
set_option hygiene false in
local notation "hfl₀" => (chartUnitLift_exists M xfer roots conj keep positive d hpc).choose_spec

set_option quotPrecheck false in
set_option hygiene false in
local notation "uF" => fun y => bundleUnitVec M xfer roots conj keep positive d hpc Z₀ fl₀ y ()

set_option quotPrecheck false in
set_option hygiene false in
local notation "Su" => stringUnitVec M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Uword" => fun e n p => DP e n p *ᵥ chartPure (frobRegAlg R).unit (Su (uF) n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SPM" => strProdMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Phys" => ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "RestI" => RestInputs M xfer roots conj keep positive d lxfer hpc hper R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Sl" => stringSlices M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "MW" => stringMul M xfer roots conj keep positive d hpc


set_option quotPrecheck false in
set_option hygiene false in
local notation "An" => fun (U : List (LiftObj M xfer roots conj keep positive d hpc)) =>
  Equiv.cast (congrArg (LL k) (List.append_nil U))

private theorem stringColOf_sub' {X Y : Type} [Fintype Y] (A B : Matrix X Y ℂ) :
    stringColOf (A - B) = stringColOf A - stringColOf B := by
  funext s
  simp only [stringColOf, Matrix.sub_apply, Finset.sum_sub_distrib, Pi.sub_apply]

private theorem stringColOf_smul' {X Y : Type} [Fintype Y] (a : ℂ) (A : Matrix X Y ℂ) :
    stringColOf (a • A) = a • stringColOf A := by
  funext s
  simp only [stringColOf, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.smul_apply]

private theorem tensV_dotProduct' {X X₁ X₂ : Type} [Fintype X] [Fintype X₁] [Fintype X₂] (sp : X ≃ X₁ × X₂)
    (a : X₁ → ℂ) (b : X₂ → ℂ) (w : X → ℂ) :
    star (tensV sp a b) ⬝ᵥ w = star a ⬝ᵥ fun i => ∑ j, star (b j) * w (sp.symm (i, j)) := by
  unfold dotProduct tensV
  rw [← Equiv.sum_comp sp.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.apply_symm_apply, Pi.star_apply, star_mul']
  ring

set_option maxHeartbeats 1600000 in
/-- **The closure from the right is read as the partial trace** (Lemma 15.75 (T2e)), at every trace factor `dd` of
the pieces and every star structure `Sw` of the words. -/
theorem rightCloseRead_holds (O : OuterOpening (shoreFamily M)) (dd : ℂ)
    (Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ) :
    RightCloseRead M xfer roots conj keep positive d lxfer hpc hper R O dd Sw := by
  intro k₀ k₁ e f g he hf hdd hR hL honto ω τ xs ys hinv hiw hsplit _hnil hx hy ht p p' hp hp' S₁ S' _ _ _ _
    par₁ par' Ξ₁ Ξ' δ₁ δ₂ RLI₁ RLI' hletter hphys z hz hfz n hn hfn hclose
  obtain ⟨RL₁, -, -⟩ := RLI₁
  obtain ⟨RL', -, -⟩ := RLI'
  have hc := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O he).1
  have hd := (chart_string_agreement M xfer roots conj keep positive d lxfer hpc R O hf).1
  have hpT := chart_close_path_append M xfer roots conj keep positive d lxfer hpc R O xs ys hp hp'
  let pT := chartAppendPairs xs ys p p'
  have hi := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O xs he hdd hR hp).1
  have hfac := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O (xs ++ ys) he hdd hR hpT).2
  have hP' := (chart_dual_path_facts M xfer roots conj keep positive d lxfer hpc hper R O ys hf hdd hR hp').1
  have hU := (PL₀).choose_spec.choose_spec.1
  have hml := (PL₀).choose_spec.choose_spec.2
  have hP := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 _ pT
  have hm := chart_strProdMap_mem M xfer roots conj keep positive d lxfer hpc hper R hU hml e (xs ++ ys).length
  have hu := chart_string_unit_col_mem_central M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 _ pT
  have ha := chart_domain_append_transport M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 τ xs ys
    hx hinv hiw p p'
  have hg := chart_signed_glue M xfer roots conj keep positive d lxfer hpc hper R hU hml O hc he.1 hd hf.1 τ xs hx hinv
    hiw ω hsplit ys
  have hun := chart_signed_append_unit M xfer roots conj keep positive d lxfer hpc hper R hfl₀ O hc he.1 hd hf.1 ω τ xs
    ys hx hinv hiw p p'
  have htot := chart_dual_append M xfer roots conj keep positive d lxfer hpc hper R e f ω τ hc.2.1 hc.1 xs ys
    p μ₀ _ _ _ S₁ par₁ Ξ₁ RL₁ p' μ₀ _ _ _ S' par' Ξ' RL' pT μ₀ _ _ hphys hP hm hu ha hg hun
  have mt : Met e ω (xs ++ ys) pT (δ₁ * δ₂) := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc
    hper R e ω (xs ++ ys) pT μ₀ _ _ _ _ _ _ _ _ hc htot
    (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O (xs ++ ys) hc hdd hR hL ht).2
  have m₁ : Met e ω xs p δ₁ := chart_dual_reading_metric M xfer roots conj keep positive d lxfer hpc hper R e ω xs p
    μ₀ _ _ _ _ _ _ _ _ hc RL₁ (chart_close_counts M xfer roots conj keep positive d lxfer hpc R O xs hc hdd hR hL hx).2
  have hte : (LA e).trace ≠ 0 := leftMulR_trace_ne_of_cut M xfer roots conj keep positive d lxfer hpc R hc
    he.2.2.2.2.1
  -- the unit of `T′` at `ẽ`, its reading, and its carrying to `e`
  have hsg' := RL'.1.2.2.2.2.2.2.2
  have hcol' := hsg'.2.2.2.2.2.2.1.1
  have hpar' := hsg'.2.2.2.2.2.1
  have htrace' := RL'.2.2.2
  have hfix' := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hd hf.1 ys.length p' hP'
    RL'.1.2.2.1.1
  have ht' := τ.maps _ hcol'
  have hcm := chart_right_close_mem M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 xs ys
    (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p'))) z ht' hz
  have hcf := chart_right_close_fix M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 τ xs ys p p' pT ha hi
    (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p'))) ht' z hfz
  set c := (LP (1 : Matrix (LL k W₁) (LL k W₁) ℂ) (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p')))ᴴ *
    z.submatrix ((Ka) xs ys).symm id).submatrix ((An) W₁).symm id with hc_def
  -- pairing against the domain of `T₁`
  have key : ∀ b ∈ (Kc e).maps [] W₁, DP e xs.length p * b = b →
      star (stringColOf (ω.ω [] W₁ b)) ⬝ᵥ stringColOf (ω.ω [] W₁ n) =
        star (stringColOf (ω.ω [] W₁ b)) ⬝ᵥ stringColOf (ω.ω [] W₁ (δ₂ • c)) := by
    intro b hb hfb
    have hins_m := chart_domain_append_mem M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 xs ys hb ht'
    have hins_f := chart_domain_append_fix_tau M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 τ
      xs ys p p' pT ha hb hcol' hfb hfix'
    have hI := chart_insert_right_tail M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 τ xs ys hx
      hinv hiw p p' hfac b hb hfb
    have hpair := chart_close_pairing_right_tail M xfer roots conj keep positive d lxfer hpc R (e := e) xs ys
      (Ch e xs (Uv b)) (Uv z)
    rw [← hI, ← hclose, mt hins_m hz hins_f hfz, m₁ hb hn hfb hfn] at hpair
    have hprod := chart_signed_prod_col M xfer roots conj keep positive d lxfer hpc hper R ω (Za xs ys) b
      (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p'))) hb ht'
    have hcon := chart_close_contraction_right M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 ω xs ys
      (τ.τ [] V₁ (VC V₁ ((Uword) f ys.length p'))) z ht' hz
    rw [hprod, tensV_dotProduct', ← hcon] at hpair
    rw [map_smul, stringColOf_smul', dotProduct_smul, smul_eq_mul]
    have h2 : (LA e).trace * δ₁ * (δ₂ * (star (stringColOf (ω.ω [] W₁ b)) ⬝ᵥ stringColOf (ω.ω [] W₁ c))) =
        (LA e).trace * δ₁ * (star (stringColOf (ω.ω [] W₁ b)) ⬝ᵥ stringColOf (ω.ω [] W₁ n)) := by
      rw [← hpair]; ring
    exact (mul_left_cancel₀ (mul_ne_zero hte RL₁.2.1) h2).symm
  -- uniqueness over the domain of `T₁`
  have hn' : n = δ₂ • c := by
    have hmem := ((Kc e).maps [] W₁).sub_mem hn (((Kc e).maps [] W₁).smul_mem δ₂ hcm)
    have hfm : DP e xs.length p * (n - δ₂ • c) = n - δ₂ • c := by
      rw [Matrix.mul_sub, Matrix.mul_smul, hfn, hcf]
    have h0 := key _ hmem hfm
    have hcol := chart_signed_column_form M xfer roots conj keep positive d lxfer hpc hper R hc ω hmem hmem
    have hz0 : star (stringColOf (ω.ω [] W₁ (n - δ₂ • c))) ⬝ᵥ stringColOf (ω.ω [] W₁ (n - δ₂ • c)) = 0 := by
      have hs : stringColOf (ω.ω [] W₁ (n - δ₂ • c)) =
          stringColOf (ω.ω [] W₁ n) - stringColOf (ω.ω [] W₁ (δ₂ • c)) := by
        rw [map_sub, stringColOf_sub']
      calc star (stringColOf (ω.ω [] W₁ (n - δ₂ • c))) ⬝ᵥ stringColOf (ω.ω [] W₁ (n - δ₂ • c))
          = star (stringColOf (ω.ω [] W₁ (n - δ₂ • c))) ⬝ᵥ
              (stringColOf (ω.ω [] W₁ n) - stringColOf (ω.ω [] W₁ (δ₂ • c))) :=
            congrArg (fun v => star (stringColOf (ω.ω [] W₁ (n - δ₂ • c))) ⬝ᵥ v) hs
        _ = 0 := by rw [dotProduct_sub, h0, sub_self]
    rw [hz0, zero_smul] at hcol
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hcol)
  exact chart_close_read_right M xfer roots conj keep positive d lxfer hpc hper R O hc he.1 hd hf.1 ω τ xs ys p p' pT
    ha ((Uword) f ys.length p') hcol' par₁ par' Ξ₁ Ξ' hpar' htrace' z hz hfz n hn'

/-- **`RightCloseRead` at every star structure of the words** (Lemma 15.75 (T2e)), as used by
`t2eCoordsFull_of_setting`. -/
theorem rightCloseRead_all (O : OuterOpening (shoreFamily M)) (r : ℕ) :
    ∀ Sw : (n : ℕ) → Matrix (Wh (zw n)) (Wh (zw n)) ℂ,
      RightCloseRead M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) Sw :=
  fun Sw => rightCloseRead_holds M xfer roots conj keep positive d lxfer hpc hper R O (r : ℂ) Sw

end SymPlGH.Paper.Section15Steps
