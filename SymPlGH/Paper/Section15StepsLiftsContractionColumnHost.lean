module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnIdentity
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnHost
public import SymPlGH.Paper.Section15StepsLiftsLetterActions
public import SymPlGH.Paper.Section15StepsLiftsLetterB0
public import SymPlGH.Paper.Section15StepsBothSidesListPass
public import SymPlGH.Paper.Section15StepsStringsAssoc
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnReduce
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostRows

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the product of the host passes the column passages

For the mirror string `V_(R,-1) V_(R,1)` returning to `p` the passage `c'_{tf}` of the fine classes of columns is the
passage `c_{Z'}` of the host of the mirror leg read through the chart `H = L_p ⊗ G'` (the host clause of 7g on the
other side). The contraction `ε_{V,Vᵛ}` (the product of the host) is `a^{1/2} H (1 ⊗ m_{Z'}) ε_{Z'} (H^* ⊗ H^*)`:
the two strings concatenated through `H`, the cap of the two middle letters the product of matrices (7d). The
concatenation `ε_{Z'}` commutes with the passages, `c_{Z'}` being a map of carriers and the lists of rows passing the
fine classes of columns trivially, and `m_{Z'}` commutes with `c_{Z'}` (7d on the other side); hence the passage
through the host passes `ε_{V,Vᵛ}`.

* generic: `concatGen_hom_leftC`, `strConcatTo_chart`, `appendRightMap_hom`, `appendLeftMap_hom`,
  `capMatrix_applyC`, `commutesPass_chart_adjointC`, `passesHostMap_of_chart`, `concatGen_commutes`;
* `capMidStr`, `chartPairOf`, `capMidStr_eq`, `capMid_chart_of`: the cap of the two middle letters;
* `hostZPassR_hom`, `hostChartR_hom`, `mirrorCapMid_hom`, `capJunction_host`;
* `rhoPassDR_block`, `listPass_eq_rhoDR`, `concatGenZ_commutes`;
* `hostCapConcat_chart`: `ε_{V,Vᵛ} (H ⊗ H) = a^{1/2} H (1 ⊗ m) ε_Z ((L_p ⊗ 1) ⊗ (L_p ⊗ 1))`;
* `hostCapConcat_passes`: **the passage through the host passes `ε_{V,Vᵛ}`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid





section Mirror

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "ZZ" => pair.leftSupport × Fin q
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

/-- **The passage `c_{Z'}` of the fine classes of columns through the host is a map of carriers.** -/
theorem hostZPassR_carrierHom :
    Carrier.Hom (M.DR.tensor (M.DR.tensor M.AL)) ((M.DR.tensor M.AL).tensor M.DR) (hostZPassR M) := by
  rw [show hostZPassR M = sideHostPass M.rightSide from rfl, sideHostPass_eq_successive]
  exact Carrier.Hom.successive M.RR_hom M.fourCycleR_hom

/-- The chart `G'` of the host in the coordinates of the mirror string `V_(R,-1) V_(R,1)`. -/
abbrev hostChartG : Matrix (strType q [true, false]) (pair.leftSupport × Fin q) ℂ :=
  (hostZChartR charts).submatrix (hostStrEquiv (q := q)) id

/-- **The chart `G'` is a map of carriers** into the mirror string. -/
theorem hostChartG_hom : Carrier.Hom (M.DR.tensor M.AL) ((KK).strCarrier [true, false]) (hostChartG (charts := charts)) := by
  have h := M.chartR_hom.comp ((Carrier.Hom.id M.R1).kron (hom_strRightUnit M.Rv))
  have e : hostChartG (charts := charts) = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChartR charts :
      Matrix (strType q [true, false]) (pair.leftSupport × Fin q) ℂ) := by
    funext y w
    rcases y with ⟨y1, y2, u⟩
    cases u
    change hostZChartR charts (y1, y2) w =
      ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
        hostZChartR charts x w
    rw [Finset.sum_eq_single (y1, y2)]
    · simp [strRightUnit, Matrix.one_apply]
    · rintro ⟨a, b⟩ _ hab
      by_cases ha : y1 = a
      · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
        simp [strRightUnit, Matrix.one_apply, hb]
      · simp [strRightUnit, Matrix.one_apply, ha]
    · simp
  rw [e]
  exact h

/-- **The cap of the two middle letters of the mirror string `V V̄ V V̄` is a map of carriers.** -/
theorem mirrorCapMid_hom :
    Carrier.Hom ((KK).strCarrier [true, false, true, false]) ((KK).strCarrier [true, false]) (capMidStr q) := by
  have h2 := appendLeftMap_hom (KK) [false] (capFT q) (mirrorCap_hom M)
  rw [← capRest_eq] at h2
  exact appendRightMap_hom (KK) [true] (capRest q) h2

/-- **The cap at the junction of two hosts** is the cap of the two middle letters, beside the lists. -/
theorem capJunction_host :
    capJunction M (listL k) [true] [false] [true, false] rfl =
      (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capMidStr q := by
  ext ⟨g, t⟩ ⟨g', t'⟩
  show (if g = g' ∧ ((t.1, ()) : Fin q × Unit) = (t'.1, ()) ∧ t'.2.1 = t'.2.2.1 ∧
      ((t.2.1, ()) : Fin q × Unit) = (t'.2.2.2.1, ()) then (1 : ℂ) else 0) =
    (if g = g' then 1 else 0) * ((if ((t.1, ()) : Fin q × Unit) = (t'.1, ()) then 1 else 0) *
      (if t'.2.1 = t'.2.2.1 ∧ t.2.1 = t'.2.2.2.1 then 1 else 0))
  split_ifs <;> simp_all

/-- The right unit on the second letter of `V_(R,-1) V_(R,1)`, in the coordinates of the string. -/
def strTwoUnit : Matrix (strType q [true, false]) (Fin q × Fin q) ℂ :=
  (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)

theorem strTwoUnit_iso : (strTwoUnit (q := q))ᴴ * strTwoUnit (q := q) = 1 := by
  have h : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q))ᴴ *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, strRightUnit_iso,
      Matrix.one_kronecker_one]
  exact h

theorem strTwoUnit_coiso : strTwoUnit (q := q) * (strTwoUnit (q := q))ᴴ = 1 := by
  have h : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, strRightUnit_coiso,
      Matrix.one_kronecker_one]
  exact h

theorem strTwoUnit_hom : Carrier.Hom (M.R1.tensor M.Rv) ((KK).strCarrier [true, false]) (strTwoUnit (q := q)) :=
  (Carrier.Hom.id M.R1).kron (hom_strRightUnit M.Rv)

theorem hostChartG_eq : hostChartG (charts := charts) = strTwoUnit (q := q) * hostZChartR charts := by
  funext y w
  rcases y with ⟨y1, y2, u⟩
  cases u
  change hostZChartR charts (y1, y2) w =
    ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
      hostZChartR charts x w
  rw [Finset.sum_eq_single (y1, y2)]
  · simp [strRightUnit, Matrix.one_apply]
  · rintro ⟨a, b⟩ _ hab
    by_cases ha : y1 = a
    · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
      simp [strRightUnit, Matrix.one_apply, hb]
    · simp [strRightUnit, Matrix.one_apply, ha]
  · simp

include M in
theorem hostChartG_iso : (hostChartG (charts := charts))ᴴ * hostChartG (charts := charts) = 1 := by
  rw [hostChartG_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strTwoUnit (q := q))ᴴ,
    strTwoUnit_iso, Matrix.one_mul]
  exact M.chartR_iso

/-- **The chart of the host is a coisometry onto the string returning to the place**: `H H^* = l(p) r(p)`. -/
theorem hostStrChart_coiso :
    hostStrChartC M k r * (hostStrChartC M k r)ᴴ = returning (KK) (listL k) pR [true, false] := by
  have h := returnProj_hom (listL k) (M.R1.tensor M.Rv) ((KK).strCarrier [true, false]) _ (strTwoUnit_hom M)
    strTwoUnit_coiso pR
  have hP := host_returnProjC M k r
  change _ = returnProj (OF) (listL k) ((KK).strCarrier [true, false]) pR
  rw [h, hP, show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
    conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hostChartG_eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem hostStrChart_iso :
    (hostStrChartC M k r)ᴴ * hostStrChartC M k r =
      listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ) := by
  rw [show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
    conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
    hostChartG_iso M]

/-- The product `m_{Z'}` of the host of the mirror leg. -/
abbrev hostMulR : Matrix (pair.leftSupport × Fin q) ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ :=
  Structure.openedMul (coordinateCopy (C := pair.leftSupport))ᴴ M.rightSide.u (coordinateCopy (C := Fin q))ᴴ

/-- **The product of the host** `ε_{V,Vᵛ}` in the coordinates of the strings `V V̄` and `V V̄ V V̄`. -/
def hostProd : Matrix (ListTupC M k × strType q [true, false])
    ((ListTupC M k × strType q [true, false]) × (ListTupC M k × strType q [true, false])) ℂ :=
  returning (KK) (listL k) pR [true, false] * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capMidStr q) *
    strConcatTo (KK) (listL k) [true, false] [true, false] [true, false, true, false] rfl *
    (returning (KK) (listL k) pR [true, false] ⊗ₖ returning (KK) (listL k) pR [true, false])

theorem capConcat_hostProd :
    capConcatTo M (KK) (listL k) pR [true] [false] [true, false] rfl = hostProd M k r := by
  unfold capConcatTo
  rw [capJunction_host]
  rfl

/-- **The product of the host read through the chart** (Lemma 15.35, 7d, on the other side):
`ε_{V,Vᵛ} (H ⊗ H) = a^{1/2} H (1 ⊗ m_{Z'}) ε_{Z'} ((L_p ⊗ 1) ⊗ (L_p ⊗ 1))`. -/
theorem hostProd_chart :
    hostProd M k r * (hostStrChartC M k r ⊗ₖ hostStrChartC M k r) =
      chartUnitScale (Fin q) pair.leftSupport • (hostStrChartC M k r *
        (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M) *
          concatGen (listL k) (M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q)) *
        ((listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ)) ⊗ₖ
          (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ)))) := by
  set L := listLeft (OF) (listL k) pR with hL
  set G := hostChartG (charts := charts) with hG
  set cg := concatGen (listL k) (M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q) with hcg
  set s := chartUnitScale (Fin q) pair.leftSupport with hs
  set R := returning (KK) (listL k) pR [true, false] with hR
  set L1 := L ⊗ₖ (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ) with hL1
  set X := L1 ⊗ₖ L1 with hX
  have hs0 : s ≠ 0 := M.rightSide.scale_ne
  have hH : hostStrChartC M k r = ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) * L1 := by
    rw [hL1, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]; rfl
  have hRH : R * hostStrChartC M k r = hostStrChartC M k r := returning_hostStrChartColumn M k r
  have hcat : strConcatTo (KK) (listL k) [true, false] [true, false] [true, false, true, false] rfl *
      (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G)) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ chartPairOf G) * cg :=
    strConcatTo_chart (listL k) (KK) [true, false] [true, false] (M.DR.tensor M.AL) G (hostChartG_hom M) G
  have hcap : ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capMidStr q) *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ chartPairOf G) =
      s • (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) *
        ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul,
      capMid_chart_of (hostZChartR charts) (hostMulR M) s hs0 (host_algebraR M k r).2.1,
      ← mul_kronecker_mul, Matrix.one_mul, kronecker_smul]
  have hl : cg * (L1 ⊗ₖ (1 : Matrix (ListTupC M k × (pair.leftSupport × Fin q))
      (ListTupC M k × (pair.leftSupport × Fin q)) ℂ)) =
      (L ⊗ₖ (1 : Matrix ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q))
        ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ)) * cg :=
    concatGen_adjLeft (sort := listL k) (Pc := M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q) pR
  have h1 : cg * X = (L ⊗ₖ (1 : Matrix ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q))
        ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ)) *
      (cg * ((1 : Matrix (ListTupC M k × (pair.leftSupport × Fin q))
        (ListTupC M k × (pair.leftSupport × Fin q)) ℂ) ⊗ₖ L1)) := by
    rw [show X = (L1 ⊗ₖ (1 : Matrix (ListTupC M k × (pair.leftSupport × Fin q))
        (ListTupC M k × (pair.leftSupport × Fin q)) ℂ)) * ((1 : Matrix (ListTupC M k × (pair.leftSupport × Fin q))
        (ListTupC M k × (pair.leftSupport × Fin q)) ℂ) ⊗ₖ L1) by rw [hX, ← mul_kronecker_mul, Matrix.mul_one,
          Matrix.one_mul], ← Matrix.mul_assoc, hl, Matrix.mul_assoc]
  have hcgX : cg * X = (L ⊗ₖ (1 : Matrix ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q))
      ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ)) * (cg * X) := by
    conv_rhs => rw [h1, ← Matrix.mul_assoc, ← mul_kronecker_mul, listLeft_pR_idemColumn M k r, Matrix.one_mul]
    exact h1
  have hμL : ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M) *
      (L ⊗ₖ (1 : Matrix ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q))
        ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ)) =
      L1 * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M) := by
    rw [hL1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  set capM := (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ capMidStr q with hcapM
  set sc := strConcatTo (KK) (listL k) [true, false] [true, false] [true, false, true, false] rfl with hsc
  set A := ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) ⊗ₖ ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G)
    with hA
  set μ1 := (1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M with hμ1
  have hHH : hostStrChartC M k r ⊗ₖ hostStrChartC M k r = A * X := by
    rw [hH, hX, hA, mul_kronecker_mul]
  have step1 : R * capM * sc * (R ⊗ₖ R) * (hostStrChartC M k r ⊗ₖ hostStrChartC M k r) = R * capM * sc * (A * X) := by
    rw [Matrix.mul_assoc _ (R ⊗ₖ R), ← mul_kronecker_mul, hRH, hHH]
  have step2 : R * capM * sc * (A * X) = s • (R * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) * μ1 * (cg * X)) := by
    calc R * capM * sc * (A * X) = R * (capM * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ chartPairOf G)) * (cg * X) := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (R * capM) sc A, hcat]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcap, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  have step3 : R * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) * μ1 * (cg * X) =
      hostStrChartC M k r * (μ1 * cg) * X := by
    rw [hcgX, ← Matrix.mul_assoc, Matrix.mul_assoc (R * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G)) μ1, hμL,
      ← Matrix.mul_assoc (R * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G)) L1 μ1,
      Matrix.mul_assoc R ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ G) L1, ← hH, hRH]
    simp only [Matrix.mul_assoc]
  unfold hostProd
  rw [step1, step2, step3]

open SymPlGH.Evaluation.Odd.Opened in
/-- **The lists of rows pass the fine classes of columns trivially**: `ρ' = 1` on the lists of the coarse classes of
rows. -/
theorem rhoPassDR_block (a b : pair.leftSupport) :
    passageBlock (listRhoPass (OF) (listL k) M.DR) a b = if a = b then 1 else 0 := by
  ext z z'
  rw [passageBlock_rhoPass]
  have hc : cableBlocks (fun i => M.DR.pass (listL k i)) z' z = if z' = z then 1 else 0 := by
    unfold cableBlocks
    by_cases h : z' = z
    · subst h
      rw [if_pos rfl]
      apply List.prod_eq_one
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      change passageBlock (M.DR.pass false) _ _ = 1
      rw [M.DR_false]
      erw [coordinateCodeExchange_block]
      exact if_pos rfl
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      apply List.prod_eq_zero
      refine List.mem_ofFn.2 ⟨i, ?_⟩
      change passageBlock (M.DR.pass false) _ _ = 0
      rw [M.DR_false]
      erw [coordinateCodeExchange_block]
      exact if_neg hi
  rw [hc]
  by_cases h1 : z' = z
  · subst h1; by_cases h2 : a = b <;> simp [h2, Matrix.one_apply, eq_comm]
  · have h1' : ¬ z = z' := fun h => h1 h.symm
    by_cases h2 : a = b <;> simp [h1, h1', h2, Matrix.one_apply]

/-- **A passage with the lists untouched is the passage after `ρ'`** on the lists of rows. -/
theorem listPass_eq_rhoDR {X : Type} [Fintype X] [DecidableEq X] (c : Matrix (X × pair.leftSupport) (pair.leftSupport × X) ℂ) :
    listPass (OF) (listL k) c = successiveCarrierPassage (listRhoPass (OF) (listL k) M.DR) c := by
  ext ⟨⟨z, x⟩, a⟩ ⟨b, ⟨z', x'⟩⟩
  change passageBlock (listPass (OF) (listL k) c) a b (z, x) (z', x') =
    passageBlock (successiveCarrierPassage (listRhoPass (OF) (listL k) M.DR) c) a b (z, x) (z', x')
  rw [passageBlock_listPass, passageBlock_successiveCarrierPassage, Finset.sum_eq_single b]
  · rw [rhoPassDR_block, if_pos rfl]
  · intro h _ hh
    rw [rhoPassDR_block, if_neg hh, Matrix.zero_kronecker]
  · simp

theorem listPass_coiso {X : Type} [Fintype X] [DecidableEq X] (c : Matrix (X × pair.leftSupport) (pair.leftSupport × X) ℂ)
    (hc : c * cᴴ = 1) : listPass (OF) (listL k) c * (listPass (OF) (listL k) c)ᴴ = 1 := by
  have h1 : (1 : Matrix ((ListTupC M k × X) × pair.leftSupport) ((ListTupC M k × X) × pair.leftSupport) ℂ) =
      (1 : Matrix (ListTupC M k × X) (ListTupC M k × X) ℂ) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) :=
    Matrix.one_kronecker_one.symm
  have h2 := (hostSupply_mul_adj_iff c 1).1 (by rw [hc, Matrix.one_kronecker_one])
  rw [h1, hostSupply_mul_adj_iff]
  intro a b
  simp only [passageBlock_listPass, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← kron_finsum_right, h2 a b]
  split_ifs <;> simp

/-- **The concatenation of two copies of `𝒩 ⊗ Z'` commutes with the passages** `1 ⊗ c_{Z'}`, `c_{Z'}` being a map of
carriers and the lists of rows passing the fine classes of columns trivially. -/
theorem concatGenZ_commutes :
    CommutesPass (successiveCarrierPassage (listPass (OF) (listL k) (hostZPassR M)) (listPass (OF) (listL k) (hostZPassR M)))
      (listPass (OF) (listL k) (successiveCarrierPassage (hostZPassR M) (hostZPassR M)))
      (concatGen (listL k) (M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q)) := by
  rw [listPass_eq_rhoDR, listPass_eq_rhoDR]
  exact concatGen_commutes (listL k) M.DR (M.DR.tensor M.AL) (hostZPassR M) (hostZPassR_carrierHom M) (hostZPassR M)

/-- **The product of the host through its chart**: `ε_{V,Vᵛ} = a^{1/2} H ν (H^* ⊗ H^*)`,
`ν = (1 ⊗ m_{Z'}) ε_{Z'}`. -/
theorem hostProd_eq :
    hostProd M k r = chartUnitScale (Fin q) pair.leftSupport • (hostStrChartC M k r *
      (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ hostMulR M) *
        concatGen (listL k) (M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q)) *
      ((hostStrChartC M k r)ᴴ ⊗ₖ (hostStrChartC M k r)ᴴ)) := by
  have hRR : hostProd M k r * (returning (KK) (listL k) pR [true, false] ⊗ₖ returning (KK) (listL k) pR [true, false]) =
      hostProd M k r := by
    unfold hostProd
    rw [Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _), ← mul_kronecker_mul,
      returning_idem _ _ _ _ (pR_idemColumn M k r)]
  have hLH : (listLeft (OF) (listL k) pR ⊗ₖ (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ)) *
      (hostStrChartC M k r)ᴴ = (hostStrChartC M k r)ᴴ := by
    rw [show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
      conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
      Matrix.one_mul]
  rw [← hRR, ← hostStrChart_coiso M k r, mul_kronecker_mul, ← Matrix.mul_assoc, hostProd_chart, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc _ (_ ⊗ₖ _) (_ ⊗ₖ _), ← mul_kronecker_mul, hLH]

end Corner

end Mirror

section MirrorPasses

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

include hfin in
/-- **The passage through the host passes its product** (Lemma 15.35, 7d, on the other side, read on the mirror
strings): `c'_{tf} (1 ⊗ ε_{V,Vᵛ}) = (ε_{V,Vᵛ} ⊗ 1) c'_{tf} c'_{tf}`. -/
theorem hostProd_passes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage (stringPassColumn M k r [true, false]) (stringPassColumn M k r [true, false]))
      (stringPassColumn M k r [true, false]) (hostProd M k r) := by
  have hJ : CommutesPass (listPass (OF) (listL k) (hostZPassR M)) (stringPassColumn M k r [true, false])
      (hostStrChartC M k r) := stringPass_hostColumn M k r hfin hk
  have hc := (stringPass_onRangeColumn M k r hfin hk [true, false]).1
  have hc' := listPass_coiso M k (hostZPassR M) (hostZPass_unitaryC M).2
  have hJR : (hostStrChartC M k r)ᴴ * returning (KK) (listL k) pR [true, false] = (hostStrChartC M k r)ᴴ := by
    rw [← hostStrChart_coiso M k r, ← Matrix.mul_assoc, hostStrChart_iso M k r,
      show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
      conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
      Matrix.one_mul]
  have hν := (concatGenZ_commutes M k).passComp ((sideHostPass_mul M.rightSide).listPass (OF) (listL k))
  have h := passesHostMap_of_chart _ _ _ _ hJ hc hc' hJR _ _ _ (hostProd_eq M k r) hν
  exact (passesHostMap_iff_commutesPass _ _ _ _).1 h

end Corner

end MirrorPasses

end SymPlGH.Paper.Section15Steps
