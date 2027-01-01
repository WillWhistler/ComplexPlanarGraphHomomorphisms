module

public import SymPlGH.Paper.Section15PiecesT3_1572StringL4Defs
public import SymPlGH.Paper.Section15Lemma1575T2eCoordsPhys
public import SymPlGH.Paper.Section15PiecesChartStringDomainCalc
public import SymPlGH.Paper.Section15PiecesChartStringDomainMem
public import SymPlGH.Paper.Section15PiecesChartStringHerm
public import SymPlGH.Paper.Section15PiecesChartStringRight
public import SymPlGH.Paper.Section15PiecesChartSignedClosurePoints
public import SymPlGH.Paper.Section15PiecesT3_1572GapCons
public import SymPlGH.Paper.Section15Lemma1575StringProductMap
public import SymPlGH.Paper.Section15Lemma1570Printed
public import SymPlGH.Paper.Section15Lemma1572WholeListPrinted

/-!
# Lemma 15.76 (T3): the chart of the vector of an operator on a string

For a string `T` of pieces, a cut `e` and an operator `X` on `𝒩 ⊗ (Vᵛ V)^n` commuting with `L_e ⊗ 1` and with the
right actions, with its cut `X_e = (L_e ⊗ 1) T X T`:

* `stringOpVec_dot`: `⟨v, P̂_T^*(K)⟩ = tr(P̂_T(v)^* K)` for every vector `v`;
* `stringOpVec_cut`: the vector of the cut is the adjoint of the chart, `⟨v, P̂_T^*(X_e)⟩ = tr(ch_T(v)^* X)`;
* `stringOpMap_cut_chart`: the chart of the projection onto `𝖠_T` of `(L_e ⊗ 1) P̂_T^*(X_e)`, normalised by the unit
  (`⟨u, u⟩ / tr((L_e ⊗ 1) T)`), is `X_e`; `stringOpMap_cut_chart_of` for any map `g` with `(L_e ⊗ 1) g` the map
  `P̂_T^*(X_e)`;
* `stringDomainProj_cut_mem`: for a map `g` of the lifts from the unit, `P (L_e ⊗ 1) g` is a map of the calculus at `e`.

Paper: Lemma 15.76 (T3); Lemma 15.75 (T2e), the proof, *the map `ch_T` keeps inner products*, *it is onto*,
*two spaces*.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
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
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

local notation "Wc" => partCFamily M xfer roots conj keep positive d hpc

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "DWn" => fun (n : ℕ) => strType q (doubledWord n)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SCo" => stringChartCore M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ch" => pieceStringChart M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "PS" => pieceString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Pr" => stringDomainProj M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Dm" => stringDomain M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lw" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "MU" => mapUnitVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SV" => stringOpVec M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "SM" => stringOpMap M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Nr" => numRightString M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "EL[" e ", " n "]" =>
  (leftMulR (frobRegAlg R) e ⊗ₖ (1 : Matrix (strType q (doubledWord n)) (strType q (doubledWord n)) ℂ))

/-- **A chart that keeps inner products, onto the operators cut by a projection `I`, inverts its adjoint**: if the
image of `𝖣` under `ch` is the set of the operators `Y` with `I Y = Y = Y I` commuting with the operators `N z`, the
chart keeps the inner products up to `tr I / c₀`, and `⟨v, u⟩ = (c₀ / tr I) tr(ch(v)^* X)` on `𝖣` for a vector `u` of
`𝖣` and an operator `X` commuting with the `N z`, then `ch(u) = I X I`. -/
theorem chart_eq_of_adjoint {V ι Z : Type} [Fintype V] [Fintype ι] [DecidableEq ι]
    (ch : (V → ℂ) → Matrix ι ι ℂ) (Dsp : Submodule ℂ (V → ℂ)) (I X : Matrix ι ι ℂ) (N : Z → Matrix ι ι ℂ)
    (c₀ : ℂ) (u : V → ℂ) (hIh : Iᴴ = I) (hIi : I * I = I)
    (hrange : ∀ Y, (∃ v ∈ Dsp, ch v = Y) ↔ (I * Y = Y ∧ Y * I = Y ∧ ∀ z, Y * N z = N z * Y))
    (hIN : ∀ z, I * N z = N z * I) (hXN : ∀ z, X * N z = N z * X)
    (hip : ∀ v ∈ Dsp, ∀ w ∈ Dsp, c₀ * Matrix.trace ((ch v)ᴴ * ch w) = Matrix.trace I * (star v ⬝ᵥ w))
    (huD : u ∈ Dsp) (hus : ∀ v ∈ Dsp, star v ⬝ᵥ u = c₀ / Matrix.trace I * Matrix.trace ((ch v)ᴴ * X)) :
    ch u = I * X * I := by
  obtain ⟨w, hw, hchw⟩ : ∃ w ∈ Dsp, ch w = I * X * I := by
    refine (hrange _).mpr ⟨?_, ?_, fun z => ?_⟩
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hIi]
    · rw [Matrix.mul_assoc, hIi]
    · rw [Matrix.mul_assoc, hIN z, ← Matrix.mul_assoc, Matrix.mul_assoc I X, hXN z, ← Matrix.mul_assoc,
        hIN z, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hcut : ∀ v ∈ Dsp, I * ch v * I = ch v := fun v hv => by
    have h := (hrange (ch v)).mp ⟨v, hv, rfl⟩
    rw [h.1, h.2.1]
  have htr : ∀ v ∈ Dsp, Matrix.trace ((ch v)ᴴ * X) = Matrix.trace ((ch v)ᴴ * ch w) := fun v hv => by
    rw [hchw]
    calc Matrix.trace ((ch v)ᴴ * X) = Matrix.trace ((I * ch v * I)ᴴ * X) := by rw [hcut v hv]
      _ = Matrix.trace (I * ((ch v)ᴴ * I * X)) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hIh]
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ch v)ᴴ * I * X * I) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((ch v)ᴴ * (I * X * I)) := by simp only [Matrix.mul_assoc]
  by_cases hτ : Matrix.trace I = 0
  · have hI0 : I = 0 :=
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (by rw [hIh, hIi]; exact hτ)
    have hu0 := (hrange (ch u)).mp ⟨u, huD, rfl⟩
    rw [← hu0.1, hI0, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · have hc0 : ∀ v ∈ Dsp, star v ⬝ᵥ u = star v ⬝ᵥ w := by
      intro v hv
      by_cases hc : c₀ = 0
      · have h := hip v hv v hv
        have hvv : star v ⬝ᵥ v = 0 := by
          rw [hc, zero_mul] at h
          exact (mul_eq_zero.mp h.symm).resolve_left hτ
        rw [dotProduct_star_self_eq_zero.mp hvv, star_zero, zero_dotProduct, zero_dotProduct]
      · rw [hus v hv, htr v hv, div_mul_eq_mul_div, hip v hv w hw]
        field_simp
    have hdiff : u - w ∈ Dsp := Submodule.sub_mem _ huD hw
    have h0 : star (u - w) ⬝ᵥ (u - w) = 0 := by
      rw [dotProduct_sub, hc0 _ hdiff, sub_self]
    rw [sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h0), hchw]

/-- **The vector of an operator is the adjoint of `P̂_T`**: `⟨v, P̂_T^*(K)⟩ = tr(P̂_T(v)^* K)` for every vector `v` of
the lift of the word `𝖠₀ ⋯ 𝖠₀`. -/
theorem stringOpVec_dot (xs : List (Cs.X pieceSort))
    (K : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ) (v : LL k (zw xs.length) → ℂ) :
    star v ⬝ᵥ SV xs K = Matrix.trace ((SCo xs v)ᴴ * K) := by
  have hv : SCo xs v = ∑ p, v p • SCo xs (Pi.single p 1) := by
    have h := stringChartCore_sum M xfer roots conj keep positive d lxfer hpc R xs v
      (fun p => (Pi.single p 1 : LL k (zw xs.length) → ℂ))
    have hf : (fun r => ∑ p, v p * (Pi.single p 1 : LL k (zw xs.length) → ℂ) r) = v := by
      funext r
      simp [Pi.single_apply]
    rw [hf] at h
    exact h
  rw [hv, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
  simp only [dotProduct, Pi.star_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, stringOpVec]

/-- The left action `L_e ⊗ 1` of a projection `e` of `𝒩` on the string is self-adjoint and idempotent. -/
theorem stringLeft_herm_idem {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (n : ℕ) : (EL[e, n])ᴴ = EL[e, n] ∧ EL[e, n] * EL[e, n] = EL[e, n] := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  · rw [← Matrix.mul_kronecker_mul, ← leftMulR_regAlgProd _ (frobRegAlg_assoc R), hc.2.1, Matrix.one_mul]

/-- **The vector of the cut of an operator is the adjoint of the chart** (Lemma 15.75 (T2e), *two spaces*): for the
cut `X_e = (L_e ⊗ 1) T X T`, `⟨v, P̂_T^*(X_e)⟩ = tr(ch_T(v)^* X)` for every vector `v`. -/
theorem stringOpVec_cut {e : Fin k → ℂ} (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (xs : List (Cs.X pieceSort)) (X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ)
    (v : LL k (zw xs.length) → ℂ) :
    star v ⬝ᵥ SV xs (EL[e, xs.length] * PS xs * X * PS xs) = Matrix.trace ((Ch e xs v)ᴴ * X) := by
  rw [stringOpVec_dot]
  have hE := (stringLeft_herm_idem M xfer roots conj keep positive d lxfer hpc R hc xs.length).1
  have hT := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs
  have hTE := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e
  unfold pieceStringChart
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE, hT, hTE]
  calc Matrix.trace ((SCo xs v)ᴴ * (EL[e, xs.length] * PS xs * X * PS xs))
      = Matrix.trace (((SCo xs v)ᴴ * EL[e, xs.length] * PS xs * X) * PS xs) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace (PS xs * ((SCo xs v)ᴴ * EL[e, xs.length] * PS xs * X)) := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

include hper in
/-- **The maps of the lifts from the unit, cut by `e` and projected onto `𝖠_T`, are maps of the calculus**: for a
map `g` of the lifts from `𝒩` into the lift of `𝖠₀ ⋯ 𝖠₀` and a number `c`, `P (L_e ⊗ 1)(c g)` is a map of the calculus
at `e` from the unit. -/
theorem stringDomainProj_cut_mem (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (n : ℕ) (p : Fin n → Cs.X centreSortJ × Cs.X centreSortJ) {g : Matrix (LL k (zw n)) (LL k []) ℂ}
    (hg : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R g) (c : ℂ) :
    Pr e n p * (Lw (zw n) e * (c • g)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n) := by
  have hh : Lw (zw n) e * (c • g) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] (zw n) := by
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, hg, rfl⟩)
  exact (stringDomain_vecCol_of_map M xfer roots conj keep positive d lxfer hpc hper R O hc hC n p hh).2.2

include hper in
set_option maxHeartbeats 1000000 in
/-- **The chart of the vector of an operator** (Lemma 15.76 (T3); Lemma 15.75 (T2e), *the map `ch_T` keeps inner
products*, *it is onto*, *two spaces*): let the chart of the string `T = xs` at the cut `e` have the laws
`ReadingLawsPhys` on `𝖠_T` with the unit `one`, `P` the orthogonal projection onto `𝖠_T`, and `X` an operator on the
string commuting with `L_e ⊗ 1` and with the right actions, with the cut `X_e = (L_e ⊗ 1) T X T`. Then the projection
onto `𝖠_T` of `(L_e ⊗ 1)` applied to the map `P̂_T^*(X_e)` of the lifts, normalised by the unit
(`⟨one, one⟩ / tr((L_e ⊗ 1) T)`), has the chart `X_e`. -/
theorem stringOpMap_cut_chart (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (xs : List (Cs.X pieceSort)) (pairs : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
      ((zeroAlgPairBundle M xfer roots conj keep positive d hpc).L × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length))
      (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one : LL k (zw xs.length) → ℂ)
    (hL : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e xs pairs μ Sw one)
    (hP : Pr e xs.length pairs * Pr e xs.length pairs = Pr e xs.length pairs ∧
      (Pr e xs.length pairs)ᴴ = Pr e xs.length pairs)
    (X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ)
    (hXl : EL[e, xs.length] * X = X * EL[e, xs.length])
    (hXr : ∀ z, X * Nr xs.length z = Nr xs.length z * X) :
    Ch e xs (MU (Pr e xs.length pairs * (Lw (zw xs.length) e *
        ((star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)) •
          SM xs (EL[e, xs.length] * PS xs * X * PS xs))))) =
      EL[e, xs.length] * PS xs * X * PS xs := by
  unfold ReadingLawsPhys at hL
  beta_reduce at hL
  obtain ⟨-, -, ⟨hone, hchone⟩, -, ⟨-, hip⟩, -, hrange⟩ := hL
  obtain ⟨hEh, hEi⟩ := stringLeft_herm_idem M xfer roots conj keep positive d lxfer hpc R hc xs.length
  have hTh := chart_string_piece_herm M xfer roots conj keep positive d lxfer hpc R xs
  have hTi := chart_pieceString_idem M xfer roots conj keep positive d lxfer hpc R xs
  have hTE := chart_pieceString_leftLinear M xfer roots conj keep positive d lxfer hpc R xs e
  have hIh : (EL[e, xs.length] * PS xs)ᴴ = EL[e, xs.length] * PS xs := by
    rw [Matrix.conjTranspose_mul, hEh, hTh, hTE]
  have hIi : (EL[e, xs.length] * PS xs) * (EL[e, xs.length] * PS xs) = EL[e, xs.length] * PS xs := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (PS xs) (EL[e, xs.length]) (PS xs), hTE, Matrix.mul_assoc (EL[e, xs.length]) (PS xs) (PS xs),
      hTi, ← Matrix.mul_assoc (EL[e, xs.length]) (EL[e, xs.length]), hEi]
  have hYI : EL[e, xs.length] * PS xs * X * PS xs =
      (EL[e, xs.length] * PS xs) * X * (EL[e, xs.length] * PS xs) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc X (EL[e, xs.length]) (PS xs), ← hXl, Matrix.mul_assoc (EL[e, xs.length]) X (PS xs),
      ← Matrix.mul_assoc (PS xs) (EL[e, xs.length]), hTE, Matrix.mul_assoc (EL[e, xs.length]) (PS xs),
      ← Matrix.mul_assoc (EL[e, xs.length]) (EL[e, xs.length]), hEi]
  have hIN := ((hrange _).mp ⟨one, hone, hchone⟩).2.2
  have hPm := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs.length pairs
  have hLP : Lw (zw xs.length) e * Pr e xs.length pairs = Pr e xs.length pairs :=
    cutLiftCalc_wordLeft_cut M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hPm
  have hLh : (Lw (zw xs.length) e)ᴴ = Lw (zw xs.length) e := by
    unfold wordLeft
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, frobRegAlg_leftMulR_adj, hc.2.2]
  have hfixP : ∀ v ∈ Dm e xs.length pairs, Pr e xs.length pairs *ᵥ v = v := fun v hv => by
    obtain ⟨x, rfl⟩ := hv
    change Pr e xs.length pairs *ᵥ (Pr e xs.length pairs *ᵥ x) = Pr e xs.length pairs *ᵥ x
    rw [Matrix.mulVec_mulVec, hP.1]
  have hfixL : ∀ v ∈ Dm e xs.length pairs, Lw (zw xs.length) e *ᵥ v = v := fun v hv => by
    obtain ⟨x, rfl⟩ := hv
    change Lw (zw xs.length) e *ᵥ (Pr e xs.length pairs *ᵥ x) = Pr e xs.length pairs *ᵥ x
    rw [Matrix.mulVec_mulVec, hLP]
  have hadj : ∀ (A : Matrix (LL k (zw xs.length)) (LL k (zw xs.length)) ℂ) (v y : LL k (zw xs.length) → ℂ),
      star v ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ v) ⬝ᵥ y := fun A v y => by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  have hu : MU (Pr e xs.length pairs * (Lw (zw xs.length) e *
        ((star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)) •
          SM xs (EL[e, xs.length] * PS xs * X * PS xs)))) =
      Pr e xs.length pairs *ᵥ (Lw (zw xs.length) e *ᵥ ((star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)) •
        SV xs (EL[e, xs.length] * PS xs * X * PS xs))) := by
    change (Pr e xs.length pairs * (Lw (zw xs.length) e *
        ((star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)) •
          SM xs (EL[e, xs.length] * PS xs * X * PS xs)))) *ᵥ unitVecNil M xfer roots conj keep positive d lxfer hpc R = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    unfold stringOpMap
    rw [vecCol_mulVec_unitVecNil]
  refine Eq.trans ?_ hYI.symm
  refine chart_eq_of_adjoint (Ch e xs) (Dm e xs.length pairs) _ X (Nr xs.length) (star one ⬝ᵥ one) _
    hIh hIi hrange hIN hXr hip ?_ ?_
  · rw [hu]
    exact ⟨_, rfl⟩
  · intro v hv
    rw [hu, hadj, hP.2, hfixP v hv, hadj, hLh, hfixL v hv, dotProduct_smul, smul_eq_mul,
      stringOpVec_cut M xfer roots conj keep positive d lxfer hpc R hc xs X v]

include hper in
/-- **The chart of the vector of an operator, for a map `g` with `(L_e ⊗ 1) g = P̂_T^*(X_e)`** (Lemma 15.76 (T3)):
under the hypotheses of `stringOpMap_cut_chart`, `ch_T(P (L_e ⊗ 1)(c g)) = X_e` with `c = ⟨one, one⟩ / tr((L_e ⊗ 1) T)`. -/
theorem stringOpMap_cut_chart_of (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ}
    (hc : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e)
    (hC : InNumberedC M xfer roots conj keep positive d lxfer Wc R O e)
    (xs : List (Cs.X pieceSort)) (pairs : Fin xs.length → Cs.X centreSortJ × Cs.X centreSortJ)
    (μ : Matrix (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L
      ((zeroAlgPairBundle M xfer roots conj keep positive d hpc).L × (zeroAlgPairBundle M xfer roots conj keep positive d hpc).L) ℂ)
    (Sw : Matrix (wordL M xfer roots conj keep positive d hpc (zw xs.length))
      (wordL M xfer roots conj keep positive d hpc (zw xs.length)) ℂ)
    (one : LL k (zw xs.length) → ℂ)
    (hL : ReadingLawsPhys M xfer roots conj keep positive d lxfer hpc R e xs pairs μ Sw one)
    (hP : Pr e xs.length pairs * Pr e xs.length pairs = Pr e xs.length pairs ∧
      (Pr e xs.length pairs)ᴴ = Pr e xs.length pairs)
    (X : Matrix (Fin k × (DWn) xs.length) (Fin k × (DWn) xs.length) ℂ)
    (hXl : EL[e, xs.length] * X = X * EL[e, xs.length])
    (hXr : ∀ z, X * Nr xs.length z = Nr xs.length z * X)
    {g : Matrix (LL k (zw xs.length)) (LL k []) ℂ}
    (hg : Lw (zw xs.length) e * g = SM xs (EL[e, xs.length] * PS xs * X * PS xs)) :
    Ch e xs (MU (Pr e xs.length pairs * (Lw (zw xs.length) e *
        ((star one ⬝ᵥ one / Matrix.trace (EL[e, xs.length] * PS xs)) • g)))) =
      EL[e, xs.length] * PS xs * X * PS xs := by
  have h := stringOpMap_cut_chart M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs pairs μ Sw one hL
    hP X hXl hXr
  have hw : ∀ c : ℂ, Lw (zw xs.length) e * (c • g) =
      Lw (zw xs.length) e * (c • SM xs (EL[e, xs.length] * PS xs * X * PS xs)) := fun c => by
    rw [← hg, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
      wordLeft_idem M xfer roots conj keep positive d lxfer hpc R hc.2.1]
  rw [hw]
  exact h

end SymPlGH.Paper.Section15Steps
