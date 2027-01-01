module

public import SymPlGH.Paper.Section15PiecesChartDomainAppendRead
public import SymPlGH.Paper.Section15PiecesChartStringClose
public import SymPlGH.Paper.Section15PiecesChartUncutInside
public import SymPlGH.Paper.Section15Lemma1575StringProductMap

/-!
# Lemma 15.75 (T2e) in the signed coordinates: the rest of a string and the closure from the left

For `T = T₁ T′` with `eT₁ = T₁ ẽ`:

* `t2eCoords_rest`: the vector of `1 ⊗ X` at `e` is `u₁ ⊗ x′`, so `ω_e(1 ⊗ X) = 1 ⊗ ω(X)`, the matrix of `X` read in
  the coordinates carried from `e` along `T₁`;
* `t2eCoords_close_of_inputs`: the closure of the letters of `T₁` from the left of an operator passed by the lifts,
  with the vector `z` at `e`, leaves the operator with the vector `n` at `ẽ`, `τ n = (u₁^* ⊗ 1) z`; and its matrix
  in the carried coordinates is the partial trace over the factors of `T₁` of the matrix of `z` at `e`.

Paper: Lemma 15.75 (T2e); the proof, *the rest of a string* and *the closure from the left*.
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
local notation "Cl" => closeLeftStr M xfer roots conj keep positive d lxfer hpc R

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

/-- **The rest of a string** (Lemma 15.75 (T2e)): for `T = T₁ T′`, the product of the domains being that of `T₁` and
the domain of `T′` carried from `ẽ`, and `ch_T(u₁ ⊗ x′) = 1_{T₁} ⊗ ch_{T′}(b)` for the map `x′ = τ b`, a map `z` at
`e` in the domain of `T` whose chart is `1_{T₁} ⊗ ch_{T′}(b)`, for `b` in the domain of `T′` at `ẽ`, has the matrix
`ω_e(z) = ω(u₁) ⊗ ω(b)`, `ω(b)` read in the coordinates carried from `e` along `T₁`. -/
theorem t2eCoords_rest (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (hinj : Set.InjOn (Ch e (xs ++ ys)) (Dmn e (xs ++ ys).length pT))
    (one₁ : LL k W₁ → ℂ)
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hone : one₁ ∈ Dmn e xs.length p) (hcol : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (hins : ∀ x' ∈ (Kc e).maps [] V₁, ∀ b ∈ (Kc f).maps [] V₁, τ.τ [] V₁ b = x' →
      Ch e (xs ++ ys) (Uv ((LP (VC W₁ one₁) x').submatrix ((Ka) xs ys) id)) = (insT) b) :
    ∀ b ∈ (Kc f).maps [] V₁, ∀ z ∈ (Kc e).maps [] T₁,
      DP f ys.length p' * b = b → DP e (xs ++ ys).length pT * z = z →
      Ch e (xs ++ ys) (Uv z) = (insT) b →
      ω.ω [] (W₁ ++ V₁) (z.submatrix ((Ka) xs ys).symm id) =
        (ω.ω [] W₁ (VC W₁ one₁) ⊗ₖ (ω.carried τ).ω [] V₁ b).submatrix
          (ω.split W₁ V₁) (ω.split [] []) := by
  intro b hb z hz hfb hfz heq
  have htb := τ.maps _ hb
  have hm := chart_domain_append_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs ys hcol htb
  have hfu := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    xs.length p hP hone
  have hfm := chart_domain_append_fix_tau M xfer roots conj keep positive d lxfer hpc hper R O
    hc hC hf hF τ xs ys p p' pT happ hcol hb hfu hfb
  have eq := chart_domain_map_ext M xfer roots conj keep positive d lxfer hpc hper R O hc hC
    (xs ++ ys) pT hz hm hfz hfm hinj (heq.trans (hins _ htb b hb rfl).symm)
  exact chart_domain_append_read_prod M xfer roots conj keep positive d lxfer hpc hper R ω τ
    xs ys hcol hb eq

/-! ### Maps from the unit to the unit, and the inner products of vectors -/

include hper in
/-- **A map of the calculus at a cut from the unit to the unit is a multiple of the identity**, the multiple being its
trace over the trace of the cut: the signed space of the unit has one point. -/
theorem t2e_nil_scalar {e : Fin k → ℂ} (ω : CutSignedCoords (Kc e))
    {g : Matrix (LL k []) (LL k []) ℂ} (hg : g ∈ (Kc e).maps [] []) :
    g = (Matrix.trace g / Matrix.trace (leftMulR (frobRegAlg R) e)) • (Kc e).idm [] := by
  have hne : Matrix.trace (leftMulR (frobRegAlg R) e) ≠ 0 := ω.cutTrace_ne
  have hid := ω.trace _ (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e [])
  rw [ω.id, Matrix.trace_one] at hid
  have hidm : Matrix.trace ((Kc e).idm []) = Matrix.trace (leftMulR (frobRegAlg R) e) := by
    change Matrix.trace (wordLeft M xfer roots conj keep positive d lxfer hpc R [] e) = _
    unfold wordLeft
    rw [Matrix.trace_kronecker, Matrix.trace_one]
    have hc1 : Fintype.card (wordL M xfer roots conj keep positive d hpc []) = 1 := rfl
    rw [hc1, Nat.cast_one, mul_one]
  rw [hidm] at hid
  have hcard : Fintype.card (ω.S []) = 1 := by
    have h1 : (Kc e).cutTrace = Matrix.trace (leftMulR (frobRegAlg R) e) := rfl
    rw [h1] at hid
    have : ((Fintype.card (ω.S []) : ℕ) : ℂ) = 1 := by
      have := hid.symm
      rw [mul_eq_left₀ hne] at this
      exact this
    exact_mod_cast this
  obtain ⟨s₀, hs₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have htr := ω.trace g hg
  have htrω : Matrix.trace (ω.ω [] [] g) = ω.ω [] [] g s₀ s₀ := by
    unfold Matrix.trace Matrix.diag
    rw [Finset.sum_eq_single s₀ (fun b _ hb => absurd (hs₀ b) hb) (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : (Kc e).cutTrace = Matrix.trace (leftMulR (frobRegAlg R) e) := rfl
  rw [h1, htrω] at htr
  have hc : Matrix.trace g / Matrix.trace (leftMulR (frobRegAlg R) e) = ω.ω [] [] g s₀ s₀ := by
    rw [htr, mul_div_cancel_left₀ _ hne]
  rw [hc]
  have hmem : g - (ω.ω [] [] g s₀ s₀) • (Kc e).idm [] ∈ (Kc e).maps [] [] :=
    Submodule.sub_mem _ hg (Submodule.smul_mem _ _
      (cutLiftCalc_idm_mem M xfer roots conj keep positive d lxfer hpc hper R e []))
  have h0 := ω.faithful _ hmem (by
    rw [map_sub, map_smul, ω.id]
    ext s t
    rw [hs₀ s, hs₀ t]
    simp)
  exact (sub_eq_zero.mp h0)

/-- The inner product of the vectors of two maps from the unit is the vector product of the composite at the unit. -/
theorem t2e_vec_inner {U : List (LiftObj M xfer roots conj keep positive d hpc)}
    (a b : Matrix (LL k U) (LL k []) ℂ) :
    star (Uv a) ⬝ᵥ Uv b = star (Uvec) ⬝ᵥ ((aᴴ * b) *ᵥ Uvec) := by
  change star (a *ᵥ Uvec) ⬝ᵥ (b *ᵥ Uvec) = _
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

include hper in
/-- **The inner product of the vectors of two maps of the calculus from the unit**: the trace of `a^* b` over the trace
of the cut, times the inner product of the unit with its cut. -/
theorem t2e_vec_inner_trace (O : OuterOpening (shoreFamily M)) {e : Fin k → ℂ} (hc : Cp e)
    (ω : CutSignedCoords (Kc e)) {U : List (LiftObj M xfer roots conj keep positive d hpc)}
    {a b : Matrix (LL k U) (LL k []) ℂ} (ha : a ∈ (Kc e).maps [] U) (hb : b ∈ (Kc e).maps [] U) :
    star (Uv a) ⬝ᵥ Uv b = (Matrix.trace (aᴴ * b) / Matrix.trace (leftMulR (frobRegAlg R) e)) *
      (star (Uvec) ⬝ᵥ ((Kc e).idm [] *ᵥ Uvec)) := by
  have hm : aᴴ * b ∈ (Kc e).maps [] [] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hb
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 ha)
  rw [t2e_vec_inner]
  conv_lhs => rw [t2e_nil_scalar M xfer roots conj keep positive d lxfer hpc hper R ω hm]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The chart of the zero vector is zero. -/
theorem t2e_chart_zero (e : Fin k → ℂ) (xs : List (Cs.X pieceSort)) : Ch e xs 0 = 0 := by
  rw [chart_string_eq_uncut, map_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero]

/-- A map from the unit fixed by the domain projection has its vector in the domain. -/
theorem t2e_uv_mem {e : Fin k → ℂ} {n : ℕ} {p : Fin n → PA} {w : Matrix (LL k (zw n)) (LL k []) ℂ}
    (hw : DP e n p * w = w) : Uv w ∈ Dmn e n p := by
  refine ⟨Uv w, ?_⟩
  change DP e n p *ᵥ (w *ᵥ Uvec) = w *ᵥ Uvec
  rw [Matrix.mulVec_mulVec, hw]

/-- A map from the unit along an equality of words. -/
theorem t2e_maps_cast {e : Fin k → ℂ} {U V : List (LiftObj M xfer roots conj keep positive d hpc)} (h : U = V)
    {z : Matrix (LL k U) (LL k []) ℂ} (hz : z ∈ (Kc e).maps [] U) :
    z.submatrix (Equiv.cast (congrArg (LL k) h)).symm id ∈ (Kc e).maps [] V := by
  subst h
  simpa using hz

/-- Moving a reindexing of the rows across an adjoint product. -/
theorem t2e_conj_submatrix {A B C : Type} [Fintype A] [Fintype B] (σ : A ≃ B) (X : Matrix B C ℂ)
    (Y : Matrix A C ℂ) : (X.submatrix σ id)ᴴ * Y = Xᴴ * Y.submatrix σ.symm id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp σ (fun b => star (X b i) * Y (σ.symm b) j)]
  simp

set_option quotPrecheck false in
set_option hygiene false in
local notation "Ec" => fun c : Fin k → ℂ => fun xs : List (Cs.X pieceSort) =>
  (leftMulR (frobRegAlg R) c ⊗ₖ (1 : Matrix ((Dw) xs.length) ((Dw) xs.length) ℂ)) * PS xs

include hper in
/-- **The closure from the left, its vector** (Lemma 15.75 (T2e), *the closure from the left*): for `T = T₁ T′`, the
closure of the letters of `T₁` from the left of the chart of a map `z` of the calculus at `e` in the domain of `T` is
the chart of a map `n` at `ẽ` in the domain of `T′`; then `τ n = (u₁^* ⊗ 1) z`. The inner products of the readings
of `T` at `e` and of `T′` at `ẽ` (normalised by their units `u`, `u′`) are compared through the units:
`tr ch_{T′}(u′) · tr L_ẽ · tr(u^* u) = tr ch_T(u) · tr L_e · tr(u′^* u′)`. -/
theorem t2eCoords_close_tau (O : OuterOpening (shoreFamily M)) {e f : Fin k → ℂ}
    (hc : Cp e) (hC : NC O e) (hf : Cp f) (hF : NC O f)
    (ω : CutSignedCoords (Kc e)) (τ : CalcReading (Kc e) (Kc f)) (xs ys : List (Cs.X pieceSort))
    (hsurj : ∀ h ∈ (Kc e).maps [] V₁, ∃ h' ∈ (Kc f).maps [] V₁, τ.τ [] V₁ h' = h)
    (p : Fin xs.length → PA) (p' : Fin ys.length → PA) (pT : Fin (xs ++ ys).length → PA)
    (happ : (DP e (xs ++ ys).length pT).submatrix ((Ka) xs ys).symm ((Ka) xs ys).symm =
      LP (DP e xs.length p) (τ.τ V₁ V₁ (DP f ys.length p')))
    (hP : DP e xs.length p * DP e xs.length p = DP e xs.length p)
    (hP' : DP f ys.length p' * DP f ys.length p' = DP f ys.length p')
    (one₁ : LL k W₁ → ℂ) (hone₁ : one₁ ∈ Dmn e xs.length p) (hcol₁ : VC W₁ one₁ ∈ (Kc e).maps [] W₁)
    (one : LL k T₁ → ℂ) (hcol : VC T₁ one ∈ (Kc e).maps [] T₁)
    (hone : one ∈ Dmn e (xs ++ ys).length pT ∧ Ch e (xs ++ ys) one = (Ec) e (xs ++ ys))
    (hip : star one ⬝ᵥ one ≠ 0 ∧ ∀ v ∈ Dmn e (xs ++ ys).length pT, ∀ w ∈ Dmn e (xs ++ ys).length pT,
      (star one ⬝ᵥ one) * Matrix.trace ((Ch e (xs ++ ys) v)ᴴ * Ch e (xs ++ ys) w) =
        Matrix.trace ((Ec) e (xs ++ ys)) * (star v ⬝ᵥ w))
    (one' : LL k V₁ → ℂ) (hcol' : VC V₁ one' ∈ (Kc f).maps [] V₁)
    (hone' : one' ∈ Dmn f ys.length p' ∧ Ch f ys one' = (Ec) f ys)
    (hip' : star one' ⬝ᵥ one' ≠ 0 ∧ ∀ v ∈ Dmn f ys.length p', ∀ w ∈ Dmn f ys.length p',
      (star one' ⬝ᵥ one') * Matrix.trace ((Ch f ys v)ᴴ * Ch f ys w) = Matrix.trace ((Ec) f ys) * (star v ⬝ᵥ w))
    (hinj' : Set.InjOn (Ch f ys) (Dmn f ys.length p'))
    (hins : ∀ x' ∈ (Kc e).maps [] V₁, ∀ b ∈ (Kc f).maps [] V₁, τ.τ [] V₁ b = x' →
      Ch e (xs ++ ys) (Uv ((LP (VC W₁ one₁) x').submatrix ((Ka) xs ys) id)) = (insT) b)
    (hN1 : Matrix.trace (Ch f ys one') * Matrix.trace (leftMulR (frobRegAlg R) f) *
        Matrix.trace ((VC T₁ one)ᴴ * VC T₁ one) =
      Matrix.trace (Ch e (xs ++ ys) one) * Matrix.trace (leftMulR (frobRegAlg R) e) *
        Matrix.trace ((VC V₁ one')ᴴ * VC V₁ one')) :
    ∀ z ∈ (Kc e).maps [] T₁, ∀ n ∈ (Kc f).maps [] V₁,
      DP e (xs ++ ys).length pT * z = z → DP f ys.length p' * n = n →
      Ch f ys (Uv n) = Cl ys xs (Ch e (xs ++ ys) (Uv z)) →
      τ.τ [] V₁ n = LP (VC W₁ one₁)ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) * z.submatrix ((Ka) xs ys).symm id := by
  intro z hz n hn hfz hfn hcl
  let E : SignedCoordsAt.LiftCut M xfer roots conj keep positive d lxfer hpc R :=
    ⟨e, hc, chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC⟩
  have hbim : ∀ {U U' : List (LiftObj M xfer roots conj keep positive d hpc)} {h : Matrix (LL k U') (LL k U) ℂ},
      h ∈ (Kc e).maps U U' → _ := fun hh =>
    SignedCoordsAt.isLiftBimod_of_mem M xfer roots conj keep positive d lxfer hpc hper R E hh
  have hPm1 := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hc hC xs.length p
  have hPm' := stringDomainProj_mem_cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R O hf hF ys.length p'
  set Ph : Matrix (LL k V₁) (LL k V₁) ℂ := τ.τ V₁ V₁ (DP f ys.length p') with hPhdef
  have hPhm : Ph ∈ (Kc e).maps V₁ V₁ := τ.maps _ hPm'
  have hPhidem : Ph * Ph = Ph := by rw [hPhdef, ← τ.comp _ _ hPm' hPm', hP']
  set u₁ := VC W₁ one₁ with hu₁def
  set zt := z.submatrix ((Ka) xs ys).symm id with hztdef
  have hztm : zt ∈ (Kc e).maps [] (W₁ ++ V₁) :=
    t2e_maps_cast M xfer roots conj keep positive d lxfer hpc hper R (Za xs ys) hz
  have hztfix : LP (DP e xs.length p) Ph * zt = zt := by
    rw [← happ, hztdef, Matrix.submatrix_mul_equiv, hfz]
  have hu₁a : u₁ᴴ ∈ (Kc e).maps W₁ [] :=
    cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.2 hcol₁
  set Q := u₁ᴴ * DP e xs.length p with hQdef
  have hQm : Q ∈ (Kc e).maps W₁ [] :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hPm1 hu₁a
  have hweq : LP u₁ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) * zt = LP Q Ph * zt := by
    conv_lhs => rw [← hztfix]
    rw [← Matrix.mul_assoc, ← liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R u₁ᴴ
      (DP e xs.length p) (1 : Matrix (LL k V₁) (LL k V₁) ℂ) Ph (hbim hPm1).2
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]), Matrix.one_mul]
  have hLm : LP Q Ph ∈ (Kc e).maps (W₁ ++ V₁) ([] ++ V₁) :=
    cutLiftCalc_prod_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hc.1
      (chart_word_agree_of_inNumberedC M xfer roots conj keep positive d lxfer hpc R O hC) hQm hPhm
  set w : Matrix (LL k V₁) (LL k []) ℂ := LP u₁ᴴ (1 : Matrix (LL k V₁) (LL k V₁) ℂ) * zt with hwdef
  have hwm : w ∈ (Kc e).maps [] V₁ := by
    rw [hweq]
    exact cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hc.2.1 hztm hLm
  have hPhw : Ph * w = w := by
    have key : Ph * (show Matrix (LL k V₁) (LL k (W₁ ++ V₁)) ℂ from LP Q Ph) = LP Q Ph := by
      have h1 : (LP (1 : Matrix (LL k []) (LL k []) ℂ) Ph : Matrix (LL k V₁) (LL k V₁) ℂ) = Ph :=
        liftWordProd_nil_left M xfer roots conj keep positive d lxfer hpc R Ph
      have h2 := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
        (1 : Matrix (LL k []) (LL k []) ℂ) Q Ph Ph (hbim hQm).2 (hbim hPhm).1
      rw [Matrix.one_mul, hPhidem, h1] at h2
      exact h2.symm
    rw [hweq, ← Matrix.mul_assoc, key]
  -- the constants
  have hcE : Matrix.trace (leftMulR (frobRegAlg R) e) ≠ 0 := ω.cutTrace_ne
  have hcF : Matrix.trace (leftMulR (frobRegAlg R) f) ≠ 0 := (ω.carried τ).cutTrace_ne
  set sE := star (Uvec) ⬝ᵥ ((Kc e).idm [] *ᵥ Uvec) with hsE
  set sF := star (Uvec) ⬝ᵥ ((Kc f).idm [] *ᵥ Uvec) with hsF
  set G := Matrix.trace ((VC T₁ one)ᴴ * VC T₁ one) with hG
  set G' := Matrix.trace ((VC V₁ one')ᴴ * VC V₁ one') with hG'
  have hone_e : star one ⬝ᵥ one = (G / Matrix.trace (leftMulR (frobRegAlg R) e)) * sE := by
    have h := t2e_vec_inner_trace M xfer roots conj keep positive d lxfer hpc hper R O hc ω hcol hcol
    rwa [show Uv (VC T₁ one) = one from vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R T₁ one] at h
  have hone_f : star one' ⬝ᵥ one' = (G' / Matrix.trace (leftMulR (frobRegAlg R) f)) * sF := by
    have h := t2e_vec_inner_trace M xfer roots conj keep positive d lxfer hpc hper R O hf (ω.carried τ) hcol' hcol'
    rwa [show Uv (VC V₁ one') = one' from vecCol_mulVec_unitVecNil M xfer roots conj keep positive d lxfer hpc R V₁ one'] at h
  have hGne : G ≠ 0 := by
    intro h0; apply hip.1; rw [hone_e, h0, zero_div, zero_mul]
  have hsEne : sE ≠ 0 := by
    intro h0; apply hip.1; rw [hone_e, h0, mul_zero]
  have hG'ne : G' ≠ 0 := by
    intro h0; apply hip'.1; rw [hone_f, h0, zero_div, zero_mul]
  have hsFne : sF ≠ 0 := by
    intro h0; apply hip'.1; rw [hone_f, h0, mul_zero]
  have ht'ne : Matrix.trace ((Ec) f ys) ≠ 0 := by
    intro h0
    have h := hip'.2 one' hone'.1 one' hone'.1
    rw [h0, zero_mul, mul_eq_zero, or_iff_right hip'.1, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at h
    have h2 := hinj' hone'.1 (Submodule.zero_mem _) (h.trans (t2e_chart_zero M xfer roots conj keep positive d lxfer hpc R f ys).symm)
    apply hip'.1; rw [h2, star_zero, zero_dotProduct]
  -- the pairing with every transported map of the domain at ẽ
  have key : ∀ b ∈ (Kc f).maps [] V₁, DP f ys.length p' * b = b →
      Matrix.trace ((τ.τ [] V₁ b)ᴴ * τ.τ [] V₁ n) = Matrix.trace ((τ.τ [] V₁ b)ᴴ * w) := by
    intro b hb hfb
    set x' : Matrix (LL k V₁) (LL k []) ℂ := τ.τ [] V₁ b with hx'
    have hx'm : x' ∈ (Kc e).maps [] V₁ := τ.maps _ hb
    set zb := (LP u₁ x').submatrix ((Ka) xs ys) id with hzb
    have hzbm := chart_domain_append_mem M xfer roots conj keep positive d lxfer hpc hper R O hc hC
      xs ys hcol₁ hx'm
    have hfu := chart_domain_fix_vecCol M xfer roots conj keep positive d lxfer hpc hper R O hc hC
      xs.length p hP hone₁
    have hzbfix := chart_domain_append_fix_tau M xfer roots conj keep positive d lxfer hpc hper R O
      hc hC hf hF τ xs ys p p' pT happ hcol₁ hb hfu hfb
    -- physical pairings
    have h1 := hip'.2 _ (t2e_uv_mem M xfer roots conj keep positive d lxfer hpc R hfb) _
      (t2e_uv_mem M xfer roots conj keep positive d lxfer hpc R hfn)
    have hins' := hins x' hx'm b hb rfl
    beta_reduce at hins'
    rw [hcl, ← chart_string_close_cut_trace M xfer roots conj keep positive d lxfer hpc R hc ys xs
      (Ch f ys (Uv b)) (Uv z), ← hins'] at h1
    have h2 := hip.2 _ (t2e_uv_mem M xfer roots conj keep positive d lxfer hpc R hzbfix) _
      (t2e_uv_mem M xfer roots conj keep positive d lxfer hpc R hfz)
    rw [hone_f, t2e_vec_inner_trace M xfer roots conj keep positive d lxfer hpc hper R O hf (ω.carried τ) hb hn] at h1
    rw [hone_e, t2e_vec_inner_trace M xfer roots conj keep positive d lxfer hpc hper R O hc ω hzbm hz] at h2
    -- the product with the unit of `T₁`
    have hzw : zbᴴ * z = x'ᴴ * w := by
      rw [hzb, t2e_conj_submatrix]
      have hsplit : (LP u₁ x' : Matrix (LL k (W₁ ++ V₁)) (LL k []) ℂ) =
          (show Matrix (LL k (W₁ ++ V₁)) (LL k V₁) ℂ from LP u₁ (1 : Matrix (LL k V₁) (LL k V₁) ℂ)) * x' := by
        have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R
          u₁ (1 : Matrix (LL k []) (LL k []) ℂ) (1 : Matrix (LL k V₁) (LL k V₁) ℂ) x'
          (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
        rw [Matrix.mul_one, Matrix.one_mul, liftWordProd_nil_left] at h
        exact h
      rw [hsplit, Matrix.conjTranspose_mul, liftWordProd_one_right_conjTranspose, Matrix.mul_assoc]
    -- the transport keeps the traces
    have hbn : (τ.τ [] V₁ b)ᴴ * τ.τ [] V₁ n = τ.τ [] [] (bᴴ * n) := by
      rw [τ.comp n bᴴ hn (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.2 hb),
        τ.adj b hb]
    have htr := τ.trace (bᴴ * n) (cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.1 hn
      (cutLiftCalc_adj_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.2 hb))
    change Matrix.trace (leftMulR (frobRegAlg R) e) * _ = Matrix.trace (leftMulR (frobRegAlg R) f) * _ at htr
    rw [hbn, ← hzw]
    rw [hone.2] at hN1
    rw [hone'.2] at hN1
    set X := Matrix.trace ((Ch e (xs ++ ys) (Uv zb))ᴴ * Ch e (xs ++ ys) (Uv z))
    set A := Matrix.trace (bᴴ * n)
    set B := Matrix.trace (zbᴴ * z)
    set t := Matrix.trace ((Ec) e (xs ++ ys))
    set t' := Matrix.trace ((Ec) f ys)
    set cE := Matrix.trace (leftMulR (frobRegAlg R) e)
    set cF := Matrix.trace (leftMulR (frobRegAlg R) f)
    -- h1 : G'/cF * sF * X = t' * (A/cF * sF);  h2 : G/cE * sE * X = t * (B/cE * sE)
    have e1 : G' * X = t' * A := by
      apply mul_left_cancel₀ (div_ne_zero hsFne hcF)
      calc sF / cF * (G' * X) = G' / cF * sF * X := by ring
        _ = t' * (A / cF * sF) := h1
        _ = sF / cF * (t' * A) := by ring
    have e2 : G * X = t * B := by
      apply mul_left_cancel₀ (div_ne_zero hsEne hcE)
      calc sE / cE * (G * X) = G / cE * sE * X := by ring
        _ = t * (B / cE * sE) := h2
        _ = sE / cE * (t * B) := by ring
    have e3 : t' * G * (A * cE - B * cF) = 0 := by
      linear_combination (-G * cE) * e1 + (cE * G') * e2 - B * hN1
    have e4 : A * cE = B * cF := sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left (mul_ne_zero ht'ne hGne))
    apply mul_left_cancel₀ hcF
    rw [← htr]
    linear_combination e4
  set D : Matrix (LL k V₁) (LL k []) ℂ := τ.τ [] V₁ n - w with hDdef
  have hDm : D ∈ (Kc e).maps [] V₁ := Submodule.sub_mem _ (τ.maps n hn) hwm
  have hPhD : Ph * D = D := by
    rw [hDdef, Matrix.mul_sub, hPhw, hPhdef, ← τ.comp n _ hn hPm', hfn]
  obtain ⟨b₀, hb₀, hτb₀⟩ := hsurj D hDm
  have hbm : DP f ys.length p' * b₀ ∈ (Kc f).maps [] V₁ :=
    cutLiftCalc_comp_mem M xfer roots conj keep positive d lxfer hpc hper R hf.2.1 hb₀ hPm'
  have hτb : τ.τ [] V₁ (DP f ys.length p' * b₀) = D := by
    rw [τ.comp b₀ _ hb₀ hPm', hτb₀, ← hPhdef, hPhD]
  have hfb : DP f ys.length p' * (DP f ys.length p' * b₀) = DP f ys.length p' * b₀ := by
    rw [← Matrix.mul_assoc, hP']
  have hk := key _ hbm hfb
  rw [hτb] at hk
  have h0 : Matrix.trace (Dᴴ * (τ.τ [] V₁ n - w)) = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, hk, sub_self]
  have hD0 : D = 0 := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := D)).mp h0
  exact sub_eq_zero.mp hD0

end SymPlGH.Paper.Section15Steps
