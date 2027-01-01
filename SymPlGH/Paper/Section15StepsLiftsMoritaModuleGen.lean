module

public import SymPlGH.Paper.Section15StepsLiftsMoritaModule
public import SymPlGH.Paper.Section15StepsLiftsMoritaMapsGen

/-!
# Section 15.11, Lemma 15.43(iv): the insertion of the cup into `M` and the contraction of `H`, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

With the normalised cap `a` (`normCapNGen`):

* `cupInsGen`: `ι : M → E ⊗ M`, `m ↦ m ⊗ a^*(𝟙)`, in the coordinates of the host; `cupIns_gramGen`:
  `ι^* (E ⊗ 1) ι = P`, from `cupInsN_hostGen` (`ι` is cut to the host and to `M`) and `cupInsN_isoGen`.
* `capConGen`: `β : H ⊗ E → H`, `h ⊗ (m ⊗ h') ↦ a(h ⊗ m) h'`; `capCon_gramGen`: `β (1 ⊗ E) β^* = Q`.
* `host_mhGen`: `ε^* E ε = B_{MH} (P ⊗ Q)`, with the reassociated forms `host_mh_kronGen`, `host_mh_kron'Gen`.
* `capConNGen`, `capCon_absorbGen`, `capCon_mulVecGen`: `β (v ⊗ ε(x ⊗ y)) = a(v ⊗ x) y`.
* `mCapConGen`, `host_contractGen`: (64a) `e m = (M ⊗ β)(e ⊗ E)`, `e = ε^* E`, `m = c^{-1/2} m_E`
  (from `host_contract_vecGen` on product vectors).
* `cupInsN_balGen`, `cupIns_adj_mulVecGen`: `ι^*(ε(x ⊗ y) ⊗ x') = r(a(y ⊗ x')) x`; `cupInsAdjHGen`, `host_split_adjGen`:
  (64a) in adjoint form, `m (E ⊗ e^*) = e^* (ι^* ⊗ H)`.
* `cupIns_rightGen`: `ι` is right linear; `cupIns_isoGen`: `ι^* ι = 1`; `cupInsAdjH_coisoGen`, `cupInsAdjH_balGen`;
  `hostMulN_coisoGen`: the normalised product is a coisometry onto the host, `m m^* = E`.
* `cupIns_coassocGen` (from `cupIns_coassoc_vecGen`): (64a) coassociativity, `P ι^* (m ⊗ M) = P ι^* (E ⊗ ι^*)`;
  `listRight_mulVec_frameProd`, `normCapN_right_vecGen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

variable (M : pair.ShoreMatrices C finite charts)
  (K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q) {n : ℕ} (sort : Fin (n + 2) → Bool)
  (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ) (c : ℝ)

variable (L : LegPlaceLaws K sort pc)

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "G0" => CodeFamily.Tup (shoreFamily M) sort × strType q []
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "aN" => normCapNGen M K sort pc c
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "l0" => adjLeft (Y := strType q []) (shoreFamily M) sort

/-- The concatenation `M ⊗ 𝒩 → M`, the right action, and its adjoint. -/
abbrev rightConcGen : Matrix Gm (Gm × G0) ℂ := strConcatTo K sort [true] [] [true] rfl

/-- `M → M ⊗ (H ⊗ M)`, `m ↦ m ⊗ a^*(𝟙)`. -/
def cupInsNGen : Matrix (Gm × (Gh × Gm)) Gm ℂ := ((1 : Matrix Gm Gm ℂ) ⊗ₖ (aN)ᴴ) * (rightConcGen M K sort)ᴴ

/-- **The insertion `ι : M → E ⊗ M`**, `m ↦ m ⊗ a^*(𝟙)`, read in the coordinates of the host. -/
def cupInsGen : Matrix (Eh × Gm) Gm ℂ :=
  (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id

/-- The host in the coordinates `M ⊗ H`: `ε^* E ε = B (P ⊗ Q)`. -/
theorem host_mhGen : εEᴴ * E * εE = balanceWith sort rM lH * (Pm ⊗ₖ Qh) := by
  rw [Matrix.mul_assoc, returning_host_concatGen, ← Matrix.mul_assoc]
  congr 1
  exact strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]

/-- The balance `B_{MH}` with the cuts, beside `M`, reassociated. -/
theorem host_mh_kronGen :
    ((balanceWith sort rM lH * (Pm ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gm Gh Gm).symm
        (Equiv.prodAssoc Gm Gh Gm).symm =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((rM (Pi.single p.1 1) * Pm) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) := by
  rw [balanceWith, Matrix.sum_mul]
  simp only [Matrix.smul_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨a, b, d⟩ ⟨a', b', d'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {M K sort pc c} in
/-- **The insertion is cut to the host and to `M`**: `(ε^* E ε ⊗ 1) ι = ι P`, at an idempotent, Hermitian place. -/
theorem cupInsN_hostGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    ((balanceWith sort rM lH * (Pm ⊗ₖ Qh)) ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gm Gh Gm).symm
        (Equiv.prodAssoc Gm Gh Gm).symm * cupInsNGen M K sort pc c = cupInsNGen M K sort pc c * Pm := by
  -- the cut `Q` and the left action pass the adjoint of the cap
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hcutQ' : (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * aNᴴ = aNᴴ := by
    have := congrArg conjTranspose hcutQ
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hQh] at this
  have hleft : ∀ η, (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * aNᴴ = aNᴴ * l0 η := fun η =>
    (adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) (lB := l0)
      (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
      (fun η η' h => adjLeft_respects sort η η' h) aN (normCapN_leftGen M K sort pc c) η).symm
  -- the right concatenation and the left action, and its balance
  have hε : (rightConcGen M K sort)ᴴ * Pm = (Pm ⊗ₖ (1 : Matrix G0 G0 ℂ)) * (rightConcGen M K sort)ᴴ := by
    have h := strConcat_adjLeft (K := K) (sort := sort) [true] [] pc
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul] at h'
    have e1 : (adjLeft (Y := strType q [true]) (shoreFamily M) sort pc ⊗ₖ (1 : Matrix G0 G0 ℂ))ᴴ =
        Pm ⊗ₖ (1 : Matrix G0 G0 ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one]
      exact congrArg (fun A => A ⊗ₖ (1 : Matrix G0 G0 ℂ)) hPh
    have e2 : (adjLeft (Y := strType q ([true] ++ [])) (shoreFamily M) sort pc)ᴴ = Pm := hPh
    rw [e1, e2] at h'
    exact h'.symm
  have hbal : balanceWith sort rM l0 * (rightConcGen M K sort)ᴴ = (rightConcGen M K sort)ᴴ := by
    have hb := strConcat_adjoint_mul (K := K) (sort := sort) [true] []
    have hc := strConcatTo_coisometry K sort [true] [] [true] rfl
    change (rightConcGen M K sort)ᴴ * rightConcGen M K sort = balanceWith sort rM l0 at hb
    rw [← hb, Matrix.mul_assoc, hc, Matrix.mul_one]
  have term : ∀ p : Gs × Gs, ((rM (Pi.single p.1 1) * Pm) ⊗ₖ ((lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * (rightConcGen M K sort)ᴴ) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * ((rM (Pi.single p.1 1) ⊗ₖ l0 (Pi.single p.2 1)) *
        ((Pm ⊗ₖ (1 : Matrix G0 G0 ℂ)) * (rightConcGen M K sort)ᴴ)) := by
    intro p
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show (lH (Pi.single p.2 1) * Qh) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (lH (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, hcutQ', hleft]
    simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsum : ∀ Z : Matrix (Gm × G0) Gm ℂ,
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * ((rM (Pi.single p.1 1) ⊗ₖ l0 (Pi.single p.2 1)) * Z)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * (balanceWith sort rM l0 * Z) := by
    intro Z
    simp only [balanceWith, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul]
  rw [host_mh_kronGen, cupInsNGen, Matrix.sum_mul]
  rw [Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul, term p], hsum, ← hε, ← Matrix.mul_assoc
    (balanceWith sort rM l0), hbal, Matrix.mul_assoc]

variable {M K sort pc c} in
theorem cupInsN_isoGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1) :
    (cupInsNGen M K sort pc c)ᴴ * cupInsNGen M K sort pc c = 1 := by
  simp only [cupInsNGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Gm Gm ℂ) ⊗ₖ aN), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    normCapN_coisoGen M K sort pc c hc h, Matrix.one_kronecker_one, Matrix.one_mul]
  exact strConcatTo_coisometry K sort [true] [] [true] rfl

variable {M K sort pc c} in
/-- **The insertion is an isometry onto the host beside `M`**: `ι^* (E ⊗ 1) ι = P`. -/
theorem cupIns_gramGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    (cupInsGen M K sort pc c)ᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * cupInsGen M K sort pc c = Pm := by
  simp only [cupInsGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (E ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc (εEᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, conj_sub_equiv, show εEᴴ * (E * εE) = εEᴴ * E * εE from (Matrix.mul_assoc _ _ _).symm,
    host_mhGen, Matrix.mul_assoc, cupInsN_hostGen hQi hPi hQh hPh, ← Matrix.mul_assoc, cupInsN_isoGen hc h, Matrix.one_mul]

local notation "r0" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [])

/-- The concatenation `𝒩 ⊗ H → H`, the left action. -/
abbrev leftConcGen : Matrix Gh (G0 × Gh) ℂ := strConcatTo K sort [] [false] [false] rfl

/-- **The contraction `β : H ⊗ E → H`**, `h ⊗ (m ⊗ h') ↦ a(h ⊗ m) h'`, in the coordinates of the host. -/
def capConGen : Matrix Gh (Gh × Eh) ℂ :=
  leftConcGen M K sort * (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm *
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ)

/-- The balance `B_{MH}` with the cuts, after `H`, reassociated. -/
theorem host_mh_kron'Gen :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ (balanceWith sort rM lH * (Pm ⊗ₖ Qh))).submatrix (Equiv.prodAssoc Gh Gm Gh)
        (Equiv.prodAssoc Gh Gm Gh) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) := by
  rw [balanceWith, Matrix.sum_mul]
  simp only [Matrix.smul_mul, ← Matrix.mul_kronecker_mul]
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {M K sort pc c} in
include L in
/-- **The contraction is a coisometry onto `H`**: `β (1 ⊗ E) β^* = Q`. -/
theorem capCon_gramGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    capConGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * (capConGen M K sort pc c)ᴴ = Qh := by
  have hcutP : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hr : ∀ η, aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) = r0 η * aN := normCapN_rightGen (L := L) M K sort pc c
  have hbal : leftConcGen M K sort * balanceWith sort r0 lH = leftConcGen M K sort :=
    strConcat_mul_balance (K := K) (sort := sort) [] [false]
  have hQ : leftConcGen M K sort * ((1 : Matrix G0 G0 ℂ) ⊗ₖ Qh) = Qh * leftConcGen M K sort :=
    strConcat_adjRight K sort [] [false] pc
  have hco : leftConcGen M K sort * (leftConcGen M K sort)ᴴ = 1 :=
    strConcatTo_coisometry K sort [] [false] [false] rfl
  have term : ∀ p : Gs × Gs, (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      (((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) ⊗ₖ (lH (Pi.single p.2 1) * Qh)) *
        (aN ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ = (r0 (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1)) *
          ((1 : Matrix G0 G0 ℂ) ⊗ₖ Qh) := by
    intro p
    have h1 : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) = r0 (Pi.single p.1 1) * aN := by
      rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (rM (Pi.single p.1 1) * Pm)) =
          ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.1 1)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
        ← Matrix.mul_assoc, hr, Matrix.mul_assoc, hcutP]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, h1, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, normCapN_coisoGen M K sort pc c hc h, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hsum : ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      ((r0 (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1)) * ((1 : Matrix G0 G0 ℂ) ⊗ₖ Qh)) =
      balanceWith sort r0 lH * ((1 : Matrix G0 G0 ℂ) ⊗ₖ Qh) := by
    simp only [balanceWith, Matrix.sum_mul, Matrix.smul_mul]
  simp only [capConGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ E), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc ((aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm),
    ← Matrix.mul_assoc ((aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * (E * εE)))),
    conj_sub_equiv', Equiv.symm_symm, show εEᴴ * (E * εE) = εEᴴ * E * εE from (Matrix.mul_assoc _ _ _).symm,
    host_mhGen, host_mh_kron'Gen, Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, term]
  rw [hsum, ← Matrix.mul_assoc (leftConcGen M K sort), ← Matrix.mul_assoc (leftConcGen M K sort), hbal, hQ, Matrix.mul_assoc,
    hco, Matrix.mul_one]

/-- The contraction before the host coordinates: `Φ : H ⊗ (M ⊗ H) → H`, `h ⊗ m ⊗ h' ↦ a(h ⊗ m) h'`. -/
def capConNGen : Matrix Gh (Gh × (Gm × Gh)) ℂ :=
  leftConcGen M K sort * (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm

theorem capCon_eqGen : capConGen M K sort pc c = capConNGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εEᴴ) := rfl

include L in
/-- The contraction absorbs the balance of `M ⊗ H`. -/
theorem capConN_balanceGen :
    capConNGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ balanceWith sort rM lH) = capConNGen M K sort pc c := by
  have hr : ∀ η, aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) = r0 η * aN := normCapN_rightGen (L := L) M K sort pc c
  have hbal : leftConcGen M K sort * balanceWith sort r0 lH = leftConcGen M K sort :=
    strConcat_mul_balance (K := K) (sort := sort) [] [false]
  have key : (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ balanceWith sort rM lH) =
      balanceWith sort r0 lH * (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Gh Gm Gh).symm := by
    have e : ((1 : Matrix Gh Gh ℂ) ⊗ₖ balanceWith sort rM lH) =
        (∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          (((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.1 1)) ⊗ₖ lH (Pi.single p.2 1))).submatrix
          (Equiv.prodAssoc Gh Gm Gh).symm (Equiv.prodAssoc Gh Gm Gh).symm := by
      ext ⟨a, b, d⟩ ⟨a', b', d'⟩
      simp only [balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hXY : (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
          (((1 : Matrix Gh Gh ℂ) ⊗ₖ rM (Pi.single p.1 1)) ⊗ₖ lH (Pi.single p.2 1))) =
        balanceWith sort r0 lH * (aN ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [Matrix.mul_sum, balanceWith, Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hr]
    rw [e, ← Matrix.submatrix_mul _ _ id (Equiv.prodAssoc Gh Gm Gh).symm (Equiv.prodAssoc Gh Gm Gh).symm
      (Equiv.prodAssoc Gh Gm Gh).symm.bijective, hXY, Matrix.submatrix_mul _ _ id id (Equiv.prodAssoc Gh Gm Gh).symm
      Function.bijective_id, Matrix.submatrix_id_id]
  rw [capConNGen, Matrix.mul_assoc, key, ← Matrix.mul_assoc, hbal]

include L in
theorem capCon_absorbGen : capConGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) = capConNGen M K sort pc c := by
  rw [capCon_eqGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hb : εEᴴ * εE = balanceWith sort rM lH := strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  rw [hb, capConN_balanceGen (L := L)]

include L in
/-- **The contraction on a vector of the host**: `β(v ⊗ ε(x ⊗ y)) = a(v ⊗ x) y`. -/
theorem capCon_mulVecGen (v : Gh → ℂ) (x : Gm → ℂ) (y : Gh → ℂ) :
    capConGen M K sort pc c *ᵥ (fun p => v p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2) =
      lH (fun g => (aN *ᵥ fun r => v r.1 * x r.2) (nilPt M sort g)) *ᵥ y := by
  have h1 : (fun p : Gh × Eh => v p.1 * (εE *ᵥ fun r => x r.1 * y r.2) p.2) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ εE) *ᵥ fun p => v p.1 * (fun r : Gm × Gh => x r.1 * y r.2) p.2 := by
    rw [kron_mulVec_prodVec (1 : Matrix Gh Gh ℂ) εE v (fun r : Gm × Gh => x r.1 * y r.2), Matrix.one_mulVec]
  rw [h1, Matrix.mulVec_mulVec, capCon_absorbGen (L := L), capConNGen, ← Matrix.mulVec_mulVec, Matrix.submatrix_mulVec_equiv]
  have h2 : ((fun p : Gh × (Gm × Gh) => v p.1 * (fun r : Gm × Gh => x r.1 * y r.2) p.2) ∘
      (Equiv.prodAssoc Gh Gm Gh).symm.symm) = fun p => (fun r : Gh × Gm => v r.1 * x r.2) p.1 * y p.2 := by
    funext p
    obtain ⟨⟨a, b⟩, d⟩ := p
    simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply]
    ring
  rw [h2, Function.comp_id, kron_mulVec_prodVec aN (1 : Matrix Gh Gh ℂ) (fun r : Gh × Gm => v r.1 * x r.2) y,
    Matrix.one_mulVec]
  have h3 : (fun p : G0 × Gh => (aN *ᵥ fun r : Gh × Gm => v r.1 * x r.2) p.1 * y p.2) =
      fun p => (fun g : Gs => (aN *ᵥ fun r : Gh × Gm => v r.1 * x r.2) (nilPt M sort g)) p.1.1 * y p.2 := by
    funext p
    obtain ⟨⟨g, u⟩, h⟩ := p
    rfl
  rw [h3]
  exact strConcat_nil_mulVec K sort [false]
    (fun g : Gs => (aN *ᵥ fun r : Gh × Gm => v r.1 * x r.2) (nilPt M sort g)) y

/-- The contraction of `H` after `M ⊗ H`: `M ⊗ β : (M ⊗ H) ⊗ E → M ⊗ H`. -/
def mCapConGen : Matrix (Gm × Gh) ((Gm × Gh) × Eh) ℂ :=
  ((1 : Matrix Gm Gm ℂ) ⊗ₖ capConGen M K sort pc c).submatrix id (Equiv.prodAssoc Gm Gh Eh)

variable {M K sort pc c} in
include L in
/-- **The product of the host against the contraction**, on product vectors of the host:
`(√c)^{-1} e m (ε(x₁ ⊗ y₁) ⊗ ε(x₂ ⊗ y₂)) = (M ⊗ β)(e ⊗ E)(ε(x₁ ⊗ y₁) ⊗ ε(x₂ ⊗ y₂))`, `e = ε^* E`. -/
theorem host_contract_vecGen (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (x₁ x₂ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ *ᵥ (E *ᵥ (hostMulGen M K sort pc *ᵥ
        (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.2)))) =
      mCapConGen M K sort pc c *ᵥ (fun p => (εEᴴ *ᵥ (E *ᵥ (εE *ᵥ fun r => x₁ r.1 * y₁ r.2))) p.1 *
        (E *ᵥ (εE *ᵥ fun r => x₂ r.1 * y₂ r.2)) p.2) := by
  have hr := isRightActionOf_adjRight (Y := strType q [true]) (sort := sort)
    (KindCharts.strCarrier K [true])
  have hl := isLeftActionOf_adjLeft (Y := strType q [false]) (F := shoreFamily M) (sort := sort)
  have hEE : ∀ z, E *ᵥ (E *ᵥ z) = E *ᵥ z := fun z => by
    rw [Matrix.mulVec_mulVec, returning_idem K sort pc (padded []) hp]
  have hK : ∀ x y, εEᴴ *ᵥ (E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2)) =
      balanceWith sort rM lH *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, host_mhGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  have hE : ∀ x y, E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2) = εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concatGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  set lam := legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2 with hlam
  -- the left side
  have hPP : Pm *ᵥ (rM lam *ᵥ (Pm *ᵥ x₁)) = rM lam *ᵥ (Pm *ᵥ x₁) := by
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam,
      Matrix.mul_assoc, hPi]
  have hQQ : Qh *ᵥ (Qh *ᵥ y₂) = Qh *ᵥ y₂ := by rw [Matrix.mulVec_mulVec, hQi]
  rw [hostMul_concatGen (L := L), hEE, hK, hPP, hQQ]
  -- the balance moves the list to `H`
  have hb := congrArg (fun A => A *ᵥ fun r : Gm × Gh => (Pm *ᵥ x₁) r.1 * (Qh *ᵥ y₂) r.2)
    (balanceWith_balance (sort := sort) hr hl lam)
  simp only at hb
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec, kron_mulVec_prodVec, Matrix.one_mulVec,
    Matrix.one_mulVec] at hb
  rw [hb, hK, hE]
  -- the right side, term by term
  set μ : Gs → ℂ := fun g => (aN *ᵥ fun r : Gh × Gm => (Qh *ᵥ y₁) r.1 * (Pm *ᵥ x₂) r.2) (nilPt M sort g) with hμ
  have hμl : μ = ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • lam := by
    funext g
    have hc' : legCap K sort pc *ᵥ (fun r : Gh × Gm => (Qh *ᵥ y₁) r.1 * (Pm *ᵥ x₂) r.2) = lam := by
      rw [← kron_mulVec_prodVec, Matrix.mulVec_mulVec, legCap_cutGen M K sort pc hQi hPi]
    rw [hμ, ← hc']
    simp only [normCapNGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, mul_assoc]
  have hterm : ∀ p : Gs × Gs, mCapConGen M K sort pc c *ᵥ (fun q => (fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x₁)) r.1 *
      (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y₁)) r.2) q.1 * (εE *ᵥ fun r => (Pm *ᵥ x₂) r.1 * (Qh *ᵥ y₂) r.2) q.2) =
      fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x₁)) r.1 * (lH (Pi.single p.2 1) *ᵥ (lH μ *ᵥ (Qh *ᵥ y₂))) r.2 := by
    intro p
    rw [mCapConGen, one_kron_assoc_mulVec, capCon_mulVecGen (L := L)]
    have hv : (fun r : Gh × Gm => (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y₁)) r.1 * (Pm *ᵥ x₂) r.2) =
        (lH (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => (Qh *ᵥ y₁) r.1 * (Pm *ᵥ x₂) r.2 := by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec]
    rw [hv, Matrix.mulVec_mulVec _ aN, normCapN_leftGen, ← Matrix.mulVec_mulVec _ (l0 (Pi.single p.2 1)) aN]
    have hf : (fun g : Gs => (l0 (Pi.single p.2 1) *ᵥ (aN *ᵥ fun r : Gh × Gm => (Qh *ᵥ y₁) r.1 * (Pm *ᵥ x₂) r.2))
        (nilPt M sort g)) = (shoreFamily M).frameProd sort (Pi.single p.2 1) μ := by
      rw [← listLeft_mulVec_frameProd]
      funext g
      simp only [hμ, Matrix.mulVec, dotProduct, adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_strNil,
        nil_one_entry, mul_one]
    rw [hf, adjLeft_mul, ← Matrix.mulVec_mulVec _ (lH (Pi.single p.2 1)) (lH μ)]
  have hsplit : (fun q : (Gm × Gh) × Eh => (∑ p : Gs × Gs,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x₁)) r.1 * (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y₁)) r.2) q.1 *
        (εE *ᵥ fun r => (Pm *ᵥ x₂) r.1 * (Qh *ᵥ y₂) r.2) q.2) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        fun q => (fun r => (rM (Pi.single p.1 1) *ᵥ (Pm *ᵥ x₁)) r.1 *
          (lH (Pi.single p.2 1) *ᵥ (Qh *ᵥ y₁)) r.2) q.1 * (εE *ᵥ fun r => (Pm *ᵥ x₂) r.1 * (Qh *ᵥ y₂) r.2) q.2 := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hR : mCapConGen M K sort pc c *ᵥ (fun q => (balanceWith sort rM lH *ᵥ fun r => (Pm *ᵥ x₁) r.1 * (Qh *ᵥ y₁) r.2) q.1 *
      (εE *ᵥ fun r => (Pm *ᵥ x₂) r.1 * (Qh *ᵥ y₂) r.2) q.2) =
      balanceWith sort rM lH *ᵥ fun r => (Pm *ᵥ x₁) r.1 * (lH μ *ᵥ (Qh *ᵥ y₂)) r.2 := by
    rw [balanceWith_mulVec_prod_morita, balanceWith_mulVec_prod_morita, hsplit, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hterm]
  rw [hR, hμl, adjLeft_smul_vec, Matrix.smul_mulVec, ← Matrix.mulVec_smul]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {M K sort pc c} in
include L in
/-- **(64a) The product of the host against the contraction**: `e m = (M ⊗ β)(e ⊗ E)`, with `e = ε^* E` and
the normalised product `m = (√c)^{-1} m_E`. -/
theorem host_contractGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ * E * hostMulGen M K sort pc) =
      mCapConGen M K sort pc c * ((εEᴴ * E) ⊗ₖ E) := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have key : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ * E * hostMulGen M K sort pc) * (εE ⊗ₖ εE) =
      mCapConGen M K sort pc c * ((εEᴴ * E) ⊗ₖ E) * (εE ⊗ₖ εE) := by
    refine matrix_ext_prod4 fun x₁ y₁ x₂ y₂ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec εE εE (fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2), Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, host_contract_vecGen (L := L) hp hQi hPi, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have e1 : ∀ X : Matrix (Gm × Gh) (Eh × Eh) ℂ, X = X * (εE ⊗ₖ εE) * (εEᴴ ⊗ₖ εEᴴ) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ * E * hostMulGen M K sort pc)), key, ← e1]

/-- **The insertion lies in the product over `𝒩`**: `(B_{MH} ⊗ 1) ι = ι` on `M ⊗ (H ⊗ M)`. -/
theorem cupInsN_balGen :
    (balanceWith sort rM lH ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gm Gh Gm).symm
        (Equiv.prodAssoc Gm Gh Gm).symm * cupInsNGen M K sort pc c = cupInsNGen M K sort pc c := by
  have hleft : ∀ η, (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * aNᴴ = aNᴴ * l0 η := fun η =>
    (adj_comm_left sort (lA := fun η => lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) (lB := l0)
      (fun η η' h => kron_one_respects (adjLeft_respects sort η η' h))
      (fun η η' h => adjLeft_respects sort η η' h) aN (normCapN_leftGen M K sort pc c) η).symm
  have hbal : balanceWith sort rM l0 * (rightConcGen M K sort)ᴴ = (rightConcGen M K sort)ᴴ := by
    have hb := strConcat_adjoint_mul (K := K) (sort := sort) [true] []
    have hc := strConcatTo_coisometry K sort [true] [] [true] rfl
    change (rightConcGen M K sort)ᴴ * rightConcGen M K sort = balanceWith sort rM l0 at hb
    rw [← hb, Matrix.mul_assoc, hc, Matrix.mul_one]
  have hk : (balanceWith sort rM lH ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix (Equiv.prodAssoc Gm Gh Gm).symm
      (Equiv.prodAssoc Gm Gh Gm).symm =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (rM (Pi.single p.1 1) ⊗ₖ (lH (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gm Gm ℂ))) := by
    ext ⟨a, b, d⟩ ⟨a', b', d'⟩
    simp only [balanceWith, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.kroneckerMap_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have term : ∀ p : Gs × Gs, (rM (Pi.single p.1 1) ⊗ₖ (lH (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * (rightConcGen M K sort)ᴴ) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * ((rM (Pi.single p.1 1) ⊗ₖ l0 (Pi.single p.2 1)) * (rightConcGen M K sort)ᴴ) := by
    intro p
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hleft, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hsum : ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * ((rM (Pi.single p.1 1) ⊗ₖ l0 (Pi.single p.2 1)) * (rightConcGen M K sort)ᴴ)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ aNᴴ) * (balanceWith sort rM l0 * (rightConcGen M K sort)ᴴ) := by
    simp only [balanceWith, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul]
  rw [hk, cupInsNGen, Matrix.sum_mul]
  rw [Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_mul, term p], hsum, hbal]

/-- **The adjoint of the insertion on a vector of the host beside `M`**:
`ι^*(ε(x ⊗ y) ⊗ x') = r(a(y ⊗ x')) x`. -/
theorem cupIns_adj_mulVecGen (x x' : Gm → ℂ) (y : Gh → ℂ) :
    (cupInsGen M K sort pc c)ᴴ *ᵥ (fun p => (εE *ᵥ fun r => x r.1 * y r.2) p.1 * x' p.2) =
      rM (fun g => (aN *ᵥ fun r => y r.1 * x' r.2) (nilPt M sort g)) *ᵥ x := by
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have hbh : (balanceWith sort rM lH)ᴴ = balanceWith sort rM lH := by
    rw [← hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hN : (cupInsNGen M K sort pc c)ᴴ * (balanceWith sort rM lH ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix
      (Equiv.prodAssoc Gm Gh Gm).symm (Equiv.prodAssoc Gm Gh Gm).symm = (cupInsNGen M K sort pc c)ᴴ := by
    have := congrArg conjTranspose (cupInsN_balGen M K sort pc c)
    rwa [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, hbh] at this
  have h1 : (fun p : Eh × Gm => (εE *ᵥ fun r => x r.1 * y r.2) p.1 * x' p.2) =
      (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun p => (fun r : Gm × Gh => x r.1 * y r.2) p.1 * x' p.2 := by
    rw [kron_mulVec_prodVec εE (1 : Matrix Gm Gm ℂ) (fun r : Gm × Gh => x r.1 * y r.2) x', Matrix.one_mulVec]
  rw [h1, cupInsGen, conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, conjTranspose_kronecker,
    conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hb, conjTranspose_submatrix, sub_mul_equiv, hN,
    Matrix.submatrix_mulVec_equiv, Function.comp_id]
  have h2 : (fun p : (Gm × Gh) × Gm => (fun r : Gm × Gh => x r.1 * y r.2) p.1 * x' p.2) ∘
      (Equiv.prodAssoc Gm Gh Gm).symm = fun p => x p.1 * (fun r : Gh × Gm => y r.1 * x' r.2) p.2 := by
    funext p
    obtain ⟨a, b, d⟩ := p
    simp only [Function.comp, Equiv.prodAssoc_symm_apply]
    ring
  rw [h2, cupInsNGen, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec (1 : Matrix Gm Gm ℂ) aN x
      (fun r : Gh × Gm => y r.1 * x' r.2), Matrix.one_mulVec]
  have h3 : (fun p : Gm × G0 => x p.1 * (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) p.2) =
      fun p => x p.1 * (fun g : Gs => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g)) p.2.1 := by
    funext p
    obtain ⟨m, g, u⟩ := p
    rfl
  rw [h3]
  exact strConcat_nilRight_mulVecGen M K sort x (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x' r.2) (nilPt M sort g))

/-- The insertion beside `H`, reassociated: `ι^* ⊗ H : E ⊗ (M ⊗ H) → M ⊗ H`. -/
def cupInsAdjHGen : Matrix (Gm × Gh) (Eh × (Gm × Gh)) ℂ :=
  ((cupInsGen M K sort pc c)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix id (Equiv.prodAssoc Eh Gm Gh).symm

variable {M K sort pc c} in
include L in
/-- **(64a), adjoint form**: `m (E ⊗ e^*) = e^* (ι^* ⊗ H)`, with `e^* = E ε` and `m = c^{-1/2} m_E`. -/
theorem host_split_adjGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMulGen M K sort pc * (E ⊗ₖ (E * εE))) = E * εE * cupInsAdjHGen M K sort pc c := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hE : ∀ x y, E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2) = εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concatGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  have hPP : ∀ (lam : Gs → ℂ) (x : Gm → ℂ), Pm *ᵥ (rM lam *ᵥ (Pm *ᵥ x)) = rM lam *ᵥ (Pm *ᵥ x) := by
    intro lam x
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc, show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam,
      Matrix.mul_assoc, hPi]
  have hPr : ∀ (lam : Gs → ℂ) (x : Gm → ℂ), Pm *ᵥ (rM lam *ᵥ x) = rM lam *ᵥ (Pm *ᵥ x) := by
    intro lam x
    simp only [Matrix.mulVec_mulVec]
    rw [show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam]
  have hQQ : ∀ y, Qh *ᵥ (Qh *ᵥ y) = Qh *ᵥ y := fun y => by rw [Matrix.mulVec_mulVec, hQi]
  have hPPx : ∀ x, Pm *ᵥ (Pm *ᵥ x) = Pm *ᵥ x := fun x => by rw [Matrix.mulVec_mulVec, hPi]
  have key : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMulGen M K sort pc * (E ⊗ₖ (E * εE))) *
      (εE ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) = E * εE * cupInsAdjHGen M K sort pc c *
      (εE ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) := by
    refine matrix_ext_prod4 fun x₁ y₁ x₂ y₂ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec εE (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) (fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2),
      Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec E (E * εE) (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2),
      ← Matrix.mulVec_mulVec _ E εE, hE, hE, hostMul_concatGen (L := L), hQQ, hPPx]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cupInsAdjHGen, Matrix.submatrix_mulVec_equiv, Function.comp_id]
    have h2 : (fun p : Eh × (Gm × Gh) => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 * (fun r : Gm × Gh => x₂ r.1 * y₂ r.2) p.2) ∘
        (Equiv.prodAssoc Eh Gm Gh).symm.symm = fun p => (fun q : Eh × Gm => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) q.1 * x₂ q.2) p.1 *
          y₂ p.2 := by
      funext p
      obtain ⟨⟨a, b⟩, d⟩ := p
      simp only [Function.comp, Equiv.symm_symm, Equiv.prodAssoc_apply]
      ring
    rw [h2, kron_mulVec_prodVec (cupInsGen M K sort pc c)ᴴ (1 : Matrix Gh Gh ℂ)
      (fun q : Eh × Gm => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) q.1 * x₂ q.2) y₂, Matrix.one_mulVec, cupIns_adj_mulVecGen,
      hE, hPr]
    -- the two lists agree
    have hc' : legCap K sort pc *ᵥ (fun u : Gh × Gm => (Qh *ᵥ y₁) u.1 * (Pm *ᵥ x₂) u.2) =
        legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2 := by
      rw [← kron_mulVec_prodVec, Matrix.mulVec_mulVec, legCap_cutGen M K sort pc hQi hPi]
    have hμ : (fun g => (aN *ᵥ fun r : Gh × Gm => y₁ r.1 * x₂ r.2) (nilPt M sort g)) =
        ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) := by
      funext g
      simp only [normCapNGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
        Pi.smul_apply, Finset.mul_sum, mul_assoc]
    have hs : ∀ (s : ℂ) (A : Matrix Gm Gm ℂ) (v : Gm → ℂ) (w : Gh → ℂ),
        (fun r : Gm × Gh => ((s • A) *ᵥ v) r.1 * w r.2) = s • fun r => (A *ᵥ v) r.1 * w r.2 := by
      intro s A v w
      funext r
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hc', hμ, adjRight_smul_vec, hs, Matrix.mulVec_smul, Matrix.mulVec_smul, hE, hPPx, hQQ, hPr]
  have e1 : ∀ X : Matrix Eh (Eh × (Gm × Gh)) ℂ,
      X = X * (εE ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) * (εEᴴ ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (hostMulGen M K sort pc * (E ⊗ₖ (E * εE)))), key, ← e1]

include L in
/-- **The insertion is right linear**: `ι r(η) = (1 ⊗ r(η)) ι`. -/
theorem cupIns_rightGen (η : Gs → ℂ) :
    cupInsGen M K sort pc c * rM η = ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM η) * cupInsGen M K sort pc c := by
  have hζ : (rightConcGen M K sort)ᴴ * rM η = ((1 : Matrix Gm Gm ℂ) ⊗ₖ r0 η) * (rightConcGen M K sort)ᴴ :=
    adj_comm_right sort (rA := fun η => (1 : Matrix Gm Gm ℂ) ⊗ₖ r0 η) (rB := rM)
      (fun η η' h => one_kron_respects (adjRight_respects sort _ η η' h))
      (fun η η' h => adjRight_respects sort _ η η' h) (rightConcGen M K sort)
      (fun η => strConcat_adjRight K sort [true] [] η) η
  have ha : aNᴴ * r0 η = ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) * aNᴴ :=
    adj_comm_right sort (rA := fun η => (1 : Matrix Gh Gh ℂ) ⊗ₖ rM η) (rB := r0)
      (fun η η' h => one_kron_respects (adjRight_respects sort _ η η' h))
      (fun η η' h => adjRight_respects sort _ η η' h) aN (normCapN_rightGen (L := L) M K sort pc c) η
  have hN : cupInsNGen M K sort pc c * rM η =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η)) * cupInsNGen M K sort pc c := by
    rw [cupInsNGen, Matrix.mul_assoc, hζ, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ha,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hk : ((1 : Matrix Gm Gm ℂ) ⊗ₖ ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM η)).submatrix (Equiv.prodAssoc Gm Gh Gm)
      (Equiv.prodAssoc Gm Gh Gm) = ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ rM η) := by
    ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
    simp only [Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  rw [cupInsGen, Matrix.mul_assoc, show (cupInsNGen M K sort pc c).submatrix (Equiv.prodAssoc Gm Gh Gm) id * rM η =
      (cupInsNGen M K sort pc c * rM η).submatrix (Equiv.prodAssoc Gm Gh Gm) id by
        rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id], hN,
    Matrix.submatrix_mul _ _ (Equiv.prodAssoc Gm Gh Gm) (Equiv.prodAssoc Gm Gh Gm) id
      (Equiv.prodAssoc Gm Gh Gm).bijective, hk, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

variable {M K sort pc c} in
theorem cupIns_isoGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1) :
    (cupInsGen M K sort pc c)ᴴ * cupInsGen M K sort pc c = 1 := by
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  simp only [cupInsGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (εEᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one, hb,
    ← Matrix.mul_assoc, conj_sub_equiv, Matrix.mul_assoc, cupInsN_balGen, cupInsN_isoGen hc h]

variable {M K sort pc c} in
theorem cupInsAdjH_coisoGen (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1) :
    cupInsAdjHGen M K sort pc c * (cupInsAdjHGen M K sort pc c)ᴴ = 1 := by
  rw [cupInsAdjHGen, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ id (Equiv.prodAssoc Eh Gm Gh).symm id
    (Equiv.prodAssoc Eh Gm Gh).symm.bijective, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, cupIns_isoGen hc h, Matrix.one_kronecker_one, Matrix.submatrix_id_id]

include L in
/-- `ι^* ⊗ H` commutes with the balance of `M ⊗ H`. -/
theorem cupInsAdjH_balGen :
    cupInsAdjHGen M K sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ balanceWith sort rM lH) =
      balanceWith sort rM lH * cupInsAdjHGen M K sort pc c := by
  have hι : ∀ η, (cupInsGen M K sort pc c)ᴴ * ((1 : Matrix Eh Eh ℂ) ⊗ₖ rM η) = rM η * (cupInsGen M K sort pc c)ᴴ := fun η =>
    adj_comm_right sort (rA := rM) (rB := fun η => (1 : Matrix Eh Eh ℂ) ⊗ₖ rM η)
      (fun η η' h => adjRight_respects sort _ η η' h)
      (fun η η' h => one_kron_respects (adjRight_respects sort _ η η' h)) (cupInsGen M K sort pc c)
      (cupIns_rightGen (L := L) M K sort pc c) η
  have hk : ∀ (A : Matrix Gm Gm ℂ) (B : Matrix Gh Gh ℂ),
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (A ⊗ₖ B)).submatrix (Equiv.prodAssoc Eh Gm Gh).symm.symm
        (Equiv.prodAssoc Eh Gm Gh).symm.symm = ((1 : Matrix Eh Eh ℂ) ⊗ₖ A) ⊗ₖ B := by
    intro A B
    ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
    simp only [Equiv.symm_symm, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, mul_assoc]
  have term : ∀ p : Gs × Gs, cupInsAdjHGen M K sort pc c *
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ (rM (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1))) =
      (rM (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1)) * cupInsAdjHGen M K sort pc c := by
    intro p
    rw [cupInsAdjHGen, sub_mul_equiv, hk, ← Matrix.mul_kronecker_mul, hι, Matrix.one_mul,
      show (rM (Pi.single p.1 1) * (cupInsGen M K sort pc c)ᴴ) ⊗ₖ lH (Pi.single p.2 1) =
        (rM (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1)) * ((cupInsGen M K sort pc c)ᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.submatrix_mul _ _ id id (Equiv.prodAssoc Eh Gm Gh).symm Function.bijective_id, Matrix.submatrix_id_id]
  rw [balanceWith, ← kronecker_sum_right', Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul, term]

variable {M K sort pc c} in
include L in
/-- **The normalised product of the host is a coisometry onto the host**: `m m^* = E`. -/
theorem hostMulN_coisoGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) :
    (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) * (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc)ᴴ = E := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hb : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hm : hostMulGen M K sort pc * (E ⊗ₖ E) = hostMulGen M K sort pc := by
    rw [hostMulGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE]
  have hsplit : (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) =
      E * εE * cupInsAdjHGen M K sort pc c * ((1 : Matrix Eh Eh ℂ) ⊗ₖ εEᴴ) := by
    rw [← host_split_adjGen (L := L) hQi hPi, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_assoc E εE εEᴴ, hco, Matrix.mul_one, hm]
  rw [hsplit]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, hEh,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Eh Eh ℂ) ⊗ₖ εEᴴ), ← Matrix.mul_kronecker_mul, Matrix.one_mul, hb,
    ← Matrix.mul_assoc (cupInsAdjHGen M K sort pc c), cupInsAdjH_balGen (L := L), Matrix.mul_assoc, ← Matrix.mul_assoc
      (cupInsAdjHGen M K sort pc c), cupInsAdjH_coisoGen hc h, Matrix.one_mul, ← hb]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc E εE εEᴴ, hco, Matrix.mul_one, Matrix.mul_assoc E εE εEᴴ, hco, Matrix.mul_one, hEE]

include L in
/-- The normalised cap is right linear, on vectors read at the points of `𝒩`. -/
theorem normCapN_right_vecGen (y : Gh → ℂ) (x : Gm → ℂ) (μ : Gs → ℂ) :
    (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * (rM μ *ᵥ x) r.2) (nilPt M sort g)) =
      (shoreFamily M).frameProd sort (fun g => (aN *ᵥ fun r : Gh × Gm => y r.1 * x r.2) (nilPt M sort g)) μ := by
  have hv : (fun r : Gh × Gm => y r.1 * (rM μ *ᵥ x) r.2) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM μ) *ᵥ fun r => y r.1 * x r.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [hv, Matrix.mulVec_mulVec, normCapN_rightGen (L := L), adjRight_nil K, ← Matrix.mulVec_mulVec,
    ← listRight_mulVec_frameProd]
  funext g
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, sum_strNil, nil_one_entry,
    mul_one]

variable {M K sort pc c} in
include L in
/-- **(64a) Coassociativity, adjoint form**: `P ι^* (m ⊗ M) = P ι^* (E ⊗ ι^*)`, on product vectors of the host. -/
theorem cupIns_coassoc_vecGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (x₁ x₂ x₃ : Gm → ℂ) (y₁ y₂ : Gh → ℂ) :
    Pm *ᵥ ((cupInsGen M K sort pc c)ᴴ *ᵥ (fun p => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ) • (hostMulGen M K sort pc *ᵥ
      (fun q => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) q.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) q.2))) p.1 * x₃ p.2)) =
      Pm *ᵥ ((cupInsGen M K sort pc c)ᴴ *ᵥ (fun p => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1 *
        ((cupInsGen M K sort pc c)ᴴ *ᵥ fun q => (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) q.1 * x₃ q.2) p.2)) := by
  have hE : ∀ x y, E *ᵥ (εE *ᵥ fun r : Gm × Gh => x r.1 * y r.2) = εE *ᵥ fun r => (Pm *ᵥ x) r.1 * (Qh *ᵥ y) r.2 := by
    intro x y
    rw [Matrix.mulVec_mulVec, returning_host_concatGen, ← Matrix.mulVec_mulVec, kron_mulVec_prodVec]
  have hPr : ∀ (lam : Gs → ℂ) (x : Gm → ℂ), Pm *ᵥ (rM lam *ᵥ x) = rM lam *ᵥ (Pm *ᵥ x) := by
    intro lam x
    simp only [Matrix.mulVec_mulVec]
    rw [show Pm * rM lam = rM lam * Pm from adjLeft_adjRight_comm _ sort _ pc lam]
  have hPPx : ∀ x, Pm *ᵥ (Pm *ᵥ x) = Pm *ᵥ x := fun x => by rw [Matrix.mulVec_mulVec, hPi]
  have hQQ : ∀ y, Qh *ᵥ (Qh *ᵥ y) = Qh *ᵥ y := fun y => by rw [Matrix.mulVec_mulVec, hQi]
  have hcutQ : aN * (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hQa : ∀ (y : Gh → ℂ) (x : Gm → ℂ), aN *ᵥ (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * x r.2) =
      aN *ᵥ fun r => y r.1 * x r.2 := by
    intro y x
    rw [show (fun r : Gh × Gm => (Qh *ᵥ y) r.1 * x r.2) = (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun r => y r.1 * x r.2 by
      rw [kron_mulVec_prodVec, Matrix.one_mulVec], Matrix.mulVec_mulVec, hcutQ]
  have hlam : (fun g => (aN *ᵥ fun r : Gh × Gm => y₁ r.1 * x₂ r.2) (nilPt M sort g)) =
      ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (legCap K sort pc *ᵥ fun u => y₁ u.1 * x₂ u.2) := by
    funext g
    simp only [normCapNGen, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Finset.mul_sum, mul_assoc]
  -- the right side
  rw [cupIns_adj_mulVecGen, cupIns_adj_mulVecGen, normCapN_right_vecGen (L := L), adjRight_mul, ← Matrix.mulVec_mulVec, hPr, hPr]
  -- the left side
  have hs : ∀ (s : ℂ) (v : Eh → ℂ) (w : Gm → ℂ), (fun p : Eh × Gm => (s • v) p.1 * w p.2) =
      s • fun p => v p.1 * w p.2 := by
    intro s v w; funext p; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hs, Matrix.mulVec_smul, Matrix.mulVec_smul, hostMul_concatGen (L := L), hE, cupIns_adj_mulVecGen]
  rw [hQa, hPr, hPPx, hPr, hPPx, hlam, adjRight_smul_vec, Matrix.smul_mulVec, Matrix.mulVec_smul]
  simp only [hQa]

variable {M K sort pc c} in
include L in
/-- **(64a) Coassociativity of the insertion, adjoint form**: `P ι^* (m ⊗ M) = P ι^* (E ⊗ ι^*)`, with
`m = c^{-1/2} m_E`; its adjoint is `(m^* ⊗ M) ι P = (E ⊗ ι) ι P`. -/
theorem cupIns_coassocGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) :
    Pm * (cupInsGen M K sort pc c)ᴴ * ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      Pm * (cupInsGen M K sort pc c)ᴴ *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupInsGen M K sort pc c)ᴴ).submatrix id (Equiv.prodAssoc Eh Eh Gm) := by
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have key : Pm * (cupInsGen M K sort pc c)ᴴ * ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) ⊗ₖ
      (1 : Matrix Gm Gm ℂ)) * ((εE ⊗ₖ εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) = Pm * (cupInsGen M K sort pc c)ᴴ *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ (cupInsGen M K sort pc c)ᴴ).submatrix id (Equiv.prodAssoc Eh Eh Gm) *
        ((εE ⊗ₖ εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    refine matrix_ext_prod5 fun x₁ y₁ x₂ y₂ x₃ => ?_
    have hv : ((εE ⊗ₖ εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ
        (fun p => ((x₁ p.1.1.1 * y₁ p.1.1.2) * (x₂ p.1.2.1 * y₂ p.1.2.2)) * x₃ p.2) =
        fun p => ((εE *ᵥ fun r => x₁ r.1 * y₁ r.2) p.1.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) p.1.2) * x₃ p.2 := by
      rw [kron_mulVec_prodVec (εE ⊗ₖ εE) (1 : Matrix Gm Gm ℂ)
          (fun r : (Gm × Gh) × (Gm × Gh) => (x₁ r.1.1 * y₁ r.1.2) * (x₂ r.2.1 * y₂ r.2.2)) x₃,
        kron_mulVec_prodVec εE εE (fun r => x₁ r.1 * y₁ r.2) (fun r => x₂ r.1 * y₂ r.2), Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      kron_mulVec_prodVec _ (1 : Matrix Gm Gm ℂ)
        (fun q : Eh × Eh => (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) q.1 * (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) q.2) x₃,
      Matrix.one_mulVec, Matrix.smul_mulVec,
      one_kron_assoc_mulVec (cupInsGen M K sort pc c)ᴴ (εE *ᵥ fun r => x₁ r.1 * y₁ r.2) (εE *ᵥ fun r => x₂ r.1 * y₂ r.2) x₃]
    exact cupIns_coassoc_vecGen (L := L) hp hQi hPi x₁ x₂ x₃ y₁ y₂
  have e1 : ∀ X : Matrix Gm ((Eh × Eh) × Gm) ℂ,
      X = X * ((εE ⊗ₖ εE) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((εEᴴ ⊗ₖ εEᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    intro X
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hco, Matrix.one_kronecker_one,
      Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [e1 (Pm * (cupInsGen M K sort pc c)ᴴ * ((((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) ⊗ₖ
    (1 : Matrix Gm Gm ℂ))), key, ← e1]

end Shores

end SymPlGH.Paper.Section15Steps
