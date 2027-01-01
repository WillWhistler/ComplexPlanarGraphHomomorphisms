module

public import SymPlGH.Paper.Section15StepsLiftsMoritaSplit
public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocksGen

/-!
# Section 15.11, Lemma 15.43(iv): the projection `Π` and the two legs `W`, `V` of the lift, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

With `e = ε^* E : E → M ⊗ H`, `W(y, x) = (e ⊗ M) w(y, x) : M → M ⊗ H ⊗ M` and `V(y, x) = v(y, x)(H ⊗ e^*)`:

* `hostWW_mixedGen`: **(64d)** `∑_x W(y, x) W(y', x)^* = (M ⊗ Π(y, y'))(e e^* ⊗ M)`;
* `hostVV_mixedGen`: **(64d)** `∑_y V(y, x)^* V(y, x') = (Π(x, x') ⊗ H)(H ⊗ e e^*)`;
* `hostPiFullGen`: the projection `Π` on `X ⊗ H ⊗ M`; `hostPiFull_hermGen`, `hostPiFull_idemGen`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {s : Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded []))) ℂ}

variable (L : LegPlaceLaws K sort pc)

local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "E" => returning K sort pc (padded [])
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "ιN" => cupInsGen M K sort pc c
local notation "βN" => capConGen M K sort pc c
local notation "eE" => strConcatTo K sort [true] [false] (padded []) rfl ᴴ *
  returning K sort pc (padded [])

variable (K pc c) in
/-- `W(y, x) = (e ⊗ M) w(y, x) : M → (M ⊗ H) ⊗ M`. -/
def hostWWGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix ((Gm × Gh) × Gm) Gm ℂ :=
  ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsWGen K pc c s y x

include L in
/-- **(64d), the first leg**: `∑_x W(y, x) W(y', x)^* = (M ⊗ Π(y, y'))(e e^* ⊗ M)`. -/
theorem hostWW_mixedGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y y' : Xo) :
    ∑ x, hostWWGen K pc c s y x * (hostWWGen K pc c s y' x)ᴴ =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostPiGen K pc c s y y').submatrix (Equiv.prodAssoc Gm Gh Gm) (Equiv.prodAssoc Gm Gh Gm) *
        (((εEᴴ * E) * (εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hEe : E * (εEᴴ * E)ᴴ = (εEᴴ * E)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← Matrix.mul_assoc, hEE]
  have hc : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (εEᴴ * E * hostMulGen M K sort pc) =
      mCapConGen M K sort pc c * ((εEᴴ * E) ⊗ₖ E) := host_contractGen (L := L) (c := c) hp hQi hPi
  have h1 : ∑ x, hostWWGen K pc c s y x * (hostWWGen K pc c s y' x)ᴴ =
      ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (∑ x, hostInsWGen K pc c s y x * (hostInsWGen K pc c s y' x)ᴴ) *
        ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [hostWWGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_sum,
      Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1, hostW_mixedGen (L := L) hU hP hp hQi hPi hQh hPh hEh]
  have h2 : ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ))) * ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (mCapConGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (((εEᴴ * E) ⊗ₖ E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
          ((εEᴴ * E)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul (εEᴴ * E) mN, Matrix.mul_one, Matrix.mul_smul, hc,
      show (mCapConGen M K sort pc c * ((εEᴴ * E) ⊗ₖ E)) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (mCapConGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (((εEᴴ * E) ⊗ₖ E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc _ (E ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul E (εEᴴ * E)ᴴ, hEe,
      Matrix.mul_one]
  rw [h2, Matrix.mul_assoc (mCapConGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)), kron_kron_one_mul_sub,
    hostW_EcutGen hU hEh hEE,
    show (εEᴴ * E) ⊗ₖ hostInsWGen K pc c s y y' =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ hostInsWGen K pc c s y y') * ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, ← Matrix.mul_assoc,
    mCapConGen, mcap_interchange, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rfl

variable (K pc c) in
/-- `V(y, x) = v(y, x)(H ⊗ e^*) : H ⊗ (M ⊗ H) → H`. -/
def hostVVGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix Gh (Gh × (Gm × Gh)) ℂ :=
  hostVGen K pc c s y x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ)

include L in
/-- (64a) in adjoint form: `(E ⊗ e) m^* = (ι ⊗ H) e`. -/
theorem hostMulN_adj_insGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hEh : Eᴴ = E) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)) * mNᴴ = (cupInsAdjHGen M K sort pc c)ᴴ * (εEᴴ * E) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  obtain ⟨-, hEEm⟩ := hostMulN_adj_cutsGen (c := c) hp hEh
  have h := congrArg conjTranspose (host_split_adjGen (L := L) (c := c) hQi hPi)
  simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_kronecker, hEh] at h
  rw [← hEEm, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc _ E E, hEE,
    conjTranspose_smul, Matrix.mul_smul]
  exact h

include L in
/-- **(64d), the second leg**: `∑_y V(y, x)^* V(y, x') = (Π(x, x') ⊗ H)(H ⊗ e e^*)`. -/
theorem hostVV_mixedGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostVVGen K pc c s y x)ᴴ * hostVVGen K pc c s y x' =
      (hostPiGen K pc c s x x' ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gh Gm Gh).symm
          (Equiv.prodAssoc Gh Gm Gh).symm *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ)) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have heE : εEᴴ * E * E = εEᴴ * E := by rw [Matrix.mul_assoc, hEE]
  have h1 : ∑ y, (hostVVGen K pc c s y x)ᴴ * hostVVGen K pc c s y x' = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)) *
      (∑ y, (hostVGen K pc c s y x)ᴴ * hostVGen K pc c s y x') * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) := by
    simp only [hostVVGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1, hostV_mixedGen (L := L) hU hP hp hQi hPi hQh hEh, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)),
    one_kron_mul_sub_kron, heE, kron_sub_split, Matrix.mul_assoc, Matrix.mul_assoc,
    show ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E))) * (((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ)) =
      (1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ (εEᴴ * E)) * mNᴴ * (εEᴴ * E)ᴴ) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_assoc],
    hostMulN_adj_insGen (L := L) hp hQi hPi hEh,
    show (1 : Matrix Gh Gh ℂ) ⊗ₖ ((cupInsAdjHGen M K sort pc c)ᴴ * (εEᴴ * E) * (εEᴴ * E)ᴴ) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ (cupInsAdjHGen M K sort pc c)ᴴ) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((εEᴴ * E) * (εEᴴ * E)ᴴ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc],
    ← Matrix.mul_assoc, cupInsAdjHGen, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose,
    v_ins_interchange, hostPi_eq_vGen]

theorem hostWW_gramGen (hU : HostUnitaryGen M K sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostWWGen K pc c s y x)ᴴ * hostWWGen K pc c s y x' = if x = x' then Pm else 0 := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have e : ∀ y, (hostWWGen K pc c s y x)ᴴ * hostWWGen K pc c s y x' = (hostInsWGen K pc c s y x)ᴴ * hostInsWGen K pc c s y x' := by
    intro y
    rw [hostWWGen, hostWWGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (((εEᴴ * E)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, he,
      hostW_EcutGen hU hEh hEE]
  simp only [e]
  exact hostW_isoGen hU hc h hQi hPi hQh hPh x x'

include L in
theorem hostVV_gramGen (hU : HostUnitaryGen M K sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (a a' : Xo) :
    ∑ x, hostVVGen K pc c s a x * (hostVVGen K pc c s a' x)ᴴ = if a = a' then Qh else 0 := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have he : (εEᴴ * E)ᴴ * (εEᴴ * E) = E := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have hvE : ∀ x, hostVGen K pc c s a x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) = hostVGen K pc c s a x := fun x => by
    rw [hostVGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_rightGen hU hEh hEE]
  have e : ∀ x, hostVVGen K pc c s a x * (hostVVGen K pc c s a' x)ᴴ =
      βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock s a x * (passageBlock s a' x)ᴴ)) * βNᴴ := by
    intro x
    rw [hostVVGen, hostVVGen, conjTranspose_mul (hostVGen K pc c s a' x), conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, he, ← Matrix.mul_assoc, hvE, hostVGen, hostVGen,
      conjTranspose_mul βN, conjTranspose_kronecker,
      conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s a x),
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  simp only [e, ← Matrix.mul_sum, ← Matrix.sum_mul, ← kron_sum_factor_right, hostBlock_sum_adjGen hU]
  split_ifs
  · rw [← capCon_gramGen (L := L) hc h hQi hPi, Matrix.mul_assoc]
  · rw [Matrix.kronecker_zero, Matrix.mul_zero, Matrix.zero_mul]

include L in
theorem hostPi_leftGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostPiGen K pc c s y x * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostPiGen K pc c s y x := by
  rw [hostPiGen, Matrix.mul_assoc, kron_one_interchange, ← Matrix.mul_assoc, kron_one_sub_left,
    capCon_leftGen (L := L) M K sort pc c η, ← Matrix.mul_assoc,
    show (adjLeft (Y := strType q [false]) (shoreFamily M) sort η * βN) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
        (βN ⊗ₖ (1 : Matrix Gm Gm ℂ)) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id]

include L in
theorem hostPi_rightGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostPiGen K pc c s y x * ((1 : Matrix Gh Gh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η) *
        hostPiGen K pc c s y x := by
  rw [hostPi_eq_vGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, cupIns_rightGen (L := L) M K sort pc c η,
    show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η) * ιN)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η)) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, one_kron_sub_right, Matrix.mul_assoc]

include L in
theorem hostPi_QcutGen (hU : HostUnitaryGen M K sort pc s) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostPiGen K pc c s y x = hostPiGen K pc c s y x := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hβ : ∀ B : Matrix Gh (Gh × Eh) ℂ, (Qh * B) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (Qh ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (B ⊗ₖ (1 : Matrix Gm Gm ℂ)) := fun B => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hostPiGen, ← hostW_EcutGen hU hEh hEE y x, kron_one_sub_mul_cut', capCon_cutGen (L := L) hQi hPi, hβ,
    Matrix.submatrix_mul _ _ id id _ Function.bijective_id, Matrix.submatrix_id_id, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hQi, Matrix.mul_one]

include L in
theorem hostWW_rightGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostWWGen K pc c s y x * adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η) * hostWWGen K pc c s y x := by
  set R := adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true]) η
  have h1 : (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) * (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ R) =
      ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ R) * ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hostWWGen, hostInsWGen, Matrix.mul_assoc, Matrix.mul_assoc, cupIns_rightGen (L := L) M K sort pc c η,
    ← Matrix.mul_assoc (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)), h1, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((εEᴴ * E) ⊗ₖ (1 : Matrix Gm Gm ℂ)), h2]
  simp only [Matrix.mul_assoc]

include L in
theorem hostVV_leftGen (η : CodeFamily.Tup (shoreFamily M) sort → ℂ) (y x : Xo) :
    hostVVGen K pc c s y x * (adjLeft (Y := strType q [false]) (shoreFamily M) sort η ⊗ₖ
        (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      adjLeft (Y := strType q [false]) (shoreFamily M) sort η * hostVVGen K pc c s y x := by
  set L₀ := adjLeft (Y := strType q [false]) (shoreFamily M) sort η
  have h1 : ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) * (L₀ ⊗ₖ (1 : Matrix (Gm × Gh) (Gm × Gh) ℂ)) =
      (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ (εEᴴ * E)ᴴ) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x) * (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) =
      (L₀ ⊗ₖ (1 : Matrix Eh Eh ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hostVVGen, hostVGen, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, Matrix.mul_assoc βN, h2, ← Matrix.mul_assoc βN,
    capCon_leftGen (L := L) M K sort pc c η]
  simp only [Matrix.mul_assoc]
  rfl

end Shores

end SymPlGH.Paper.Section15Steps
