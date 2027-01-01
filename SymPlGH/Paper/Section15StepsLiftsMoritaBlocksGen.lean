module

public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocks
public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobeniusGen
public import SymPlGH.Paper.Section15StepsLiftsHostLawsGen

/-!
# Section 15.11, Lemma 15.43(iv): the passage through the host, read on its entries, for charts with either leg

The statements below hold for charts `K` of the shore with the laws of the legs at the place
(`LegPlaceLaws K sort pc`).

For the passage `s : X ⊗ E → E ⊗ X` of an object through the host, with entries `s(y, x) : E → E`:

* `hostBlock_adj_sumGen`, `hostBlock_sum_adjGen`: the two unitarity conditions on the entries;
* `hostBlock_cut_leftGen`, `hostBlock_cut_rightGen`: the entries are cut to the host on both sides;
* `hostBlock_productGen`: `s(y, x) m = m ∑_z s(z, x) ⊗ s(y, z)` for the normalised product `m`;
* `hostBlock_pair_unitary`, `hostBlock_coproductGen`: **`m^* s(y, x) = (∑_z s(z, x) ⊗ s(y, z)) m^*`**.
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

variable {M : pair.ShoreMatrices C finite charts}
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
local notation "aN" => normCapNGen M K sort pc c

/-- The insertion is cut to `M` on its last factor: `(E ⊗ P) ι = ι`. -/
theorem cupIns_McutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) * ιN = ιN := by
  have hcutP : aN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) = aN := by
    conv_lhs => rw [← normCapN_cutGen M K sort pc c hQi hPi]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPi, Matrix.mul_one, normCapN_cutGen M K sort pc c hQi hPi]
  have hcutP' : ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * aNᴴ = aNᴴ := by
    have := congrArg conjTranspose hcutP
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPh] at this
  rw [cupInsGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show εE ⊗ₖ Pm = (εE ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix (Gm × Gh) (Gm × Gh) ℂ) ⊗ₖ Pm) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, one_kron_mul_sub_assoc, cupInsNGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hcutP']

theorem hostBlock_adj_sumGen (hU : HostUnitaryGen M K sort pc s) (a b : Xo) :
    ∑ d, (passageBlock s d a)ᴴ * passageBlock s d b = if a = b then E else 0 :=
  (hostSupply_adj_mul_iff s E).1 hU.1 a b

theorem hostBlock_sum_adjGen (hU : HostUnitaryGen M K sort pc s) (a b : Xo) :
    ∑ d, passageBlock s a d * (passageBlock s b d)ᴴ = if a = b then E else 0 :=
  (hostSupply_mul_adj_iff s E).1 hU.2 a b

theorem hostBlock_cut_rightGen (hU : HostUnitaryGen M K sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    passageBlock s y x * E = passageBlock s y x := by
  have h := mul_eq_of_adj_mul s ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)
    (by rw [conjTranspose_kronecker, conjTranspose_one, hEh])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) hU.1
  rw [← passageBlock_mul_one_kron, h]

theorem hostBlock_cut_leftGen (hU : HostUnitaryGen M K sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    E * passageBlock s y x = passageBlock s y x := by
  have h := mul_eq_of_adj_mul sᴴ (E ⊗ₖ (1 : Matrix Xo Xo ℂ))
    (by rw [conjTranspose_kronecker, conjTranspose_one, hEh])
    (by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]) (by rw [conjTranspose_conjTranspose]; exact hU.2)
  have h' := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_one, hEh] at h'
  rw [← passageBlock_kron_one_mul_cut, h']

/-- **The product of the host passes, on the entries**, for the normalised product. -/
theorem hostBlock_productGen (hP : HostProductGen M K sort pc s) (y x : Xo) :
    passageBlock s y x * mN = mN * hostPair s y x := by
  have h := (passesHostMap_iff_blocks s s s (hostMulGen M K sort pc)).1 hP y x
  rw [Matrix.mul_smul, Matrix.smul_mul, h, hostPair]

theorem hostPair_unitaryGen (hU : HostUnitaryGen M K sort pc s) (y y' : Xo) :
    ∑ x, hostPair s y x * (hostPair s y' x)ᴴ = if y = y' then E ⊗ₖ E else 0 := by
  simp only [hostPair, conjTranspose_sum, conjTranspose_kronecker, Matrix.sum_mul, Matrix.mul_sum,
    ← Matrix.mul_kronecker_mul]
  rw [Finset.sum_comm]
  have e : ∀ z' : Xo, ∑ x : Xo, ∑ z : Xo, (passageBlock s z x * (passageBlock s z' x)ᴴ) ⊗ₖ
      (passageBlock s y z * (passageBlock s y' z')ᴴ) =
      E ⊗ₖ (passageBlock s y z' * (passageBlock s y' z')ᴴ) := by
    intro z'
    rw [Finset.sum_comm]
    simp only [← kron_sum_factor_left, hostBlock_sum_adjGen hU]
    rw [Finset.sum_eq_single z' (fun b _ hb => by rw [if_neg hb, Matrix.zero_kronecker]) (by simp), if_pos rfl]
  rw [Finset.sum_congr rfl fun z' _ => e z', ← kron_sum_factor_right, hostBlock_sum_adjGen hU]
  split_ifs <;> simp <;> rfl

/-- **The coproduct passes, on the entries**: `m^* s(y, x) = (∑_z s(z, x) ⊗ s(y, z)) m^*`. -/
theorem hostBlock_coproductGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hmE : mNᴴ * E = mNᴴ) (hEEm : (E ⊗ₖ E) * mNᴴ = mNᴴ) (y x : Xo) :
    mNᴴ * passageBlock s y x = hostPair s y x * mNᴴ := by
  have hadj : ∀ y' x', mNᴴ * (passageBlock s y' x')ᴴ = (hostPair s y' x')ᴴ * mNᴴ := fun y' x' => by
    have := congrArg conjTranspose (hostBlock_productGen (c := c) hP y' x')
    rwa [conjTranspose_mul, conjTranspose_mul] at this
  symm
  calc hostPair s y x * mNᴴ
      = ∑ x', hostPair s y x' * mNᴴ * (if x' = x then E else 0) := by
        rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb, Matrix.mul_zero]) (by simp), if_pos rfl,
          Matrix.mul_assoc, hmE]
    _ = ∑ y', (∑ x', hostPair s y x' * (mNᴴ * (passageBlock s y' x')ᴴ)) * passageBlock s y' x := by
        simp only [← hostBlock_adj_sumGen hU]
        simp only [Matrix.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [Matrix.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by simp only [Matrix.mul_assoc]
    _ = ∑ y', (if y = y' then E ⊗ₖ E else 0) * mNᴴ * passageBlock s y' x := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        simp only [hadj, ← Matrix.mul_assoc]
        rw [← Matrix.sum_mul Finset.univ (fun x => hostPair s y x * (hostPair s y' x)ᴴ) mNᴴ, hostPair_unitaryGen hU]
    _ = mNᴴ * passageBlock s y x := by
        rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.zero_mul, Matrix.zero_mul])
          (by simp), if_pos rfl, hEEm]

theorem hostMulN_adj_cutsGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hEh : Eᴴ = E) :
    mNᴴ * E = mNᴴ ∧ (E ⊗ₖ E) * mNᴴ = mNᴴ := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hEm : E * hostMulGen M K sort pc = hostMulGen M K sort pc := by
    rw [hostMulGen]
    simp only [← Matrix.mul_assoc, hEE]
  have hm : hostMulGen M K sort pc * (E ⊗ₖ E) = hostMulGen M K sort pc := by
    rw [hostMulGen, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hEE]
  constructor
  · rw [← conjTranspose_conjTranspose E, ← conjTranspose_mul, Matrix.mul_smul, hEh, hEm]
  · rw [show E ⊗ₖ E = (E ⊗ₖ E)ᴴ by rw [conjTranspose_kronecker, hEh], ← conjTranspose_mul, Matrix.smul_mul, hm]

variable (K pc c) in
/-- `w(y, x) = (s(y, x) ⊗ M) ι : M → E ⊗ M`, the entries of `w = (s ⊗ M)(X ⊗ ι)`. -/
def hostInsWGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix (Eh × Gm) Gm ℂ :=
  (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * cupInsGen M K sort pc c

theorem hostW_isoGen (hU : HostUnitaryGen M K sort pc s) (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (x x' : Xo) :
    ∑ y, (hostInsWGen K pc c s y x)ᴴ * hostInsWGen K pc c s y x' = if x = x' then Pm else 0 := by
  simp only [hostInsWGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc ((passageBlock s _ x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)), ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← kron_sum_factor_left, hostBlock_adj_sumGen hU]
  split_ifs
  · rw [← Matrix.mul_assoc]
    exact cupIns_gramGen hc h hQi hPi hQh hPh
  · rw [Matrix.zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]

theorem hostW_cutPGen (hU : HostUnitaryGen M K sort pc s) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    hostInsWGen K pc c s y x * Pm = hostInsWGen K pc c s y x := by
  rw [hostInsWGen, Matrix.mul_assoc, ← cupIns_cutGen hQi hPi hQh hPh, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hostBlock_cut_rightGen hU hEh hEE]

theorem hostW_McutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (y x : Xo) :
    ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) * hostInsWGen K pc c s y x = hostInsWGen K pc c s y x := by
  rw [hostInsWGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    show passageBlock s y x ⊗ₖ Pm = (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ Pm) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    Matrix.mul_assoc, cupIns_McutGen hQi hPi hQh hPh]

include L in
/-- **The coproduct of the host through `w`**: `(m^* ⊗ M) w(y, x) = ∑_z (E ⊗ w(y, z)) w(z, x)`. -/
theorem hostW_coprodGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsWGen K pc c s y x =
      ∑ z, ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z).submatrix (Equiv.prodAssoc Eh Eh Gm) id * hostInsWGen K pc c s z x := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  obtain ⟨hmE, hEEm⟩ := hostMulN_adj_cutsGen (c := c) hp hEh
  have hco : (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * Pm =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ ιN).submatrix (Equiv.prodAssoc Eh Eh Gm) id * ιN * Pm := by
    have := congrArg conjTranspose (cupIns_coassocGen (L := L) (c := c) hp hQi hPi)
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_submatrix,
      conjTranspose_conjTranspose, hPh, Matrix.mul_assoc] at this
    simp only [Matrix.mul_assoc]
    exact this
  conv_lhs => rw [← hostW_cutPGen hU hQi hPi hQh hPh hEh hEE]
  rw [hostInsWGen]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_coproductGen hU hP hmE hEEm,
    show (hostPair s y x * mNᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
      (hostPair s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    Matrix.mul_assoc, ← Matrix.mul_assoc (mNᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) ιN Pm, hco, hostPair,
    kron_sum_factor_left, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_kron_one_mul_sub,
    show passageBlock s z x ⊗ₖ ((passageBlock s y z ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN) =
      ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z) * (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
        rw [hostInsWGen, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
    Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) ιN Pm]
  congr 1
  exact hostW_cutPGen hU hQi hPi hQh hPh hEh hEE z x

variable (K pc c) in
/-- **The projection `Π = (β ⊗ Z)(H ⊗ w)`** (64b), on its entries `Π(y, x) : H ⊗ M → H ⊗ M`. -/
def hostPiGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix (Gh × Gm) (Gh × Gm) ℂ :=
  (capConGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsWGen K pc c s y x)

theorem hostW_EcutGen (hU : HostUnitaryGen M K sort pc s) (hEh : Eᴴ = E) (hEE : E * E = E) (y x : Xo) :
    (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * hostInsWGen K pc c s y x = hostInsWGen K pc c s y x := by
  rw [hostInsWGen, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_cut_leftGen hU hEh hEE]

include L in
/-- (64a), the Frobenius law of `H ⊗ E` with the cut on the input: `β^* β (H ⊗ E) = (β ⊗ E)(H ⊗ m^*)`. -/
theorem capCon_frob_rightGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (hQh : Qhᴴ = Qh) (hEh : Eᴴ = E) :
    βNᴴ * βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) =
      (βN ⊗ₖ (1 : Matrix Eh Eh ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  rw [← capCon_frobGen (L := L) hp hQi hPi hQh hEh, Matrix.mul_assoc, capCon_cutGen (L := L) hQi hPi, ← Matrix.mul_assoc,
    ← capCon_adj_cutGen (L := L) hQi hPi hQh hEh]

include L in
/-- **The key equality of (64b)**: `(β^* ⊗ Z) Π(y, x) = ∑_z (H ⊗ w(y, z)) Π(z, x)`. -/
theorem hostPi_keyGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    ((βN ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm)ᴴ * hostPiGen K pc c s y x =
      ∑ z, ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsWGen K pc c s y z) * hostPiGen K pc c s z x := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  rw [hostPiGen, ← Matrix.mul_assoc, sub_adj_mul_sub, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hostW_EcutGen hU hEh hEE y x, kron_one_sub_mul_one_kron_cut,
    capCon_frob_rightGen (L := L) hp hQi hPi hQh hEh, kron_one_sub_mul_frob, hostW_coprodGen (L := L) hU hP hp hQi hPi hQh hPh hEh,
    kron_sum_factor_right, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z).submatrix
      (Equiv.prodAssoc Eh Eh Gm) id * hostInsWGen K pc c s z x)) =
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z).submatrix (Equiv.prodAssoc Eh Eh Gm) id) *
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostInsWGen K pc c s z x) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
    ← Matrix.mul_assoc, frob_interchange, hostPiGen, Matrix.mul_assoc]

theorem hostPi_McutGen (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (y x : Xo) :
    ((1 : Matrix Gh Gh ℂ) ⊗ₖ Pm) * hostPiGen K pc c s y x = hostPiGen K pc c s y x := by
  rw [hostPiGen, ← Matrix.mul_assoc, one_kron_cut_interchange, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hostW_McutGen hQi hPi hQh hPh]

include L in
/-- **(64b) `Π^* Π = Π`**, on the entries. -/
theorem hostPi_adj_mulGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hc : 0 < c)
    (h : legCap K sort pc * (legCap K sort pc)ᴴ = (c : ℂ) • 1)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh) (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y x : Xo) :
    ∑ y', (hostPiGen K pc c s y' y)ᴴ * hostPiGen K pc c s y' x = hostPiGen K pc c s y x := by
  have e : ∀ y', (hostPiGen K pc c s y' y)ᴴ * hostPiGen K pc c s y' x =
      ∑ z, ((1 : Matrix Gh Gh ℂ) ⊗ₖ ((hostInsWGen K pc c s y' y)ᴴ * hostInsWGen K pc c s y' z)) * hostPiGen K pc c s z x := by
    intro y'
    rw [show (hostPiGen K pc c s y' y)ᴴ = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (hostInsWGen K pc c s y' y)ᴴ) *
        ((capConGen M K sort pc c ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm)ᴴ by
          rw [hostPiGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one],
      Matrix.mul_assoc, hostPi_keyGen (L := L) hU hP hp hQi hPi hQh hPh hEh, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul, ← kron_sum_factor_right, hostW_isoGen hU hc h hQi hPi hQh hPh]
  rw [Finset.sum_eq_single y (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.kronecker_zero, Matrix.zero_mul])
    (by simp), if_pos rfl, hostPi_McutGen hQi hPi hQh hPh]

include L in
/-- **(64c), the first mixed law, on the entries**: `∑_x w(y, x) w(y', x)^* = (m ⊗ M)(E ⊗ w(y, y'))(E ⊗ M)`. -/
theorem hostW_mixedGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hPh : Pmᴴ = Pm) (hEh : Eᴴ = E) (y y' : Xo) :
    ∑ x, hostInsWGen K pc c s y x * (hostInsWGen K pc c s y' x)ᴴ =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y y').submatrix (Equiv.prodAssoc Eh Eh Gm) id *
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hsE : ∀ a b, (passageBlock s a b)ᴴ = E * (passageBlock s a b)ᴴ := fun a b => by
    have := congrArg conjTranspose (hostBlock_cut_rightGen hU hEh hEE a b)
    rw [conjTranspose_mul, hEh] at this
    exact this.symm
  have term : ∀ x, hostInsWGen K pc c s y x * (hostInsWGen K pc c s y' x)ᴴ =
      (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ∑ z, ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z).submatrix
        (Equiv.prodAssoc Eh Eh Gm) id * ((passageBlock s z x * (passageBlock s y' x)ᴴ) ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
    intro x
    have hl : (passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (E ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← hsE]
    rw [hostInsWGen, hostInsWGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hl,
      show (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN * (ιNᴴ * ((E ⊗ₖ (1 : Matrix Gm Gm ℂ)) *
          ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)))) =
        (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (ιN * ιNᴴ * (E ⊗ₖ (1 : Matrix Gm Gm ℂ))) *
          ((passageBlock s y' x)ᴴ ⊗ₖ (1 : Matrix Gm Gm ℂ)) by simp only [Matrix.mul_assoc],
      cupIns_frobGen (L := L) hp hQi hPi hQh hPh hEh,
      ← Matrix.mul_assoc (passageBlock s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)),
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hostBlock_productGen hP,
      show (mN * hostPair s y x) ⊗ₖ (1 : Matrix Gm Gm ℂ) =
        (mN ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (hostPair s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, hostPair, kron_sum_factor_left, Matrix.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, kron_kron_one_mul_sub,
      show passageBlock s z x ⊗ₖ ((passageBlock s y z ⊗ₖ (1 : Matrix Gm Gm ℂ)) * ιN) =
        ((1 : Matrix Eh Eh ℂ) ⊗ₖ hostInsWGen K pc c s y z) * (passageBlock s z x ⊗ₖ (1 : Matrix Gm Gm ℂ)) by
          rw [hostInsWGen, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [term, ← Matrix.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Matrix.mul_sum, ← kron_sum_factor_left, hostBlock_sum_adjGen hU]
  rw [Finset.sum_eq_single y' (fun b _ hb => by rw [if_neg hb, Matrix.zero_kronecker, Matrix.mul_zero]) (by simp),
    if_pos rfl, Matrix.mul_assoc]

variable (K pc c) in
/-- `v(y, x) = β (H ⊗ s(y, x)) : H ⊗ E → H`, the entries of `v = (β ⊗ X)(H ⊗ s)`. -/
def hostVGen (s : Matrix (Eh × Xo) (Xo × Eh) ℂ) (y x : Xo) : Matrix Gh (Gh × Eh) ℂ :=
  capConGen M K sort pc c * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x)

/-- **The second form of `Π`** (64b): `Π(y, x) = (v(y, x) ⊗ M)(H ⊗ ι)`. -/
theorem hostPi_eq_vGen (y x : Xo) :
    hostPiGen K pc c s y x = (hostVGen K pc c s y x ⊗ₖ (1 : Matrix Gm Gm ℂ)).submatrix id (Equiv.prodAssoc Gh Eh Gm).symm *
      ((1 : Matrix Gh Gh ℂ) ⊗ₖ ιN) := by
  rw [hostPiGen, hostInsWGen, kron_one_sub_mul_cut', hostVGen]

include L in
/-- **(64c), the second mixed law, on the entries**: `∑_y v(y, x)^* v(y, x') = (v(x, x') ⊗ E)(H ⊗ m^*)`. -/
theorem hostV_mixedGen (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hQh : Qhᴴ = Qh)
    (hEh : Eᴴ = E) (x x' : Xo) :
    ∑ y, (hostVGen K pc c s y x)ᴴ * hostVGen K pc c s y x' =
      (hostVGen K pc c s x x' ⊗ₖ E).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  obtain ⟨hmE, hEEm⟩ := hostMulN_adj_cutsGen (c := c) hp hEh
  have term : ∀ y, (hostVGen K pc c s y x)ᴴ * hostVGen K pc c s y x' =
      ∑ z, (hostVGen K pc c s z x' ⊗ₖ ((passageBlock s y x)ᴴ * passageBlock s y z)).submatrix id
        (Equiv.prodAssoc Gh Eh Eh).symm * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) := by
    intro y
    have h1 : (hostVGen K pc c s y x)ᴴ * hostVGen K pc c s y x' = ((1 : Matrix Gh Gh ℂ) ⊗ₖ (passageBlock s y x)ᴴ) *
        (βNᴴ * βN * ((1 : Matrix Gh Gh ℂ) ⊗ₖ E)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x') := by
      rw [hostVGen, hostVGen, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
      conv_lhs => rw [← hostBlock_cut_leftGen hU hEh hEE y x']
      rw [show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (E * passageBlock s y x')) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ E) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ passageBlock s y x') by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]]
      simp only [Matrix.mul_assoc]
    rw [h1, capCon_frob_rightGen (L := L) hp hQi hPi hQh hEh]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hostBlock_coproductGen hU hP hmE hEEm,
      show ((1 : Matrix Gh Gh ℂ) ⊗ₖ (hostPair s y x' * mNᴴ)) =
        ((1 : Matrix Gh Gh ℂ) ⊗ₖ hostPair s y x') * ((1 : Matrix Gh Gh ℂ) ⊗ₖ mNᴴ) by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      hostPair, kron_sum_factor_right, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, frob_interchange_adj]
    rfl
  simp only [term]
  rw [Finset.sum_comm]
  simp only [← Matrix.sum_mul]
  congr 1
  have e : ∀ z, ∑ y, (hostVGen K pc c s z x' ⊗ₖ ((passageBlock s y x)ᴴ * passageBlock s y z)).submatrix id
      (Equiv.prodAssoc Gh Eh Eh).symm =
      (hostVGen K pc c s z x' ⊗ₖ (if x = z then E else 0)).submatrix id (Equiv.prodAssoc Gh Eh Eh).symm := by
    intro z
    rw [← hostBlock_adj_sumGen hU x z, kron_sum_factor_right]
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  simp only [e]
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg (Ne.symm hb), Matrix.kronecker_zero]; rfl) (by simp),
    if_pos rfl]

end Shores

end SymPlGH.Paper.Section15Steps
