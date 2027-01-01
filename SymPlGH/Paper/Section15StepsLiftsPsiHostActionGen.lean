module

public import SymPlGH.Paper.Section15StepsLiftsPsiHostAction
public import SymPlGH.Paper.Section15StepsLiftsSecondWayActionsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocksGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaLiftGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaFrobeniusGen
public import SymPlGH.Paper.Section15StepsLiftsEncodingGen
public import SymPlGH.Paper.Section15StepsLiftsHostSandwichGen

/-!
# Section 15.11, Lemma 15.43(iv): the action of the host on `H` carried by `ψ`, for charts with either leg

The statements of `Section15StepsLiftsPsiHostAction`, for charts `K` of the shore with the laws of the legs at the
place (`LegPlaceLaws K sort pc`): the charts of the shore and those with the legs exchanged (Lemma 15.17(a)).
Each name carries the suffix `Gen`.

* `hostActHGen`, `hostMulAtGen`: the maps `B_z = β(· ⊗ E z)` and `m_z = m(· ⊗ E z)`;
* `hostConc_hostActHGen`, `hostConc_adj_hostActHGen`: `(1 ⊗ B_z) e = e m_z` and `e^* (1 ⊗ B_z) = m_z e^*`, with
  `e = ε^* E`;
* `hostBlock_hostMulAtGen`: `s_{ad} m_z = ∑_k m_{s_{ak} z} s_{kd}`;
* `psiRowAtGen`, `liftHostPass_eqAtGen`, `liftEncodingAtGen`, `liftEncoding_gramAtGen`: the rows of `ψ`, (60b) at
  the host and the encoding, for a lift `Λ` at the place;
* `psi_host_forwardGen`: the rows of `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` satisfy `ψ_a (1 ⊗ B_z) = ∑_k B_{s_{ak} z} ψ_k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ}
  {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])

variable (M K sort pc c) in
/-- **The right action `B_z = β(· ⊗ E z)` of a vector of the host on the leg `H`.** -/
def hostActHGen (z : Eh → ℂ) : Matrix Gh Gh ℂ :=
  slotAt (capConGen M K sort pc c) (returning K sort pc (padded []) *ᵥ z)

variable (M K sort pc c) in
/-- **The right multiplication `m_z = m(· ⊗ E z)` of the host** by a vector, `m` the normalised product. -/
def hostMulAtGen (z : Eh → ℂ) : Matrix Eh Eh ℂ :=
  slotAt (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMulGen M K sort pc) (returning K sort pc (padded []) *ᵥ z)

theorem returning_mulVec_idemGen (hp : (shoreFamily M).frameProd sort pc pc = pc) (z : Eh → ℂ) :
    E *ᵥ (E *ᵥ z) = E *ᵥ z := by
  rw [Matrix.mulVec_mulVec, returning_idem K sort pc (padded []) hp]

/-- `(1 ⊗ B_z) e = e m_z`, `e = ε^* E` (from (64a), `host_contractGen`). -/
theorem hostConc_hostActHGen (L : LegPlaceLaws K sort pc) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (z : Eh → ℂ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActHGen M K sort pc c z) * (εEᴴ * E) = (εEᴴ * E) * hostMulAtGen M K sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z))
    (host_contractGen (L := L) (M := M) (K := K) (sort := sort) (pc := pc) (c := c) hp hQi hPi)
  rw [slotAt_smul, slotAt_mul_left, ← Matrix.mul_smul, ← slotAt_smul, slotAt_mul_kron,
    returning_mulVec_idemGen hp, mCapConGen, slotAt_one_kron] at h
  exact h.symm

theorem hostActH_leftGen (L : LegPlaceLaws K sort pc) (η : Gs → ℂ) (z : Eh → ℂ) :
    hostActHGen M K sort pc c z * lH η = lH η * hostActHGen M K sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (capCon_leftGen (L := L) M K sort pc c η)
  rw [slotAt_mul_kron, Matrix.one_mulVec, slotAt_mul_left] at h
  exact h

theorem hostActH_QcutGen (L : LegPlaceLaws K sort pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (z : Eh → ℂ) :
    hostActHGen M K sort pc c z * Qh = hostActHGen M K sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z))
    (capCon_QcutGen (L := L) (M := M) (K := K) (sort := sort) (pc := pc) (c := c) hQi hPi)
  rw [slotAt_mul_kron, Matrix.one_mulVec] at h
  exact h

theorem hostActH_cutGen (L : LegPlaceLaws K sort pc) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (z : Eh → ℂ) :
    Qh * hostActHGen M K sort pc c z = hostActHGen M K sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z))
    (capCon_cutGen (L := L) (M := M) (K := K) (sort := sort) (pc := pc) (c := c) hQi hPi)
  rw [slotAt_mul_kron, Matrix.mul_one, returning_mulVec_idemGen hp, slotAt_mul_left] at h
  exact h.symm

/-- `e^* (1 ⊗ B_z) = m_z e^*`, `e = ε^* E`. -/
theorem hostConc_adj_hostActHGen (L : LegPlaceLaws K sort pc) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (z : Eh → ℂ) :
    (εEᴴ * E)ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActHGen M K sort pc c z) =
      hostMulAtGen M K sort pc c z * (εEᴴ * E)ᴴ := by
  set B := hostActHGen M K sort pc c z with hB
  set e := εEᴴ * E with he
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry K sort [true] [false] (padded []) rfl
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have hee : eᴴ * e = E := by
    rw [he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have hee' : e * eᴴ = balanceWith sort rM lH * (Pm ⊗ₖ Qh) := by
    rw [he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
      ← Matrix.mul_assoc]
    exact host_mhGen M K sort pc
  have hcomm : ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * (e * eᴴ) = (e * eᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) := by
    rw [hee', ← Matrix.mul_assoc, balanceWith_commute_right (fun η => hostActH_leftGen L η z), Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hB, hostActH_QcutGen L hQi hPi, hostActH_cutGen L hp hQi hPi]
  have hEm : E * hostMulGen M K sort pc = hostMulGen M K sort pc := by
    rw [hostMulGen]
    simp only [← Matrix.mul_assoc, hEE]
  have hEmz : E * hostMulAtGen M K sort pc c z = hostMulAtGen M K sort pc c z := by
    rw [hostMulAtGen, ← slotAt_mul_left, Matrix.mul_smul, hEm]
  have hee2 : eᴴ * e * eᴴ = eᴴ := by
    rw [hee, he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← Matrix.mul_assoc, hEE]
  calc eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) = eᴴ * e * eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) := by rw [hee2]
    _ = eᴴ * (((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * e) * eᴴ := by
        have hcomm2 : e * (eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B)) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * (e * eᴴ) := by
          rw [← Matrix.mul_assoc, ← hcomm]
        simp only [Matrix.mul_assoc]
        rw [hcomm2]
    _ = hostMulAtGen M K sort pc c z * eᴴ := by
        rw [hB, he, hostConc_hostActHGen L hp hQi hPi z, ← he, ← Matrix.mul_assoc, hee, hEmz]

/-- **The product of the host passes, on the entries, at a vector**: `s_{ad} m_z = ∑_k m_{s_{ak} z} s_{kd}`. -/
theorem hostBlock_hostMulAtGen {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {s : Matrix (Eh × Xo) (Xo × Eh) ℂ} (hU : HostUnitaryGen M K sort pc s) (hP : HostProductGen M K sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hEh : Eᴴ = E) (z : Eh → ℂ) (a d : Xo) :
    passageBlock s a d * hostMulAtGen M K sort pc c z =
      ∑ k, hostMulAtGen M K sort pc c (passageBlock s a k *ᵥ z) * passageBlock s k d := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) hp
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (hostBlock_productGen (c := c) hP a d)
  rw [slotAt_mul_left, hostPair, Matrix.mul_sum, slotAt_sum] at h
  rw [hostMulAtGen, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slotAt_mul_kron, hostMulAtGen, Matrix.mulVec_mulVec, hostBlock_cut_rightGen hU hEh hEE,
    Matrix.mulVec_mulVec, hostBlock_cut_leftGen hU hEh hEE]

end Shores

section LiftAt

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {N : ℕ}
  {sort : Fin (N + 1) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The row of `ψ` at a letter `a` of the passing object**, for a lift at the place: `ψ_a : X^♮ ⊗ H → H`. -/
def psiRowAtGen (Λ : LiftAt K sort pc Xo cX) (a : Xo) :
    Matrix (G × strType q [false]) (Λ.L × (G × strType q [false])) ℂ :=
  psiRowOf Λ.ψ a

/-- **The balance of `M ⊗_𝒩 X^♮` fixes `φ`**, for a lift at the place: `B φ = φ`, when the leg `M` is cut by an
idempotent. -/
theorem balance_mul_phiAtGen (Λ : LiftAt K sort pc Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Λ.bim.l * Λ.φ = Λ.φ := by
  set Bl := balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Λ.bim.l with hBl
  have hidem : Bl * Bl = Bl := balanceWith_idem
    (isRightActionOf_adjRight (Y := strType q [true]) (sort := sort) (K.strCarrier [true]))
    Λ.bim.isLeftActionOf
  have hcomm : Bl * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) =
      (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Bl := by
    rw [hBl, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, legMs, adjLeft_adjRight_comm]
  have hsrc : Λ.φᴴ * Λ.φ = (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := Λ.φ_source
  have hsi : ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc) =
      (1 : Matrix Xo Xo ℂ) ⊗ₖ legMs (q := q) sort pc := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hP]
  have hpi : Λ.φ * (Λ.φᴴ * Λ.φ) = Λ.φ := by
    rw [hsrc]; exact mul_balance_of_gram _ _ hsrc hsi
  have hrng : Λ.φ * Λ.φᴴ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Bl := Λ.φ_range
  calc Bl * Λ.φ = Bl * (Λ.φ * Λ.φᴴ * Λ.φ) := by rw [Matrix.mul_assoc, hpi]
    _ = (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (Bl * Bl) * Λ.φ := by
        rw [hrng, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm]
        simp only [Matrix.mul_assoc]
    _ = Λ.φ := by rw [hidem, ← hrng, Matrix.mul_assoc, hpi]

/-- **(60b), the host, for a lift at the place: `D_host = (1_M ⊗ ψ)(φ ⊗ 1_H)`.** -/
theorem liftHostPass_eqAtGen (Λ : LiftAt K sort pc Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    liftHostPassGen (K := K) cX =
      ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Λ.ψ).submatrix
          (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id *
        (Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm := by
  set Cc := strConcatTo K sort [true] [false] (padded []) rfl with hCc
  set Ψ' := ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ Λ.ψ).submatrix
    (Equiv.prodAssoc (G × strType q [true]) (G × strType q [false]) Xo) id with hΨ
  set Φ' := (Λ.φ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
    (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm
    (Equiv.prodAssoc Xo (G × strType q [true]) (G × strType q [false])).symm with hΦ
  have hhost : (Cc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' = cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc) := Λ.host
  have hgram : Ccᴴ * Cc = balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
      (adjLeft (Y := strType q [false]) (shoreFamily M) sort) :=
    strConcat_adjoint_mul_succ K sort [true] [false]
  have hslide : (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true]))
        (adjLeft (Y := strType q [false]) (shoreFamily M) sort) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
      Ψ' * (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm := by
    have hterm : ∀ a b : G,
        ((adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1) ⊗ₖ
            adjLeft (Y := strType q [false]) (shoreFamily M) sort (Pi.single b 1)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' =
          Ψ' * ((adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single a 1) ⊗ₖ
            Λ.bim.l (Pi.single b 1)) ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
              (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm
              (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm := fun a b =>
      kron_slide_one_kron _ _ _ _ (Λ.ψ_left (Pi.single b 1)).symm
    simp only [balanceWith, sum_kronecker_right, submatrix_finsum, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_kronecker, Matrix.submatrix_smul, Matrix.smul_mul, Matrix.mul_smul, hterm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Matrix.mul_smul]
    rfl
  have habs : (balanceWith sort (adjRight (shoreFamily M) sort (K.strCarrier [true])) Λ.bim.l ⊗ₖ
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm
          (Equiv.prodAssoc (G × strType q [true]) Λ.L (G × strType q [false])).symm * Φ' = Φ' := by
    rw [hΦ, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, balance_mul_phiAtGen Λ hP]
  calc liftHostPassGen cX = (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (cX [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Cc)) := by
        rw [liftHostPassGen, Matrix.mul_assoc]
    _ = ((Ccᴴ * Cc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Ψ' * Φ' := by
        rw [← hhost]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Ccᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = Ψ' * Φ' := by rw [hgram, hslide, Matrix.mul_assoc, habs]

/-- **The encoding of a lift at the place in `H ⊗ X ⊗ M`**: `A = (1_H ⊗ φ^*)(Ω ⊗ 1_{X^♮})`. -/
def liftEncodingAtGen (Λ : LiftAt K sort pc Xo cX) :
    Matrix ((G × strType q [false]) × (Xo × (G × strType q [true]))) Λ.L ℂ :=
  Matrix.of fun a x => ∑ m : G × strType q [true], capVecGen M K sort pc (a.1, m) * (Λ.φ)ᴴ (a.2.1, a.2.2) (m, x)

/-- **The encoding of a lift at the place is a multiple of an isometry**: `A^* A = λ₀`, when `ev ev^* = λ₀` and the
leg `M` is cut by an idempotent. -/
theorem liftEncoding_gramAtGen (L : LegPlaceLaws K sort pc) (Λ : LiftAt K sort pc Xo cX) (lam : ℂ)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = lam • 1)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    (liftEncodingAtGen Λ)ᴴ * liftEncodingAtGen Λ = lam • 1 := by
  set φ := Λ.φ with hφ
  have hA : (liftEncodingAtGen Λ)ᴴ * liftEncodingAtGen Λ =
      ∑ h : G × strType q [false], (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h)ᴴ *
        (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h) := by
    ext x x'
    simp only [liftEncodingAtGen, capSliceGen, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.sum_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, hφ]
    simp only [mul_comm (capVecGen (K := K) M sort pc _) _]
  have hB : φ * φᴴ = ∑ p : G × G, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      ((legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single p.1 1)) ⊗ₖ
        Λ.bim.l (Pi.single p.2 1)) := by
    rw [hφ, Λ.φ_range, balanceWith, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hstep : ∀ h : G × strType q [false],
      (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h)ᴴ *
          (φᴴ * capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h) =
        (capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h)ᴴ * (φ * φᴴ) *
          capSliceGen (K := K) (M := M) (pc := pc) (L := Λ.L) h := by
    intro h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hA]
  simp only [hstep, hB, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    capSlice_sandwichGen (K := K)]
  rw [Finset.sum_comm]
  have hs : ∀ p : G × G, ∑ h : G × strType q [false], ∑ m₂ : G × strType q [true], ∑ m₁ : G × strType q [true],
      star (capVecGen (K := K) M sort pc (h, m₁)) *
        (legMs (q := q) sort pc *
          adjRight (shoreFamily M) sort (K.strCarrier [true]) (Pi.single p.1 1)) m₁ m₂ *
        capVecGen (K := K) M sort pc (h, m₂) = lam := fun p => capVec_sandwichGen (K := K) (L := L) lam hgram hP p.1
  simp only [smul_smul, ← Finset.sum_smul, ← Finset.mul_sum, hs]
  simp only [mul_comm _ lam, ← smul_smul, ← Finset.smul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_smul, coUnit_sum_fst, one_smul]
  exact leftAction_unit_sum sort Λ.bim.isLeftActionOf

end LiftAt

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ}
  {sort : Fin (n + 2) → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl

/-- **The host action carried by `ψ`** (Lemma 15.43(iv), (8b)), for charts `K` with the laws of the legs: for a lift
`Λ` at the place of an object `X`, with the passage `s = c_{X,E}` through the host, the rows of
`ψ : X^♮ ⊗_𝒩 H → H ⊗ X` satisfy `ψ_a (1 ⊗ B_z) = ∑_k B_{s_{ak} z} ψ_k` for every vector `z` of the host. -/
theorem psi_host_forwardGen (L : LegPlaceLaws K sort pc) {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Λ : LiftAt K sort pc Xo cX) (H : HostHypsGen K pc c (cX [])) (z : Eh → ℂ) (a : Xo) :
    psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ hostActHGen M K sort pc c z) =
      ∑ k, hostActHGen M K sort pc c (passageBlock (cX []) a k *ᵥ z) * psiRowAtGen Λ k := by
  have hEE : E * E = E := returning_idem K sort pc (padded []) H.hp
  set e := εEᴴ * E with he
  have hblk : ∀ a d, passageBlock (liftHostPassGen (K := K) cX) a d = e * passageBlock (cX []) a d * eᴴ := by
    intro a d
    unfold liftHostPassGen
    rw [passageBlock_conj_maps, he, conjTranspose_mul, conjTranspose_conjTranspose, H.hEh, Matrix.mul_assoc εEᴴ E,
      hostBlock_cut_leftGen H.hU H.hEh hEE, ← Matrix.mul_assoc _ E εE, Matrix.mul_assoc _ _ E,
      hostBlock_cut_rightGen H.hU H.hEh hEE]
  have hK : ∀ d, passageBlock (liftHostPassGen (K := K) cX) a d *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActHGen M K sort pc c z) =
      ∑ k, ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActHGen M K sort pc c (passageBlock (cX []) a k *ᵥ z)) *
        passageBlock (liftHostPassGen (K := K) cX) k d := by
    intro d
    rw [hblk, Matrix.mul_assoc, he, hostConc_adj_hostActHGen L H.hp H.hQi H.hPi H.hEh z, ← he, ← Matrix.mul_assoc,
      Matrix.mul_assoc e, hostBlock_hostMulAtGen H.hU H.hP H.hp H.hEh z a d, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hblk, ← Matrix.mul_assoc e, he, ← hostConc_hostActHGen L H.hp H.hQi H.hPi, ← he]
    simp only [Matrix.mul_assoc]
  have hKe : liftHostPassGen (K := K) cX = hostPassOf Λ.ψ Λ.φ := liftHostPass_eqAtGen Λ H.hPi
  rw [hKe] at hK
  set ψa := psiRowAtGen Λ a * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ hostActHGen M K sort pc c z) with hψa
  set ψb := ∑ k, hostActHGen M K sort pc c (passageBlock (cX []) a k *ᵥ z) * psiRowAtGen Λ k with hψb
  have hrel : ∀ (h' h : G × strType q [false]) d (m' m : G × strType q [true]),
      ∑ x, Λ.φ (m', x) (d, m) * (ψa - ψb) h' (x, h) = 0 := by
    intro h' h d m' m
    simp only [hψa, hψb, psiRowAtGen]
    have e := congrFun (congrFun (hK d) (m', h')) (m, h)
    rw [hostPassOf_mul_right] at e
    simp only [Matrix.sum_apply, hostPassOf_mul_left] at e
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Matrix.sum_apply, Finset.mul_sum]
    rw [e]
    rw [Finset.sum_comm]
  have hgram : legCap K sort pc * (legCap K sort pc)ᴴ = ((c : ℂ)) • 1 := H.h
  have hc0 : ((c : ℂ)) ≠ 0 := by exact_mod_cast H.hc.ne'
  have hzero : ψa - ψb = 0 := by
    ext h' ⟨x, h⟩
    have := eq_zero_of_phi_kills Λ.φ (capVecGen M K sort pc) (liftEncodingAtGen Λ) (fun r x => rfl) (c : ℂ)
      (liftEncoding_gramAtGen L Λ (c : ℂ) hgram H.hPi) hc0 (fun x => (ψa - ψb) h' (x, h)) (hrel h' h)
    exact congrFun this x
  exact sub_eq_zero.mp hzero

end Lift

end SymPlGH.Paper.Section15Steps
