module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions
public import SymPlGH.Paper.Section15StepsLiftsMoritaBlocks
public import SymPlGH.Paper.Section15StepsLiftsMoritaLift

/-!
# Section 15.11, Lemma 15.43(iv): the action of the host on `H` carried by `ψ`

The host `E = (V Vᵛ)^c` acts on the leg `H` from the right by the contraction `β : H ⊗ E → H`. For a vector `z`
of `E ⊗ 𝒩` write `B_z = β(· ⊗ E z) : H → H` and `m_z = m(· ⊗ E z) : E → E`, `m` the normalised product of the host.

* `slotAt`: a map out of `A ⊗ T` with a vector put into its last factor;
* `hostActH`, `hostMulAt`: the maps `B_z` and `m_z`;
* `hostConc_hostActH`, `hostConc_adj_hostActH`: `(1 ⊗ B_z) e = e m_z` and `e^* (1 ⊗ B_z) = m_z e^*`, with
  `e = ε^* E`;
* `hostBlock_hostMulAt`: `s_{ad} m_z = ∑_k m_{s_{ak} z} s_{kd}` for the blocks of the passage through the host;
* `psi_host_forward`: **the host action carried by `ψ`**: for the lift of an object `X` at the place, the rows of
  `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` satisfy `ψ_a (1 ⊗ B_z) = ∑_k B_{s_{ak} z} ψ_k`: acting on `H` by `z` after `X^♮` has
  passed `H` is letting `z` pass `X` first and then acting on `H`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Slot

variable {R A A' T S : Type} [Fintype A] [Fintype A'] [Fintype T] [Fintype S] [DecidableEq A] [DecidableEq S]

/-- A map out of `A ⊗ T` with the vector `z` put into its last factor. -/
def slotAt (X : Matrix R (A × T) ℂ) (z : T → ℂ) : Matrix R A ℂ := Matrix.of fun r a => ∑ t, X r (a, t) * z t

theorem slotAt_mul_left {R' : Type} [Fintype R] (Y : Matrix R' R ℂ) (X : Matrix R (A × T) ℂ) (z : T → ℂ) :
    slotAt (Y * X) z = Y * slotAt X z := by
  ext r a
  simp only [slotAt, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem slotAt_mul_kron {T' : Type} [Fintype T'] (X : Matrix R (A × T) ℂ) (P : Matrix A A' ℂ) (Q : Matrix T T' ℂ)
    (z : T' → ℂ) : slotAt (X * (P ⊗ₖ Q)) z = slotAt X (Q *ᵥ z) * P := by
  ext r a
  simp only [slotAt, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem slotAt_add (X Y : Matrix R (A × T) ℂ) (z : T → ℂ) : slotAt (X + Y) z = slotAt X z + slotAt Y z := by
  ext r a
  simp only [slotAt, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem slotAt_sum {ι : Type} (t : Finset ι) (X : ι → Matrix R (A × T) ℂ) (z : T → ℂ) :
    slotAt (∑ k ∈ t, X k) z = ∑ k ∈ t, slotAt (X k) z := by
  classical
  induction t using Finset.induction_on with
  | empty => ext r a; simp [slotAt]
  | insert k t hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, slotAt_add, ih]

theorem slotAt_smul (x : ℂ) (X : Matrix R (A × T) ℂ) (z : T → ℂ) : slotAt (x • X) z = x • slotAt X z := by
  ext r a
  simp only [slotAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem slotAt_one_kron {Hh Hh' : Type} [Fintype Hh] [DecidableEq Hh] (B : Matrix Hh' (Hh × T) ℂ) (z : T → ℂ) :
    slotAt (((1 : Matrix S S ℂ) ⊗ₖ B).submatrix id (Equiv.prodAssoc S Hh T)) z = (1 : Matrix S S ℂ) ⊗ₖ slotAt B z := by
  ext ⟨s, h⟩ ⟨s', h'⟩
  simp only [slotAt, Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

end Slot

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "mN" => ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc
local notation "βN" => capCon M sort pc c
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs (shoreKindCharts M) sort pc
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])

variable (M sort pc c) in
/-- **The right action `B_z = β(· ⊗ E z)` of a vector of the host on the leg `H`.** -/
def hostActH (z : Eh → ℂ) : Matrix Gh Gh ℂ := slotAt (capCon M sort pc c) (returning (shoreKindCharts M) sort pc (padded []) *ᵥ z)

variable (M sort pc c) in
/-- **The right multiplication `m_z = m(· ⊗ E z)` of the host** by a vector, `m` the normalised product. -/
def hostMulAt (z : Eh → ℂ) : Matrix Eh Eh ℂ :=
  slotAt (((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • hostMul M sort pc) (returning (shoreKindCharts M) sort pc (padded []) *ᵥ z)

theorem returning_mulVec_idem (hp : (shoreFamily M).frameProd sort pc pc = pc) (z : Eh → ℂ) :
    E *ᵥ (E *ᵥ z) = E *ᵥ z := by
  rw [Matrix.mulVec_mulVec, returning_idem (shoreKindCharts M) sort pc (padded []) hp]

/-- `(1 ⊗ B_z) e = e m_z`, `e = ε^* E` (from (64a), `host_contract`). -/
theorem hostConc_hostActH (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (z : Eh → ℂ) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActH M sort pc c z) * (εEᴴ * E) = (εEᴴ * E) * hostMulAt M sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (host_contract (M := M) (sort := sort) (pc := pc) (c := c) hp hQi hPi)
  rw [slotAt_smul, slotAt_mul_left, ← Matrix.mul_smul, ← slotAt_smul, slotAt_mul_kron,
    returning_mulVec_idem hp, mCapCon, slotAt_one_kron] at h
  exact h.symm

theorem hostActH_left (η : Gs → ℂ) (z : Eh → ℂ) : hostActH M sort pc c z * lH η = lH η * hostActH M sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (capCon_left M sort pc c η)
  rw [slotAt_mul_kron, Matrix.one_mulVec, slotAt_mul_left] at h
  exact h

theorem hostActH_Qcut (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm) (z : Eh → ℂ) :
    hostActH M sort pc c z * Qh = hostActH M sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (capCon_Qcut (M := M) (sort := sort) (pc := pc) (c := c) hQi hPi)
  rw [slotAt_mul_kron, Matrix.one_mulVec] at h
  exact h

theorem hostActH_cut (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh) (hPi : Pm * Pm = Pm)
    (z : Eh → ℂ) : Qh * hostActH M sort pc c z = hostActH M sort pc c z := by
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (capCon_cut (M := M) (sort := sort) (pc := pc) (c := c) hQi hPi)
  rw [slotAt_mul_kron, Matrix.mul_one, returning_mulVec_idem hp, slotAt_mul_left] at h
  exact h.symm

/-- `e^* (1 ⊗ B_z) = m_z e^*`, `e = ε^* E`. -/
theorem hostConc_adj_hostActH (hp : (shoreFamily M).frameProd sort pc pc = pc) (hQi : Qh * Qh = Qh)
    (hPi : Pm * Pm = Pm) (hEh : Eᴴ = E) (z : Eh → ℂ) :
    (εEᴴ * E)ᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActH M sort pc c z) = hostMulAt M sort pc c z * (εEᴴ * E)ᴴ := by
  set B := hostActH M sort pc c z with hB
  set e := εEᴴ * E with he
  have hco : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have hee : eᴴ * e = E := by
    rw [he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc εE, hco,
      Matrix.one_mul, hEE]
  have hee' : e * eᴴ = balanceWith sort rM lH * (Pm ⊗ₖ Qh) := by
    rw [he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE,
      ← Matrix.mul_assoc]
    exact host_mh M sort pc
  have hcomm : ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * (e * eᴴ) = (e * eᴴ) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) := by
    rw [hee', ← Matrix.mul_assoc, balanceWith_commute_right (fun η => hostActH_left η z), Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hB, hostActH_Qcut hQi hPi, hostActH_cut hp hQi hPi]
  have hEm : E * hostMul M sort pc = hostMul M sort pc := by
    rw [hostMul]
    simp only [← Matrix.mul_assoc, hEE]
  have hEmz : E * hostMulAt M sort pc c z = hostMulAt M sort pc c z := by
    rw [hostMulAt, ← slotAt_mul_left, Matrix.mul_smul, hEm]
  have hee2 : eᴴ * e * eᴴ = eᴴ := by
    rw [hee, he, conjTranspose_mul, conjTranspose_conjTranspose, hEh, ← Matrix.mul_assoc, hEE]
  calc eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) = eᴴ * e * eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) := by rw [hee2]
    _ = eᴴ * (((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * e) * eᴴ := by
        have hcomm2 : e * (eᴴ * ((1 : Matrix Gm Gm ℂ) ⊗ₖ B)) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ B) * (e * eᴴ) := by
          rw [← Matrix.mul_assoc, ← hcomm]
        simp only [Matrix.mul_assoc]
        rw [hcomm2]
    _ = hostMulAt M sort pc c z * eᴴ := by
        rw [hB, he, hostConc_hostActH hp hQi hPi z, ← he, ← Matrix.mul_assoc, hee, hEmz]

/-- **The product of the host passes, on the entries, at a vector**: `s_{ad} m_z = ∑_k m_{s_{ak} z} s_{kd}`. -/
theorem hostBlock_hostMulAt {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {s : Matrix (Eh × Xo) (Xo × Eh) ℂ} (hU : HostUnitary M sort pc s) (hP : HostProduct M sort pc s)
    (hp : (shoreFamily M).frameProd sort pc pc = pc) (hEh : Eᴴ = E) (z : Eh → ℂ) (a d : Xo) :
    passageBlock s a d * hostMulAt M sort pc c z =
      ∑ k, hostMulAt M sort pc c (passageBlock s a k *ᵥ z) * passageBlock s k d := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) hp
  have h := congrArg (fun X => slotAt X (E *ᵥ z)) (hostBlock_product (c := c) hP a d)
  rw [slotAt_mul_left, hostPair, Matrix.mul_sum, slotAt_sum] at h
  rw [hostMulAt, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [slotAt_mul_kron, hostMulAt, Matrix.mulVec_mulVec, hostBlock_cut_right hU hEh hEE,
    Matrix.mulVec_mulVec, hostBlock_cut_left hU hEh hEE]

end Shores

section Lift

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {c : ℝ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "E" => returning (shoreKindCharts M) sort pc (padded [])
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl

/-- **The host action carried by `ψ`** (Lemma 15.43(iv), (8b)): for the lift of an object `X` at the place, with the
passage `s = c_{X,E}` through the host, the rows of `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` satisfy
`ψ_a (1 ⊗ B_z) = ∑_k B_{s_{ak} z} ψ_k` for every vector `z` of the host, `B_z = β(· ⊗ E z)` the right action of the
host on `H`. -/
theorem psi_host_forward {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (H : HostHyps pc c (cX [])) (z : Eh → ℂ) (a : Xo) :
    psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ hostActH M sort pc c z) =
      ∑ k, hostActH M sort pc c (passageBlock (cX []) a k *ᵥ z) * psiRow Y k := by
  have hEE : E * E = E := returning_idem (shoreKindCharts M) sort pc (padded []) H.hp
  set e := εEᴴ * E with he
  -- the blocks of the passage through the host, read on `M ⊗ H`
  have hblk : ∀ a d, passageBlock (liftHostPass cX) a d = e * passageBlock (cX []) a d * eᴴ := by
    intro a d
    unfold liftHostPass
    rw [passageBlock_conj_maps, he, conjTranspose_mul, conjTranspose_conjTranspose, H.hEh, Matrix.mul_assoc εEᴴ E,
      hostBlock_cut_left H.hU H.hEh hEE, ← Matrix.mul_assoc _ E εE, Matrix.mul_assoc _ _ E,
      hostBlock_cut_right H.hU H.hEh hEE]
  have hK : ∀ d, passageBlock (liftHostPass cX) a d * ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActH M sort pc c z) =
      ∑ k, ((1 : Matrix Gm Gm ℂ) ⊗ₖ hostActH M sort pc c (passageBlock (cX []) a k *ᵥ z)) *
        passageBlock (liftHostPass cX) k d := by
    intro d
    rw [hblk, Matrix.mul_assoc, he, hostConc_adj_hostActH H.hp H.hQi H.hPi H.hEh z, ← he, ← Matrix.mul_assoc,
      Matrix.mul_assoc e, hostBlock_hostMulAt H.hU H.hP H.hp H.hEh z a d, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hblk, ← Matrix.mul_assoc e, he, ← hostConc_hostActH H.hp H.hQi H.hPi, ← he]
    simp only [Matrix.mul_assoc]
  have hKe : liftHostPass cX = hostPassOf Y.Λ.ψ Y.Λ.φ := liftHostPass_eq Y H.hPi
  rw [hKe] at hK
  set ψa := psiRow Y a * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ hostActH M sort pc c z) with hψa
  set ψb := ∑ k, hostActH M sort pc c (passageBlock (cX []) a k *ᵥ z) * psiRow Y k with hψb
  -- the two sides read through `φ`
  have hrel : ∀ (h' h : G × strType q [false]) d (m' m : G × strType q [true]),
      ∑ x, Y.Λ.φ (m', x) (d, m) * (ψa - ψb) h' (x, h) = 0 := by
    intro h' h d m' m
    simp only [hψa, hψb, psiRow]
    have e := congrFun (congrFun (hK d) (m', h')) (m, h)
    rw [hostPassOf_mul_right] at e
    simp only [Matrix.sum_apply, hostPassOf_mul_left] at e
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero, Matrix.sum_apply, Finset.mul_sum]
    rw [e]
    rw [Finset.sum_comm]
  have hgram : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = ((c : ℂ)) • 1 := H.h
  have hc0 : ((c : ℂ)) ≠ 0 := by exact_mod_cast H.hc.ne'
  have hzero : ψa - ψb = 0 := by
    ext h' ⟨x, h⟩
    have := eq_zero_of_phi_kills Y.Λ.φ (capVec M sort pc) (liftEncoding Y) (fun r x => rfl) (c : ℂ)
      (liftEncoding_gram Y (c : ℂ) hgram H.hPi) hc0 (fun x => (ψa - ψb) h' (x, h)) (hrel h' h)
    exact congrFun this x
  exact sub_eq_zero.mp hzero

end Lift

end SymPlGH.Paper.Section15Steps
