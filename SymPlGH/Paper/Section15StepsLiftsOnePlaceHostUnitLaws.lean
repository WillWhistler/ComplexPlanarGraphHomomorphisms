module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceHostUnit

/-!
# Section 15.11, Lemma 15.58 (c): the laws of the inserted unit of the host

At a place `p_c`, for the vector `Ω = ε^* e` of `M ⊗ H` and the insertion `I_D(d) = (φ_D ⊗ 1_H)(d ⊗ Ω)`:

* `hostOmega_balance`, `hostOmega_cut`: `Ω` lies in `M ⊗_𝒩 H` and is cut by the two legs.
* `hostIns_eq`: `I_D = (φ_D ⊗ 1)(1 ⊗ Ω)`, as a product of matrices.
* `hostIns_balM`, `hostIns_balH`, `hostIns_legs`: `I_D` lands in `M ⊗_𝒩 D^♮ ⊗_𝒩 H`, cut by the legs.
* `hostIns_lifted`: on a vector `v` with the lift `u`, `I_D v = u⁺(u_E)`, the padded lifted vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort
local notation "εE" => strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl
local notation "rC" => strConcatTo (shoreKindCharts M) sort [true] [] [true] rfl

/-- **`Ω` lies in `M ⊗_𝒩 H`**: `ε^* ε` is the product over `𝒩` and `ε ε^* = 1`. -/
theorem hostOmega_balance :
    balanceWith sort rM lH *ᵥ hostOmega M sort pc = hostOmega M sort pc := by
  have h1 : εEᴴ * εE = balanceWith sort rM lH := strConcatTo_adjoint_mul [true] [false] (padded []) rfl
  have h2 : εE * εEᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl
  unfold hostOmega
  rw [Matrix.mulVec_mulVec, ← h1, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The concatenation onto the empty second string carries the left action. -/
theorem rightConc_adjLeft (η : G → ℂ) :
    rC * (adjLeft (Y := strType q [true]) (shoreFamily M) sort η ⊗ₖ (1 : Matrix (G × strType q []) _ ℂ)) =
      adjLeft (Y := strType q [true]) (shoreFamily M) sort η * rC :=
  strConcatTo_adjLeft (shoreKindCharts M) sort [true] [] [true] rfl η

/-- **The adjoint concatenation onto the host after the cut by the place**: `ε^* l(p_c) r(p_c) = (l(p_c) ⊗ r(p_c)) ε^*`. -/
theorem hostConc_adjoint_returning (hpc : IsPlace M sort pc) :
    εEᴴ * returning (shoreKindCharts M) sort pc (padded []) =
      (legMs (q := q) sort pc ⊗ₖ legHs (shoreKindCharts M) sort pc) * εEᴴ := by
  have hC : padConc (shoreKindCharts M) sort [] = εE * (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) := rfl
  have hco : rC * rCᴴ = 1 := strConcatTo_coisometry (shoreKindCharts M) sort [true] [] [true] rfl
  have hco' : (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (rC ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, hco, Matrix.one_mul,
      Matrix.one_kronecker_one]
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hR := congrArg conjTranspose (returning_padConc (shoreKindCharts M) sort pc [])
  simp only [conjTranspose_mul, returning_herm_of hpc, conjTranspose_kronecker, conjTranspose_one, (hl _).2,
    (hr _ _).2] at hR
  rw [hC, conjTranspose_mul] at hR
  have hmid : (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      (((legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ
        legHs (shoreKindCharts M) sort pc) * (rC ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ) =
      legMs (q := q) sort pc ⊗ₖ legHs (shoreKindCharts M) sort pc := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc, rightConc_adjLeft, Matrix.mul_assoc, hco, Matrix.mul_one]
  calc εEᴴ * returning (shoreKindCharts M) sort pc (padded [])
      = (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((rC ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ * εEᴴ *
          returning (shoreKindCharts M) sort pc (padded [])) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hco', Matrix.one_mul]
    _ = (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((legMs (q := q) sort pc ⊗ₖ
          (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ legHs (shoreKindCharts M) sort pc) *
          ((rC ⊗ₖ (1 : Matrix Gh Gh ℂ))ᴴ * εEᴴ)) := by rw [hR]
    _ = (legMs (q := q) sort pc ⊗ₖ legHs (shoreKindCharts M) sort pc) * εEᴴ := by
        rw [← hmid]; simp only [Matrix.mul_assoc]

/-- **`Ω` is cut by the two legs**: `(l(p_c) ⊗ r(p_c)) Ω = Ω`. -/
theorem hostOmega_cut (hpc : IsPlace M sort pc) :
    (legMs (q := q) sort pc ⊗ₖ legHs (shoreKindCharts M) sort pc) *ᵥ hostOmega M sort pc = hostOmega M sort pc := by
  have hE : returning (shoreKindCharts M) sort pc (padded []) *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
    rw [hostUnit, Matrix.mulVec_mulVec, returning_idem_of hpc]
  unfold hostOmega
  conv_rhs => rw [← hE]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hostConc_adjoint_returning hpc]

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The insertion as a product of matrices**: `I_D = (φ ⊗ 1)(1 ⊗ Ω)` through the regroupings. -/
theorem hostIns_eq (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    hostIns Y = (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * coordRelabel (Equiv.prodAssoc Xo Gm Gh) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) *
      coordRelabel (Equiv.prodPUnit Xo) := by
  ext ⟨⟨a, l⟩, ⟨g, t⟩⟩ x
  simp only [hostIns, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    coordRelabel_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodPUnit_apply, Prod.mk.injEq,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Fintype.sum_unique]

/-- `φ` is fixed by the product over `𝒩` of `M` and the lift. -/
theorem phi_balance (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    balanceWith sort rM Y.Λ.bim.l * Y.Λ.φ = Y.Λ.φ := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hc : (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l =
      balanceWith sort rM Y.Λ.bim.l * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_commute_left (sort := sort) (lX' := Y.Λ.bim.l)
      (fun η => adjLeft_adjRight_comm (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true]) pc η)
  have hb := balanceWith_idem (isRightActionOf_adjRight (Y := strType q [true]) (sort := sort)
    ((shoreKindCharts M).strCarrier [true])) Y.Λ.bim.isLeftActionOf
  calc balanceWith sort rM Y.Λ.bim.l * Y.Λ.φ = balanceWith sort rM Y.Λ.bim.l * (Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ) := by
        rw [lift_phi_partial_of hpc Y]
    _ = Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ := by
        rw [Y.Λ.φ_range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc _ _ (balanceWith sort rM _),
          hb]
    _ = Y.Λ.φ := lift_phi_partial_of hpc Y

/-- `φ` is fixed by the leg `M`. -/
theorem phi_legM_cut (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ = Y.Λ.φ := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  calc (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * Y.Λ.φ =
        (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * (Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ) := by
        rw [lift_phi_partial_of hpc Y]
    _ = Y.Λ.φ * Y.Λ.φᴴ * Y.Λ.φ := by
        rw [Y.Λ.φ_range, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, (hl _).1,
          Matrix.one_mul]
    _ = Y.Λ.φ := lift_phi_partial_of hpc Y

/-- **The insertion lands in the product over `𝒩` of `M` and the lift.** -/
theorem hostIns_balM (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    (balanceWith sort rM Y.Λ.bim.l ⊗ₖ (1 : Matrix Gh Gh ℂ)) * hostIns Y = hostIns Y := by
  rw [hostIns_eq]
  simp only [← Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, phi_balance hpc Y, Matrix.one_mul]

/-- A map on the last two of three wires passes the regrouping. -/
theorem one_kron_submatrix_relabel {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (A : Matrix (Y × Z) (Y × Z) ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc X Y Z) (Equiv.prodAssoc X Y Z) *
        coordRelabel (Equiv.prodAssoc X Y Z) =
      coordRelabel (Equiv.prodAssoc X Y Z) * ((1 : Matrix X X ℂ) ⊗ₖ A) := by
  rw [mul_coordRelabel, coordRelabel_mul, Matrix.submatrix_submatrix]
  congr 1

/-- The insertion after a map of `M ⊗ H` that fixes `Ω`. -/
theorem hostIns_fix_of (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (A : Matrix (Gm × Gh) (Gm × Gh) ℂ)
    (hA : A *ᵥ hostOmega M sort pc = hostOmega M sort pc) :
    (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Xo Xo ℂ) ⊗ₖ A).submatrix (Equiv.prodAssoc Xo Gm Gh)
      (Equiv.prodAssoc Xo Gm Gh)) * coordRelabel (Equiv.prodAssoc Xo Gm Gh) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ Matrix.of fun a (_ : Unit) => hostOmega M sort pc a) *
      coordRelabel (Equiv.prodPUnit Xo) = hostIns Y := by
  rw [hostIns_eq, Matrix.mul_assoc _ _ (coordRelabel (Equiv.prodAssoc Xo Gm Gh)), one_kron_submatrix_relabel,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ ((1 : Matrix Xo Xo ℂ) ⊗ₖ A), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    ← vecCol_mulVec, hA]

/-- **The insertion is cut by the legs.** -/
theorem hostIns_legs (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    zLegs M sort pc Y.Λ.L * hostIns Y = hostIns Y := by
  obtain ⟨-, hr, -⟩ := isPlace_facts hpc
  have hΩH : ((1 : Matrix Gm Gm ℂ) ⊗ₖ legHs (shoreKindCharts M) sort pc) *ᵥ hostOmega M sort pc =
      hostOmega M sort pc := by
    conv_lhs => rw [← hostOmega_cut hpc]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hr _ _).1]
    exact hostOmega_cut hpc
  conv_rhs => rw [← hostIns_fix_of Y _ hΩH]
  rw [hostIns_eq]
  simp only [← Matrix.mul_assoc]
  congr 3
  unfold zLegs
  rw [← Matrix.mul_kronecker_mul, phi_legM_cut hpc Y, one_kron_kron_assoc, Matrix.one_kronecker_one,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- **The product over `𝒩` of the lift and `H` passes `φ ⊗ 1`** as the product over `𝒩` of `M` and `H`, `φ`
carrying the right action of `M` to that of the lift. -/
theorem phi_kron_balH (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r lH).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)) * (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
    (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (((1 : Matrix Xo Xo ℂ) ⊗ₖ balanceWith sort rM lH).submatrix
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)) := by
  unfold balanceWith
  rw [sum_smul_kronecker_right, sum_smul_kronecker_right, submatrix_sum_smul, submatrix_sum_smul, Matrix.sum_mul,
    Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, one_kron_kron_assoc, one_kron_kron_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Y.Λ.φ_right]
  rfl

/-- **The insertion lands in the product over `𝒩` of the lift and `H`**, `φ` carrying the right action. -/
theorem hostIns_balH (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    (((1 : Matrix Gm Gm ℂ) ⊗ₖ balanceWith sort Y.Λ.bim.r lH).submatrix (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _)) * hostIns Y = hostIns Y := by
  conv_rhs => rw [← hostIns_fix_of Y _ hostOmega_balance]
  rw [hostIns_eq]
  simp only [← Matrix.mul_assoc]
  rw [phi_kron_balH]

/-- The identification `𝒩 ⊗ ∅ = 𝒩` carries the left action on `𝒩 ⊗ ∅` to that of `𝒩`. -/
theorem emptyIns_adjLeft (η : G → ℂ) :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjLeft (Y := strType q []) (shoreFamily M) sort η *
      emptyIns (M := M) (sort := sort) (q := q) = listLeft (shoreFamily M) sort η := by
  ext z z'
  simp only [emptyIns, adjLeft, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_unique, apply_ite star, star_one, star_zero, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The concatenation onto the empty second string, read on `M ⊗ 𝒩`**: `(1 ⊗ e^*) C^* = B ι`, the product over
`𝒩` after `m ↦ m ⊗ 𝟙`. -/
theorem rightConc_adjoint_eq :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q))ᴴ) * rCᴴ =
      balanceWith sort rM (listLeft (shoreFamily M) sort) *
        Matrix.of (fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0) := by
  have hone : rC * (((1 : Matrix Gm Gm ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
      Matrix.of (fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0)) = 1 := by
    refine Matrix.ext_of_mulVec_single fun m' => ?_
    rw [← Matrix.mulVec_mulVec]
    have e1 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
        Matrix.of (fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0)) *ᵥ Pi.single m' 1 =
        fun r => (Pi.single m' (1 : ℂ) : Gm → ℂ) r.1 * (shoreFamily M).frameUnit sort r.2.1 := by
      funext ⟨m, g, u⟩
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, emptyIns, Pi.single_apply, CodeFamily.frameUnit,
        Fintype.sum_prod_type, Matrix.one_apply]
    rw [e1, strConcat_nilRight_mulVec, adjRight_unit, Matrix.one_mulVec]
  have hg : rCᴴ * rC = balanceWith sort rM (adjLeft (Y := strType q []) (shoreFamily M) sort) :=
    strConcatTo_adjoint_mul [true] [] [true] rfl
  have hb : ((1 : Matrix Gm Gm ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q))ᴴ) *
      balanceWith sort rM (adjLeft (Y := strType q []) (shoreFamily M) sort) *
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) =
      balanceWith sort rM (listLeft (shoreFamily M) sort) := by
    unfold balanceWith
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, emptyIns_adjLeft]
  calc ((1 : Matrix Gm Gm ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q))ᴴ) * rCᴴ
      = ((1 : Matrix Gm Gm ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q))ᴴ) * rCᴴ *
          (rC * (((1 : Matrix Gm Gm ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
            Matrix.of (fun (p : Gm × G) (m : Gm) => if p.1 = m then (1 : ℂ) else 0))) := by rw [hone, Matrix.mul_one]
    _ = _ := by rw [← hb, ← hg]; simp only [Matrix.mul_assoc]

/-- **The insertion of the unit of the host on a lifted vector is the padded lifted vector**:
`I_D v = u⁺(u_E)` for the lift `u` of `v`. -/
theorem hostIns_lifted (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    {v : Xo → ℂ} {u : Matrix Y.Λ.L G ℂ} (hu : IsLiftedVector Y v u) :
    hostIns Y *ᵥ v = zSeed (pc := pc) Y u := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hC : padConc (shoreKindCharts M) sort [] = εE * (rC ⊗ₖ (1 : Matrix Gh Gh ℂ)) := rfl
  have hΩM : (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ hostOmega M sort pc = hostOmega M sort pc := by
    conv_lhs => rw [← hostOmega_cut hpc]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hl _).1]
    exact hostOmega_cut hpc
  have h1 : hostIns Y *ᵥ v = ((Y.Λ.φ * Matrix.of (fun (p : Xo × Gm) (m : Gm) => v p.1 *
      if p.2 = m then (1 : ℂ) else 0)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *ᵥ hostOmega M sort pc := by
    funext ⟨⟨a, l⟩, h⟩
    simp only [hostIns, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => enter [2, x]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hk : ∀ A : Matrix (Gm × Y.Λ.L) Gm ℂ, (A * legMs (q := q) sort pc) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
      (A ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (legMs (q := q) sort pc ⊗ₖ (1 : Matrix Gh Gh ℂ)) := fun A => by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h1, hu.2.1, hk, ← Matrix.mulVec_mulVec, hΩM, Matrix.mul_assoc _ (balanceWith sort rM _),
    ← rightConc_adjoint_eq]
  unfold zSeed
  rw [hC, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
  rw [show (((1 : Matrix Gm Gm ℂ) ⊗ₖ (u * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((rCᴴ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * εEᴴ) = ((((1 : Matrix Gm Gm ℂ) ⊗ₖ u) *
        (((1 : Matrix Gm Gm ℂ) ⊗ₖ (emptyIns (M := M) (sort := sort) (q := q))ᴴ) * rCᴴ)) ⊗ₖ
        (1 : Matrix Gh Gh ℂ)) * εEᴴ by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]]
  rw [← Matrix.mulVec_mulVec]
  rfl

end SymPlGH.Paper.Section15Steps
