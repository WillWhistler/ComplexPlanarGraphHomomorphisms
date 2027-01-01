module

public import SymPlGH.Paper.Section15StepsLiftsRuleL3Place
public import SymPlGH.Paper.Section15StepsLiftsJunctionsAtPlaceGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaGen
public import SymPlGH.Paper.Section15StepsLiftsMoritaMapsGen
public import SymPlGH.Paper.Section15StepsLiftsOfMapsGen
public import SymPlGH.Paper.Section15StepsLiftsRuleL3ActionsGen
public import SymPlGH.Paper.Section15DualLegPlaceLaws

/-!
# Section 15.11, Lemma 15.43, rule (L3): at its own place the lift is the object

At a place `p = p_c` of the distinguished classes, for an object `X` with its passages `c_T` through the strings `T^c`
returning to the place, which pass the junctions at the place, and a lift `X^♮` whose passage through the host is that
of `X` through `(V Vᵛ)^c`: the map `φ` of the lift, on `X ⊗ V^c`, is the passage `c_V` followed by a map
`w : X → p X^♮` (`phi_corner`).
-/
@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q} {n : ℕ} {sort : Fin (n + 2) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

local notation "Gs" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]
local notation "Eh" => CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])
local notation "Pm" => legMs (q := q) sort pc
local notation "Qh" => legHs K sort pc
local notation "E" => returning K sort pc (padded [])
local notation "εE" => strConcatTo K sort [true] [false] (padded []) rfl
local notation "QV" => returning K sort pc [true]
local notation "QW" => returning K sort pc [false]
local notation "rM" => adjRight (shoreFamily M) sort (KindCharts.strCarrier K [true])
local notation "lH" => adjLeft (Y := strType q [false]) (shoreFamily M) sort

section Host

variable (M K sort pc) in
/-- **The concatenation of the two cut corner strings** `ε (Q_V ⊗ Q_W)`, onto the host string `V Vᵛ`; it is
`junctionCutGen (K := K)` for `[true]`, `[false]`, read on the padded empty string. -/
def cornerCutGen : Matrix Eh (Gm × Gh) ℂ := εE * (QV ⊗ₖ QW)


/-- `φ` is fixed by the product over `𝒩` of `M` and the lift. -/
theorem lift_phi_balanceGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (hPi : Pm * Pm = Pm) :
    balanceWith sort rM Y.Λ.bim.l * Y.Λ.φ = Y.Λ.φ := by
  have h1 := fixed_of_partialIsometry Y.Λ.φ (by rw [Y.Λ.φ_source, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hPi])
  rw [Y.Λ.φ_range] at h1
  have hc : (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) * balanceWith sort rM Y.Λ.bim.l =
      balanceWith sort rM Y.Λ.bim.l * (Pm ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) :=
    balanceWith_commute_left (fun η => adjLeft_adjRight_comm _ sort _ pc η)
  have hB := balanceWith_idem (sort := sort) (isRightActionOf_adjRight (KindCharts.strCarrier K [true]))
    (BimoduleWire.isLeftActionOf Y.Λ.bim)
  conv_lhs => rw [← h1]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc _ _ (balanceWith _ _ _), hB]
  exact h1

/-- The host projection fixes the concatenation of the two cut corner strings: `E ε (Q_V ⊗ Q_W) = ε (Q_V ⊗ Q_W)`. -/
theorem host_junctionCutGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) :
    E * cornerCutGen (K := K) M sort pc = cornerCutGen (K := K) M sort pc := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hPQ : Pm * QV = QV := by
    unfold returning returnProj
    rw [← Matrix.mul_assoc, (hl _).1]
  have hQQ : Qh * QW = QW := by
    unfold returning returnProj
    rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, (hr _ _).1]
  unfold cornerCutGen
  rw [← Matrix.mul_assoc, returning_host_concatGen (K := K), Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPQ, hQQ]

/-- **The passage through the host on the cut corners** (the host clause and the junction at the place): on
`X ⊗ (V^c ⊗ (Vᵛ)^c)`, `(1 ⊗ ψ)(φ ⊗ 1) = (B (Q_V ⊗ Q_W) ⊗ 1)(c_V then c_W)`. -/
theorem host_cornerGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCutGen (K := K) M sort pc) =
      (cornerCutGen (K := K) M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id *
        (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) =
      ((εEᴴ * cornerCutGen (K := K) M sort pc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) := by
  obtain ⟨c₀, hc, hgram, hp, hQi, hPi, hQh, hPh, hEh⟩ := place_dataGen (K := K) (L := L) hpc
  set Am := ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id with hAm
  set Φm := (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm
    (Equiv.prodAssoc Xo Gm Gh).symm with hΦm
  have h1 : (εE ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Am * Φm * ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) =
      (cornerCutGen (K := K) M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]) := by
    have hh := Y.Λ.host
    rw [hAm, hΦm, hh, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hpad, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      show εE * (QV ⊗ₖ QW) = cornerCutGen (K := K) M sort pc from rfl, host_junctionCutGen (K := K) (L := L) hpc, hj]
  -- the balance over `𝒩` of `M` and `H` passes `1 ⊗ ψ` and `φ ⊗ 1`
  have hB : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have hψl : ∀ η, Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun η => Y.Λ.ψ_left η
  have hbal : (balanceWith sort rM lH ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Am * Φm = Am * Φm := by
    unfold balanceWith
    rw [← kronecker_sum_left', Matrix.sum_mul, Matrix.sum_mul]
    have hterm : ∀ p : Gs × Gs, ((coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (rM (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1))) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Am * Φm =
        coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p • (Am *
          (((rM (Pi.single p.1 1) ⊗ₖ Y.Λ.bim.l (Pi.single p.2 1)) * Y.Λ.φ) ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix
            (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm) := by
      intro p
      rw [Matrix.smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, hAm, kron_assoc_mul_left, Matrix.mul_one,
        ← hψl, ← Matrix.one_mul (rM (Pi.single p.1 1)), ← kron_assoc_mul_right, Matrix.mul_assoc, hΦm,
        kron_assoc_phi, Matrix.one_mul]
    simp only [hterm]
    simp only [← Matrix.mul_smul, ← Matrix.mul_sum]
    rw [← submatrix_kron_one_sum]
    simp only [← Matrix.smul_mul, ← Matrix.sum_mul]
    rw [show (∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (rM (Pi.single p.1 1) ⊗ₖ Y.Λ.bim.l (Pi.single p.2 1))) = balanceWith sort rM Y.Λ.bim.l from rfl,
      lift_phi_balanceGen (K := K) Y hPi]
  have k := congrArg (fun A => (εEᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * A) h1
  simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB] at k
  rw [hbal] at k
  exact k

end Host

section Cap

variable (M K sort pc) in
/-- The normalised cap of the leg, read as a list: `a(v)`. -/
def capListVecGen (c₀ : ℝ) (v : Gh × Gm → ℂ) : Gs → ℂ := fun g => (normCapNGen (K := K) M sort pc c₀ *ᵥ v) (nilPt M sort g)

/-- **The evaluation of the leg `H` against a vector `m₂` of `M` by the right action on the lift**:
`l ⊗ h ↦ r(a(h ⊗ m₂)) l`. -/
def evCapGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ) (m₂ : Gm) :
    Matrix Y.Λ.L (Y.Λ.L × Gh) ℂ :=
  Matrix.of fun l' p => Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀ (Pi.single (p.2, m₂) 1)) l' p.1

theorem bimR_sumGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) {ι : Type} [Fintype ι] (cf : ι → ℂ)
    (η : ι → Gs → ℂ) : Y.Λ.bim.r (∑ i, cf i • η i) = ∑ i, cf i • Y.Λ.bim.r (η i) := by
  have hr := BimoduleWire.isRightActionOf Y.Λ.bim
  rw [hr.expand]
  simp_rw [hr.expand (η _), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem capListVec_prodGen (c₀ : ℝ) (v : Gh → ℂ) (m₂ : Gm) :
    capListVecGen (K := K) M sort pc c₀ (fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2) =
      ∑ h, v h • capListVecGen (K := K) M sort pc c₀ (Pi.single (h, m₂) 1) := by
  funext g
  simp only [capListVecGen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `ev_{m₂}(l ⊗ v) = r(a(v ⊗ m₂)) l`. -/
theorem evCap_insRightGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ) (m₂ : Gm) (v : Gh → ℂ) :
    evCapGen (K := K) Y c₀ m₂ * insRight v =
      Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀ (fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2)) := by
  rw [capListVec_prodGen (K := K), bimR_sumGen (K := K)]
  ext l' l
  simp only [evCapGen, insRight, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `a((l(η) v) ⊗ m₂) = η a(v ⊗ m₂)`. -/
theorem capListVec_leftGen (c₀ : ℝ) (η : Gs → ℂ) (v : Gh → ℂ) (m₂ : Gm) :
    capListVecGen (K := K) M sort pc c₀ (fun u => (lH η *ᵥ v) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2) =
      (shoreFamily M).frameProd sort η (capListVecGen (K := K) M sort pc c₀ (fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2)) := by
  have hv : (fun u : Gh × Gm => (lH η *ᵥ v) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2) =
      (lH η ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2 := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec]
  have hl := normCapN_leftGen (K := K) M sort pc c₀ η
  funext g
  rw [← listLeft_mulVec_frameProd]
  simp only [capListVecGen]
  rw [hv, Matrix.mulVec_mulVec, hl, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    sum_strNil, nilPt, ite_true, mul_one]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [if_pos rfl, mul_one, capListVecGen, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, nilPt]
  simp
  intro h; exact absurd rfl h

/-- `ev_{m₂} B (l ⊗ v) = r(a(v ⊗ m₂)) l`: the evaluation is balanced. -/
theorem evCap_balance_insRightGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ) (m₂ : Gm)
    (v : Gh → ℂ) :
    evCapGen (K := K) Y c₀ m₂ * balanceWith sort Y.Λ.bim.r lH * insRight v =
      Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀ (fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2)) := by
  have hr := BimoduleWire.isRightActionOf Y.Λ.bim
  unfold balanceWith
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ p : Gs × Gs, evCapGen (K := K) Y c₀ m₂ * (coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
      (Y.Λ.bim.r (Pi.single p.1 1) ⊗ₖ lH (Pi.single p.2 1))) * insRight v =
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        Y.Λ.bim.r ((shoreFamily M).frameProd sort (Pi.single p.1 1) ((shoreFamily M).frameProd sort
          (Pi.single p.2 1) (capListVecGen (K := K) M sort pc c₀ (fun u => v u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2)))) := by
    intro p
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, kron_mul_insRight, ← Matrix.mul_assoc, evCap_insRightGen (K := K),
      capListVec_leftGen (K := K), hr.mul, hr.mul, hr.mul]
  simp only [hterm]
  rw [← bimR_sumGen (K := K), coUnit_frameProd_sum]

variable (M K sort pc) in
/-- **The cut cup** `κ = (Q_W ⊗ Q_V) a^*(𝟙)` of the corner strings. -/
def kapCutGen (c₀ : ℝ) : Gh × Gm → ℂ :=
  (QW ⊗ₖ QV) *ᵥ ((normCapNGen (K := K) M sort pc c₀)ᴴ *ᵥ fun _ => 1)

/-- **The cut cup evaluates to the place**: `a(κ) = p`. -/
theorem capListVec_kapCutGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = (c₀ : ℂ) • 1) :
    capListVecGen (K := K) M sort pc c₀ (kapCutGen (K := K) M sort pc c₀) = pc := by
  obtain ⟨-, -, -, hp, hQi, hPi, -, -, -⟩ := place_dataGen (K := K) (L := L) hpc
  have hco := normCapN_coisoGen (K := K) M sort pc c₀ hc hgram
  have hcut := normCapN_cutGen (K := K) M sort pc c₀ hQi hPi
  have hQ : QW = lH pc * Qh := rfl
  have hV : QV = Pm * rM pc := rfl
  have hk : normCapNGen (K := K) M sort pc c₀ * (QW ⊗ₖ QV) =
      adjLeft (Y := strType q []) (shoreFamily M) sort pc *
        adjRight (shoreFamily M) sort (K.strCarrier []) pc * normCapNGen (K := K) M sort pc c₀ := by
    rw [hQ, hV, show (lH pc * Qh) ⊗ₖ (Pm * rM pc) =
        (lH pc ⊗ₖ (1 : Matrix Gm Gm ℂ)) * (Qh ⊗ₖ Pm) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ rM pc) by
      simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, normCapN_leftGen (K := K), Matrix.mul_assoc _ (normCapNGen (K := K) _ _ _ _), hcut,
      Matrix.mul_assoc, normCapN_rightGen (K := K) (L := L), ← Matrix.mul_assoc]
  have hu : ∀ a b : strType q [], (a = b) = True := fun a b => eq_true (Subsingleton.elim a b)
  have hu' : ∀ a b : Unit, (a = b) = True := fun a b => eq_true (Subsingleton.elim a b)
  funext g
  simp only [capListVecGen, kapCutGen]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hk, Matrix.mul_assoc _ (normCapNGen (K := K) _ _ _ _), hco,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, adjRight_nil K]
  have e1 : (listRight (shoreFamily M) sort pc ⊗ₖ (1 : Matrix (strType q []) (strType q []) ℂ)) *ᵥ
      (fun _ : Gs × strType q [] => (1 : ℂ)) = fun z => pc z.1 := by
    funext z
    have := congrFun (listRight_mulVec_frameProd M sort pc ((shoreFamily M).frameUnit sort)) z.1
    rw [frameProd_unit_left'] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
      sum_strNil, mul_one, CodeFamily.frameUnit] at this ⊢
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by split_ifs with hh <;> first | exact absurd (Subsingleton.elim _ _) hh | simp
  rw [e1]
  have := congrFun (listLeft_mulVec_frameProd M sort pc pc) g
  rw [hp] at this
  simp only [Matrix.mulVec, dotProduct, adjLeft, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    sum_strNil, nilPt] at this ⊢
  rw [← this]
  exact Finset.sum_congr rfl fun x _ => by split_ifs with hh <;> first | exact absurd (Subsingleton.elim _ _) hh | simp

theorem capListVec_sum_basisGen (c₀ : ℝ) (A : Matrix Gh Gh ℂ) (κ : Gh × Gm → ℂ) :
    ∑ h : Gh, ∑ m₂ : Gm, κ (h, m₂) •
        capListVecGen (K := K) M sort pc c₀ (fun u => (A *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2) =
      capListVecGen (K := K) M sort pc c₀ ((A ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ κ) := by
  have hκ : κ = ∑ i : Gh × Gm, κ i • (Pi.single i (1 : ℂ) : Gh × Gm → ℂ) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hs : ∀ (h : Gh) (m₂ : Gm), (Pi.single (h, m₂) (1 : ℂ) : Gh × Gm → ℂ) =
      fun u => (Pi.single h (1 : ℂ) : Gh → ℂ) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2 := by
    intro h m₂; funext u
    obtain ⟨a, b⟩ := u
    by_cases h1 : a = h <;> by_cases h2 : b = m₂ <;> simp [Pi.single_apply, h1, h2]
  conv_rhs => rw [hκ, Matrix.mulVec_sum,
    Fintype.sum_prod_type (fun i : Gh × Gm => (A ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ (κ i • (Pi.single i (1 : ℂ) : Gh × Gm → ℂ)))]
  have hlin : ∀ {ι : Type} (S : Finset ι) (f : ι → Gh × Gm → ℂ),
      capListVecGen (K := K) M sort pc c₀ (∑ h ∈ S, f h) = ∑ h ∈ S, capListVecGen (K := K) M sort pc c₀ (f h) := by
    intro ι S f; funext g
    simp only [capListVecGen, Matrix.mulVec_sum, Finset.sum_apply]
  have hsm : ∀ (c : ℂ) (v : Gh × Gm → ℂ), capListVecGen (K := K) M sort pc c₀ (c • v) = c • capListVecGen (K := K) M sort pc c₀ v := by
    intro c v; funext g; simp only [capListVecGen, Matrix.mulVec_smul, Pi.smul_apply]
  rw [hlin]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hlin]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [Matrix.mulVec_smul, hsm, hs, kron_mulVec_prodVec, Matrix.one_mulVec]

theorem bimR_finsumGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) {ι : Type} (S : Finset ι)
    (η : ι → Gs → ℂ) : Y.Λ.bim.r (∑ i ∈ S, η i) = ∑ i ∈ S, Y.Λ.bim.r (η i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have h := Y.Λ.bim.r_smul 0 0
      erw [smul_zero, zero_smul] at h
      exact h
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Y.Λ.bim.r_add, ih]

/-- **(C1) The contraction of the leg `H` recovers `φ`** on `X ⊗ V^c`. -/
theorem ctr_phiGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ)
    (hc : 0 < c₀) (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = (c₀ : ℂ) • 1) :
    ∑ h : Gh, ∑ m₂ : Gm, kapCutGen (K := K) M sort pc c₀ (h, m₂) •
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ evCapGen (K := K) Y c₀ m₂) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.ψᴴ * Y.Λ.ψ)) *
        (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) * insLast (Xx := Xo) (A := Gm) (Pi.single h 1)) =
      Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  have hψs : Y.Λ.ψᴴ * Y.Λ.ψ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) := Y.Λ.ψ_source
  have hterm : ∀ (h : Gh) (m₂ : Gm),
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ evCapGen (K := K) Y c₀ m₂) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.ψᴴ * Y.Λ.ψ)) *
        (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) * insLast (Xx := Xo) (A := Gm) (Pi.single h 1) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀
        (fun u => ((Qh * QW) *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2))) *
        Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) := by
    intro h m₂
    have hin : evCapGen (K := K) Y c₀ m₂ * (Y.Λ.ψᴴ * Y.Λ.ψ) * insRight (QW *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) =
        Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀
          (fun u => ((Qh * QW) *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2)) := by
      rw [hψs, Matrix.mul_assoc, Matrix.mul_assoc, kron_insRight, ← Matrix.mul_assoc, evCap_balance_insRightGen (K := K),
        Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, kron_insLast, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (insLast _), phi_insLast,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hin]
  simp only [hterm]
  have hsum : ∑ h : Gh, ∑ m₂ : Gm, kapCutGen (K := K) M sort pc c₀ (h, m₂) •
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (capListVecGen (K := K) M sort pc c₀
        (fun u => ((Qh * QW) *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2))) *
        Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV)) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r (∑ h : Gh, ∑ m₂ : Gm, kapCutGen (K := K) M sort pc c₀ (h, m₂) • capListVecGen (K := K) M sort pc c₀
        (fun u => ((Qh * QW) *ᵥ (Pi.single h (1 : ℂ) : Gh → ℂ)) u.1 * (Pi.single m₂ (1 : ℂ) : Gm → ℂ) u.2))) *
        Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) := by
    rw [bimR_finsumGen (K := K), ← kronecker_sum_right', Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [bimR_finsumGen (K := K), ← kronecker_sum_right', Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [Y.Λ.bim.r_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.smul_mul]
  rw [hsum, capListVec_sum_basisGen (K := K)]
  have hk : ((Qh * QW) ⊗ₖ (1 : Matrix Gm Gm ℂ)) *ᵥ kapCutGen (K := K) M sort pc c₀ = kapCutGen (K := K) M sort pc c₀ := by
    have hQQ : Qh * QW = QW := by
      unfold returning returnProj
      rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, (hr _ _).1]
    have hWW : QW * QW = QW := by
      unfold returning returnProj
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adjRight _ _ _ pc), ← adjLeft_adjRight_comm, Matrix.mul_assoc,
        (hr _ _).1, ← Matrix.mul_assoc, (hl _).1]
    unfold kapCutGen
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, hQQ, hWW, Matrix.one_mul]
  have hφr : Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ rM pc) = ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.bim.r pc) * Y.Λ.φ :=
    Y.Λ.φ_right pc
  rw [hk, capListVec_kapCutGen (K := K) (L := L) hpc c₀ hc hgram, ← hφr, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  congr 2
  unfold returning returnProj
  rw [← Matrix.mul_assoc, ← adjLeft_adjRight_comm, Matrix.mul_assoc, (hr _ _).1]

end Cap


section Corner

/-- **The corner map `w : X → X^♮`**: `w = ∑ κ(h, m₂) ev_{m₂} ψ^* (Q_W ⊗ 1) c_W (1 ⊗ e_h)`, the passage `c_W`
of `X` through `(Vᵛ)^c` read through `ψ^*` and contracted with the cut cup `κ` by the evaluation of the leg. -/
def cornerWGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ)
    (cW : Matrix (Gh × Xo) (Xo × Gh) ℂ) : Matrix Y.Λ.L Xo ℂ :=
  ∑ h : Gh, ∑ m₂ : Gm, kapCutGen (K := K) M sort pc c₀ (h, m₂) •
    (evCapGen (K := K) Y c₀ m₂ * Y.Λ.ψᴴ * (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cW * insRight (Pi.single h 1))

/-- `ψ^*` carries the left action on `H` to that on the lift. -/
theorem psi_adj_leftGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (η : Gs → ℂ) :
    Y.Λ.ψᴴ * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y.Λ.ψᴴ := by
  obtain ⟨-, hQi, -, -, -⟩ := isPlace_legsGen (K := K) (L := L) hpc
  have hψl : ∀ η, Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Y.Λ.ψ :=
    fun η => Y.Λ.ψ_left η
  have hψr : Y.Λ.ψ * Y.Λ.ψᴴ = Qh ⊗ₖ (1 : Matrix Xo Xo ℂ) := Y.Λ.ψ_range
  have hψs : Y.Λ.ψᴴ * Y.Λ.ψ = balanceWith sort Y.Λ.bim.r lH * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Qh) :=
    Y.Λ.ψ_source
  have hpi : Y.Λ.ψᴴ * Y.Λ.ψ * Y.Λ.ψᴴ = Y.Λ.ψᴴ := by
    have k := fixed_of_partialIsometry Y.Λ.ψᴴ (by
      rw [Matrix.conjTranspose_conjTranspose, hψr, ← Matrix.mul_kronecker_mul, hQi, Matrix.one_mul])
    rwa [Matrix.conjTranspose_conjTranspose] at k
  have hcQ : (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
      (Qh ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, adjLeft_adjRight_comm _ sort _ η pc]
  have hcB : (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (Y.Λ.ψᴴ * Y.Λ.ψ) =
      (Y.Λ.ψᴴ * Y.Λ.ψ) * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
    rw [hψs, ← Matrix.mul_assoc, balanceWith_commute_left (fun η' => Y.Λ.bim.comm η η')]
    simp only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  calc Y.Λ.ψᴴ * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ))
      = Y.Λ.ψᴴ * Y.Λ.ψ * Y.Λ.ψᴴ * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by rw [hpi]
    _ = Y.Λ.ψᴴ * (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (Y.Λ.ψ * Y.Λ.ψᴴ) := by
        rw [Matrix.mul_assoc Y.Λ.ψᴴ Y.Λ.ψ Y.Λ.ψᴴ, hψr, Matrix.mul_assoc, ← hcQ, ← Matrix.mul_assoc]
    _ = Y.Λ.ψᴴ * Y.Λ.ψ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y.Λ.ψᴴ := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc Y.Λ.ψᴴ (lH η ⊗ₖ (1 : Matrix Xo Xo ℂ)) Y.Λ.ψ, ← hψl,
          ← Matrix.mul_assoc]
    _ = (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y.Λ.ψᴴ := by
        rw [← hcB, Matrix.mul_assoc, hpi]

/-- The evaluation of the leg commutes with the left action on the lift. -/
theorem evCap_leftGen (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX) (c₀ : ℝ) (m₂ : Gm) (η : Gs → ℂ) :
    evCapGen (K := K) Y c₀ m₂ * (Y.Λ.bim.l η ⊗ₖ (1 : Matrix Gh Gh ℂ)) = Y.Λ.bim.l η * evCapGen (K := K) Y c₀ m₂ := by
  ext l' ⟨l, h⟩
  have hc := congrFun (congrFun (Y.Λ.bim.comm η (capListVecGen (K := K) M sort pc c₀ (Pi.single (h, m₂) 1))) l') l
  simp only [Matrix.mul_apply] at hc
  simp only [evCapGen, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact hc.symm

/-- **(C2) One term of the contraction**, read through the passage of `X` through the cut corners: the term
`(h, m₂)` of the contraction of `(1 ⊗ ψ^*ψ)(φ ⊗ 1)(1 ⊗ Q_V ⊗ Q_W)` is
`B_{ML} (Q_V ⊗ 1)(1 ⊗ ev_{m₂} ψ^* (Q_W ⊗ 1) c_W (1 ⊗ e_h)) c_V`. -/
theorem corner_termGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCutGen (K := K) M sort pc) =
      (cornerCutGen (K := K) M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)) (c₀ : ℝ) (h : Gh) (m₂ : Gm) :
    ((1 : Matrix Gm Gm ℂ) ⊗ₖ evCapGen (K := K) Y c₀ m₂) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.ψᴴ * Y.Λ.ψ)) *
        (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) * insLast (Xx := Xo) (A := Gm) (Pi.single h 1) =
      balanceWith sort rM Y.Λ.bim.l * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ (evCapGen (K := K) Y c₀ m₂ * Y.Λ.ψᴴ * (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cp [false] *
          insRight (B := Xo) (Pi.single h (1 : ℂ)))) * cp [true] := by
  have hc := host_cornerGen (K := K) (L := L) hpc Y cp hj hpad
  have hc' : ∀ {Rr : Type} [Fintype Rr] (Xm : Matrix (Xo × (Gm × Gh)) Rr ℂ),
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id *
        ((Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm
          (Equiv.prodAssoc Xo Gm Gh).symm * (((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) * Xm)) =
      ((εEᴴ * cornerCutGen (K := K) M sort pc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (successiveCarrierPassage (cp [true]) (cp [false]) * Xm) := by
    intro Rr _ Xm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  have hB : εEᴴ * εE = balanceWith sort rM lH :=
    strConcat_adjoint_mul (K := K) (sort := sort) [true] [false]
  have hKc : εEᴴ * cornerCutGen (K := K) M sort pc = ∑ p : Gs × Gs,
      coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        ((rM (Pi.single p.1 1) * QV) ⊗ₖ (lH (Pi.single p.2 1) * QW)) := by
    unfold cornerCutGen
    rw [← Matrix.mul_assoc, hB, balanceWith, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul]
  have step1 : ((1 : Matrix Gm Gm ℂ) ⊗ₖ evCapGen (K := K) Y c₀ m₂) * ((1 : Matrix Gm Gm ℂ) ⊗ₖ (Y.Λ.ψᴴ * Y.Λ.ψ)) *
        (Y.Λ.φ ⊗ₖ (1 : Matrix Gh Gh ℂ)).submatrix (Equiv.prodAssoc Gm Y.Λ.L Gh).symm (Equiv.prodAssoc Xo Gm Gh).symm *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (QV ⊗ₖ QW)) * insLast (Xx := Xo) (A := Gm) (Pi.single h 1) =
      ((1 : Matrix Gm Gm ℂ) ⊗ₖ evCapGen (K := K) Y c₀ m₂) *
        ((((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id)ᴴ *
          ((εEᴴ * cornerCutGen (K := K) M sort pc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ (cp [false] * insRight (B := Xo) (Pi.single h (1 : ℂ)))) * cp [true]).submatrix
            (Equiv.prodAssoc Gm Gh Xo) id) := by
    rw [← succ_insLast, ← adj_assoc_kron_self]
    simp only [Matrix.mul_assoc]
    rw [hc']
  have step2 : ((((1 : Matrix Gm Gm ℂ) ⊗ₖ Y.Λ.ψ).submatrix (Equiv.prodAssoc Gm Gh Xo) id)ᴴ *
          ((εEᴴ * cornerCutGen (K := K) M sort pc) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ (cp [false] * insRight (B := Xo) (Pi.single h (1 : ℂ)))) * cp [true]).submatrix
            (Equiv.prodAssoc Gm Gh Xo) id) =
      ∑ p : Gs × Gs, coUnit ((shoreFamily M).frameMul sort) ((shoreFamily M).frameUnit sort) p •
        (((rM (Pi.single p.1 1) * QV) ⊗ₖ ((Y.Λ.bim.l (Pi.single p.2 1) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Y.Λ.ψᴴ *
          (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)))) *
          (((1 : Matrix Gm Gm ℂ) ⊗ₖ (cp [false] * insRight (B := Xo) (Pi.single h (1 : ℂ)))) * cp [true])) := by
    rw [hKc, ← kronecker_sum_left', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, adj_assoc_kron_mul,
      show (lH (Pi.single p.2 1) * QW) ⊗ₖ (1 : Matrix Xo Xo ℂ) =
        (lH (Pi.single p.2 1) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc Y.Λ.ψᴴ, psi_adj_leftGen (K := K) (L := L) hpc Y]
  rw [step1, step2, Matrix.mul_sum]
  unfold balanceWith
  rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  congr 1
  simp only [← Matrix.mul_assoc]
  congr 1
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [evCap_leftGen (K := K)]

/-- **(Φc) At its own place `φ` is the passage through `V^c` followed by `w`** (Lemma 15.43, (L3)): on `X ⊗ V^c`,
`φ (1 ⊗ Q_V) = B_{ML} (Q_V ⊗ 1)(1 ⊗ w) c_V`, for an object whose passages `c_T` pass the junction of the two cut
corners and whose passage through the host is that through `(V Vᵛ)^c`. -/
theorem phi_cornerGen (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc) (Y : PlaceLiftGen (K := K) (M := M) (sort := sort) (pc := pc) Xo cX)
    (cp : ∀ T : List Bool, Matrix ((Gs × strType q T) × Xo) (Xo × (Gs × strType q T)) ℂ)
    (hj : cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ cornerCutGen (K := K) M sort pc) =
      (cornerCutGen (K := K) M sort pc ⊗ₖ (1 : Matrix Xo Xo ℂ)) * successiveCarrierPassage (cp [true]) (cp [false]))
    (hpad : cX [] = cp (padded []) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ E)) (c₀ : ℝ) (hc : 0 < c₀)
    (hgram : legCap K sort pc * (legCap K sort pc)ᴴ = (c₀ : ℂ) • 1) :
    Y.Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QV) =
      balanceWith sort rM Y.Λ.bim.l * (QV ⊗ₖ (1 : Matrix Y.Λ.L Y.Λ.L ℂ)) *
        ((1 : Matrix Gm Gm ℂ) ⊗ₖ cornerWGen (K := K) Y c₀ (cp [false])) * cp [true] := by
  rw [← ctr_phiGen (K := K) (L := L) hpc Y c₀ hc hgram]
  simp only [corner_termGen (K := K) (L := L) hpc Y cp hj hpad c₀]
  unfold cornerWGen
  simp only [← kronecker_sum_right', Matrix.kronecker_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

end Corner

end SymPlGH.Paper.Section15Steps
