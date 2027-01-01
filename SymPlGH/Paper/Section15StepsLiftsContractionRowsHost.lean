module

public import SymPlGH.Paper.Section15StepsLiftsContractionRowsCore
public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostRows

/-!
# Section 15.11, Lemma 15.42 (8a) at one number: the middle contraction commutes with the passages

The contraction `χ : 𝒥 ⊗ Vᵛ ⊗ V ⊗ 𝒥 → 𝒥` of (15.contraction) commutes with the passages. For the strings `S = V`,
`S' = Vᵛ` the contraction `ε_{V,Vᵛ}` is the product of the host (Lemma 15.35, 7d), which commutes with the passages;
so `Θ_{V,Vᵛ} ((1 ⊗ χ) ⊗ 1)` does. Bending the two outer legs of `Θ_{V,Vᵛ}` with the cups `∑_s ū_s ⊗ u_s` of
`Vᵛ ⊗ V` gives a map `ι` of `𝒥` with `ι^* ι = λ² B_{AA}` that commutes with the passages, and `ι χ` is the bent
`Θ_{V,Vᵛ} ((1 ⊗ χ) ⊗ 1)`; cancelling `ι` gives the statement.

* `bendMat`, `bendMat_commutes`, `bendMat_apply`, `bendMat_mul`: bending the two outer legs of a map;
* `legStrip`, `stripPass_leg`: the string of one letter, `u_b = (U_b ⊗ 1) c_b (1 ⊗ U_b^*)`;
* `legCup`, `legCup_transparent`: the cup of `Vᵛ ⊗ V` on the strings is transparent;
* `stripCap_host_commutes`: the contraction `ε_{V,Vᵛ}` commutes with the passages;
* `hostBend`, `hostBend_iso`: the bent gluing map of the host, `ι^* ι = λ² B_{AA}`;
* `middleCut_commutes`: **`χ` commutes with the passages**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Bend

variable {D H Mm K Z : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] [Fintype Mm] [DecidableEq Mm]
  [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]

/-- **Bending the two outer legs of a map** `F : Mm ⊗ K ⊗ H → Z` with a vector `ω` of `H ⊗ Mm`:
`k ↦ ∑ ω(h, m') ω(h', m) e_h ⊗ F(e_{m'} ⊗ e_k ⊗ e_{h'}) ⊗ e_m`. -/
def bendMat (ω : H × Mm → ℂ) (F : Matrix Z ((Mm × K) × H) ℂ) : Matrix ((H × Z) × Mm) K ℂ :=
  (((1 : Matrix H H ℂ) ⊗ₖ F) ⊗ₖ (1 : Matrix Mm Mm ℂ)) *
    (Carrier.assocMat H ((Mm × K) × H) Mm * (((1 : Matrix H H ℂ) ⊗ₖ Carrier.assocMat (Mm × K) H Mm) *
      ((Carrier.assocMat H (Mm × K) (H × Mm))ᴴ * (((Carrier.assocMat H Mm K)ᴴ ⊗ₖ (1 : Matrix (H × Mm) (H × Mm) ℂ)) *
        (vecInsR (X := (H × Mm) × K) ω * vecInsL (X := K) ω)))))

/-- **The bent map commutes with the passages** when `F` does and `ω` is transparent. -/
theorem bendMat_commutes {cH : Matrix (H × D) (D × H) ℂ} {cM : Matrix (Mm × D) (D × Mm) ℂ}
    {cK : Matrix (K × D) (D × K) ℂ} {cZ : Matrix (Z × D) (D × Z) ℂ} {ω : H × Mm → ℂ}
    (hω : Transparent (successiveCarrierPassage cH cM) ω) {F : Matrix Z ((Mm × K) × H) ℂ}
    (hF : CommutesPass (successiveCarrierPassage (successiveCarrierPassage cM cK) cH) cZ F) :
    CommutesPass cK (successiveCarrierPassage (successiveCarrierPassage cH cZ) cM) (bendMat ω F) := by
  have h1 : CommutesPass cK (successiveCarrierPassage (successiveCarrierPassage cH cM) cK) (vecInsL (X := K) ω) :=
    commutesPass_vecInsL hω
  have h2 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage cH cM) cK)
      (successiveCarrierPassage (successiveCarrierPassage (successiveCarrierPassage cH cM) cK)
        (successiveCarrierPassage cH cM)) (vecInsR (X := (H × Mm) × K) ω) := commutesPass_vecInsR hω
  have h3 := ((commutesPass_assoc cH cM cK).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2).passKron
    (CommutesPass.passOne (cX := successiveCarrierPassage cH cM))
  have h4 := (commutesPass_assoc cH (successiveCarrierPassage cM cK)
    (successiveCarrierPassage cH cM)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have h5 := (CommutesPass.passOne (cX := cH)).passKron (commutesPass_assoc (successiveCarrierPassage cM cK) cH cM)
  have h6 := commutesPass_assoc cH (successiveCarrierPassage (successiveCarrierPassage cM cK) cH) cM
  have h7 := ((CommutesPass.passOne (cX := cH)).passKron hF).passKron (CommutesPass.passOne (cX := cM))
  have h := ((((((h1.passComp h2).passComp h3).passComp h4).passComp h5).passComp h6).passComp h7)
  unfold bendMat
  simpa only [Matrix.mul_assoc] using h

/-- The regrouping inside the bent map. -/
def bendRegroup : (H × ((Mm × K) × H)) × Mm → ((H × Mm) × K) × (H × Mm) :=
  fun x => (((x.1.1, x.1.2.1.1), x.1.2.1.2), (x.1.2.2, x.2))

theorem bendMat_eq (ω : H × Mm → ℂ) (F : Matrix Z ((Mm × K) × H) ℂ) :
    bendMat ω F = (((1 : Matrix H H ℂ) ⊗ₖ F) ⊗ₖ (1 : Matrix Mm Mm ℂ)) *
      (funMat (bendRegroup (H := H) (Mm := Mm) (K := K)) * (vecInsR (X := (H × Mm) × K) ω * vecInsL (X := K) ω)) := by
  have hc : Carrier.assocMat H ((Mm × K) × H) Mm * (((1 : Matrix H H ℂ) ⊗ₖ Carrier.assocMat (Mm × K) H Mm) *
      ((Carrier.assocMat H (Mm × K) (H × Mm))ᴴ * ((Carrier.assocMat H Mm K)ᴴ ⊗ₖ
        (1 : Matrix (H × Mm) (H × Mm) ℂ)))) = funMat (bendRegroup (H := H) (Mm := Mm) (K := K)) := by
    rw [assocMat_eq_funMat, assocMat_eq_funMat, assocMat_conj_eq_funMat, assocMat_conj_eq_funMat]
    simp only [one_eq_funMat, funMat_kron, funMat_mul]
    rfl
  unfold bendMat
  rw [← hc]
  simp only [Matrix.mul_assoc]

theorem bendMat_apply (ω : H × Mm → ℂ) (F : Matrix Z ((Mm × K) × H) ℂ) (h : H) (z : Z) (m : Mm) (k : K) :
    bendMat ω F ((h, z), m) k = ∑ m', ∑ h', ω (h, m') * ω (h', m) * F z ((m', k), h') := by
  have hv : ∀ (a : (H × Mm) × K) (b : H × Mm),
      (vecInsR (X := (H × Mm) × K) ω * vecInsL (X := K) ω) (a, b) k = ω b * ω a.1 * (if a.2 = k then 1 else 0) := by
    intro a b
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp only [vecInsR, vecInsL, Matrix.of_apply, if_true, one_mul]
      ring
    · intro y _ hy
      simp [vecInsR, Ne.symm hy]
    · simp
  rw [bendMat_eq, Matrix.mul_apply]
  simp only [funMat_mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, bendRegroup, hv,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq']
  refine Finset.sum_congr rfl fun m' _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun h' _ => ?_
  ring

theorem bendMat_mul {K' : Type} [Fintype K'] [DecidableEq K'] (ω : H × Mm → ℂ) (F : Matrix Z ((Mm × K) × H) ℂ)
    (g : Matrix K K' ℂ) :
    bendMat ω (F * (((1 : Matrix Mm Mm ℂ) ⊗ₖ g) ⊗ₖ (1 : Matrix H H ℂ))) = bendMat ω F * g := by
  ext ⟨⟨h, z⟩, m⟩ k
  have hFG : ∀ (m' : Mm) (h' : H), (F * (((1 : Matrix Mm Mm ℂ) ⊗ₖ g) ⊗ₖ (1 : Matrix H H ℂ))) z ((m', k), h') =
      ∑ k'', F z ((m', k''), h') * g k'' k := by
    intro m' h'
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [bendMat_apply, Matrix.mul_apply]
  simp only [hFG, bendMat_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ m', ∑ h', ∑ k'', ω (h, m') * ω (h', m) * (F z ((m', k''), h') * g k'' k)
      = ∑ m', ∑ k'', ∑ h', ω (h, m') * ω (h', m) * (F z ((m', k''), h') * g k'' k) :=
        Finset.sum_congr rfl fun m' _ => Finset.sum_comm
    _ = ∑ k'', ∑ m', ∑ h', ω (h, m') * ω (h', m) * (F z ((m', k''), h') * g k'' k) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k'' _ => Finset.sum_congr rfl fun m' _ =>
        Finset.sum_congr rfl fun h' _ => by ring

end Bend

section Range

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem mul_oneKron_of_blocks {c : Matrix (X × D) (D × X) ℂ} {R : Matrix X X ℂ}
    (h : ∀ a b, passageBlock c a b * R = passageBlock c a b) : c * ((1 : Matrix D D ℂ) ⊗ₖ R) = c := by
  ext ⟨x, a⟩ ⟨b, y⟩
  have e := congrFun (congrFun (h a b) x) y
  simp only [passageBlock, Matrix.mul_apply, Matrix.of_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact e

theorem kronOne_mul_of_blocks {c : Matrix (X × D) (D × X) ℂ} {R : Matrix X X ℂ}
    (h : ∀ a b, R * passageBlock c a b = passageBlock c a b) : (R ⊗ₖ (1 : Matrix D D ℂ)) * c = c := by
  ext ⟨x, a⟩ ⟨b, y⟩
  have e := congrFun (congrFun (h a b) x) y
  simp only [passageBlock, Matrix.mul_apply, Matrix.of_apply] at e
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact e

/-- **A successive passage of passages on ranges is supported on the product of the ranges.** -/
theorem succ_mul_oneKron_of_onRange {Q₁ : Matrix X X ℂ} {Q₂ : Matrix Y Y ℂ} {c₁ : Matrix (X × D) (D × X) ℂ}
    {c₂ : Matrix (Y × D) (D × Y) ℂ} (h₁ : PassageOnRange Q₁ c₁) (h₂ : PassageOnRange Q₂ c₂) :
    successiveCarrierPassage c₁ c₂ * ((1 : Matrix D D ℂ) ⊗ₖ (Q₁ ⊗ₖ Q₂)) = successiveCarrierPassage c₁ c₂ := by
  refine mul_oneKron_of_blocks fun a b => ?_
  rw [passageBlock_successiveCarrierPassage, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, (h₁.2.2.1 h b).1, (h₂.2.2.1 a h).1]

end Range

section Strip

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

local notation "p1" => placeOne (shoreFamily M) (listR 1) 0 S.charts.right.referenceClass
local notation "JJ" => Fin q × Fin q

/-! ### The strings of one letter -/

theorem listLeft_one_apply (z z' : ListTup M 1) :
    listLeft (shoreFamily M) (listR 1) p1 z z' = if z = z' then p1 z else 0 := by
  rw [listLeft_pR M 1 0, Matrix.diagonal_apply, p1_apply]
  by_cases h : z = z'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    by_cases h2 : z = refTup M
    · rw [if_pos h2]
      subst h2
      split_ifs with h3
      · rfl
      · exact absurd rfl h3
    · rw [if_neg h2]
      split_ifs with h3
      · exact absurd ((refTup_iff M z).1 h3) h2
      · rfl
  · rw [if_neg h, if_neg h]

theorem p1_mul_self (z : ListTup M 1) : p1 z * p1 z = p1 z := by
  rw [p1_apply]; split_ifs <;> simp

theorem listLeft_kron_ins {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (Xm : Matrix Y' Y ℂ) :
    (listLeft (shoreFamily M) (listR 1) p1 ⊗ₖ Xm) * listPlaceIns M 0 0 Y = listPlaceIns M 0 0 Y' * Xm := by
  ext ⟨z, y'⟩ y
  have l : ((listLeft (shoreFamily M) (listR 1) p1 ⊗ₖ Xm) * listPlaceIns M 0 0 Y) (z, y') y = p1 z * Xm y' y := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z]
    · simp only [kroneckerMap_apply, listLeft_one_apply, listPlaceIns, Matrix.of_apply, if_true, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      linear_combination (Xm y' y) * p1_mul_self M z
    · intro z' _ hz
      simp [listLeft_one_apply, Ne.symm hz]
    · simp
  have r : (listPlaceIns M 0 0 Y' * Xm) (z, y') y = p1 z * Xm y' y := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y']
    · simp [listPlaceIns]
    · intro y'' _ hy; simp [listPlaceIns, Ne.symm hy]
    · simp
  rw [l, r]

/-- **The chart of the string of one letter**: `U_b`, the masked source on `V` and its conjugate on `Vᵛ`. -/
abbrev legStrip (b : Bool) : Matrix (strType q [b]) pair.rightSupport ℂ :=
  strRightUnit (Fin q) * legU (charts := S.charts) b

theorem legStrip_apply (b : Bool) (y : strType q [b]) (s : pair.rightSupport) :
    legStrip (S := S) b y s = legU (charts := S.charts) b y.1 s := by
  change ∑ x, strRightUnit (Fin q) y x * legU (charts := S.charts) b x s = _
  rw [Finset.sum_eq_single y.1]
  · rw [show strRightUnit (Fin q) y y.1 = (1 : ℂ) from if_pos rfl, one_mul]
  · intro x _ hx
    rw [show strRightUnit (Fin q) y x = (0 : ℂ) from if_neg (Ne.symm hx), zero_mul]
  · simp

include M in
theorem legStrip_iso (b : Bool) : (legStrip (S := S) b)ᴴ * legStrip (S := S) b = 1 := by
  show (strRightUnit (Fin q) * legU (charts := S.charts) b)ᴴ * (strRightUnit (Fin q) * legU (charts := S.charts) b) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (strRightUnit (Fin q))ᴴ, strRightUnit_iso,
    Matrix.one_mul, legU_iso M b]

theorem refBlock_leg (b : Bool) : refBlock M [b] = legStrip (S := S) b * (legStrip (S := S) b)ᴴ := by
  have hR := returning_one M [b]
  have hJ := listPlaceIns_iso M (strType q [b])
  obtain ⟨Xz, hXz⟩ : ∃ Xz : Matrix (strType q [b]) (strType q [b]) ℂ,
      Xz = strRightUnit (Fin q) * legZ (charts := S.charts) b * (strRightUnit (Fin q))ᴴ := ⟨_, rfl⟩
  have hL : returning (shoreKindCharts M) (listR 1) p1 [b] = listLeft (shoreFamily M) (listR 1) p1 ⊗ₖ Xz := by
    rw [hXz]; exact returning_leg M 1 0 b
  have hK := listLeft_kron_ins M Xz
  have e : (listPlaceIns M 0 0 (strType q [b]))ᴴ * returning (shoreKindCharts M) (listR 1) p1 [b] *
      listPlaceIns M 0 0 (strType q [b]) = refBlock M [b] := by
    rw [hR, Matrix.mul_assoc, Matrix.mul_assoc, hJ, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  have e2 : (listPlaceIns M 0 0 (strType q [b]))ᴴ * returning (shoreKindCharts M) (listR 1) p1 [b] *
      listPlaceIns M 0 0 (strType q [b]) = Xz := by
    rw [hL, Matrix.mul_assoc, hK, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  rw [← e, e2, hXz]
  show strRightUnit (Fin q) * legZ (charts := S.charts) b * (strRightUnit (Fin q))ᴴ =
    (strRightUnit (Fin q) * legU (charts := S.charts) b) * (strRightUnit (Fin q) * legU (charts := S.charts) b)ᴴ
  rw [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc (strRightUnit (Fin q)), ← Matrix.mul_assoc (legU _),
    legU_coiso (charts := S.charts) b]

theorem refBlock_legStrip (b : Bool) : refBlock M [b] * legStrip (S := S) b = legStrip (S := S) b := by
  rw [refBlock_leg, Matrix.mul_assoc, legStrip_iso M, Matrix.mul_one]

theorem legStrip_data (b : Bool) : ThetaData 1 (legStrip (S := S) b) (refBlock M [b]) 1 1 :=
  ⟨one_ne_zero, star_one ℂ, by rw [one_smul, refBlock_leg], by rw [one_smul, legStrip_iso M], refBlock_herm M [b],
    refBlock_idem M [b], conjTranspose_one, Matrix.mul_one _, conjTranspose_one, Matrix.mul_one _⟩

theorem stripTheta_legTheta (b : Bool) :
    stripTheta M [b] * legTheta M 1 0 b = legStrip (S := S) b * (listPlaceIns M 0 0 pair.rightSupport)ᴴ := by
  have h := listLeft_kron_ins M ((legStrip (S := S) b)ᴴ)
  have e : (listPlaceIns M 0 0 (strType q [b]))ᴴ * legTheta M 1 0 b =
      legStrip (S := S) b * (listPlaceIns M 0 0 pair.rightSupport)ᴴ := by
    have h' := congrArg conjTranspose h
    rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_conjTranspose, listLeft_pR_herm M 1 0,
      conjTranspose_mul, conjTranspose_conjTranspose] at h'
    rw [legTheta]
    exact h'
  rw [stripTheta, Matrix.mul_assoc, e, ← Matrix.mul_assoc, refBlock_legStrip]

theorem thetaPass_ins_listPass {X : Type} [Fintype X] [DecidableEq X]
    (c : Matrix (X × pair.rightSupport) (pair.rightSupport × X) ℂ) :
    thetaPass 1 (listPlaceIns M 0 0 X)ᴴ (listPass (shoreFamily M) (listR 1) c) = c := by
  refine passage_ext_blocks fun a b => ?_
  rw [passageBlock_thetaPass, passageBlock_listPass, inv_one, one_smul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, kron_one_listPlaceIns, ← Matrix.mul_assoc, listPlaceIns_iso, Matrix.one_mul]

/-- **The passage through the string of one letter** is the passage of the corner wire carried by `U_b`. -/
theorem stripPass_leg (b : Bool) : stripPass M [b] = thetaPass 1 (legStrip (S := S) b) (legC M b) := by
  have e : stripPass M [b] = thetaPass 1 (stripTheta M [b])
      (thetaPass 1 (legTheta M 1 0 b) (listPass (shoreFamily M) (listR 1) (legC M b))) := rfl
  rw [e, thetaPass_thetaPass, stripTheta_legTheta, ← one_mul (1 : ℂ), ← thetaPass_thetaPass, one_mul,
    thetaPass_ins_listPass]

theorem legStrip_commutes (b : Bool) : CommutesPass (legC M b) (stripPass M [b]) (legStrip (S := S) b) := by
  rw [stripPass_leg]
  exact (legStrip_data M b).commutes CommutesPass.passOne

/-- **The cup `∑_s ū_s ⊗ u_s` of `Vᵛ ⊗ V`** on the strings. -/
def legCup : strType q [false] × strType q [true] → ℂ :=
  (legStrip (S := S) false ⊗ₖ legStrip (S := S) true) *ᵥ (fun p => SymPlGH.Paper.StepsDualYB.mateCup p ())

theorem legCup_transparent :
    Transparent (successiveCarrierPassage (stripPass M [false]) (stripPass M [true])) (legCup (S := S)) := by
  have hc := cup_transparent_mate_left (legC_blocks M true)
  exact hc.map ((legStrip_commutes M false).passKron (legStrip_commutes M true))

theorem legCup_apply (h : strType q [false]) (m : strType q [true]) :
    legCup (S := S) (h, m) = ∑ s, legStrip (S := S) false h s * legStrip (S := S) true m s := by
  rw [legCup, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp [SymPlGH.Paper.StepsDualYB.mateCup, kroneckerMap_apply]
  · intro s' _ hs; simp [SymPlGH.Paper.StepsDualYB.mateCup, Ne.symm hs]
  · simp

/-! ### The host: the contraction `ε_{V,Vᵛ}` is the product of the host -/

theorem hostChartStr_iso : (hostChartStr M)ᴴ * hostChartStr M = 1 := by
  have h := (host_algebra_core M 1 0).1
  ext w w'
  have e := congrFun (congrFun h w) w'
  rw [Matrix.mul_apply] at e ⊢
  rw [← e]
  exact Fintype.sum_equiv (hostStrEquiv (q := q)) _ _ fun z => rfl

theorem refBlock_hostChart : refBlock M [true, false] * hostChartStr M = hostChartStr M := by
  rw [refBlock_host, Matrix.mul_assoc, hostChartStr_iso, Matrix.mul_one]

/-- The product of matrices of `End(V)`, the cap of the two middle letters (host algebra, Lemma 15.35). -/
abbrev hostProdMat : Matrix (Fin q × Fin q) ((Fin q × Fin q) × (Fin q × Fin q)) ℂ :=
  ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
    (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ))) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
        (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))

omit M in
theorem hostProdMat_eq_sum :
    hostProdMat (q := q) = ∑ c : Fin q, funMat (fun x : Fin q × Fin q => ((x.1, c), (c, x.2))) := by
  ext ⟨a, d⟩ ⟨⟨a', b⟩, ⟨c, d'⟩⟩
  rw [show hostProdMat (q := q) (a, d) ((a', b), (c, d')) = if a = a' ∧ b = c ∧ d = d' then 1 else 0 from
    capMatrix_apply a d a' b c d', Matrix.sum_apply]
  simp only [funMat_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = c <;> by_cases h3 : d = d'
  · subst h1; subst h2; subst h3
    rw [if_pos ⟨rfl, rfl, rfl⟩, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  all_goals
    rw [if_neg (by tauto)]
    refine (Finset.sum_eq_zero fun c' _ => if_neg ?_).symm
    rintro ⟨⟨e1, e2⟩, e3, e4⟩
    first
    | exact h1 e1.symm
    | exact h2 (e2.trans e3.symm)
    | exact h3 e4.symm

/-- The cap at the junction of `V Vᵛ` and `V Vᵛ`, in the coordinates of the string `V Vᵛ`. -/
abbrev capAppHost : Matrix (strType q [true, false]) (strType q [true, false] × strType q [true, false]) ℂ :=
  capApp (q := q) [true] [false]

/-- The contraction of the gluing map of the host, in the coordinates of the string `V Vᵛ`. -/
abbrev thetaContractHost : Matrix (strType q [true, false]) ((strType q [true] × (Fin q × Fin q)) × strType q [false]) ℂ :=
  Corner.thetaContract (q := q) [] true false []

/-- The contraction `ε_{V,Vᵛ}` in the coordinates of the string `V Vᵛ`. -/
abbrev stripCapHost : Matrix (strType q [true, false]) (strType q [true, false] × strType q [true, false]) ℂ :=
  stripCap M [true] [false]

theorem capApp_apply (S₁ S₂ : List Bool) (a : strType q (S₁ ++ S₂))
    (p : strType q (S₁ ++ [false]) × strType q (true :: S₂)) :
    capApp (q := q) S₁ S₂ a p = ∑ c : Fin q, if p = capPick S₁ S₂ c a then 1 else 0 := by
  rw [capApp_eq_sum, Matrix.sum_apply]
  rfl

theorem capApp_host :
    capAppHost (q := q) * (hostChartStr M ⊗ₖ hostChartStr M) =
      (hostProdMat (q := q) * (hostZChart S.charts ⊗ₖ hostZChart S.charts)).submatrix (hostStrEquiv (q := q)) id := by
  ext a z
  change ∑ p, capApp (q := q) [true] [false] a p * (hostChartStr M ⊗ₖ hostChartStr M) p z =
    (hostProdMat (q := q) * (hostZChart S.charts ⊗ₖ hostZChart S.charts)) (hostStrEquiv a) z
  rw [hostProdMat_eq_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp only [capApp_apply, Finset.sum_mul, ite_mul, one_mul, zero_mul, funMat_mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

/-- **The contraction `ε_{V,Vᵛ}` on two copies of the chart of the host** is `a^{1/2} G_L m_Z`. -/
theorem stripCap_host :
    stripCapHost M * (hostChartStr M ⊗ₖ hostChartStr M) =
      chartUnitScale (Fin q) pair.rightSupport •
        (hostChartStr M * Evaluation.Odd.hostMul S.charts.right S.charts.rightForm M.hadamard) := by
  have hB := refBlock_hostChart M
  have hm := (host_algebra_core M 1 0).2.1
  have hs := M.shoreScale_ne
  have hm' : hostProdMat (q := q) * (hostZChart S.charts ⊗ₖ hostZChart S.charts) =
      chartUnitScale (Fin q) pair.rightSupport •
        (hostZChart S.charts * Evaluation.Odd.hostMul S.charts.right S.charts.rightForm M.hadamard) := by
    rw [hm, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have e : stripCapHost M * (hostChartStr M ⊗ₖ hostChartStr M) =
      refBlock M [true, false] * (capAppHost (q := q) *
          (hostChartStr M ⊗ₖ hostChartStr M)) := by
    show refBlock M [true, false] * (capAppHost (q := q) *
        (refBlock M [true, false] ⊗ₖ refBlock M [true, false])) * (hostChartStr M ⊗ₖ hostChartStr M) = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, hB]
  have e2 : (hostProdMat (q := q) * (hostZChart S.charts ⊗ₖ hostZChart S.charts)).submatrix (hostStrEquiv (q := q)) id =
      chartUnitScale (Fin q) pair.rightSupport •
        (hostChartStr M * Evaluation.Odd.hostMul S.charts.right S.charts.rightForm M.hadamard) := by
    rw [hm']
    ext a w
    rfl
  rw [e, capApp_host, e2, Matrix.mul_smul, ← Matrix.mul_assoc, hB]

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPass M 1) (transferRangeProj M 1 0)))
include hfin

/-- **The contraction `ε_{V,Vᵛ}` commutes with the passages**: it is the product of the host (7d). -/
theorem stripCap_host_commutes :
    CommutesPass (successiveCarrierPassage (stripPass M [true, false]) (stripPass M [true, false]))
      (stripPass M [true, false]) (stripCapHost M) := by
  have hG : CommutesPass (hostZPass M) (stripPass M [true, false]) (hostChartStr M) := stripPass_host M hfin
  have hm := hostPass_mul M
  have hfT : CommutesPass (successiveCarrierPassage (hostZPass M) (hostZPass M)) (stripPass M [true, false])
      (stripCapHost M * (hostChartStr M ⊗ₖ hostChartStr M)) := by
    rw [stripCap_host]
    exact (hm.passComp hG).passSmul _
  have hon := stripPass_onRange M hfin [true, false]
  refine commutesPass_of_mul_onto one_ne_zero (hG.passKron hG) hfT ?_ ?_
    (succ_mul_oneKron_of_onRange hon hon)
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← refBlock_host, one_smul]
  · show refBlock M [true, false] * (capAppHost (q := q) *
        (refBlock M [true, false] ⊗ₖ refBlock M [true, false])) * (refBlock M [true, false] ⊗ₖ refBlock M [true, false]) =
      refBlock M [true, false] * (capAppHost (q := q) *
        (refBlock M [true, false] ⊗ₖ refBlock M [true, false]))
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, refBlock_idem]

omit hfin in
theorem legCup_sumM (h : strType q [false]) (y : strType q [true]) :
    ∑ m', legCup (S := S) (h, m') * refBlock M [true] y m' = legCup (S := S) (h, y) := by
  simp only [legCup_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e := congrFun (congrFun (refBlock_legStrip M true) y) s
  rw [Matrix.mul_apply] at e
  rw [← e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  ring

omit hfin in
theorem legCup_sumH (m : strType q [true]) (y : strType q [false]) :
    ∑ h', legCup (S := S) (h', m) * refBlock M [false] y h' = legCup (S := S) (y, m) := by
  simp only [legCup_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e := congrFun (congrFun (refBlock_legStrip M false) y) s
  rw [Matrix.mul_apply] at e
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h' _ => ?_
  ring

omit hfin in
include M in
theorem legCup_normH (y : strType q [true]) :
    ∑ h, star (legCup (S := S) (h, y)) * legCup (S := S) (h, y) = lamR pair := by
  have hI := legStrip_iso M (S := S) false
  simp only [legCup_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have key : ∀ s t, ∑ h, star (legStrip (S := S) false h s) * star (legStrip (S := S) true y s) *
      (legStrip (S := S) false h t * legStrip (S := S) true y t) =
      star (legStrip (S := S) true y s) * legStrip (S := S) true y t * (if s = t then 1 else 0) := by
    intro s t
    have e := congrFun (congrFun hI s) t
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := strType q [false]), key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hd := cornerZ_diag M y.1
  rw [← hd]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [legStrip_apply, legU, Bool.cond_true]
  ring

omit hfin in
include M in
theorem legCup_normM (y : strType q [false]) :
    ∑ m, star (legCup (S := S) (y, m)) * legCup (S := S) (y, m) = lamR pair := by
  have hI := legStrip_iso M (S := S) true
  simp only [legCup_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  have key : ∀ s t, ∑ m, star (legStrip (S := S) false y s) * star (legStrip (S := S) true m s) *
      (legStrip (S := S) false y t * legStrip (S := S) true m t) =
      star (legStrip (S := S) false y s) * legStrip (S := S) false y t * (if s = t then 1 else 0) := by
    intro s t
    have e := congrFun (congrFun hI s) t
    rw [Matrix.mul_apply, Matrix.one_apply] at e
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.conjTranspose_apply]
    ring
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (γ := strType q [true]), key, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hd := cornerZ_diag M y.1
  rw [← hd]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [legStrip_apply, legU, Bool.cond_false, Matrix.map_apply, star_star]

omit hfin in
theorem legCup_sumM' (h : strType q [false]) (y1 : Fin q) :
    ∑ m', legCup (S := S) (h, m') * refBlock M [true] (y1, ()) m' = legCup (S := S) (h, (y1, ())) :=
  legCup_sumM M h (y1, ())

omit hfin in
theorem legCup_sumH' (m : strType q [true]) (y1 : Fin q) :
    ∑ h', legCup (S := S) (h', m) * refBlock M [false] (y1, ()) h' = legCup (S := S) ((y1, ()), m) :=
  legCup_sumH M m (y1, ())

omit hfin in
include M in
theorem legCup_normH' (y1 : Fin q) :
    ∑ h, star (legCup (S := S) (h, (y1, ()))) * legCup (S := S) (h, (y1, ())) = lamR pair :=
  legCup_normH M (y1, ())

omit hfin in
include M in
theorem legCup_normM' (y1 : Fin q) :
    ∑ m, star (legCup (S := S) ((y1, ()), m)) * legCup (S := S) ((y1, ()), m) = lamR pair :=
  legCup_normM M (y1, ())

/-- **The gluing map of the host**, `Θ_{V,Vᵛ}` on the strings. -/
abbrev hostGluing : Matrix (strType q [true, false]) ((strType q [true] × JJ) × strType q [false]) ℂ :=
  stripGluing M [] true false []

omit hfin in
theorem hostGluing_apply (z : strType q [true, false]) (m' : strType q [true]) (k : JJ) (h' : strType q [false]) :
    hostGluing M z ((m', k), h') =
      refBlock M [true] (z.1, ()) m' * blockAA M (z.1, z.2.1) k * refBlock M [false] (z.2.1, ()) h' := by
  have e : hostGluing M = thetaContractHost (q := q) *
      ((refBlock M [true] ⊗ₖ blockAA M) ⊗ₖ refBlock M [false]) := stripGluing_eq M [] true false []
  have hT : ∀ w, thetaContractHost (q := q) z w = if w = Corner.glueEmb (q := q) [] true false [] z then 1 else 0 :=
    fun w => Corner.thetaContract_eq_emb [] true false [] z w
  rw [e, Matrix.mul_apply]
  simp only [hT, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨z1, z2, u⟩ := z
  cases u
  rfl

/-- **The bent gluing map of the host**: `ι = (1 ⊗ Θ_{V,Vᵛ} ⊗ 1)(cup ⊗ · ⊗ cup)`, a map of `𝒥`. -/
abbrev hostBend : Matrix ((strType q [false] × strType q [true, false]) × strType q [true]) JJ ℂ :=
  bendMat (legCup (S := S)) (hostGluing M)

omit hfin in
theorem hostBend_apply (h : strType q [false]) (z : strType q [true, false]) (m : strType q [true]) (k : JJ) :
    hostBend M ((h, z), m) k = legCup (S := S) (h, (z.1, ())) * legCup (S := S) ((z.2.1, ()), m) *
      blockAA M (z.1, z.2.1) k := by
  rw [hostBend, bendMat_apply]
  simp only [hostGluing_apply]
  have e : ∀ m' h', legCup (S := S) (h, m') * legCup (S := S) (h', m) *
      (refBlock M [true] (z.1, ()) m' * blockAA M (z.1, z.2.1) k * refBlock M [false] (z.2.1, ()) h') =
      (legCup (S := S) (h, m') * refBlock M [true] (z.1, ()) m') *
        ((legCup (S := S) (h', m) * refBlock M [false] (z.2.1, ()) h') * blockAA M (z.1, z.2.1) k) := by
    intro m' h'; ring
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, legCup_sumH' M, legCup_sumM' M]
  ring

omit hfin in
/-- **`λ^{-1} ι` is an isometry on the transfer wire**: `ι^* ι = λ² B_{AA}`. -/
theorem hostBend_iso : (hostBend M)ᴴ * hostBend M = lamR pair ^ 2 • blockAA M := by
  ext k k'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.conjTranspose_apply, hostBend_apply, star_mul']
  have e : ∀ (h : strType q [false]) (z : strType q [true, false]) (m : strType q [true]),
      star (legCup (S := S) (h, (z.1, ()))) * star (legCup (S := S) ((z.2.1, ()), m)) *
        star (blockAA M (z.1, z.2.1) k) *
        (legCup (S := S) (h, (z.1, ())) * legCup (S := S) ((z.2.1, ()), m) * blockAA M (z.1, z.2.1) k') =
      (star (legCup (S := S) (h, (z.1, ()))) * legCup (S := S) (h, (z.1, ()))) *
        ((star (legCup (S := S) ((z.2.1, ()), m)) * legCup (S := S) ((z.2.1, ()), m)) *
          (star (blockAA M (z.1, z.2.1) k) * blockAA M (z.1, z.2.1) k')) := by
    intro h z m; ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, legCup_normH' M, legCup_normM' M]
  have hB : (blockAA M)ᴴ * blockAA M = blockAA M := by rw [blockAA_herm, blockAA_idem]
  have hb := congrFun (congrFun hB k) k'
  rw [Matrix.mul_apply] at hb
  rw [← hb, ← Fintype.sum_equiv (hostStrEquiv (q := q))
    (fun z => (blockAA M)ᴴ k (z.1, z.2.1) * blockAA M (z.1, z.2.1) k') _ (fun z => rfl)]
  simp only [Finset.mul_sum, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- **The bent gluing map commutes with the passages.** -/
theorem hostBend_commutes :
    CommutesPass (transferStripPass M) (successiveCarrierPassage (successiveCarrierPassage (stripPass M [false])
      (stripPass M [true, false])) (stripPass M [true])) (hostBend M) :=
  bendMat_commutes (legCup_transparent M) (stripGluing_commutes M hfin [] true false [])

/-- The passage through the middle factors `𝒥 Vᵛ V 𝒥` of the contraction. -/
abbrev midPass : Matrix ((((JJ × strType q [false]) × (strType q [true] × JJ))) × pair.rightSupport)
    (pair.rightSupport × ((JJ × strType q [false]) × (strType q [true] × JJ))) ℂ :=
  successiveCarrierPassage (successiveCarrierPassage (transferStripPass M) (stripPass M [false]))
    (successiveCarrierPassage (stripPass M [true]) (transferStripPass M))

/-- **The middle contraction `χ` commutes with the passages** (8a, the composition and the pairing). -/
theorem middleCut_commutes : CommutesPass (midPass M) (transferStripPass M) (middleCut M) := by
  have hon := transferStripPass_onRange M hfin
  -- the host
  have hR := (regroupSix_commutes (stripPass M [true]) (transferStripPass M) (stripPass M [false])
    (stripPass M [true]) (transferStripPass M) (stripPass M [false])).adjoint_of_unitary
      regroupSix_unitary.1 regroupSix_unitary.2
  have hΘ := (stripGluing_commutes M hfin [] true false []).passKron (stripGluing_commutes M hfin [] true false [])
  have hε := stripCap_host_commutes M hfin
  have hF0 := (hR.passComp hΘ).passComp hε
  have hcap := stripCap_gluing M [] true false []
  have hFeq : hostGluing M * (((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ middleCut M) ⊗ₖ
      (1 : Matrix (strType q [false]) (strType q [false]) ℂ)) =
      stripCapHost M * ((hostGluing M ⊗ₖ hostGluing M) * (regroupSix (A := strType q [true]) (B := JJ)
        (C := strType q [false]) (E := strType q [true]) (F := JJ) (G := strType q [false]))ᴴ) := by
    rw [← Matrix.mul_assoc]
    erw [hcap]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, regroupSix_unitary.2, Matrix.mul_one]
  have hF : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stripPass M [true]) (midPass M))
      (stripPass M [false])) (stripPass M [true, false]) (hostGluing M *
        (((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ middleCut M) ⊗ₖ
          (1 : Matrix (strType q [false]) (strType q [false]) ℂ))) := by
    rw [hFeq]
    exact hF0
  have hg := bendMat_commutes (legCup_transparent M) hF
  rw [bendMat_mul] at hg
  refine commutesPass_of_iso_mul (pow_ne_zero 2 lamR_ne_zero) (hostBend_commutes M hfin) hg (hostBend_iso M)
    (blockAA_middleCut M) ?_
  exact kronOne_mul_of_blocks fun a b => (hon.2.2.1 a b).2

end Corner

end Strip

end SymPlGH.Paper.Section15Steps
