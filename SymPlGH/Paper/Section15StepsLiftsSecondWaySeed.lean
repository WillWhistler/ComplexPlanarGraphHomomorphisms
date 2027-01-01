module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayCopy
public import SymPlGH.Paper.Section15StepsLiftsHostSandwich
public import SymPlGH.Paper.Section15StepsLiftsCups
public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws

/-!
# Section 15.11, Lemma 15.48 ((10d)): the transparent vector of the second way

The vector `𝔱 = u_Y⁺(u_E)` of `Z` (`zSeed`) and its realisation `ρ_Y⁺ 𝔱` in `T_Y⁺` (`secondSeed`):

* `zLegs_zSeed`, `secondSeed_mem`: `𝔱` is fixed by the legs, and `ρ_Y⁺ 𝔱` lies in the range of `Q_Z`.
* `padTriple_mid`: a padding is natural in the middle wire.
* `eq_of_rightAct_unit`: a map on `L ⊗ (𝒩 ⊗ ∅)` that carries the right action is fixed by its values on `x ⊗ 𝟙`.
* `uAdj_emptyUnit`: `u_{Y,P}^* (1 ⊗ u_Y) = (u_Y ⊗ 1) R_{P,∅}`, as `u_{Y,P}` carries the lifted unit of `Y` across.
* `secondPassRaw_transparent`: `𝔱` is transparent for the second way, the unit `u_E` of the host being transparent
  for the passage of the letter through the host (7d) (`cutLetter_host_transparent`).
* `hostUnit_ne_zero`: the unit of the host is not zero.
* `secondPass_transparent`: `ρ_Y⁺ 𝔱` is transparent for the second way realised in `T_Y⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Mt Ut Vt Lt Ht Xo : Type} [Fintype Mt] [DecidableEq Mt] [Fintype Ut] [DecidableEq Ut]
  [Fintype Vt] [DecidableEq Vt] [Fintype Lt] [DecidableEq Lt] [Fintype Ht] [DecidableEq Ht]
  [Fintype Xo] [DecidableEq Xo]

/-- **A padding is natural in the middle wire**: if `w₁ (1 ⊗ X) = (X ⊗ 1) w₀`, then
`K_{w₁} (1 ⊗ 1 ⊗ X ⊗ 1) = (1 ⊗ X ⊗ 1 ⊗ 1) K_{w₀}`. -/
theorem padTriple_mid (ψ : Matrix (Ht × Xo) (Lt × Ht) ℂ) (φ : Matrix (Mt × Lt) (Xo × Mt) ℂ)
    (w₁ : Matrix (Ut × Lt) (Lt × Ut) ℂ) (w₀ : Matrix (Vt × Lt) (Lt × Vt) ℂ) (X : Matrix Ut Vt ℂ)
    (h : w₁ * ((1 : Matrix Lt Lt ℂ) ⊗ₖ X) = (X ⊗ₖ (1 : Matrix Lt Lt ℂ)) * w₀) :
    (padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w₁ * padA4 (Ut := Ut) (Ht := Ht) φ) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (((1 : Matrix Mt Mt ℂ) ⊗ₖ X) ⊗ₖ (1 : Matrix Ht Ht ℂ))) =
      ((((1 : Matrix Mt Mt ℂ) ⊗ₖ X) ⊗ₖ (1 : Matrix Ht Ht ℂ)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (padA2 (Mt := Mt) (Ut := Vt) ψ * padA3 (Mt := Mt) (Ht := Ht) w₀ * padA4 (Ut := Vt) (Ht := Ht) φ) := by
  have h₁ := padTriple_apply (Mt := Mt) (Ut := Ut) ψ w₁ φ
  have h₀ := padTriple_apply (Mt := Mt) (Ut := Vt) ψ w₀ φ
  generalize padA2 (Mt := Mt) (Ut := Ut) ψ * padA3 (Mt := Mt) (Ht := Ht) w₁ * padA4 (Ut := Ut) (Ht := Ht) φ = K₁ at h₁ ⊢
  generalize padA2 (Mt := Mt) (Ut := Vt) ψ * padA3 (Mt := Mt) (Ht := Ht) w₀ * padA4 (Ut := Vt) (Ht := Ht) φ = K₀ at h₀ ⊢
  ext ⟨⟨⟨mm, u⟩, hh⟩, a⟩ ⟨x, ⟨⟨m₀, v₀⟩, h₀'⟩⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, h₁, h₀,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e : ∀ p' p, ∑ u₁, w₁ (u, p') (p, u₁) * X u₁ v₀ = ∑ v, X u v * w₀ (v, p') (p, v₀) := by
    intro p' p
    have k := congrFun (congrFun h (u, p')) (p, v₀)
    simpa only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] using k
  calc _ = ∑ p', ∑ p, ψ (hh, a) (p', h₀') * (∑ u₁, w₁ (u, p') (p, u₁) * X u₁ v₀) * φ (mm, p) (x, m₀) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [← padCol_sum_three]
        iterate 3 (refine Finset.sum_congr rfl fun _ _ => ?_)
        ring
    _ = ∑ p', ∑ p, ψ (hh, a) (p', h₀') * (∑ v, X u v * w₀ (v, p') (p, v₀)) * φ (mm, p) (x, m₀) := by
        simp only [e]
    _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [padCol_sum_three]
        iterate 3 (refine Finset.sum_congr rfl fun _ _ => ?_)
        ring
/-- Maps that intertwine two passages intertwine their blocks. -/
theorem block_intertwine {Z Z₀ D : Type} [Fintype Z] [DecidableEq Z] [Fintype Z₀] [DecidableEq Z₀] [Fintype D]
    [DecidableEq D] (K : Matrix (Z × D) (D × Z) ℂ) (K₀ : Matrix (Z₀ × D) (D × Z₀) ℂ) (X : Matrix Z Z₀ ℂ)
    (h : K * ((1 : Matrix D D ℂ) ⊗ₖ X) = (X ⊗ₖ (1 : Matrix D D ℂ)) * K₀) (a x : D) :
    passageBlock K a x * X = X * passageBlock K₀ a x := by
  ext z z₀
  have e := congrFun (congrFun h (z, a)) (x, z₀)
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  simp only [passageBlock, Matrix.mul_apply]
  exact e

end Generic

section Shore
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin N → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Gm" => CodeFamily.Tup (shoreFamily M) sort × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) sort × strType q [false]

section Seed
variable {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Yo : Type} [Fintype Yo] [DecidableEq Yo]
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

theorem returning_herm_of (hpc : IsPlace M sort pc) (T : List Bool) :
    (returning (shoreKindCharts M) sort pc T)ᴴ = returning (shoreKindCharts M) sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold returning returnProj
  rw [conjTranspose_mul, (hl _).2, (hr _ _).2, adjLeft_adjRight_comm]

theorem returning_idem_of (hpc : IsPlace M sort pc) (T : List Bool) :
    returning (shoreKindCharts M) sort pc T * returning (shoreKindCharts M) sort pc T =
      returning (shoreKindCharts M) sort pc T := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  unfold returning returnProj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (adjRight _ _ _ pc), ← adjLeft_adjRight_comm, Matrix.mul_assoc,
    (hr _ _).1, ← Matrix.mul_assoc, (hl _).1]

theorem returning_hostUnit (hpc : IsPlace M sort pc) :
    returning (shoreKindCharts M) sort pc (padded []) *ᵥ hostUnit M sort pc = hostUnit M sort pc := by
  unfold hostUnit
  rw [Matrix.mulVec_mulVec, returning_idem_of hpc]

/-- **The transparent vector of `Z` is fixed by the legs.** -/
theorem zLegs_zSeed (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (u : Matrix Y.Λ.L G ℂ) :
    zLegs M sort pc Y.Λ.L *ᵥ zSeed (pc := pc) Y u = zSeed (pc := pc) Y u := by
  obtain ⟨hl, hr, -⟩ := isPlace_facts hpc
  set W := u * (emptyIns (M := M) (sort := sort) (q := q))ᴴ
  set Lg0 := (legMs (q := q) sort pc ⊗ₖ (1 : Matrix (G × strType q []) (G × strType q []) ℂ)) ⊗ₖ
    legHs (shoreKindCharts M) sort pc with hLg0
  have h1 : zLegs M sort pc Y.Λ.L * (((1 : Matrix Gm Gm ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ W) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * Lg0 := by
    unfold zLegs
    rw [hLg0]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hLh : Lg0ᴴ = Lg0 := by
    rw [hLg0, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
    unfold legMs legHs
    rw [(hl _).2, (hr _ _).2]
  have h2 : Lg0 * (padConc (shoreKindCharts M) sort [])ᴴ =
      (padConc (shoreKindCharts M) sort [])ᴴ * returning (shoreKindCharts M) sort pc (padded []) := by
    rw [← hLh, ← conjTranspose_mul, hLg0, ← returning_padConc, conjTranspose_mul, returning_herm_of hpc]
  unfold zSeed
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, returning_hostUnit hpc]

/-- **The realised transparent vector lies in the range of `Q_Z`**. -/
theorem secondSeed_mem (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY) (n : ℕ)
    (ρ : Matrix (G × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ) (hρ : IsRealisation Y n ρ ν) (u : Matrix Y.Λ.L G ℂ) :
    zRange M sort pc Y.Λ.bim (realPow n) ρ ν *ᵥ secondSeed (pc := pc) Y n ρ u = secondSeed (pc := pc) Y n ρ u := by
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  have e : zRange M sort pc Y.Λ.bim (realPow n) ρ ν * realPad M sort (realPow n) ρ =
      returning (shoreKindCharts M) sort pc (padded (realPow n)) * realPad M sort (realPow n) ρ := by
    unfold zRange
    rw [Matrix.smul_mul, ← realPad_returning]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (realPad M sort (realPow n) ρ) (realPad M sort (realPow n) ρ)ᴴ,
      realPad_triple hpc Y n ρ ν hρ, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  unfold secondSeed
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, realPad_returning,
    ← Matrix.mulVec_mulVec, zLegs_zSeed hpc]
end Seed


theorem emptyIns_adjoint_mul : (emptyIns (M := M) (sort := sort) (q := q))ᴴ * emptyIns (M := M) (sort := sort) (q := q) = 1 := by
  ext z z'
  simp only [emptyIns, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Fintype.sum_unique]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem emptyInsAdj_adjRight (η : G → ℂ) :
    (emptyIns (M := M) (sort := sort) (q := q))ᴴ * adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η =
      listRight (shoreFamily M) sort η * (emptyIns (M := M) (sort := sort) (q := q))ᴴ := by
  rw [adjRight_nil]
  ext z ⟨z', u'⟩
  simp only [emptyIns, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {L R' : Type} [Fintype L] [DecidableEq L] [Fintype R'] [DecidableEq R']

/-- **A map on `L ⊗ (𝒩 ⊗ ∅)` that carries the right action is fixed by its values on `x ⊗ 𝟙`.** -/
theorem eq_of_rightAct_unit (F₁ F₂ : Matrix R' (L × (G × strType q [])) ℂ) (Q : (G → ℂ) → Matrix R' R' ℂ)
    (h₁ : ∀ η, F₁ * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η) =
      Q η * F₁)
    (h₂ : ∀ η, F₂ * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η) =
      Q η * F₂)
    (h : F₁ * ((1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
        (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0) =
      F₂ * ((1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)) *
        (Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0)) : F₁ = F₂ := by
  set ι := Matrix.of fun (p : L × G) (x : L) => if p.1 = x then (1 : ℂ) else 0
  set E := (1 : Matrix L L ℂ) ⊗ₖ emptyIns (M := M) (sort := sort) (q := q)
  have key : ∀ (F : Matrix R' (L × (G × strType q [])) ℂ),
      (∀ η, F * ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η) =
        Q η * F) → ∀ g, F * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι =
          Q (Pi.single g 1) * (F * E * ι) := by
    intro F hF g
    have e1 : E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) =
        ((1 : Matrix L L ℂ) ⊗ₖ adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) (Pi.single g 1)) * E := by
      simp only [E, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      exact congrArg _ (nilIns_listRight (K := shoreKindCharts M) (Pi.single g 1))
    rw [Matrix.mul_assoc F E, e1, ← Matrix.mul_assoc, hF]
    simp only [Matrix.mul_assoc]
  have hcol : ∀ g, F₁ * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι =
      F₂ * E * ((1 : Matrix L L ℂ) ⊗ₖ listRight (shoreFamily M) sort (Pi.single g 1)) * ι := by
    intro g; rw [key F₁ h₁, key F₂ h₂, h]
  ext r ⟨x, ⟨g, u⟩⟩
  have e := congrFun (congrFun (hcol g) r) x
  simp only [E, ι, emptyIns, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at e
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x_1 x_2 => F₂ r (x, x_2, default) * _)] at e
  simp only [← Finset.mul_sum, listRight_rowSum, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  obtain rfl : u = default := Subsingleton.elim _ _
  exact e

variable {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} in
/-- **The unit of the host is not zero**, as soon as some vector of the host is fixed by the place and not zero. -/
theorem hostUnit_ne_zero (hpc : IsPlace M sort pc) (s : G × strType q (padded []) → ℂ)
    (hs : returning (shoreKindCharts M) sort pc (padded []) *ᵥ s = s) (hs0 : s ≠ 0) : hostUnit M sort pc ≠ 0 := by
  obtain ⟨hp, -⟩ := isPlace_letterFacts M sort pc hpc
  obtain ⟨⟨g, t⟩, hgt⟩ : ∃ p, s p ≠ 0 := by
    by_contra h; push_neg at h; exact hs0 (funext h)
  have hpg : ∃ g', pc g' ≠ 0 := by
    by_contra h
    push_neg at h
    have h0 : pc = 0 := funext h
    have hl : adjLeft (Y := strType q (padded [])) (shoreFamily M) sort pc = 0 := by
      rw [(isLeftActionOf_adjLeft (sort := sort)).expand pc, h0]
      simp
    apply hs0
    rw [← hs]
    unfold returning returnProj
    rw [hl, Matrix.zero_mul, Matrix.zero_mulVec]
  obtain ⟨g', hg'⟩ := hpg
  intro he
  have e := congrFun he (g', (t.1, (t.1, ())))
  rw [hostUnit_eq M sort pc hp] at e
  simp [hostUnitCup] at e
  exact hg' e

section Lifts

variable {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ} {Xo Yo : Type} [Fintype Xo] [DecidableEq Xo]
  [Fintype Yo] [DecidableEq Yo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
  {cY : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Yo)
    (Yo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}

/-- **The passage carries the lifted unit across, against the empty string**: on `P ⊗ (𝒩 ⊗ ∅)`,
`u^* (1 ⊗ u_Y) = (u_Y ⊗ 1) R_{P,∅}`, read through the insertion `𝒩 → 𝒩 ⊗ ∅`. -/
theorem uAdj_emptyUnit (Y : PlaceLift (pc := pc') Yo cY) (Pw : PlaceLift (pc := pc) Xo cX)
    (u : Matrix (Pw.Λ.L × Y.Λ.L) (Y.Λ.L × Pw.Λ.L) ℂ) (uY : Matrix Y.Λ.L G ℂ)
    (hu1 : uᴴ * u = balanceWith sort Y.Λ.bim.r Pw.Λ.bim.l) (hu2 : u * uᴴ = balanceWith sort Pw.Λ.bim.r Y.Λ.bim.l)
    (hur : ∀ η, u * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) = ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) * u)
    (huY : ∀ η, uY * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * uY ∧
      uY * listRight (shoreFamily M) sort η = Y.Λ.bim.r η * uY)
    (hcl : u * (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * balanceWith sort Pw.Λ.bim.r (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0))
    (hR0 : liftPassage_empty_statement Pw) :
    uᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) =
      ((uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * Pw.R [] := by
  set ε := emptyIns (M := M) (sort := sort) (q := q)
  set ιA := Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0
  set ιB := Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0
  have hεε : εᴴ * ε = 1 := emptyIns_adjoint_mul
  have hpi : uᴴ * balanceWith sort Pw.Λ.bim.r Y.Λ.bim.l = uᴴ := by
    rw [← hu2]
    have k := mul_gram_of_idem uᴴ (by
      rw [conjTranspose_conjTranspose, hu2]
      exact balanceWith_idem Pw.Λ.bim.isRightActionOf Y.Λ.bim.isLeftActionOf)
    rwa [conjTranspose_conjTranspose] at k
  have hpi2 : uᴴ * u * (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) =
      (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l := by
    rw [hu1]
    exact balanceWith_pass_left _ _ _ uY (fun η => (huY η).2)
  have hbr : balanceWith sort Pw.Λ.bim.r Y.Λ.bim.l * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) =
      ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * balanceWith sort Pw.Λ.bim.r (listLeft (shoreFamily M) sort) :=
    balanceWith_pass_right _ _ _ uY (fun η => (huY η).1)
  have key2 : uᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * ιB =
      (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l * ιA := by
    calc uᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * ιB
        = uᴴ * balanceWith sort Pw.Λ.bim.r Y.Λ.bim.l * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * ιB := by rw [hpi]
      _ = uᴴ * (((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) *
            balanceWith sort Pw.Λ.bim.r (listLeft (shoreFamily M) sort) * ιB) := by
          rw [Matrix.mul_assoc uᴴ, hbr]; simp only [Matrix.mul_assoc]
      _ = uᴴ * u * (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * ιA := by rw [← hcl]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hpi2]
  refine eq_of_rightAct_unit (L := Pw.Λ.L) _ _ (fun η => (1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) ?_ ?_ ?_
  · intro η
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc uY,
      emptyInsAdj_adjRight, ← Matrix.mul_assoc uY, (huY η).2, Matrix.mul_assoc,
      show (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (Y.Λ.bim.r η * (uY * εᴴ)) =
        ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (uY * εᴴ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul], ← Matrix.mul_assoc,
      ← adjoint_carries_right Pw.Λ.bim Y.Λ.bim u hur η, Matrix.mul_assoc]
  · intro η
    have hc : ((uY * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
        ((1 : Matrix (G × strType q []) (G × strType q []) ℂ) ⊗ₖ Pw.Λ.bim.r η) =
        ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) * ((uY * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
        Matrix.one_mul]
    have hR4 : Pw.R [] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ
        adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier []) η) =
        ((1 : Matrix (G × strType q []) (G × strType q []) ℂ) ⊗ₖ Pw.Λ.bim.r η) * Pw.R [] := (Pw.isPass []).2.2.2.1 η
    rw [Matrix.mul_assoc, hR4, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]
  · have hL : uᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ (uY * εᴴ)) * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) * ιB =
        uᴴ * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * ιB := by
      rw [Matrix.mul_assoc uᴴ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc uY, hεε, Matrix.mul_one]
    have hR := hR0
    unfold liftPassage_empty_statement LiftPassesUnchanged at hR
    have hRr : (uY * εᴴ) ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) * Pw.R [] * ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ ε) * ιB =
        (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) * balanceWith sort (listRight (shoreFamily M) sort) Pw.Λ.bim.l * ιA := by
      rw [Matrix.mul_assoc _ (Pw.R []), Matrix.mul_assoc, hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.mul_assoc uY, hεε, Matrix.mul_one, Matrix.mul_one]
    rw [hL, hRr, key2]


/-- **(60b) at a place**: `(C^* ⊗ 1) c_{X,∅⁺} (1 ⊗ C) = (1 ⊗ 1 ⊗ ψ)(1 ⊗ R_{X,∅} ⊗ 1)(φ ⊗ 1 ⊗ 1)`. -/
theorem liftStringPass_eq_of_place (hpc : IsPlace M sort pc) (Pw : PlaceLift (pc := pc) Xo cX) :
    ((padConc (shoreKindCharts M) sort [])ᴴ ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cX [] *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc (shoreKindCharts M) sort []) =
      padA2 (Mt := Gm) (Ut := G × strType q []) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R []) *
        padA4 (Ut := G × strType q []) (Ht := Gh) Pw.Λ.φ := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := (hl _).1
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := by
    obtain ⟨lnum, -⟩ := hpc
    exact ⟨N - 1, by have := lnum.isLt; omega⟩
  exact liftStringPass_eq (M := M) (sort := sort) Pw hP []

/-- **The second way carries the transparent vector of `Z` across** (Lemma 15.48): `𝔱 = u_Y⁺(u_E)` is transparent for
the raw second way, as `u_{Y,P}` carries the lifted unit of `Y` across and the unit `u_E` of the host is transparent
for the passage of the letter through the host (7d). -/
theorem secondPassRaw_transparent (hpc : IsPlace M sort pc) (Y : PlaceLift (pc := pc') Yo cY)
    (Pw : PlaceLift (pc := pc) Xo cX)
    (u : Matrix (Pw.Λ.L × Y.Λ.L) (Y.Λ.L × Pw.Λ.L) ℂ) (uY : Matrix Y.Λ.L G ℂ)
    (hu1 : uᴴ * u = balanceWith sort Y.Λ.bim.r Pw.Λ.bim.l) (hu2 : u * uᴴ = balanceWith sort Pw.Λ.bim.r Y.Λ.bim.l)
    (hur : ∀ η, u * ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ Pw.Λ.bim.r η) = ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ Y.Λ.bim.r η) * u)
    (huY : ∀ η, uY * listLeft (shoreFamily M) sort η = Y.Λ.bim.l η * uY ∧
      uY * listRight (shoreFamily M) sort η = Y.Λ.bim.r η * uY)
    (hcl : u * (uY ⊗ₖ (1 : Matrix Pw.Λ.L Pw.Λ.L ℂ)) *
        (Matrix.of fun (p : G × Pw.Λ.L) (x : Pw.Λ.L) => if p.2 = x then (1 : ℂ) else 0) =
      ((1 : Matrix Pw.Λ.L Pw.Λ.L ℂ) ⊗ₖ uY) * balanceWith sort Pw.Λ.bim.r (listLeft (shoreFamily M) sort) *
        (Matrix.of fun (p : Pw.Λ.L × G) (x : Pw.Λ.L) => if p.1 = x then (1 : ℂ) else 0))
    (hR0 : liftPassage_empty_statement Pw) (htr : Transparent (cX []) (hostUnit M sort pc)) :
    Transparent (secondPassRaw Pw.Λ u) (zSeed (pc := pc) Y uY) := by
  obtain ⟨hl, -, -⟩ := isPlace_facts hpc
  have hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc := (hl _).1
  have hmid := padTriple_mid (Mt := Gm) (Ht := Gh) (Xo := Xo) Pw.Λ.ψ Pw.Λ.φ uᴴ (Pw.R []) (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)
    (uAdj_emptyUnit Y Pw u uY hu1 hu2 hur huY hcl hR0)
  have hK0 := liftStringPass_eq_of_place hpc Pw
  have hCC := padConc_coisometry_gen (shoreKindCharts M) sort []
  intro a x
  have hb : passageBlock (secondPassRaw Pw.Λ u) a x *
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        passageBlock (padA2 (Mt := Gm) (Ut := G × strType q []) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R []) *
          padA4 (Ut := G × strType q []) (Ht := Gh) Pw.Λ.φ) a x := by
    exact block_intertwine _ _ _ hmid a x
  have hb0 : passageBlock (padA2 (Mt := Gm) (Ut := G × strType q []) Pw.Λ.ψ * padA3 (Ht := Gh) (Pw.R []) *
      padA4 (Ut := G × strType q []) (Ht := Gh) Pw.Λ.φ) a x =
      (padConc (shoreKindCharts M) sort [])ᴴ * passageBlock (cX []) a x * padConc (shoreKindCharts M) sort [] := by
    rw [← hK0]
    have k := passageBlock_scaled_carry 1 (padConc (shoreKindCharts M) sort [])ᴴ (cX []) a x
    simpa only [one_smul, conjTranspose_conjTranspose] using k
  unfold zSeed
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hb, hb0]
  have e2 : (((1 : Matrix Gm Gm ℂ) ⊗ₖ (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((padConc (shoreKindCharts M) sort [])ᴴ * passageBlock (cX []) a x * padConc (shoreKindCharts M) sort []) *
      (padConc (shoreKindCharts M) sort [])ᴴ =
      (((1 : Matrix Gm Gm ℂ) ⊗ₖ (uY * (emptyIns (M := M) (sort := sort) (q := q))ᴴ)) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
        (padConc (shoreKindCharts M) sort [])ᴴ * passageBlock (cX []) a x := by
    simp only [Matrix.mul_assoc]; rw [hCC, Matrix.mul_one]
  rw [e2, ← Matrix.mulVec_mulVec, htr a x]
  split_ifs <;> simp

end Lifts

end Shore
section Second
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool}
  {pc pc' : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}

/-- **The unit of the host is transparent for the passage of a letter through the host** (7d), read on the string of
one letter and cut by the place. -/
theorem cutLetter_host_transparent (hpc : IsPlace M sort pc) (b : Bool)
    (h7 : Transparent (finePassOf (FP []) b) (hostUnit M sort pc)) :
    Transparent (cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := FP) [] [(b, false)])
      (hostUnit M sort pc) := by
  intro a c
  unfold cutStringThrough
  rw [passageBlock_mul_kron_one, ← Matrix.mulVec_mulVec, returning_hostUnit hpc]
  have e2 : passageBlock (stringThrough M d sort pc FP [] [(b, false)]) a c =
      passageBlock (letterPass d (paddedFinePass M d sort pc FP []) (b, false)) a.1 c.1 *
        passageBlock (stringPass d (paddedFinePass M d sort pc FP []) []) a.2 c.2 := rfl
  have e3 : passageBlock (stringPass d (paddedFinePass M d sort pc FP []) []) a.2 c.2 = 1 := by
    ext u v
    simp [passageBlock, stringPass, Matrix.one_apply]
  have e4 : letterPass d (paddedFinePass M d sort pc FP []) (b, false) = finePassOf (FP []) b := by
    simp [letterPass]
  rw [e2, e3, Matrix.mul_one, e4, h7 a.1 c.1]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨c1, c2⟩ := c
  have hu : a2 = c2 := Subsingleton.elim _ _
  subst hu
  by_cases h : a1 = c1
  · subst h
    rw [if_pos rfl]
    exact (if_pos rfl).symm
  · rw [if_neg h]
    exact (if_neg (fun e => h (congrArg Prod.fst e))).symm

variable {FP' : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc' (padded T)}
  {X' : GradeZeroRange M d sort pc' FP'}

/-- **The realised transparent vector is transparent for the realised second way** (Lemma 15.48): `ρ_Y⁺ 𝔱`, for the
lifted unit `u_Y` of `Y`. -/
theorem secondPass_transparent (hpc : IsPlace M sort pc) (Y : Lifted X') (b : Bool)
    (Pw : LiftedString (FP := FP) [(b, false)]) (P2 : LiftedString (FP := FP) [(b, false), (b, false)])
    (U : Matrix (Pw.Λ.L × Pw.Λ.L) P2.Λ.L ℂ) (μl : Matrix Pw.Λ.L P2.Λ.L ℂ)
    (ul : Matrix Pw.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ)
    (ρP : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow 1)) Pw.Λ.L ℂ) (νP : ℝ)
    (hsingle : liftCross_single_statement Y b Pw P2 U μl ul ρP νP)
    (hreal : IsUnitRealisation Pw (fun _ => 1) 1 ρP νP)
    (hprod : IsProductLift Pw Pw P2 (stringJuxt d [(b, false)] [(b, false)]) U)
    (hμ : IsLiftOf P2 Pw (strMul d b) μl) (hul : IsLiftedVector Pw (fun _ => 1) ul)
    (hR0 : liftPassage_empty_statement Pw) (h7 : Transparent (finePassOf (FP []) b) (hostUnit M sort pc))
    (uY : Matrix Y.Λ.L (CodeFamily.Tup (shoreFamily M) sort) ℂ) (huY : IsLiftedVector Y (X'.inclᴴ *ᵥ fun _ => 1) uY)
    (n : ℕ) (ρ : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (realPow n)) Y.Λ.L ℂ) (ν : ℝ)
    (hρ : IsRealisation Y n ρ ν) :
    Transparent (secondPass Y n ρ ν b Pw ρP νP) (secondSeed (pc := pc) Y n ρ uY) := by
  obtain ⟨hu1, hu2, hact, -, -, hYu⟩ := hsingle hreal hprod hμ hul
  have hraw := secondPassRaw_transparent hpc Y Pw (liftCross Y Pw 1 ρP νP) uY hu1 hu2 (fun η => (hact η).2) huY.1
    (hYu uY huY) hR0 (cutLetter_host_transparent hpc b h7)
  have hZ : Transparent (secondPassZ Y b Pw ρP νP) (zSeed (pc := pc) Y uY) := by
    intro a c
    rw [show passageBlock (secondPassZ Y b Pw ρP νP) a c =
      passageBlock (secondPassRaw Pw.Λ (liftCross Y Pw 1 ρP νP)) ((letterEquiv b).symm a) ((letterEquiv b).symm c)
      from rfl, hraw]
    simp only [(letterEquiv b).symm.injective.eq_iff]
  have hon := secondPassZ_onRange hpc Y b Pw P2 U μl ul ρP νP hsingle hreal hprod hμ hul
  have hν : (ν : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ.1
  obtain ⟨hLZ, hZL⟩ := zLegs_mul_zOp (pc := pc) hpc Y.Λ.bim
  have hLh := zLegs_herm (pc := pc) hpc Y.Λ.L
  have hg := realPadLegs_gram (pc := pc) hpc Y n ρ ν hρ
  have ht := zLegs_zSeed hpc Y uY
  intro a c
  set B := passageBlock (secondPassZ Y b Pw ρP νP) a c
  set R := realPad M sort (realPow n) ρ
  set Lg := zLegs M sort pc Y.Λ.L
  set Z := zOp M sort pc Y.Λ.bim
  set t := zSeed (pc := pc) Y uY
  have hBZ : B * Z = B := (hon.2.2.1 a c).1
  have key : (B * (Rᴴ * R)) *ᵥ t = (ν : ℂ) • (B *ᵥ t) := by
    calc (B * (Rᴴ * R)) *ᵥ t = (B * Z * Lg * (Rᴴ * R) * Lg) *ᵥ t := by
          symm
          rw [Matrix.mul_assoc B Z Lg, hZL, hBZ, ← Matrix.mulVec_mulVec, ht]
      _ = (B * Z * ((R * Lg)ᴴ * (R * Lg))) *ᵥ t := by
          rw [conjTranspose_mul, hLh]; simp only [Matrix.mul_assoc]
      _ = (ν : ℂ) • (B *ᵥ t) := by
          rw [hg, Matrix.mul_smul, Matrix.mul_assoc, zOp_idem hpc, hBZ, Matrix.smul_mulVec]
  have hblk : passageBlock (secondPass Y n ρ ν b Pw ρP νP) a c = ((ν : ℂ)⁻¹) • (R * B * Rᴴ) :=
    passageBlock_scaled_carry _ _ _ a c
  show passageBlock (secondPass Y n ρ ν b Pw ρP νP) a c *ᵥ (R *ᵥ t) = if a = c then R *ᵥ t else 0
  rw [hblk, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    show R * B * Rᴴ * R = R * (B * (Rᴴ * R)) by simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, key, hZ a c,
    Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hν, one_smul]
  split_ifs <;> simp

end Second
end SymPlGH.Paper.Section15Steps
