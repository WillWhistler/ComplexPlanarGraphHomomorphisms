module

public import SymPlGH.Paper.Section15Lemma1570Printed

/-!
# Lemma 15.70 in full

**Lemma 15.70** (Step 7: the scalar law) with its three further assertions, at an algebra of numberings in coordinates
with a class of realisable maps satisfying (PF), and at the algebra of numberings of the family of (5c):

* `NumberingAlgebra.minimalRealisable_of_leastRank`: a nonzero realisable central projection of least rank below a
  place (a realisable central projection) is minimal; so is the projection `h` fixed below `𝔷_{c₀}`;
* `NumberingAlgebra.reading_eq_of_le`: the number `𝔯_k(x)` is the value of `x` at every nonzero central projection
  below `k`; for `k = h` it is the reading `𝔯(x)` at the base point, which lies under `h`;
* `NumberingAlgebra.cut_map_scalar`: for a map `u` from `𝒩`, cut by `k`, into a string that commutes with the two
  actions (carried by `*`-actions on the string) and has `u^*u` realisable, `u^*u = 𝔯_k(u^*u) k` with
  `𝔯_k(u^*u) ≥ 0`, and `𝔯_k(u^*u) = 0` only if `u = 0`;
* `lemma_15_70_full`: all of Lemma 15.70 at the family of (5c).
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

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace NumberingAlgebra

variable {X : Type} [Fintype X] [DecidableEq X] {N : NumberingAlgebra X}

theorem le_trans' (hN : N.Laws) {a b c : X → ℂ} (hab : N.Le a b) (hbc : N.Le b c) : N.Le a c := by
  change N.nprod a c = a
  calc N.nprod a c = N.nprod (N.nprod a b) c := by rw [hab]
    _ = N.nprod a (N.nprod b c) := hN.assoc _ _ _
    _ = a := by rw [hbc, hab]

theorem nlmul_herm (hN : N.Laws) {v : X → ℂ} (hv : N.IsCentralProj v) : (N.nlmul v)ᴴ = N.nlmul v := by
  rw [hN.nlmul_adj, hv.adj]

/-- **A nonzero realisable central projection of least rank below a place is minimal.** -/
theorem minimalRealisable_of_leastRank (hN : N.Laws) {Re : Matrix X X ℂ → Prop} {z h : X → ℂ}
    (hh : N.IsCentralProj h) (hh0 : h ≠ 0) (hhr : Re (N.nlmul h)) (hle : N.Le h z)
    (least : ∀ k', N.IsCentralProj k' → k' ≠ 0 → Re (N.nlmul k') → N.Le k' z →
      (N.nlmul h).rank ≤ (N.nlmul k').rank) :
    N.MinimalRealisable Re h := by
  refine ⟨hh, hh0, hhr, fun k' hk' hk'r hk'h => ?_⟩
  by_cases hk0 : k' = 0
  · exact Or.inl hk0
  right
  have hrk := least k' hk' hk0 hk'r (le_trans' hN hk'h hle)
  -- `L_{k'} = L_h L_{k'}`, so the range of `L_{k'}` lies in that of `L_h`
  have e1 : N.nlmul k' = N.nlmul h * N.nlmul k' := by
    rw [← nlmul_nprod hN, hh.central k', hk'h]
  have hsub : LinearMap.range (N.nlmul k').mulVecLin ≤ LinearMap.range (N.nlmul h).mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨N.nlmul k' *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← e1]
  have heq : LinearMap.range (N.nlmul k').mulVecLin = LinearMap.range (N.nlmul h).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hsub (by rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]; exact hrk)
  -- `L_h = L_{k'} L_h`
  have hk'idem : N.nlmul k' * N.nlmul k' = N.nlmul k' := by rw [← nlmul_nprod hN, hk'.idem]
  have e2 : N.nlmul h = N.nlmul k' * N.nlmul h := by
    refine matrix_ext_mulVec fun v => ?_
    have hm : N.nlmul h *ᵥ v ∈ LinearMap.range (N.nlmul k').mulVecLin := by
      rw [heq]; exact ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hm
    simp only [Matrix.mulVecLin_apply] at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hk'idem]
  have e3 : N.nlmul h = N.nlmul k' := by
    have := congrArg Matrix.conjTranspose e2
    rw [Matrix.conjTranspose_mul, nlmul_herm hN hh, nlmul_herm hN hk'] at this
    exact this.trans e1.symm
  exact (nlmul_injective hN e3).symm

/-- **The number `𝔯_k(x)` is the value of `x` at every nonzero central projection below `k`**: if `x b = t b` for a
nonzero central projection `b ≤ k`, then `t = 𝔯_k(x)`. -/
theorem reading_eq_of_le {x k b : X → ℂ} {ω : ℝ} {t : ℂ}
    (hω : ∀ k', N.IsCentralProj k' → N.Le k' k → N.nprod x k' = (ω : ℂ) • k')
    (hb : N.IsCentralProj b) (hb0 : b ≠ 0) (hbk : N.Le b k) (hxb : N.nprod x b = t • b) : t = ω := by
  have h := (hω b hb hbk).symm.trans hxb
  by_contra hne
  apply hb0
  have : ((ω : ℂ) - t) • b = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

/-- **A map from `𝒩` cut by `k` into a string** that commutes with the two actions: `u^*u = 𝔯_k(u^*u) k`, a
nonnegative multiple of `k`, which vanishes only with `u`. The actions on the string are `*`-actions: each adjoint of
an action of `𝒩` is the action of an element whose action on the string is the adjoint. -/
theorem cut_map_scalar (hN : N.Laws) {Re : Matrix X X ℂ → Prop} (hRe : RealisableEndos Re) {k : X → ℂ}
    (hk : N.MinimalRealisable Re k) {Y : Type} [Fintype Y] [DecidableEq Y] (u : Matrix Y X ℂ)
    (lam rho : (X → ℂ) → Matrix Y Y ℂ)
    (hlam : ∀ a, u * N.nlmul a = lam a * u) (hrho : ∀ a, u * N.nrmul a = rho a * u)
    (slam : ∀ a, ∃ a', (N.nlmul a')ᴴ = N.nlmul a ∧ (lam a')ᴴ = lam a)
    (srho : ∀ a, ∃ a', (N.nrmul a')ᴴ = N.nrmul a ∧ (rho a')ᴴ = rho a)
    (hcut : u * N.nlmul k = u) (hRu : Re (uᴴ * u)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ uᴴ * u = (ω : ℂ) • N.nlmul k ∧ (ω = 0 → u = 0) := by
  have hl : ∀ a, uᴴ * u * N.nlmul a = N.nlmul a * (uᴴ * u) := by
    intro a
    obtain ⟨a', h1, h2⟩ := slam a
    rw [Matrix.mul_assoc, hlam a, ← h1, ← h2, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← hlam a',
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hr : ∀ a, uᴴ * u * N.nrmul a = N.nrmul a * (uᴴ * u) := by
    intro a
    obtain ⟨a', h1, h2⟩ := srho a
    rw [Matrix.mul_assoc, hrho a, ← h1, ← h2, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← hrho a',
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨x, hx, -, -, ω, hω0, hxk, -⟩ :=
    scalar_law hN hRe hk hRu (Matrix.posSemidef_conjTranspose_mul_self u) hl hr
  have hM : uᴴ * u = (ω : ℂ) • N.nlmul k := by
    calc uᴴ * u = uᴴ * (u * N.nlmul k) := by rw [hcut]
      _ = N.nlmul x * N.nlmul k := by rw [← Matrix.mul_assoc, hx]
      _ = (ω : ℂ) • N.nlmul k := by
        rw [← nlmul_nprod hN, hxk]; ext i j; simp [nlmul, Finset.mul_sum, mul_left_comm]
  refine ⟨ω, hω0, hM, fun h0 => ?_⟩
  rw [h0, Complex.ofReal_zero, zero_smul] at hM
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hM

end NumberingAlgebra

section Printed

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.OneRestriction SymPlGH.Paper.Renumberings
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted SymPlGH.Evaluation.Frames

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **Lemma 15.70 (Step 7: the scalar law)** in full, at the algebra `𝒩` of numberings of the family of (5c), in the
coordinates of every numbering, for a class `Re` of realisable maps of `𝒩` to itself closed under composition and
scalar multiples and satisfying (PF):
(1) a nonzero realisable central projection `h` of least rank below a place `z` (a realisable central projection;
    `z = 𝔷_{c₀}` for the projection fixed in Section 15) is minimal;
(2) at a minimal realisable central projection `k`, a positive semidefinite realisable map of `𝒩` that commutes with
    the two actions is the multiplication by `x = λ v`, `λ ≥ 0`, `v` a central projection realisable when `x ≠ 0`, and
    there is `𝔯_k(x) ≥ 0` with `x k = 𝔯_k(x) k` and `x k' = 𝔯_k(x) k'` for every central projection `k' ≤ k`
    (`lemma_15_70_printed`);
(3) `𝔯_k(x)` is the value `t` of `x` at every nonzero central projection `b ≤ k` (`x b = t b`); for `k = h` and `b`
    the simple summand of the base point, the reading `𝔯(x)` at the base point;
(4) for a map `u` from `𝒩`, cut by `k`, into a string, commuting with the two actions (carried by `*`-actions on the
    string), with `u^*u` realisable, `u^*u = 𝔯_k(u^*u) k` and `𝔯_k(u^*u) = 0` only if `u = 0`. -/
theorem lemma_15_70_full (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords) {n : ℕ}
    (R : Cs.FrameResolution n) {Re : Matrix (Fin n) (Fin n) ℂ → Prop}
    (hRe : NumberingAlgebra.RealisableEndos Re) :
    (∀ z h : Fin n → ℂ, (frobNumberingAlgebra R).IsCentralProj h → h ≠ 0 → Re (leftMulR (frobRegAlg R) h) →
      (frobNumberingAlgebra R).Le h z →
      (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → k' ≠ 0 → Re (leftMulR (frobRegAlg R) k') →
        (frobNumberingAlgebra R).Le k' z → (leftMulR (frobRegAlg R) h).rank ≤ (leftMulR (frobRegAlg R) k').rank) →
      (frobNumberingAlgebra R).MinimalRealisable Re h) ∧
    ∀ {k : Fin n → ℂ}, (frobNumberingAlgebra R).MinimalRealisable Re k →
      (∀ {T : Matrix (Fin n) (Fin n) ℂ}, Re T → T.PosSemidef →
        (∀ a, T * leftMulR (frobRegAlg R) a = leftMulR (frobRegAlg R) a * T) →
        (∀ a, T * rightMulR (frobRegAlg R) a = rightMulR (frobRegAlg R) a * T) →
        ∃ x : Fin n → ℂ, T = leftMulR (frobRegAlg R) x ∧ (frobNumberingAlgebra R).IsCentralElem x ∧
          (∃ (l : ℝ) (v : Fin n → ℂ), 0 ≤ l ∧ (frobNumberingAlgebra R).IsCentralProj v ∧ x = (l : ℂ) • v ∧
            (x ≠ 0 → Re (leftMulR (frobRegAlg R) v))) ∧
          ∃ ω : ℝ, 0 ≤ ω ∧ regAlgProd (frobRegAlg R) x k = (ω : ℂ) • k ∧
            (∀ k', (frobNumberingAlgebra R).IsCentralProj k' → (frobNumberingAlgebra R).Le k' k →
              regAlgProd (frobRegAlg R) x k' = (ω : ℂ) • k') ∧
            ∀ (b : Fin n → ℂ) (t : ℂ), (frobNumberingAlgebra R).IsCentralProj b → b ≠ 0 →
              (frobNumberingAlgebra R).Le b k → regAlgProd (frobRegAlg R) x b = t • b → t = ω) ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (u : Matrix Y (Fin n) ℂ) (lam rho : (Fin n → ℂ) → Matrix Y Y ℂ),
        (∀ a, u * leftMulR (frobRegAlg R) a = lam a * u) → (∀ a, u * rightMulR (frobRegAlg R) a = rho a * u) →
        (∀ a, ∃ a', (leftMulR (frobRegAlg R) a')ᴴ = leftMulR (frobRegAlg R) a ∧ (lam a')ᴴ = lam a) →
        (∀ a, ∃ a', (rightMulR (frobRegAlg R) a')ᴴ = rightMulR (frobRegAlg R) a ∧ (rho a')ᴴ = rho a) →
        u * leftMulR (frobRegAlg R) k = u → Re (uᴴ * u) →
        ∃ ω : ℝ, 0 ≤ ω ∧ uᴴ * u = (ω : ℂ) • leftMulR (frobRegAlg R) k ∧ (ω = 0 → u = 0) := by
  have hN := frobNumberingAlgebra_laws R
  refine ⟨fun z h hh hh0 hhr hle least =>
    NumberingAlgebra.minimalRealisable_of_leastRank hN hh hh0 hhr hle least, fun {k} hk => ⟨fun {T} hT hpos hlT hrT => ?_,
    fun {Y} _ _ u lam rho hlam hrho slam srho hcut hRu =>
      NumberingAlgebra.cut_map_scalar hN hRe hk u lam rho hlam hrho slam srho hcut hRu⟩⟩
  obtain ⟨x, hx, hc, hlv, ω, hω, hxk, hxk'⟩ :=
    lemma_15_70_printed_core M xfer roots conj keep positive d hpc lxfer Cs R hRe hk hT hpos hlT hrT
  refine ⟨x, hx, hc, hlv, ω, hω, hxk, hxk', fun b t hb hb0 hbk hxb => ?_⟩
  refine NumberingAlgebra.reading_eq_of_le (N := frobNumberingAlgebra R) (x := x) (k := k)
    (fun k' h1 h2 => ?_) hb hb0 hbk ?_
  · rw [frobNumberingAlgebra_nprod]; exact hxk' k' h1 h2
  · rw [frobNumberingAlgebra_nprod]; exact hxb

end Printed

end SymPlGH.Paper.Section15Steps
