module

public import SymPlGH.Paper.Section15StepsLiftsOnePlaceHostUnitLaws

/-!
# Section 15.11, Lemma 15.58 (c): the unit of the host spans the leg `M`, by slices

At a place `p_c`, the slices `Ω_h = Ω(·, h)` of `Ω = ε^* e` and their images under the right actions of the list
algebra span the cut leg `M`: with the normalised cap `a` and the insertion `ι` of the host,
`c^{-1/2} P x = ι^*(e ⊗ x) = ∑_h r(a(e_h ⊗ x)) Ω_h`. Hence a map `A` from `Z ⊗ M` that carries the right action on
`M` to a family of maps of its target and kills every `z ⊗ Ω_h` vanishes on `Z ⊗ P M`.

* `leg_span_omega`: `c^{-1/2} P x = ∑_h r(a(e_h ⊗ x)) Ω_h`.
* `omega_cancel`: the cancellation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The slices of `Ω` and their right translates span the cut leg `M`**: for every `x`,
`c^{-1/2} P x = ∑_h r(a(e_h ⊗ x)) Ω_h`. -/
theorem leg_span_omega (M : pair.ShoreMatrices C finite charts) {n : ℕ} (sort : Fin (n + 2) → Bool)
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (c : ℝ) (hp : (shoreFamily M).frameProd sort pc pc = pc)
    (hQi : legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc)
    (hPi : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hQh : (legHs (shoreKindCharts M) sort pc)ᴴ = legHs (shoreKindCharts M) sort pc)
    (hPh : (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc)
    (hEh : (returning (shoreKindCharts M) sort pc (padded []))ᴴ = returning (shoreKindCharts M) sort pc (padded []))
    (hc : 0 < c) (h : legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = (c : ℂ) • 1)
    (x : CodeFamily.Tup (shoreFamily M) sort × strType q [true] → ℂ) :
    ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) • (legMs (q := q) sort pc *ᵥ x) =
      ∑ h1 : CodeFamily.Tup (shoreFamily M) sort × strType q [false],
        adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
          (capAt M sort pc c (Pi.single h1 1) x) *ᵥ fun m1 => hostOmega M sort pc (m1, h1) := by
  have he : strConcatTo (shoreKindCharts M) sort [true] [false] (padded []) rfl *ᵥ hostOmega M sort pc =
      hostUnit M sort pc := by
    unfold hostOmega
    rw [Matrix.mulVec_mulVec, strConcatTo_coisometry (shoreKindCharts M) sort [true] [false] (padded []) rfl,
      Matrix.one_mulVec]
  rw [← cupIns_adj_hostUnit hp hQi hPi hQh hPh hEh hc h x, ← cupIns_adj_concat M sort pc c (hostOmega M sort pc) x,
    he]

/-- **The cancellation of the unit of the host on the leg `M`**: a map `A` from `Z ⊗ M` that carries the right
action on `M` to a family of maps of its target and kills every `z ⊗ Ω_h` vanishes on `Z ⊗ P M`. -/
theorem omega_cancel (M : pair.ShoreMatrices C finite charts) {N : ℕ} {sort : Fin N → Bool}
    {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ} (hpc : IsPlace M sort pc) {Z O : Type} [Fintype Z]
    [DecidableEq Z] [Fintype O] [DecidableEq O]
    (A : Matrix O (Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true])) ℂ)
    (R : (CodeFamily.Tup (shoreFamily M) sort → ℂ) → Matrix O O ℂ)
    (hA : ∀ η, A * ((1 : Matrix Z Z ℂ) ⊗ₖ
      adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true]) η) = R η * A)
    (h0 : ∀ (z : Z) (h1 : CodeFamily.Tup (shoreFamily M) sort × strType q [false]),
      A *ᵥ (fun p => (Pi.single z 1 : Z → ℂ) p.1 * hostOmega M sort pc (p.2, h1)) = 0) :
    A * ((1 : Matrix Z Z ℂ) ⊗ₖ legMs (q := q) sort pc) = 0 := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, hpe⟩ := hpc
  have hpc' : IsPlace M sort pc := ⟨lnum, rnum, hl, hr, a, b, ha, hb, hpe⟩
  have hne : lnum ≠ rnum := fun e => by rw [e, hr] at hl; exact Bool.noConfusion hl
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
    refine ⟨N - 2, ?_⟩
    have h1 : lnum.val ≠ rnum.val := fun e => hne (Fin.ext e)
    have := lnum.isLt
    have := rnum.isLt
    omega
  obtain ⟨hp, -, hQh, hQi, hPh, hPi⟩ := isPlace_letterFacts M sort pc hpc'
  obtain ⟨hL, hR, -⟩ := isPlace_facts hpc'
  have hEh : (returning (shoreKindCharts M) sort pc (padded []))ᴴ = returning (shoreKindCharts M) sort pc (padded []) := by
    unfold returning returnProj
    rw [conjTranspose_mul, (hL _).2, (hR _ _).2, ← adjLeft_adjRight_comm]
  subst hpe
  obtain ⟨hgram, hpos⟩ := legCap_gram_shore M sort lnum rnum hl hr a b ha hb
  set c : ℝ := (pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹
  have hs : ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hpos
    exact_mod_cast (inv_pos.mpr this).ne'
  -- on product vectors
  have key : ∀ (z : Z) (x : CodeFamily.Tup (shoreFamily M) sort × strType q [true] → ℂ),
      A *ᵥ (fun p => (Pi.single z 1 : Z → ℂ) p.1 * (legMs (q := q) sort (place (shoreFamily M) sort lnum rnum a b) *ᵥ x) p.2)
        = 0 := by
    intro z x
    have hspan := leg_span_omega M sort c hp hQi hPi hQh hPh hEh hpos hgram x
    have e1 : (fun p : Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) =>
        (Pi.single z 1 : Z → ℂ) p.1 * (legMs (q := q) sort (place (shoreFamily M) sort lnum rnum a b) *ᵥ x) p.2) =
        ((((Real.sqrt c)⁻¹ : ℝ) : ℂ))⁻¹ • ∑ h1, ((1 : Matrix Z Z ℂ) ⊗ₖ
          adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
            (capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single h1 1) x)) *ᵥ
          (fun p => (Pi.single z 1 : Z → ℂ) p.1 * hostOmega M sort (place (shoreFamily M) sort lnum rnum a b) (p.2, h1)) := by
      funext p
      have hx := congrFun hspan p.2
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hx ⊢
      have hk : ∀ h1 : CodeFamily.Tup (shoreFamily M) sort × strType q [false],
          (((1 : Matrix Z Z ℂ) ⊗ₖ adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
            (capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single h1 1) x)) *ᵥ
          (fun p => (Pi.single z 1 : Z → ℂ) p.1 * hostOmega M sort (place (shoreFamily M) sort lnum rnum a b) (p.2, h1))) p =
          (Pi.single z 1 : Z → ℂ) p.1 * (adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
            (capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single h1 1) x) *ᵥ
              fun m1 => hostOmega M sort (place (shoreFamily M) sort lnum rnum a b) (m1, h1)) p.2 := by
        intro h1
        have k := kron_mulVec_prodVec (1 : Matrix Z Z ℂ)
          (adjRight (shoreFamily M) sort (KindCharts.strCarrier (shoreKindCharts M) [true])
            (capAt M sort (place (shoreFamily M) sort lnum rnum a b) c (Pi.single h1 1) x))
          (Pi.single z 1) (fun m1 => hostOmega M sort (place (shoreFamily M) sort lnum rnum a b) (m1, h1))
        rw [Matrix.one_mulVec] at k
        exact congrFun k p
      rw [Finset.sum_congr rfl fun h1 _ => hk h1, ← Finset.mul_sum, ← hx]
      generalize ((((Real.sqrt c)⁻¹ : ℝ) : ℂ)) = s at hs ⊢
      field_simp
    rw [e1, Matrix.mulVec_smul, Matrix.mulVec_sum]
    rw [Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]]
    simp
  refine Matrix.ext_of_mulVec_single fun ⟨z, m⟩ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  have e2 : ((1 : Matrix Z Z ℂ) ⊗ₖ legMs (q := q) sort (place (shoreFamily M) sort lnum rnum a b)) *ᵥ
      Pi.single (z, m) 1 = fun p => (Pi.single z 1 : Z → ℂ) p.1 *
        (legMs (q := q) sort (place (shoreFamily M) sort lnum rnum a b) *ᵥ Pi.single m 1) p.2 := by
    have : (Pi.single (z, m) 1 : Z × (CodeFamily.Tup (shoreFamily M) sort × strType q [true]) → ℂ) =
        fun p => (Pi.single z 1 : Z → ℂ) p.1 * (Pi.single m 1 : _ → ℂ) p.2 := by
      funext ⟨z', m'⟩
      simp only [Pi.single_apply, Prod.mk.injEq]
      split_ifs <;> simp_all
    rw [this, kron_mulVec_prodVec, Matrix.one_mulVec]
  rw [e2]
  exact key z _

end SymPlGH.Paper.Section15Steps
