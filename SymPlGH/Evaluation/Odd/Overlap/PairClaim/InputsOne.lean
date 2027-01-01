module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.InputsBasic
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.SiteMarginal
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Transport

/-!
# The one-factor marginals, and the pair claim from three inputs

See Lemma 15.21.

With full one-site marginals every one-factor marginal of a block density is scalar (`marg_one`):
the pairing of the marginal with an embedded element `x` of the factor is `ψ^* embedAt(x) ψ`, which is
`(ψ^*ψ / n_p) Tr(x)` on the even part (`dot_embedAt_even`) and zero on the odd part (the density is
even). With `dens_even` and `marg_r1` this gives three of the six inputs of the pair claim, and
`pairStatement_of_rest` derives the pair claim from the remaining three (`PairRestStatement`: the
dichotomy of the flattenings, Lemma 15.21 and the exclusion of Theorem 15.22).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens IsScalar ntr)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  (C : ActualCollection L S conj) (F : ∀ t, SiteFactorization C t)

/-- **The one-factor marginals of a block density are scalar.** -/
theorem marg_one (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
    (hfull : FullMarginals spinors conj) (k : Fin spinors.size)
    [Nonempty (SpinIdx S (spinors.sites k))] (i : Fin (wordFact F (spinors.sites k)).m) :
    IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) {i}) := by
  have a0 : SpinIdx S (spinors.sites k) := Classical.arbitrary _
  have hn : (Fintype.card (SpinIdx S (spinors.sites k)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨a0⟩).ne'
  set p := (slotEquiv F (spinors.sites k) i).1
  have hnp : (S.spin (spinors.sites k)[p] : ℂ) ≠ 0 := by
    have := (spinComp (spinors.sites k) a0 p).pos; exact_mod_cast this.ne'
  refine ⟨(star (cSpinor spinors k) ⬝ᵥ cSpinor spinors k) / Fintype.card (SpinIdx S (spinors.sites k)),
    (wordFact F (spinors.sites k)).eq_of_trace_mul {i} ((wordFact F (spinors.sites k)).expect_mem _ _)
      (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _) fun a ha => ?_⟩
  have ha' := ha
  rw [Algebra.Super.Factorization.alg_singleton] at ha'
  obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 ha'
  change ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) {i} * embedAt (spinors.sites k) p x).trace =
    (((star (cSpinor spinors k) ⬝ᵥ cSpinor spinors k) / Fintype.card (SpinIdx S (spinors.sites k))) • 1 *
      embedAt (spinors.sites k) p x).trace
  have ha2 : embedAt (spinors.sites k) p x ∈ (wordFact F (spinors.sites k)).alg {i} := ha
  rw [Algebra.Super.Factorization.marg, (wordFact F (spinors.sites k)).trace_expect_mul_mem {i} _ ha2,
    Algebra.Super.trace_dens_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  -- the odd part pairs to zero
  have hodd : star (cSpinor spinors k) ⬝ᵥ
      (embedAt (spinors.sites k) p (Algebra.Super.oddPart (sitePar S (spinors.sites k)[p]) x) *ᵥ
        cSpinor spinors k) = 0 := by
    rw [← Algebra.Super.trace_dens_mul]
    apply Algebra.Super.trace_eq_zero_of_odd (par := wpar (spinors.sites k))
    have := (dens_even C spinors hsp k).mul
      (embedAt_isHom' (spinors.sites k) p (Algebra.Super.isHom_oddPart (par := sitePar S _) x))
    rwa [zero_add] at this
  have htr1 : (Algebra.Super.oddPart (sitePar S (spinors.sites k)[p]) x).trace = 0 :=
    Algebra.Super.trace_eq_zero_of_odd (Algebra.Super.isHom_oddPart x)
  conv_lhs => rw [← Algebra.Super.evenPart_add_oddPart (par := sitePar S (spinors.sites k)[p]) x]
  rw [embedAt_add, add_mulVec, dotProduct_add, hodd, add_zero,
    dot_embedAt_even C spinors hfull k p _ (Algebra.Super.isHom_evenPart x)]
  have hnt := ntr_embedAt (spinors.sites k) p x
  unfold Algebra.Super.ntr at hnt
  rw [Fintype.card_fin, div_eq_div_iff hn hnp] at hnt
  have htr : x.trace = (Algebra.Super.evenPart (sitePar S (spinors.sites k)[p]) x).trace := by
    conv_lhs => rw [← Algebra.Super.evenPart_add_oddPart (par := sitePar S (spinors.sites k)[p]) x]
    rw [trace_add, htr1, add_zero]
  rw [← htr]
  have hE : (embedAt (spinors.sites k) p x).trace =
      x.trace * Fintype.card (SpinIdx S (spinors.sites k)) / S.spin (spinors.sites k)[p] := by
    rw [eq_div_iff hnp]; exact hnt
  rw [hE]
  field_simp

/-- **The remaining inputs of the pair claim on a block word**: the dichotomy of the flattenings of
a factor (Lemma 15.21 and the minimality of the factors for projections), Lemma 15.21 for an
inclusion-minimal non-scalar marginal on at least three factors, and the exclusion of Theorem 15.22. -/
def PairRest (F : ∀ t, SiteFactorization C t) (spinors : SpinorList L S) (k : Fin spinors.size) :
    Prop :=
  (∀ (s : Fin (wordFact F (spinors.sites k)).m) (B : Finset (Fin (wordFact F (spinors.sites k)).m)),
    s ∉ B →
    (∀ x ∈ ((wordFact F (spinors.sites k)).factor s).carrier,
      (wordFact F (spinors.sites k)).flat (cSpinor spinors k) B x =
        ntr x • (wordFact F (spinors.sites k)).marg (cSpinor spinors k) B) ∨
    ∃ c : ℂ, ∀ x ∈ ((wordFact F (spinors.sites k)).factor s).carrier,
      (wordFact F (spinors.sites k)).expect {s} (dens (cSpinor spinors k) *
        (wordFact F (spinors.sites k)).flat (cSpinor spinors k) B x) = c • x) ∧
  (∀ T : Finset (Fin (wordFact F (spinors.sites k)).m),
    ¬ IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T) →
    (∀ T' ⊂ T, IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T')) →
    3 ≤ T.card → ∀ j ∈ T, Wlab F (spinors.sites k) j) ∧
  (∀ R G : Finset (Fin (wordFact F (spinors.sites k)).m), Disjoint R G → R.Nonempty →
    (∀ r ∈ R, ¬ Wlab F (spinors.sites k) r) → (∀ g ∈ G, Wlab F (spinors.sites k) g) →
    IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) R) →
    (∀ y ∈ (wordFact F (spinors.sites k)).alg R, ∃ x ∈ (wordFact F (spinors.sites k)).alg G,
      (wordFact F (spinors.sites k)).flat (cSpinor spinors k) R x = y) → False)

/-- **The remaining inputs on every block word.** -/
def PairRestStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ F : ∀ t, Structure.SiteFactorization C t, ∀ k,
      Structure.cSpinor spinors k ≠ 0 → PairRest C F spinors k

/-- **The pair claim from the remaining inputs** (Lemma 15.21, claim). -/
theorem pairStatement_of_rest (h : PairRestStatement) : PairStatement := by
  apply pairStatement_of
  intro L S conj C spinors hsp hfull F k hk
  have hne : Nonempty (SpinIdx S (spinors.sites k)) := by
    by_contra hn
    exact hk (funext fun a => absurd ⟨a⟩ hn)
  obtain ⟨hd, hl, h4⟩ := h conj C spinors hsp hfull F k hk
  exact ⟨dens_even C spinors hsp k, marg_one C F spinors hsp hfull k, marg_r1 C F spinors hsp k,
    hd, hl, h4⟩

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
