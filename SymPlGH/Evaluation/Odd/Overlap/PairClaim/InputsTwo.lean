module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.InputsOne
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.Dichotomy

/-!
# The dichotomy on a block word, and the pair claim from two inputs

See Lemma 15.21 and Theorem 15.22.

The density of a block spinor has an actual vector (`colDens_mem`) and scalar one-factor marginals
(`marg_one`), so the dichotomy of the flattenings holds at every factor of its block word
(`dich_spinor`, from `dich_word`). The pair claim then follows from Lemma 15.21 for an
inclusion-minimal non-scalar marginal on at least three factors and the exclusion of Lemma 15.21
(`pairStatement_of_lines`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens IsScalar ntr)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  (C : ActualCollection L S conj) (F : ∀ t, SiteFactorization C t)

/-- **The dichotomy of the flattenings at every factor of a block word.** -/
theorem dich_spinor (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
    (hfull : FullMarginals spinors conj) (k : Fin spinors.size) (hk : cSpinor spinors k ≠ 0)
    (s : Fin (wordFact F (spinors.sites k)).m) (B : Finset (Fin (wordFact F (spinors.sites k)).m)) :
    (∀ x ∈ ((wordFact F (spinors.sites k)).factor s).carrier,
      (wordFact F (spinors.sites k)).flat (cSpinor spinors k) B x =
        ntr x • (wordFact F (spinors.sites k)).marg (cSpinor spinors k) B) ∨
    ∃ c : ℂ, ∀ x ∈ ((wordFact F (spinors.sites k)).factor s).carrier,
      (wordFact F (spinors.sites k)).expect {s} (dens (cSpinor spinors k) *
        (wordFact F (spinors.sites k)).flat (cSpinor spinors k) B x) = c • x := by
  have : Nonempty (SpinIdx S (spinors.sites k)) := by
    by_contra hn
    exact hk (funext fun a => absurd ⟨a⟩ hn)
  exact dich_word F (spinors.sites k) (cSpinor spinors k) hk (colDens_mem C spinors hsp k) s
    (marg_one C F spinors hsp hfull k s) B

/-- **The two remaining inputs of the pair claim on a block word**: Lemma 15.21 for an
inclusion-minimal non-scalar marginal on at least three factors, and the exclusion of Theorem 15.22. -/
def PairLines (spinors : SpinorList L S) (k : Fin spinors.size) : Prop :=
  (∀ T : Finset (Fin (wordFact F (spinors.sites k)).m),
    ¬ IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T) →
    (∀ T' ⊂ T, IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T')) →
    3 ≤ T.card → ∀ j ∈ T, Wlab F (spinors.sites k) j) ∧
  (∀ R G : Finset (Fin (wordFact F (spinors.sites k)).m), Disjoint R G → R.Nonempty →
    (∀ r ∈ R, ¬ Wlab F (spinors.sites k) r) → (∀ g ∈ G, Wlab F (spinors.sites k) g) →
    IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) R) →
    (∀ y ∈ (wordFact F (spinors.sites k)).alg R, ∃ x ∈ (wordFact F (spinors.sites k)).alg G,
      (wordFact F (spinors.sites k)).flat (cSpinor spinors k) R x = y) → False)

/-- **The two remaining inputs on every block word.** -/
def PairLinesStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ F : ∀ t, Structure.SiteFactorization C t, ∀ k,
      Structure.cSpinor spinors k ≠ 0 → PairLines C F spinors k

/-- **The pair claim from the two remaining inputs** (Lemma 15.21, claim). -/
theorem pairStatement_of_lines (h : PairLinesStatement) : PairStatement :=
  pairStatement_of_rest fun conj C spinors hsp hfull F k hk =>
    ⟨fun s B _ => dich_spinor C F spinors hsp hfull k hk s B, (h conj C spinors hsp hfull F k hk).1,
      (h conj C spinors hsp hfull F k hk).2⟩

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
