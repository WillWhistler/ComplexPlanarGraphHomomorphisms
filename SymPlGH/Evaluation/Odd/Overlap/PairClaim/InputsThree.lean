module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.InputsTwo
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesFinal

/-!
# The pair claim from the exclusion of (Lemma 15.21)

See Lemma 15.21 and Theorem 15.22.

Lemma 15.21 holds on every block word (`lines_spinor`, from `lines_word`), so the pair claim follows
from the exclusion of Lemma 15.21 alone (`pairStatement_of_step4`).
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

/-- **(Lemma 15.21) on a block word.** -/
theorem lines_spinor (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors) (k : Fin spinors.size)
    (hk : cSpinor spinors k ≠ 0) (T : Finset (Fin (wordFact F (spinors.sites k)).m))
    (hns : ¬ IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T))
    (hsub : ∀ T' ⊂ T, IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) T'))
    (h3 : 3 ≤ T.card) : ∀ j ∈ T, Wlab F (spinors.sites k) j := by
  have : Nonempty (SpinIdx S (spinors.sites k)) := by
    by_contra hn
    exact hk (funext fun a => absurd ⟨a⟩ hn)
  exact fun j hj => lines_word F (spinors.sites k) (cSpinor spinors k) hk (colDens_mem C spinors hsp k) T
    hns hsub h3 j hj

/-- **The exclusion of Lemma 15.21 on a block word.** -/
def PairStep4 (spinors : SpinorList L S) (k : Fin spinors.size) : Prop :=
  ∀ R G : Finset (Fin (wordFact F (spinors.sites k)).m), Disjoint R G → R.Nonempty →
    (∀ r ∈ R, ¬ Wlab F (spinors.sites k) r) → (∀ g ∈ G, Wlab F (spinors.sites k) g) →
    IsScalar ((wordFact F (spinors.sites k)).marg (cSpinor spinors k) R) →
    (∀ y ∈ (wordFact F (spinors.sites k)).alg R, ∃ x ∈ (wordFact F (spinors.sites k)).alg G,
      (wordFact F (spinors.sites k)).flat (cSpinor spinors k) R x = y) → False

/-- **The exclusion of Lemma 15.21 on every block word.** -/
def PairStep4Statement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ F : ∀ t, Structure.SiteFactorization C t, ∀ k,
      Structure.cSpinor spinors k ≠ 0 → PairStep4 C F spinors k

/-- **The pair claim from the exclusion of Step 4** (Lemma 15.21, claim). -/
theorem pairStatement_of_step4 (h : PairStep4Statement) : PairStatement :=
  pairStatement_of_lines fun conj C spinors hsp hfull F k hk =>
    ⟨lines_spinor C F spinors hsp k hk, h conj C spinors hsp hfull F k hk⟩

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
