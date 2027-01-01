module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.ProductGroup
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded

/-!
# The labelled claim from the line bases and the block moduli

Theorem 15.22 (each other algebra has homogeneous
unitary lines that form a projective group basis; for fixed sites and a bounded block, the ordered products of
the line unitaries give a basis `u_g`; in the pure projection on the factors carrying lines of a block, the
nonzero coefficients in that basis all have the same modulus, hence for the normalised spinor `psi` each
expectation `<psi, u_g psi>` has modulus zero or one) and Lemma 15.21.

The two statements about actual diagrams:

* `LineBasisStatement` (Lemma 15.21): a factor of a site factorization with a line code has a
  projective group basis of homogeneous unitaries spanning it, whose lines carry an actual code.
* `BlockModulusStatement` (Theorem 15.22, the controlled squared norm and Lemma 13.1): for line bases
  on the labelled factors of every site, the moduli `|⟨ψ, U_g ψ⟩|` of a block spinor over the graded
  products of their ordered products take one nonzero value.

`labelledStatement_of` derives `Structure.LabelledStatement` from them: the ordered products of
the line bases are a projective group basis (`isProjectiveBasis_prod`), and the common nonzero
modulus is the one at `g = 0`, the squared norm.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx)
open Structure
open scoped ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The code projection of a family of line generators is actual (as in `HasLineCode`). -/
def LineCodeActual {conj : L.K →+* L.K} (C : ActualCollection L S conj) (t : Fin S.types)
    {D : Type} [Fintype D] (u : D → SiteMat S t) : Prop :=
  (Matrix.of fun y z => ∑ a, lineVec (u a) y * star (lineVec (u a) z) /
    trace ((u a)ᴴ * u a) ^ 2) ∈ CActual C [t, t] [t, t]

/-- **Line bases on all factors of a site**: a projective group family on every factor, spanning
the factor with an actual line code when the factor has lines, and trivial otherwise. -/
structure SiteLines {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) : Type 1 where
  B : ∀ i, FactorBasis (F.factor i)
  span : ∀ i, HasLineCode C t (F.factor i) →
    Submodule.span ℂ (Set.range (B i).u) = Subalgebra.toSubmodule (F.factor i).carrier
  code : ∀ i, HasLineCode C t (F.factor i) → LineCodeActual C t (B i).u
  triv : ∀ i, ¬ HasLineCode C t (F.factor i) → ∀ a, (B i).u a = 1

/-- **(Lemma 15.21) on a site factorization**: a factor with lines has a line basis. -/
def LineBasisStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (t : Fin S.types) (F : SiteFactorization C t) (i : Fin F.m),
    HasLineCode C t (F.factor i) →
    ∃ B : FactorBasis (F.factor i),
      Submodule.span ℂ (Set.range B.u) = Subalgebra.toSubmodule (F.factor i).carrier ∧
        LineCodeActual C t B.u

/-- **The block moduli of Theorem 15.22**: for line bases on every site, the expectations of a
block spinor over the graded products of the ordered line products take one nonzero modulus. -/
def BlockModulusStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ (F : ∀ t, SiteFactorization C t) (SL : ∀ t, SiteLines (F t)),
    ∀ k, ∃ μ : ℝ, ∀ g : (p : Fin (spinors.sites k).length) →
        ((i : Fin (F (spinors.sites k)[p]).m) → ((SL (spinors.sites k)[p]).B i).D),
      ‖star (cSpinor spinors k) ⬝ᵥ ((List.ofFn fun p => embedAt (spinors.sites k) p
          (prodU (SL (spinors.sites k)[p]).B (g p))).prod *ᵥ cSpinor spinors k)‖ = 0 ∨
      ‖star (cSpinor spinors k) ⬝ᵥ ((List.ofFn fun p => embedAt (spinors.sites k) p
          (prodU (SL (spinors.sites k)[p]).B (g p))).prod *ᵥ cSpinor spinors k)‖ = μ

/-- The graded embedding of the identity is the identity. -/
theorem embedH_one : ∀ (w : List (Fin S.types)) (p : Fin w.length),
    embedH w p 0 (natMat (1 : SiteMat S w[p])) = 1
  | [], p => Fin.elim0 p
  | t :: w, p => by
    induction p using Fin.cases with
    | zero =>
      change embedH (t :: w) 0 0 (natMat (1 : SiteMat S t)) = 1
      rw [ShiftClock.embedH_cons_zero, Matrix.one_kronecker_one]
    | succ p =>
      change embedH (t :: w) (p + 1) 0 (natMat (1 : SiteMat S w[p])) = 1
      rw [ShiftClock.embedH_cons_succ, embedH_one w p, ShiftClock.gradPow_zero,
        Matrix.one_kronecker_one]

/-- Embedding the identity at a site gives the identity. -/
theorem embedAt_one (w : List (Fin S.types)) (p : Fin w.length) :
    embedAt w p (1 : SiteMat S w[p]) = 1 := by
  rw [ShiftClock.embedAt_homog w p 1 0 Algebra.Super.isHom_one, embedH_one]

/-- A dependent if-then-else with a true condition is its first branch. -/
theorem dif_true_of {α : Type*} {p : Prop} [Decidable p] (h : p) (a : p → α) (b : ¬ p → α) :
    dite p a b = a h := by simp [h]

/-- A dependent if-then-else with a false condition is its second branch. -/
theorem dif_false_of {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a : p → α) (b : ¬ p → α) :
    dite p a b = b h := by simp [h]

/-- A factor basis consisting of identities has one element. -/
theorem card_eq_one_of_trivial {r : Type} [Fintype r] [DecidableEq r] [Nonempty r]
    {par : r → ZMod 2} {X : Algebra.Super.GradedStarSub par} (B : FactorBasis X)
    (h : ∀ a, B.u a = 1) : Fintype.card B.D = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨0, fun a => B.indep.injective ?_⟩
  rw [h, h]

/-- A factor basis spanning the graded subalgebra has as many elements as the dimension of the
    subalgebra. -/
theorem card_eq_finrank {r : Type} [Fintype r] [DecidableEq r]
    {par : r → ZMod 2} {X : Algebra.Super.GradedStarSub par} (B : FactorBasis X)
    (h : Submodule.span ℂ (Set.range B.u) = Subalgebra.toSubmodule X.carrier) :
    Fintype.card B.D = Module.finrank ℂ X.carrier := by
  rw [← finrank_span_eq_card B.indep, h]
  rfl

open Classical in
/-- Line bases exist on every site, given Lemma 15.21. -/
theorem siteLines_nonempty (hA : LineBasisStatement) {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (t : Fin S.types) (F : SiteFactorization C t) :
    Nonempty (SiteLines F) := by
  by_cases hne : Nonempty (Fin (S.spin t))
  · refine ⟨{
      B := fun i => if h : HasLineCode C t (F.factor i) then (hA conj C t F i h).choose
        else FactorBasis.trivial _
      span := fun i h => by rw [dif_true_of h]; exact (hA conj C t F i h).choose_spec.1
      code := fun i h => by rw [dif_true_of h]; exact (hA conj C t F i h).choose_spec.2
      triv := fun i h => by revert h; intro h; rw [dif_false_of h]; intro a; rfl }⟩
  · have none : ∀ i : Fin F.m, False := by
      intro i
      have h1 := F.nontrivial i
      have h2 : Module.finrank ℂ (F.factor i).carrier ≤ Module.finrank ℂ (SiteMat S t) :=
        Submodule.finrank_le (Subalgebra.toSubmodule (F.factor i).carrier)
      rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at h2
      have : S.spin t = 0 := by
        by_contra h0; exact hne ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
      have h3 : S.spin t * S.spin t * 1 = 0 := by simp [this]
      omega
    exact ⟨SiteLines.mk (fun i => (none i).elim) (fun i => (none i).elim)
      (fun i => (none i).elim) (fun i => (none i).elim)⟩

/-- The projective basis of a site of spin zero. -/
theorem isProjectiveBasis_spin_zero {t : Fin S.types} (h : ¬ Nonempty (Fin (S.spin t)))
    {D : Type} [AddCommGroup D] (u : D → SiteMat S t) (deg : D → ZMod 2) :
    IsProjectiveBasis (sitePar S t) u deg := by
  have e : IsEmpty (Fin (S.spin t)) := not_nonempty_iff.mp h
  exact {
    unitary := fun _ => Subsingleton.elim _ _
    unit := Subsingleton.elim _ _
    homogeneous := fun _ a => e.elim a
    law := fun _ _ => ⟨0, Subsingleton.elim _ _⟩
    orth := fun _ _ _ => by simp [trace]
    algebraic := fun _ a => e.elim a }

open Classical in
/-- **The labelled claim of Theorem 15.22 from Lemma 15.21 and the block moduli.** -/
theorem labelledStatement_of (hA : LineBasisStatement) (hB : BlockModulusStatement) :
    LabelledStatement := by
  intro L S conj C spinors hsp hfull F _
  let SL : ∀ t, SiteLines (F t) := fun t => Classical.choice (siteLines_nonempty hA C t (F t))
  let G : ∀ t, LabelledGroup (F t) := fun t =>
    { D := (i : Fin (F t).m) → ((SL t).B i).D
      u := prodU (SL t).B
      deg := prodDeg (SL t).B
      basis := by
        by_cases hne : Nonempty (Fin (S.spin t))
        · exact isProjectiveBasis_prod (SL t).B (F t).supercommute (F t).simple (F t).span
        · exact isProjectiveBasis_spin_zero hne _ _
      mem := fun g => by
        apply prod_mem
        intro i
        by_cases h : HasLineCode C t ((F t).factor i)
        · exact Algebra.subset_adjoin (Set.mem_biUnion (x := i) h ((SL t).B i |>.mem (g i)))
        · rw [(SL t).triv i h]; exact Subalgebra.one_mem _
      card := by
        rw [Fintype.card_pi, Finset.prod_filter]
        refine Finset.prod_congr rfl fun i _ => ?_
        split_ifs with h
        · exact card_eq_finrank _ ((SL t).span i h)
        · by_cases hne : Nonempty (Fin (S.spin t))
          · exact card_eq_one_of_trivial _ ((SL t).triv i h)
          · exact absurd (siteLines_nonempty hA C t (F t)) (by
              intro _
              have h1 := (F t).nontrivial i
              have h2 : Module.finrank ℂ ((F t).factor i).carrier ≤
                  Module.finrank ℂ (SiteMat S t) :=
                Submodule.finrank_le (Subalgebra.toSubmodule ((F t).factor i).carrier)
              rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at h2
              have : S.spin t = 0 := by
                by_contra h0; exact hne ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
              have h3 : S.spin t * S.spin t * 1 = 0 := by simp [this]
              omega) }
  refine ⟨G, fun k g => ?_⟩
  obtain ⟨μ, hμ⟩ := hB conj C spinors hsp hfull F SL k
  have h0 := hμ 0
  have one1 : ∀ p : Fin (spinors.sites k).length, prodU (SL (spinors.sites k)[p]).B
      (0 : (i : Fin (F (spinors.sites k)[p]).m) → ((SL (spinors.sites k)[p]).B i).D) = 1 :=
    fun p => prod_eq_one _ _ fun i => ((SL _).B i).unit
  have one : (List.ofFn fun p => embedAt (spinors.sites k) p
      (prodU (SL (spinors.sites k)[p]).B ((0 : (p : Fin (spinors.sites k).length) →
        ((i : Fin (F (spinors.sites k)[p]).m) → ((SL (spinors.sites k)[p]).B i).D)) p))).prod = 1 :=
    prod_eq_one _ _ fun p => by rw [Pi.zero_apply, one1 p, embedAt_one]
  rw [one, Matrix.one_mulVec] at h0
  unfold ModulusZeroOrNorm
  rcases h0 with h0 | h0
  · left
    have hv : cSpinor spinors k = 0 := by
      have := dotProduct_star_self_eq_zero.mp (norm_eq_zero.mp h0)
      exact this
    rw [hv]; simp
  · rcases hμ g with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans h0.symm)

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
