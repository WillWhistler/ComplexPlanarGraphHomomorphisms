module

public import SymPlGH.Paper.BridgeConstantDiagonal
public import SymPlGH.Paper.Section20WithoutMagnitudesProfileLaw
public import SymPlGH.Paper.IsingTorus.Torus
public import SymPlGH.Paper.IsingTorus.Insertable
public import SymPlGH.Paper.IsingTorus.Quotient
public import SymPlGH.Structure.Characters.Walsh
public import SymPlGH.Core.Rational.RationalComplexBox
public import SymPlGH.Core.ConjugatePolynomialIdentity
public import SymPlGH.Paper.Classification.ReductionsPrintedThickening
public import SymPlGH.Paper.Classification.ReductionComposition
public import SymPlGH.Paper.Classification.B3Reduces
public import SymPlGH.Structure.Rectangular.Separation
public import SymPlGH.Structure.Rectangular.PaidLabels
public import SymPlGH.Problem.Original.OriginalProportionalUniformity

/-!
# Printed statements of Sections 19 to 22, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_19_2_printed`: Lemma 19.2 (the bridge).
* `lemma_19_4_printed`: Lemma 19.4 (torsion form of an insertable unary).
* `lemma_20_5_printed`: Lemma 20.5 (the block without magnitudes reduces).
* `lemma_21_2_printed`: Lemma 21.2 (the Ising torus).
* `lemma_21_9_printed`: Lemma 21.9 (characters).
* `lemma_22_3_printed`: Lemma 22.3 (rational boxes).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstD

/-! ### Lemma 19.2 -/

section Bridge

open SymPlGH.Structure.Rectangular
open scoped BigOperators ComplexConjugate

/-- **Lemma 19.2 (the bridge is a Gram matrix)**, as printed. For a matrix `Ψ` and a real weight `v`, the value
of the bridge is the Gram matrix of the vectors `V_x(c, c') = Ψ(x,c) conj Ψ(x,c') |Q_v(c,c')|`;
its diagonal entry at `x` is `∑_{c,c'} |V_x(c,c')|²`; and if the entries of `Ψ` have absolute
value one, its diagonal is constant. -/
theorem lemma_19_2_printed_core {X Y : Type} [Fintype X] [Fintype Y] (Ψ : X → Y → ℂ) (v : X → ℝ) :
    (∀ x x', (bridge Ψ v x x' : ℂ) = ∑ p, bridgeVec Ψ v x p * conj (bridgeVec Ψ v x' p)) ∧
    (∀ x, (bridge Ψ v x x : ℂ) = ∑ p, (Complex.normSq (bridgeVec Ψ v x p) : ℂ)) ∧
    ((∀ x y, ‖Ψ x y‖ = 1) → ∀ x x', bridge Ψ v x x = bridge Ψ v x' x') :=
  ⟨fun x x' => bridge_gram Ψ v x x', fun x => bridge_self_eq Ψ v x,
    fun unit x x' => SymPlGH.Paper.bridge_self_eq_of_norm_eq_one Ψ v unit x x'⟩

end Bridge

/-! ### Lemma 19.4 -/

section TorsionForm

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools
open SymPlGH.Structure.Rectangular
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical

/-- **Lemma 19.4 (the torsion form)**, as printed. Let `L` be an insertable
list whose problem (the bipartite problem of `B`, or any problem that is not `#P`-hard) is not
`#P`-hard, holding the matrix `B` of the block, without zero entry, from the colours of one side
(the domain `D rowTag`) to those of the other (`D colTag`, nonempty). Let `f` be a unary of the
list on the side `rowTag` such that at any two twins (proportional rows of `B`) its values vanish
together and otherwise differ by a root of unity. Then any two nonzero values of `f` on that
side differ by a root of unity. -/
theorem lemma_19_4_printed {hostColours q dt : ℕ} {P : Presentation hostColours}
    {F : ExactFieldPresentation} {D : Fin dt → Set (Fin q)} (L : PaidLabels P F D)
    (notHard : ¬ IsTuringHard P) {Bm : Matrix (Fin q) (Fin q) F.K} {rowTag colTag : Fin dt}
    (placed : L.Holds Bm rowTag colTag) [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), Bm i.val j.val ≠ 0)
    {f : Fin q → F.K} (unary : L.HoldsU f rowTag)
    (twins : ∀ x ∈ D rowTag, ∀ x' ∈ D rowTag, (∃ c : ℂ, c ≠ 0 ∧ ∀ a : D colTag,
        F.complexEmbedding (Bm x a.val) = c * F.complexEmbedding (Bm x' a.val)) →
      (f x = 0 ↔ f x' = 0) ∧ (f x ≠ 0 → f x' ≠ 0 → IsOfFinOrder (f x / f x'))) :
    ∀ x ∈ D rowTag, ∀ x' ∈ D rowTag, f x ≠ 0 → f x' ≠ 0 → IsOfFinOrder (f x / f x') := by
  intro x hx x' hx' fx fx'
  haveI : CharZero F.K := RingHom.charZero F.complexEmbedding
  by_contra free
  obtain ⟨v, nonneg, zeros, special, separated, torsion⟩ :=
    exists_separatingSpecialization f fx fx' free
  obtain ⟨L', ext, ⟨mark, markEq, markPlaced⟩⟩ := L.exists_specU unary (fun c => (v c : F.K)) special
  obtain ⟨i₀, hi₀, hplace⟩ := placed
  obtain ⟨original, origEq, origPlaced⟩ := ext i₀
  have placed' : L'.Bp original rowTag colTag := origPlaced rowTag colTag hplace
  have hM : L'.M original = Bm := origEq.trans hi₀
  haveI : Nonempty (D rowTag) := ⟨⟨x, hx⟩⟩
  have zeroFree' : ∀ (i : D rowTag) (j : D colTag), L'.M original i.val j.val ≠ 0 := by
    rw [hM]; exact zeroFree
  let S := {i : Fin q // i ∈ D rowTag ∧ L'.U mark i ≠ 0}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have uniform := SymPlGH.TwoSorted.paidZeroFreeBlock_uniformProportionalRowUnary P F L'.M L'.U D
    L'.Bp L'.T original mark rowTag colTag placed' markPlaced zeroFree' e
    (fun i => ((v (e i).val : ℚ) : ℝ))
    (fun i => by
      change F.complexEmbedding (L'.U mark (e i).val) = _
      have h : L'.U mark (e i).val = (v (e i).val : F.K) := congrFun markEq _
      rw [h]; simp)
    (fun i => by exact_mod_cast nonneg _)
    (fun i j ⟨c, hc, prop⟩ => by
      have pi := (e i).property.1
      have pj := (e j).property.1
      rw [hM] at prop
      obtain ⟨zeroIff, ratio⟩ := twins _ pi _ pj ⟨c, hc, prop⟩
      by_cases h0 : f (e i).val = 0
      · rw [(zeros _).mpr h0, (zeros _).mpr (zeroIff.mp h0)]
      · exact_mod_cast torsion _ _ h0 (fun h => h0 (zeroIff.mpr h))
          (ratio h0 (fun h => h0 (zeroIff.mpr h))))
    L'.query notHard
  have vx : (v x : F.K) ≠ 0 := by
    exact_mod_cast fun h => fx ((zeros x).mp h)
  have vx' : (v x' : F.K) ≠ 0 := by
    exact_mod_cast fun h => fx' ((zeros x').mp h)
  have memx : x ∈ D rowTag ∧ L'.U mark x ≠ 0 := ⟨hx, by rw [congrFun markEq x]; exact vx⟩
  have memx' : x' ∈ D rowTag ∧ L'.U mark x' ≠ 0 :=
    ⟨hx', by rw [congrFun markEq x']; exact vx'⟩
  have := uniform (e.symm ⟨x, memx⟩) (e.symm ⟨x', memx'⟩)
  simp only [Equiv.apply_symm_apply] at this
  exact separated (by exact_mod_cast this)

end TorsionForm

/-! ### Lemma 20.5 -/

section WithoutMagnitudes

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure
open PlanarHom.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Paper.FormHardness SymPlGH.Structure.Tools SymPlGH.Classification
open SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- A matrix obtained multiplicatively from the matrix of `P`, over the same field, reduces to
it (Lemma 18.2, read on the entries in the field). -/
theorem reduces_of_specialization {q : ℕ} (P : Presentation q)
    (N : SymmetricInteraction P.field.K q)
    (special : IsZeroPreservingSpecialization
      (fun p : Fin q × Fin q => P.interaction.table p.1 p.2)
      (fun p : Fin q × Fin q => N.table p.1 p.2)) :
    Reduces { P with interaction := N } P :=
  reduces_of_publicFiniteQuery (publicBinaryInterpolationFiniteQuery P N
    (fun i j h => special.1 (i, j) h) (hasProductMaps_of_specialization _ _ special))

/-- Two presentations over one field with the same value function reduce to the same problems. -/
theorem reduces_of_value_eq_left {q n m : ℕ} (F : ExactFieldPresentation)
    (M : SymmetricInteraction F.K q) (N : SymmetricInteraction F.K n) {Z : Presentation m}
    (same : value (⟨F, M⟩ : Presentation q) = value (⟨F, N⟩ : Presentation n))
    (h : Reduces (⟨F, M⟩ : Presentation q) Z) : Reduces (⟨F, N⟩ : Presentation n) Z := by
  unfold Reduces at h ⊢
  rw [← same]
  exact h

/-- **The declared lift reduces to the block**, ordinary mode: the reverse chain of the lift,
read as reductions. -/
theorem ordinaryLift_reduces {q : ℕ} (I : OrdinaryLift.Input q) : Reduces I.lift I.P := by
  let s := I.s0
  have step4 : Reduces (I.P' s) I.P := reduces_of_specialization I.P (I.raised s) (I.raised_special s)
  have same' : value (I.P' s) =
      value ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) := by
    funext input
    exact value_eq_amplitudeWithLevelPresentation (I.P' s) (I.data' s).level (I.data' s).torsion
      (I.data' s).base (I.data' s).amplitude_factor input
  have step3 : Reduces ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) I.P :=
    reduces_of_value_eq_left I.P.field _ _ same' step4
  have step2 : Reduces ((I.data' s).presentation (I.P' s)) I.P :=
    (reduces_of_publicFiniteQuery
      ((I.data' s).toRegularizedFiniteQuery (I.P' s) (I.data' s).base I.regular)).trans step3
  have same : value ({ I.lift with interaction := I.raisedLift s } : Presentation I.N) =
      value ((I.data' s).presentation (I.P' s)) := by
    funext input
    exact value_eq_of_matrix_relabel { I.lift with interaction := I.raisedLift s }
      ((I.data' s).presentation (I.P' s)).interaction (I.relabel s) (I.raisedLift_relabel s) input
  have step1 : Reduces ({ I.lift with interaction := I.raisedLift s } : Presentation I.N) I.P :=
    reduces_of_value_eq_left I.P.field _ _ same.symm step2
  exact (reduces_of_specialization { I.lift with interaction := I.raisedLift s }
    I.lift.interaction (specialization_unscaled I.liftEntries_norm I.liftModuli_pos s)).trans step1

/-- **Lemma 20.5, ordinary mode, the reduction**: the block without magnitudes, with any
admissible multiplicities, reduces to the block. -/
theorem ordinaryLiftWith_reduces {q : ℕ} (I : OrdinaryLift.Input q) (ν : Fin I.n → ℕ)
    (hν : AdmissibleProfileMultiplicity I.p ν) : Reduces (I.liftWith ν hν) I.P := by
  have query : PublicFiniteQuery (I.liftWith ν hν) I.lift :=
    swapQuery I.P (I.dataWith ν hν).level (I.dataWith ν hν).torsion I.h I.h_pos I.p
      (I.dataWith ν hν).phase (I.dataWith ν hν).profile_factor ν I.ν I.admissible
  exact (reduces_of_publicFiniteQuery query).trans (ordinaryLift_reduces I)

set_option backward.isDefEq.respectTransparency false in
/-- **The declared lift reduces to the edge**, sorted mode (through the symmetric blocks): the
reverse chain of the lift, read as reductions. -/
theorem sortedLift_reduces {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ) :
    Reduces (I.lift k).member.2 (EdgeProblem.sorted I.F I.B).member.2 := by
  obtain ⟨NL, hNL⟩ := I.rows.exists_regular_power I.H
  obtain ⟨NR, hNR⟩ := I.cols.exists_regular_power I.H
  let s := max NL NR
  have regularL := I.rows.regular I.dvd_l I.H_pos hNL s (le_max_left _ _)
  have regularR := I.cols.regular I.dvd_r I.H_pos hNR s (le_max_right _ _)
  have special' : IsZeroPreservingSpecialization
      (fun p : Fin _ × Fin _ =>
        (unmarkedPresentation I.F I.B).symmetricBlockPresentation.interaction.table p.1 p.2)
      (fun p => (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction.table
        p.1 p.2) := by
    have e : (fun p : Fin _ × Fin _ =>
        (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction.table p.1 p.2) =
        scaledEntries (fun p => symmetricBlock I.B p.1 p.2)
          (fun p => symmetricBlock I.rows.ρ p.1 p.2) s := by
      funext p
      exact symmetricBlock_scaled I.B I.rows.ρ s p.1 p.2
    rw [e]
    show IsZeroPreservingSpecialization (fun p : Fin _ × Fin _ => symmetricBlock I.B p.1 p.2) _
    exact specialization_scaled (ι := I.F.complexEmbedding)
      (e := fun p : Fin _ × Fin _ => symmetricBlock I.B p.1 p.2)
      (ρ := fun p : Fin _ × Fin _ => symmetricBlock I.rows.ρ p.1 p.2)
      (fun p => symmetricBlock_rel (fun (t : I.F.K) (m : ℚ) => ‖I.F.complexEmbedding t‖ = (m : ℝ))
        I.B I.rows.ρ (fun x y => I.rows.norm_A x y) (by simp) p.1 p.2) s
  have step3 : Reduces (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation
      (unmarkedPresentation I.F I.B).symmetricBlockPresentation :=
    reduces_of_specialization (unmarkedPresentation I.F I.B).symmetricBlockPresentation
      (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction special'
  rw [← I.paired_eq s] at step3
  have step2 := (reduces_of_publicFiniteQuery (I.reverseQuery k s regularL regularR)).trans step3
  have special : IsZeroPreservingSpecialization
      (fun p : Fin _ × Fin _ => (I.liftPres k s).symmetricBlockPresentation.interaction.table p.1 p.2)
      (fun p => (I.liftPres k 0).symmetricBlockPresentation.interaction.table p.1 p.2) := by
    have e : (fun p : Fin _ × Fin _ =>
        (I.liftPres k s).symmetricBlockPresentation.interaction.table p.1 p.2) =
        scaledEntries (fun p => symmetricBlock (I.liftBlock k 0) p.1 p.2)
          (fun p => symmetricBlock (I.modQ k) p.1 p.2) s := by
      funext p
      change symmetricBlock (I.liftBlock k s) p.1 p.2 = _
      rw [show I.liftBlock k s = fun i j =>
        I.liftBlock k 0 i j * algebraMap ℚ I.F.K (I.modQ k i j ^ s) from
        funext fun i => funext fun j => I.liftPres_raised k s i j]
      exact symmetricBlock_scaled _ _ s p.1 p.2
    rw [e]
    show IsZeroPreservingSpecialization _
      (fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
    exact specialization_unscaled_nonneg (ι := I.F.complexEmbedding)
      (e := fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
      (ρ := fun p : Fin _ × Fin _ => symmetricBlock (I.modQ k) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (t : I.F.K) (m : ℚ) => ‖I.F.complexEmbedding t‖ = (m : ℝ))
        (I.liftBlock k 0) (I.modQ k) (fun a b => I.norm_liftPres k a b) (by simp) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (_ : ℚ) (m : ℚ) => 0 ≤ m) (I.modQ k) (I.modQ k)
        (fun i j => I.modQ_nonneg k i j) le_rfl p.1 p.2) s
  exact (reduces_of_specialization (I.liftPres k s).symmetricBlockPresentation
    (I.liftPres k 0).symmetricBlockPresentation.interaction special).trans step2

/-- **Lemma 20.5, sorted mode, the reduction**: the bipartite problem of the block without
magnitudes, with any multiplicities on the two sides, reduces to that of the block. -/
theorem sortedLiftWith_reduces {l r : ℕ} (I : SortedLift.Input l r) (νL : Fin I.rows.n → ℕ)
    (νR : Fin I.cols.n → ℕ) :
    Reduces (I.liftWith νL νR).member.2 (EdgeProblem.sorted I.F I.B).member.2 := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  have lift := sortedLift_reduces I k
  rw [I.lift_eq_liftWith k] at lift
  exact (reduces_of_publicFiniteQuery (I.swapQuery νL _ νR _ (I.rows.admissible_at I.H k hk.1)
    (I.cols.admissible_at I.H k hk.2))).trans lift

/-- **Lemma 20.5 (the block without magnitudes reduces to the block)**, as printed, for both kinds of block:
for a purified block without zero entry that satisfies the profile law, the problem of the block
without magnitudes `B̂` (with any admissible multiplicities) reduces to that of `B`; it is in
`FP` if that of `B` is, and the problem of `B` is `#P`-hard if that of `B̂` is. First the
nonbipartite block, then the bipartite problem of a rectangular block (read through the
symmetric blocks), with multiplicities on the two sides. -/
theorem lemma_20_5_printed :
    (∀ {q : ℕ} (P : Presentation q) (positive : 0 < q)
      (zeroFree : (EdgeProblem.ordinary P).ZeroFree)
      (purified : (EdgeProblem.ordinary P).Specialized)
      (laws : (EdgeProblem.ordinary P).ProfileLaws)
      (ν : Fin (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).n → ℕ)
      (hν : AdmissibleProfileMultiplicity
        (OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).p ν),
      Reduces ((OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).liftWith ν hν)
          P ∧
        (HasPolynomialTimeAlgorithm P → HasPolynomialTimeAlgorithm
          ((OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).liftWith ν hν)) ∧
        (IsTuringHard
          ((OrdinaryLift.Input.ofProfileLaws P positive zeroFree purified laws).liftWith ν hν) →
          IsTuringHard P)) ∧
    (∀ {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
      (posL : 0 < l) (posR : 0 < r) (zeroFree : (EdgeProblem.sorted F B).ZeroFree)
      (purified : (EdgeProblem.sorted F B).Specialized)
      (laws : (EdgeProblem.sorted F B).ProfileLaws)
      (νL : Fin (SortedLift.Input.mk F B posL posR zeroFree purified laws).rows.n → ℕ)
      (νR : Fin (SortedLift.Input.mk F B posL posR zeroFree purified laws).cols.n → ℕ),
      Reduces ((SortedLift.Input.mk F B posL posR zeroFree purified laws).liftWith νL νR).member.2
          (EdgeProblem.sorted F B).member.2 ∧
        (HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 →
          HasPolynomialTimeAlgorithm
            ((SortedLift.Input.mk F B posL posR zeroFree purified laws).liftWith νL νR).member.2) ∧
        (IsTuringHard
            ((SortedLift.Input.mk F B posL posR zeroFree purified laws).liftWith νL νR).member.2 →
          IsTuringHard (EdgeProblem.sorted F B).member.2)) :=
  ⟨fun P positive zeroFree purified laws ν hν =>
      ⟨ordinaryLiftWith_reduces _ ν hν,
        SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_5_nonbipartite P positive zeroFree
          purified laws ν hν⟩,
    fun F B posL posR zeroFree purified laws νL νR =>
      ⟨sortedLiftWith_reduces _ νL νR,
        SymPlGH.Paper.WithoutMagnitudesProfileLaw.lemma20_5_bipartite F B posL posR zeroFree
          purified laws νL νR⟩⟩

end WithoutMagnitudes

/-! ### Lemma 21.2 -/

section Torus

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TypedPendant SymPlGH
open SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

universe u v

/-- **Lemma 21.2 (the torus lemma)**, as printed, for the sides `s` and `t`. The Ising torus is
an algebraic torus containing the nonzero multiples of the all-ones table: for some `n` and
integer vectors `ε_{xy}`, over every field the monomial map `z ↦ (z^{ε_{xy}})` is a bijection
of the tuples of `n` units onto the torus (an injective homomorphism with the torus as range,
sending `1` to the all-ones table). Each point of the torus is a limit of binary gadget values
between the two sides (it lies in the polynomial closure of their cone); every finite list of
its algebraic points is insertable; and two points without zero entry of one irreducible family
of such limits have their entrywise quotient in the torus. -/
theorem lemma_21_2_printed {F : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d) (s t : Fin 2) :
    (∃ (n : ℕ) (ε : crossDomains l r s × crossDomains l r t → Fin n → ℤ), ∀ (K : Type u) [Field K],
      Function.Injective (monomialMap ε Kˣ) ∧ (monomialMap ε Kˣ).range = isingTorus D s t K ∧
      monomialMap ε Kˣ 1 = 1 ∧
      ∀ a : Kˣ, (fun _ : crossDomains l r s × crossDomains l r t => a) ∈ isingTorus D s t K) ∧
    (∀ {K : Type v} [Field K] (σ : Qbar →+* K) {P : crossDomains l r s × crossDomains l r t → Kˣ},
      P ∈ isingTorus D s t K →
      (fun i => (P i : K)) ∈ polynomialClosure (gadgetCone D σ s t)) ∧
    (∀ {m : ℕ} (targets : Fin m → crossDomains l r s × crossDomains l r t → Qbarˣ),
      (∀ j, targets j ∈ isingTorus D s t Qbar) →
      ∃ (a : ℕ) (roster : Fin a → ActualBipartiteBinary s t)
        (E : ExactFieldPresentation) (embed : F.K →ₐ[ℚ] E.K)
        (results : Fin m → Matrix (Fin (l+r)) (Fin (l+r)) E.K),
        (∀ x, E.intoQbar (embed x) = F.intoQbar x) ∧
        (∀ j (x : crossDomains l r s) (y : crossDomains l r t), E.intoQbar (results j x.val y.val) =
          (targets j (x,y) : Qbar)) ∧
        Nonempty (DomainProductQuery E.planarHomBasis
          (appendFamily
            (appendFamily (fun _ : Fin 1 => Matrix.of (fun x y => embed (D.nativeTable x y)))
              (fun k => Matrix.of (fun x y => embed (D.actualBinaryValue (roster k) x y))))
            results)
          (fun i : Fin 0 => i.elim0) (fun _ => 1) (crossDomains l r)
          (appendFamily (appendFamily sidePolicies (fun (_ : Fin a) x y => x = s ∧ y = t))
            (fun (_ : Fin m) x y => x = s ∧ y = t)) emptyPolicies
          SymPlGH.GHStatement.publicInputBits.toFinEncoding
          (numberFieldEncoding F.planarHomBasis).toFinEncoding
          (value D.originalPresentation.symmetricBlockPresentation))) ∧
    (∀ {K : Type v} [Field K] (σ : Qbar →+* K) (Γ : Set (crossDomains l r s × crossDomains l r t → K)),
      Γ ⊆ polynomialClosure (gadgetCone D σ s t) →
      @IsIrreducible _ (affinePolynomialTopology (crossDomains l r s × crossDomains l r t) K) Γ →
      ∀ (A A' : crossDomains l r s × crossDomains l r t → Kˣ), (fun i => (A i : K)) ∈ Γ → (fun i => (A' i : K)) ∈ Γ →
        A / A' ∈ isingTorus D s t K) :=
  ⟨isingTorus_monomialParametrisation.{u} D s t,
    fun σ _ hP => isingTorus_mem_polynomialClosure D σ hP,
    fun targets mem => exists_isingTorusListQuery D s t targets mem,
    fun σ Γ limits irreducible A A' hA hA' =>
      div_mem_isingTorus_of_isIrreducible D σ Γ limits irreducible A A' hA hA'⟩

end Torus

/-! ### Lemma 21.9 -/

section Characters

open SymPlGH.Structure.Characters SymPlGH.Structure.Grid
open scoped BigOperators

/-- **Lemma 21.9 (the character form)**, as printed. The matrix `⊗_j (α_j I + β_j J)` (`spanTable`) is
diagonal in the characters `χ_h`, with the eigenvalue `∏_j (α_j + 2 [h_j = 0] β_j)`
(`walshEigen`); so its nonzero eigenvalues are indexed by a product of subsets of `𝔽₂`, the
eigenvalue at `h` being nonzero exactly when each factor is; and if such a matrix, times a
scalar, equals `f(s) g(u)` with `g ≠ 0` (for instance `g = conj f'` with `f' ≠ 0`), then `f` is
a multiple of one character. -/
theorem lemma_21_9_printed {K : Type} [Field K] {e : ℕ} (α β : Fin e → K) :
    (∀ (s : Word e) (h : Fin e → Bool),
      ∑ u, spanTable α β s u * chi h u = walshEigen α β h * chi h s) ∧
    (∀ h : Fin e → Bool, walshEigen α β h ≠ 0 ↔ ∀ j, localEigen (α j) (β j) (h j) ≠ 0) ∧
    ([CharZero K] → ∀ (c₀ : K) (f g : Word e → K), (∀ s u, c₀ * spanTable α β s u = f s * g u) →
      g ≠ 0 → ∃ (h : Fin e → Bool) (c : K), ∀ s, f s = c * chi h s) :=
  ⟨fun s h => spanTable_walsh α β s h, fun h => walshEigen_ne_zero_iff α β h,
    fun c₀ f g hZ hg => rankOne_character c₀ α β f g hZ hg⟩

end Characters

/-! ### Lemma 22.3 -/

section Boxes

open MvPolynomial

/-- **Lemma 22.3 (identities on a rational box)**, as printed. Every nonempty open set of `ℂ^T` contains a
rational box: sets `re t`, `im t` of rational numbers, all infinite, with every point
`u + i v`, `u t ∈ re t`, `v t ∈ im t`, in the set; and a polynomial identity in `z` and
`conj z` that holds on a box (products of infinite sets of real and of imaginary parts) holds as
an identity of polynomials, that is, with independent variables `z` and `w` in place of `z` and
`conj z`. -/
theorem lemma_22_3_printed :
    (∀ {T : Type} [Fintype T] {U : Set (T → ℂ)}, IsOpen U → ∀ {z₀ : T → ℂ}, z₀ ∈ U →
      ∃ (re im : T → Set ℝ), (∀ t, (re t).Infinite) ∧ (∀ t, (im t).Infinite) ∧
        (∀ t, re t ⊆ Set.range ((↑) : ℚ → ℝ)) ∧ (∀ t, im t ⊆ Set.range ((↑) : ℚ → ℝ)) ∧
        (∀ t, 0 ∉ re t) ∧
        ∀ u v : T → ℝ, (∀ t, u t ∈ re t) → (∀ t, v t ∈ im t) →
          (fun t => (u t : ℂ) + Complex.I * (v t : ℂ)) ∈ U) ∧
    (∀ {ι : Type} (P Q : MvPolynomial (ι ⊕ ι) ℂ) (real imag : ι → Set ℝ),
      (∀ j, (real j).Infinite) → (∀ j, (imag j).Infinite) →
      (∀ u v : ι → ℝ, (∀ j, u j ∈ real j) → (∀ j, v j ∈ imag j) →
        let z (j : ι) := (u j : ℂ) + Complex.I * (v j : ℂ)
        eval (Sum.elim z (star ∘ z)) P = eval (Sum.elim z (star ∘ z)) Q) →
      P = Q) :=
  ⟨fun openU _ inside => SymPlGH.exists_rationalComplexBox_of_isOpen openU inside,
    fun P Q real imag hr hi reads =>
      SymPlGH.mvPolynomial_eq_of_eval_conjugate_box P Q real imag hr hi reads⟩

end Boxes

end SymPlGH.Paper.PrintedFirstD
