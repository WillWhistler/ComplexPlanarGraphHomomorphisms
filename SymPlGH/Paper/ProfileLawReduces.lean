module

public import SymPlGH.Paper.FormHardnessMultiplicitiesSorted

/-!
# The block without magnitudes reduces to the block (Lemma 20.5)

Lemma 20.5 of the paper: if the profile law holds, the problem of the block
without magnitudes `B̂` reduces to that of `B`; it is in `FP` if that of `B` is,
and the problem of `B` is `#P`-hard if that of `B̂` is.

Both consequences are proved here for the block without magnitudes with any
admissible multiplicities, in both modes: the ordinary mode (the problem
`Pl-GH` of a symmetric matrix) and the sorted mode (the bipartite problem, read
through the symmetric block). The reductions are those of the reverse direction
of the lift: the lift with admissible multiplicities is computed from the
declared lift by one query; the declared lift is a specialization of its raised
copy; the raised copy is computed by one query from the raised block at a
regular base; and the raised block is a specialization of the block. A
zero-preserving specialization carries a polynomial-time algorithm forward, and
each query carries one backward.

* `OrdinaryLift.Input.fp_liftWith_of_fp`, `OrdinaryLift.Input.liftWith_reduces`;
* `SortedLift.Input.fp_liftWith_of_fp`, `SortedLift.Input.liftWith_reduces`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure.Tools
open SymPlGH.Paper.FormHardness
open scoped BigOperators Classical

variable {q : ℕ} (I : Input q)

/-- A polynomial-time algorithm depends only on the value function. -/
theorem hasPolynomialTimeAlgorithm_of_value_eq {r : ℕ} (F : ExactFieldPresentation)
    (M : SymmetricInteraction F.K q) (N : SymmetricInteraction F.K r)
    (same : SymPlGH.GHStatement.value (⟨F, M⟩ : Presentation q) =
      SymPlGH.GHStatement.value (⟨F, N⟩ : Presentation r))
    (fp : SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (⟨F, N⟩ : Presentation r)) :
    SymPlGH.GHStatement.HasPolynomialTimeAlgorithm (⟨F, M⟩ : Presentation q) := by
  unfold SymPlGH.GHStatement.HasPolynomialTimeAlgorithm at fp ⊢
  rw [same]
  exact fp

/-- Polynomial time passes from the block to its declared lift (the reverse
chain of the lift, read for algorithms). -/
theorem fp_lift_of_fp (fp : HasPolynomialTimeAlgorithm I.P) : HasPolynomialTimeAlgorithm I.lift := by
  let s := I.s0
  -- the block to its raised copy
  have step4 : HasPolynomialTimeAlgorithm (I.P' s) :=
    (specialization_transfers I.P (I.raised s) (I.raised_special s)).1 fp
  have same' : SymPlGH.GHStatement.value (I.P' s) =
      SymPlGH.GHStatement.value ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) := by
    funext input
    exact value_eq_amplitudeWithLevelPresentation (I.P' s) (I.data' s).level (I.data' s).torsion
      (I.data' s).base (I.data' s).amplitude_factor input
  have step3 : HasPolynomialTimeAlgorithm
      ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) :=
    hasPolynomialTimeAlgorithm_of_value_eq I.P.field _ (I.raised s) same'.symm step4
  -- the query from the lift of the raised block to the regularized block
  have step2 : HasPolynomialTimeAlgorithm ((I.data' s).presentation (I.P' s)) :=
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _
      ((I.data' s).toRegularizedFiniteQuery (I.P' s) (I.data' s).base I.regular) step3
  -- relabelling to the raised copy of the lift
  have same : SymPlGH.GHStatement.value ({ I.lift with interaction := I.raisedLift s } :
      Presentation I.N) = SymPlGH.GHStatement.value ((I.data' s).presentation (I.P' s)) := by
    funext input
    exact value_eq_of_matrix_relabel { I.lift with interaction := I.raisedLift s }
      ((I.data' s).presentation (I.P' s)).interaction (I.relabel s) (I.raisedLift_relabel s) input
  have step1 : HasPolynomialTimeAlgorithm ({ I.lift with interaction := I.raisedLift s } :
      Presentation I.N) :=
    hasPolynomialTimeAlgorithm_of_value_eq I.P.field _ _ same step2
  exact (specialization_transfers { I.lift with interaction := I.raisedLift s } I.lift.interaction
    (specialization_unscaled I.liftEntries_norm I.liftModuli_pos s)).1 step1

variable (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν)

/-- Polynomial time passes from the block to its block without magnitudes with
any admissible multiplicities. -/
theorem fp_liftWith_of_fp (fp : HasPolynomialTimeAlgorithm I.P) :
    HasPolynomialTimeAlgorithm (I.liftWith ν hν) :=
  hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _
    (swapQuery I.P (I.dataWith ν hν).level (I.dataWith ν hν).torsion I.h I.h_pos I.p
      (I.dataWith ν hν).phase (I.dataWith ν hν).profile_factor ν I.ν I.admissible)
    (I.fp_lift_of_fp fp)

/-- **Lemma 20.5, ordinary mode.** If the profile law holds, the problem of the
block without magnitudes `B̂` (with any admissible multiplicities) reduces to
that of `B`: it is in `FP` if that of `B` is, and the problem of `B` is
`#P`-hard if that of `B̂` is. -/
theorem liftWith_reduces :
    (HasPolynomialTimeAlgorithm I.P → HasPolynomialTimeAlgorithm (I.liftWith ν hν)) ∧
      (IsTuringHard (I.liftWith ν hν) → IsTuringHard I.P) :=
  ⟨I.fp_liftWith_of_fp ν hν, I.hard_of_liftWith ν hν⟩

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open SymPlGH.Structure.Tools
open scoped BigOperators Classical

variable {l r : ℕ} (I : Input l r) (k : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial time passes from the edge to its declared lift (the reverse
chain of the lift, read for algorithms). -/
theorem fp_lift_of_fp (fp : HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2) :
    HasPolynomialTimeAlgorithm (I.lift k).member.2 := by
  obtain ⟨NL, hNL⟩ := I.rows.exists_regular_power I.H
  obtain ⟨NR, hNR⟩ := I.cols.exists_regular_power I.H
  let s := max NL NR
  have regularL := I.rows.regular I.dvd_l I.H_pos hNL s (le_max_left _ _)
  have regularR := I.cols.regular I.dvd_r I.H_pos hNR s (le_max_right _ _)
  -- the edge to its raised copy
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
  have step3 : HasPolynomialTimeAlgorithm
      (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation :=
    (specialization_transfers (unmarkedPresentation I.F I.B).symmetricBlockPresentation
      (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction special').1 fp
  rw [← I.paired_eq s] at step3
  -- the query from the raised lift to the raised edge
  have step2 : HasPolynomialTimeAlgorithm (I.liftPres k s).symmetricBlockPresentation :=
    hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _ (I.reverseQuery k s regularL regularR) step3
  -- the raised lift to the lift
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
    show IsZeroPreservingSpecialization _ (fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
    exact specialization_unscaled_nonneg (ι := I.F.complexEmbedding)
      (e := fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
      (ρ := fun p : Fin _ × Fin _ => symmetricBlock (I.modQ k) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (t : I.F.K) (m : ℚ) => ‖I.F.complexEmbedding t‖ = (m : ℝ))
        (I.liftBlock k 0) (I.modQ k) (fun a b => I.norm_liftPres k a b) (by simp) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (_ : ℚ) (m : ℚ) => 0 ≤ m) (I.modQ k) (I.modQ k)
        (fun i j => I.modQ_nonneg k i j) le_rfl p.1 p.2) s
  exact (specialization_transfers (I.liftPres k s).symmetricBlockPresentation
    (I.liftPres k 0).symmetricBlockPresentation.interaction special).1 step2

variable (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)

/-- Polynomial time passes from the edge to its block without magnitudes with
any multiplicities on the two sides. -/
theorem fp_liftWith_of_fp (fp : HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2) :
    HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2 := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  have lift := I.fp_lift_of_fp k fp
  rw [I.lift_eq_liftWith k] at lift
  exact hasPolynomialTimeAlgorithm_of_publicFiniteQuery _ _
    (I.swapQuery νL _ νR _ (I.rows.admissible_at I.H k hk.1) (I.cols.admissible_at I.H k hk.2)) lift

/-- **Lemma 20.5, sorted mode.** If the profile law holds, the bipartite problem
of the block without magnitudes `B̂` (with any multiplicities on the two sides)
reduces to that of `B`: it is in `FP` if that of `B` is, and the problem of `B`
is `#P`-hard if that of `B̂` is. -/
theorem liftWith_reduces :
    (HasPolynomialTimeAlgorithm (EdgeProblem.sorted I.F I.B).member.2 →
        HasPolynomialTimeAlgorithm (I.liftWith νL νR).member.2) ∧
      (IsTuringHard (I.liftWith νL νR).member.2 →
        IsTuringHard (EdgeProblem.sorted I.F I.B).member.2) :=
  ⟨I.fp_liftWith_of_fp νL νR, I.hard_of_liftWith νL νR⟩

end SymPlGH.Structure.SortedLift.Input
