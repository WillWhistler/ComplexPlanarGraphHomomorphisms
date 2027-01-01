module

public import SymPlGH.Paper.ProfileLawReduces
public import SymPlGH.Paper.CellReduces
@[expose] public section

attribute [local simp] Function.swap

/-!
# The reductions of Lemma 20.5 and Theorem 25.5 as finite-query reductions

A `PublicFiniteQuery S T` is a costed polynomial-time reduction that computes
the value function of `S` with finitely many queries to that of `T`; from it,
polynomial time passes from `T` to `S` and hardness from `S` to `T`. This file
states the reductions of Lemma 20.5 and Theorem 25.5 in this form, in both
modes, together with the reductions back where they exist.

* `valueQuery`: two presentations over one field with the same value.
* Lemma 20.5, ordinary mode: `OrdinaryLift.Input.liftQuery`
  (the lift to the block), `OrdinaryLift.Input.liftWithQuery` (the block without
  magnitudes with any admissible multiplicities to the block) and
  `OrdinaryLift.Input.blockQuery` (the block to the block without magnitudes).
* Lemma 20.5, sorted mode: `SortedLift.Input.liftQuery`,
  `SortedLift.Input.liftWithQuery` (any multiplicities) and
  `SortedLift.Input.blockQuery` (admissible multiplicities).
* Theorem 25.5: `cellQuery_sorted`, `cellQuery_ordinary`, `cellQuery`: the cell
  at zero (the zero sheet) to the block.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- The query that asks for the value of the input itself. -/
def selfQuery {q : ℕ} (P : Presentation q) : PublicFiniteQuery P P :=
  (ProgramRecovery.toStructuredFiniteQuery
    { transformProgram := Program.identity publicInputBits.toFinEncoding
      recoverProgram := projectSecond publicInputBits.toFinEncoding
        (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      correct := fun _ => rfl } 0)

/-- Two presentations over one field with the same value function: one query
computes the first from the second. -/
theorem valueQuery {q m : ℕ} (P : Presentation q) (Q : Presentation m)
    (field : Q.field = P.field) (same : ∀ input, HEq (value Q input) (value P input)) :
    Nonempty (PublicFiniteQuery Q P) := by
  obtain ⟨fQ, iQ⟩ := Q
  obtain ⟨fP, iP⟩ := P
  dsimp only at field
  subst field
  have equal : value ⟨fQ, iQ⟩ = value ⟨fQ, iP⟩ := funext fun input => eq_of_heq (same input)
  unfold PublicFiniteQuery
  rw [equal]
  exact ⟨selfQuery (⟨fQ, iP⟩ : Presentation q)⟩

end SymPlGH.GHStatement

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Structure.Tools
open SymPlGH.Paper.FormHardness PlanarHom.Complexity
open scoped BigOperators Classical

variable {q : ℕ} (I : Input q)

/-- **The lift reduces to the block** (ordinary mode): the value of the declared
lift is computed by a finite-query reduction to the block. -/
theorem liftQuery : Nonempty (PublicFiniteQuery I.lift I.P) := by
  let s := I.s0
  have special1 := specialization_unscaled I.liftEntries_norm I.liftModuli_pos s
  let q1 : PublicFiniteQuery I.lift ({ I.lift with interaction := I.raisedLift s } : Presentation I.N) :=
    publicBinaryInterpolationFiniteQuery { I.lift with interaction := I.raisedLift s }
      I.lift.interaction (fun i j h => special1.1 (i, j) h)
      (hasProductMaps_of_specialization _ _ special1)
  have same : ∀ input, HEq (SymPlGH.GHStatement.value ({ I.lift with interaction := I.raisedLift s } :
      Presentation I.N) input) (SymPlGH.GHStatement.value ((I.data' s).presentation (I.P' s)) input) :=
    fun input => heq_of_eq (value_eq_of_matrix_relabel { I.lift with interaction := I.raisedLift s }
      ((I.data' s).presentation (I.P' s)).interaction (I.relabel s) (I.raisedLift_relabel s) input)
  obtain ⟨q2⟩ := valueQuery ((I.data' s).presentation (I.P' s))
    ({ I.lift with interaction := I.raisedLift s } : Presentation I.N) rfl same
  let q3 := (I.data' s).toRegularizedFiniteQuery (I.P' s) (I.data' s).base I.regular
  have same' : ∀ input, HEq (SymPlGH.GHStatement.value
      ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) input)
      (SymPlGH.GHStatement.value (I.P' s) input) := fun input =>
    heq_of_eq (value_eq_amplitudeWithLevelPresentation (I.P' s) (I.data' s).level
      (I.data' s).torsion (I.data' s).base (I.data' s).amplitude_factor input).symm
  obtain ⟨q4⟩ := valueQuery (I.P' s)
    ((I.data' s).regularizedPresentation (I.P' s) (I.data' s).base) rfl same'
  have special5 := I.raised_special s
  let q5 : PublicFiniteQuery (I.P' s) I.P :=
    publicBinaryInterpolationFiniteQuery I.P (I.raised s) (fun i j h => special5.1 (i, j) h)
      (hasProductMaps_of_specialization _ _ special5)
  exact ⟨q5.comp (q4.comp (q3.comp (q2.comp q1)))⟩

variable (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν)

/-- **Lemma 20.5 as a reduction** (ordinary mode): the block without magnitudes
with any admissible multiplicities reduces to the block. -/
theorem liftWithQuery : Nonempty (PublicFiniteQuery (I.liftWith ν hν) I.P) := by
  obtain ⟨lq⟩ := I.liftQuery
  exact ⟨lq.comp (swapQuery I.P (I.dataWith ν hν).level (I.dataWith ν hν).torsion I.h I.h_pos I.p
      (I.dataWith ν hν).phase (I.dataWith ν hν).profile_factor ν I.ν I.admissible)⟩

/-- The converse reduction (ordinary mode): the block reduces to its block
without magnitudes with any admissible multiplicities, by one query. -/
def blockQuery : PublicFiniteQuery I.P (I.liftWith ν hν) :=
  let D := I.dataWith ν hν
  zeroAwareScalarStructuredFiniteQuery I.P.field
    (degreeScalarProduct (twinQuotientPresentation I.P) (amplitudeProfileScalar I.h D.hh D.profile D.base))
    (degreeScalarProduct (twinQuotientPresentation I.P)
      (multiplicityProfileScalar I.h D.hh D.profile D.multiplicity))
    (amplitudeProfileScalar_product_publicFP _ I.h D.hh D.profile D.base)
    (multiplicityProfileScalar_product_publicFP _ I.h D.hh D.profile D.multiplicity)
    (SymPlGH.GHStatement.value I.P) (SymPlGH.GHStatement.value (D.presentation I.P))
    (D.value_recovery I.P)

end SymPlGH.Structure.OrdinaryLift.Input

namespace SymPlGH.Structure.SortedLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
open SymPlGH.Structure.Tools
open scoped BigOperators Classical

variable {l r : ℕ} (I : Input l r) (k : ℕ)

set_option backward.isDefEq.respectTransparency false in
/-- **The lift reduces to the edge** (sorted mode): the bipartite value of the
lift is computed by a finite-query reduction to the edge. -/
theorem liftQuery :
    Nonempty (PublicFiniteQuery (I.lift k).member.2 (EdgeProblem.sorted I.F I.B).member.2) := by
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
  let q1 : PublicFiniteQuery (I.lift k).member.2 (I.liftPres k s).symmetricBlockPresentation :=
    publicBinaryInterpolationFiniteQuery (I.liftPres k s).symmetricBlockPresentation
      (I.liftPres k 0).symmetricBlockPresentation.interaction (fun i j h => special.1 (i, j) h)
      (hasProductMaps_of_specialization _ _ special)
  let q2 := I.reverseQuery k s regularL regularR
  let q3 : PublicFiniteQuery (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation
      (EdgeProblem.sorted I.F I.B).member.2 :=
    publicBinaryInterpolationFiniteQuery (unmarkedPresentation I.F I.B).symmetricBlockPresentation
      (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction
      (fun i j h => special'.1 (i, j) h) (hasProductMaps_of_specialization _ _ special')
  rw [← I.paired_eq s] at q3
  exact ⟨q3.comp (q2.comp q1)⟩

variable (νL : Fin I.rows.n → ℕ) (νR : Fin I.cols.n → ℕ)

/-- **Lemma 20.5 as a reduction** (sorted mode): the block without magnitudes
with any multiplicities on the two sides reduces to the edge. -/
theorem liftWithQuery :
    Nonempty (PublicFiniteQuery (I.liftWith νL νR).member.2 (EdgeProblem.sorted I.F I.B).member.2) := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  obtain ⟨lq⟩ := I.liftQuery k
  rw [I.lift_eq_liftWith k] at lq
  exact ⟨lq.comp
    (I.swapQuery νL _ νR _ (I.rows.admissible_at I.H k hk.1) (I.cols.admissible_at I.H k hk.2))⟩

/-- The converse reduction (sorted mode): the edge reduces to its block without
magnitudes with admissible multiplicities on both sides. -/
theorem blockQuery (admissibleL : AdmissibleProfileMultiplicity (I.rows.p I.H) νL)
    (admissibleR : AdmissibleProfileMultiplicity (I.cols.p I.H) νR) :
    Nonempty (PublicFiniteQuery (EdgeProblem.sorted I.F I.B).member.2 (I.liftWith νL νR).member.2) := by
  obtain ⟨k, _, hk⟩ := I.exists_powerOK
  have tq := I.toLiftQuery k hk
  rw [I.lift_eq_liftWith k] at tq
  exact ⟨(I.swapQuery _ νL _ νR admissibleL admissibleR).comp tq⟩

end SymPlGH.Structure.SortedLift.Input

namespace SymPlGH.Structure

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.SheetSelector
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open SymPlGH.Assembly (EdgeProblem)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (leftDomainEquiv)
open scoped Classical BigOperators

variable {l r : ℕ} {A : Fin l → Fin r → ℂ}

set_option backward.isDefEq.respectTransparency false in
/-- The translation formula as a reduction: the block on the rows of word `0`
and the columns of word `0` reduces to the block on the rows of word `0` and
the columns of word `b`. -/
theorem translatedBlockQuery (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation A) (readA : ∀ x y, A x y = F.complexEmbedding (B x y)) (x0 : Fin l)
    (b : G.Axis → Bool) {m n0 nb : ℕ} (rows : Fin m ≃ {x // G.leftWord x = fun _ => false})
    (cols0 : Fin n0 ≃ {y // G.rightWord y = fun _ => false})
    (colsb : Fin nb ≃ {y // G.rightWord y = b}) :
    Nonempty (PublicFiniteQuery
      (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation
      (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation) := by
  obtain ⟨E⟩ := G.exists_exact F B readA x0
  obtain ⟨N, Npos, -, right, -, rp, -, rl⟩ := E.exists_periodic_laws
  let ι := E.ι
  let κ : E.L.K := ∏ j, if b j then E.axis j else 1
  have axisne (j : G.Axis) : E.axis j ≠ 0 := by
    intro h
    apply G.axis_ne_zero j
    rw [← E.axis_read j, h, map_zero]
  have κne : κ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
    split_ifs
    · exact axisne j
    · exact one_ne_zero
  let ε (d : ℕ) : E.L.K := exactSign (right d) b
  let eq := Fintype.equivFin G.Core
  let core' (a c : Fin (Fintype.card G.Core)) : E.L.K := E.core (eq.symm a) (eq.symm c)
  let P00 := unmarkedPresentation E.L fun i j => ι (B (rows i).val (cols0 j).val)
  let P0b := unmarkedPresentation E.L fun i j => ι (B (rows i).val (colsb j).val)
  have entry0b : (fun i j => ι (B (rows i).val (colsb j).val)) = fun i j =>
      E.scale * κ * E.leftPhase (rows i).val * E.rightPhase (colsb j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (colsb j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (colsb j).property]
    simp only [core', Equiv.symm_apply_apply, κ]
    have word : (∏ k, if false = b k then (1 : E.L.K) else E.axis k) =
        ∏ k, if b k then E.axis k else 1 :=
      Finset.prod_congr rfl fun k _ => by cases b k <;> simp
    rw [word]
    ring
  have entry00 : (fun i j => ι (B (rows i).val (cols0 j).val)) = fun i j =>
      E.scale * E.leftPhase (rows i).val * E.rightPhase (cols0 j).val *
        core' (eq (G.leftCore (rows i).val)) (eq (G.rightCore (cols0 j).val)) := by
    funext i j
    rw [E.entry B readA, (rows i).property, (cols0 j).property]
    simp only [core', Equiv.symm_apply_apply, ↓reduceIte, Finset.prod_const_one, mul_one]
  have identity (input : PlaneInput) : (show E.L.K from bareValue P0b input) =
      leftDegreeProduct (fun d => κ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P00 input) := by
    change Grid.sortedSum input (fun i j => ι (B (rows i).val (colsb j).val)) = _ *
      Grid.sortedSum input (fun i j => ι (B (rows i).val (cols0 j).val))
    rw [entry0b, entry00]
    refine sortedSum_translate input (fun i => eq (G.leftCore (rows i).val))
      (fun j => eq (G.rightCore (cols0 j).val)) (fun j => eq (G.rightCore (colsb j).val))
      (fun i => E.leftPhase (rows i).val) (fun j => E.rightPhase (cols0 j).val)
      (fun j => E.rightPhase (colsb j).val) E.scale κ core' ε fun a d => ?_
    have label (y : Fin r) : eq (G.rightCore y) = a ↔ G.rightCore y = eq.symm a :=
      ⟨fun h => by rw [← h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
    simp only [label]
    rw [sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase b colsb,
      sum_enumeration_eq_exactMoment G.rightCore G.rightWord E.rightPhase _ cols0, rl d, mul_comm]
  have hvalue (input : PlaneInput) : (show E.L.K from bareValue P00 input) =
      leftDegreeProduct (fun d => κ⁻¹ ^ d) input * rightDegreeProduct ε input *
        (show E.L.K from bareValue P0b input) := by
    rw [identity]
    have left : leftDegreeProduct (fun d => κ⁻¹ ^ d) input *
        leftDegreeProduct (fun d => κ ^ d) input = 1 := by
      unfold leftDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun v _ => by
        show κ⁻¹ ^ _ * κ ^ _ = 1
        rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ κne)]
    have rightSq : rightDegreeProduct ε input * rightDegreeProduct ε input = 1 := by
      unfold rightDegreeProduct
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ => exactSign_mul_self _ _
    linear_combination (-((show E.L.K from bareValue P00 input) * rightDegreeProduct ε input *
      rightDegreeProduct ε input)) * left - (show E.L.K from bareValue P00 input) * rightSq
  have hs : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) (fun d => κ⁻¹ ^ d) :=
    (residueProfileScalar_polytime E.L.planarHomBasis 1 Nat.one_pos (fun _ : Fin 1 => κ⁻¹)
      (fun _ _ => 1)).congr fun d => by
        simp [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor]
  have hu : FP BitEncoding.unaryNat (numberFieldEncoding E.L.planarHomBasis) ε :=
    (residueProfileScalar_polytime E.L.planarHomBasis N Npos (fun _ : Fin 1 => (1 : E.L.K))
      (fun r _ => exactSign (right r.val) b)).congr fun d => by
        simp only [residueProfileScalar, PlanarHom.RankOneEvaluationMachine.factor,
          Finset.univ_unique, Finset.sum_singleton, one_pow, mul_one, ε]
        rw [← rp d]
  let query := twoShoreDegreeFactorFiniteQuery E.L _ _ hs hu (bareValue P00) (bareValue P0b) hvalue
  let pub : PublicFiniteQuery P00.symmetricBlockPresentation P0b.symmetricBlockPresentation :=
    ((publicBlockForwardFiniteQuery P0b).comp (query.comp (publicBlockReverseFiniteQuery P00))).recodeValues
      (ghPublicAnswerReader E.L) (ghFieldAnswerToPublic E.L)
      (ghPublicAnswerReader_run E.L) (ghFieldAnswerToPublic_run E.L)
  -- the field changes
  let S00 := (unmarkedPresentation F fun i j => B (rows i).val (cols0 j).val).symmetricBlockPresentation
  let S0b := (unmarkedPresentation F fun i j => B (rows i).val (colsb j).val).symmetricBlockPresentation
  obtain ⟨ret, hleft, hret⟩ :=
    PlanarHom.FixedFieldEncodingTransport.exists_fp_leftInverse
      S00.field.planarHomBasis E.L.planarHomBasis ι.toLinearMap ι.injective
  have up : PublicFiniteQuery S00 (S00.mapField E.L ι) :=
    Presentation.originalToMapFieldFiniteQuery S00 E.L ι ret hleft hret
  have down : PublicFiniteQuery (S0b.mapField E.L ι) S0b :=
    Presentation.mapFieldToOriginalFiniteQuery S0b E.L ι
  have e00 : S00.mapField E.L ι = P00.symmetricBlockPresentation :=
    symmetricBlockPresentation_mapField F E.L ι _
  have e0b : S0b.mapField E.L ι = P0b.symmetricBlockPresentation :=
    symmetricBlockPresentation_mapField F E.L ι _
  have up' : PublicFiniteQuery S00 P00.symmetricBlockPresentation := e00 ▸ up
  have down' : PublicFiniteQuery P0b.symmetricBlockPresentation S0b := e0b ▸ down
  exact ⟨down'.comp (pub.comp up')⟩

set_option backward.isDefEq.respectTransparency false in
/-- With no word axes, the zero sheet reduces to the edge. -/
theorem zeroSheetQuery_sorted_noAxis (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (empty : IsEmpty G.Axis) :
    Nonempty (PublicFiniteQuery (EdgeProblem.zeroSheet (.sorted F B) G).member.2
      (EdgeProblem.sorted F B).member.2) := by
  let S : EdgeProblem := .sorted F B
  have leftAll (x : Fin l) : G.leftWord x = fun _ => false := funext fun j => empty.elim j
  have rightAll (y : Fin r) : G.rightWord y = fun _ => false := funext fun j => empty.elim j
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ Fin l :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv leftAll)
  let cols : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ Fin r :=
    (Fintype.equivFin _).symm.trans (Equiv.subtypeUnivEquiv rightAll)
  let Q := (unmarkedPresentation F fun i j =>
    B (EdgeProblem.zeroRow (S := S) G i) (EdgeProblem.zeroCol (S := S) G j)).symmetricBlockPresentation
  let P := (unmarkedPresentation F B).symmetricBlockPresentation
  let rename := finSumFinEquiv.symm.trans ((rows.sumCongr cols).trans finSumFinEquiv)
  have table (i j : Fin (EdgeProblem.zeroRowCount (S := S) G + EdgeProblem.zeroColCount (S := S) G)) :
      Q.field.intoQbar (Q.interaction.table i j) =
        P.field.intoQbar (P.interaction.table (rename i) (rename j)) := by
    obtain ⟨u, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective i
    obtain ⟨v, rfl⟩ := (finSumFinEquiv : _ ≃ _).surjective j
    change F.intoQbar (symmetricBlock _ (finSumFinEquiv u) (finSumFinEquiv v)) =
      F.intoQbar (symmetricBlock B (rename (finSumFinEquiv u)) (rename (finSumFinEquiv v)))
    simp only [rename, Equiv.trans_apply, Equiv.symm_apply_apply]
    rcases u with i | j <;> rcases v with i' | j' <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, symmetricBlock,
        Equiv.symm_apply_apply, map_zero] <;> rfl
  exact Presentation.nonempty_fieldRelabelFiniteQuery Q P rename table

set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 25.5 as a reduction, sorted mode**: the cell `(0, 0)` of a lifted
edge with a reduced presentation reduces to the edge. -/
theorem cellQuery_sorted (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (lifted : (EdgeProblem.sorted F B).Lifted) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (EdgeProblem.zeroSheet (.sorted F B) G).member.2
      (EdgeProblem.sorted F B).member.2) := by
  let S : EdgeProblem := .sorted F B
  by_cases empty : IsEmpty G.Axis
  · exact zeroSheetQuery_sorted_noAxis F B G empty
  obtain ⟨j0⟩ := not_isEmpty_iff.mp empty
  obtain ⟨hl, hr, live, rowUniform, colUniform, -⟩ := lifted
  let x0 : Fin l := ⟨0, hl⟩
  let y0 : Fin r := ⟨0, hr⟩
  have zeroFree (i : Fin l) (j : Fin r) : B i j ≠ 0 := fun h =>
    live i j (by simp [EdgeProblem.entry, h])
  have left_fibre := leftFibre_card G rowUniform x0
  have rightFibre := rightFibre_card G colUniform y0
  have tLpos : rowClassSize (EdgeProblem.entry S) x0 ≠ 0 := by
    rw [← left_fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have tRpos : rowClassSize (transposeTable (EdgeProblem.entry S)) y0 ≠ 0 := by
    rw [← rightFibre (G.rightCore y0) (G.rightWord y0)]
    exact (Finset.card_pos.mpr ⟨y0, by simp⟩).ne'
  have large : 1 < Fintype.card (crossDomains l r 0) := by
    rw [Fintype.card_congr (leftDomainEquiv l r).symm, Fintype.card_fin]
    obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore x0) (fun _ => false)
    obtain ⟨x', -, hx'⟩ := G.left_onto (G.leftCore x0) (fun _ => true)
    have ne : x ≠ x' := by
      intro e
      have := congrFun (hx.symm.trans ((congrArg G.leftWord e).trans hx')) j0
      exact Bool.false_ne_true this
    have hxl : (x : ℕ) < l := x.isLt
    have hxl' : (x' : ℕ) < l := x'.isLt
    by_contra small
    exact ne (Fin.ext (by omega))
  obtain ⟨b, dist, hdist, member⟩ := exists_crossProbe F B G (fun _ _ => rfl) reduced hl _ _
    left_fibre rightFibre tLpos tRpos
  obtain ⟨E, block, read, ⟨masked⟩⟩ := exists_paidCrossMask F B large dist member
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃ {x // G.leftWord x = fun _ => false} :=
    (Fintype.equivFin _).symm
  let cols0 : Fin (EdgeProblem.zeroColCount (S := S) G) ≃ {y // G.rightWord y = fun _ => false} :=
    (Fintype.equivFin _).symm
  let colsb : Fin (Fintype.card {y // G.rightWord y = b}) ≃ {y // G.rightWord y = b} :=
    (Fintype.equivFin _).symm
  obtain ⟨component⟩ := nonempty_matchedBlockQuery F B G x0 zeroFree b dist hdist E block read
    rows colsb
  obtain ⟨translated⟩ := translatedBlockQuery F B G (fun _ _ => rfl) x0 b rows cols0 colsb
  exact ⟨masked.comp (component.comp translated)⟩

/-- **Theorem 25.5 as a reduction, ordinary mode**: for a symmetric lifted edge
with a reduced ordinary presentation, the problem `Pl-GH` of the cell `(0, 0)`
reduces to that of the edge. -/
theorem cellQuery_ordinary {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (EdgeProblem.zeroSheet (.ordinary P) G).member.2 P) := by
  obtain ⟨base, positive, active, distance, zero, member⟩ :=
    SymPlGH.Assembly.ordinaryWordProbe P G lifted ordinary reduced
  have live : ∀ i j, P.interaction.table i j ≠ 0 := fun i j h =>
    lifted.2.2.1 i j (by simp [EdgeProblem.entry, h])
  obtain ⟨x, -, hx⟩ := G.left_onto (G.leftCore ⟨0, lifted.1⟩) (fun _ => false)
  obtain ⟨i0, -⟩ := EdgeProblem.zeroRow_onto (S := .ordinary P) G x hx
  let row := EdgeProblem.zeroRow (S := .ordinary P) G
  have injective := EdgeProblem.zeroRow_injective (S := .ordinary P) G
  have word := EdgeProblem.zeroRow_word (S := .ordinary P) G
  have onto := EdgeProblem.zeroRow_onto (S := .ordinary P) G
  let root := row i0
  let S := sheetColours P G.leftWord root
  have mem (x : Fin q) : x ∈ S ↔ G.leftWord x = fun _ => false := by
    rw [mem_sheetColours P G.leftWord root live x, word i0]
  obtain ⟨query⟩ := nonempty_selectedSheetQuery_of_sheetProbeClosure P G.leftWord live root
    distance zero base positive active member
  let e : Fin (EdgeProblem.zeroRowCount (S := .ordinary P) G) ≃ Fin (Fintype.card (SubsetColour q S)) :=
    (Equiv.ofBijective (fun i => (⟨row i, (mem _).mpr (word i)⟩ : SubsetColour q S))
      ⟨fun i j h => injective (by
        have hv := congrArg (fun z : SubsetColour q S => z.val) h
        exact hv), fun x => by
        obtain ⟨i, hi⟩ := onto x.1 ((mem _).mp x.2)
        exact ⟨i, Subtype.ext hi⟩⟩).trans (subsetIndexEquiv S).symm
  have embed (i : Fin (EdgeProblem.zeroRowCount (S := .ordinary P) G)) :
      subsetColourEmbedding S (e i) = row i := by
    change ((subsetIndexEquiv S) ((subsetIndexEquiv S).symm _)).val = row i
    rw [Equiv.apply_symm_apply]
    rfl
  have hsame : ∀ input, SymPlGH.GHStatement.value (selectedSheet P G.leftWord root) input =
      SymPlGH.GHStatement.value (EdgeProblem.zeroSheet (.ordinary P) G).member.2 input := by
    intro input
    let g := input.val.toGraph (Classical.choose input.property)
    change Grid.homSum g (fun a b => P.interaction.table (subsetColourEmbedding S a)
        (subsetColourEmbedding S b)) = Grid.homSum g (fun i j => P.interaction.table (row i) (row j))
    rw [← Grid.homSum_equiv g e]
    simp only [embed]
  obtain ⟨same⟩ := valueQuery (selectedSheet P G.leftWord root)
    (EdgeProblem.zeroSheet (.ordinary P) G).member.2 rfl (fun input => (heq_of_eq (hsame input)).symm)
  exact ⟨query.comp same⟩

/-- **Theorem 25.5 as a reduction**, both modes: for a lifted edge and a reduced
presentation in its mode, the cell `(0, 0)` (the zero sheet) reduces to the
edge by a finite-query reduction. -/
theorem cellQuery (D : EdgeProblem) (G : GridPresentation D.entry) (lifted : D.Lifted)
    (mode : D.InMode G) (reduced : G.Reduced) :
    Nonempty (PublicFiniteQuery (D.zeroSheet G).member.2 D.member.2) := by
  cases D with
  | ordinary P => exact cellQuery_ordinary P G lifted mode reduced
  | sorted F B => exact cellQuery_sorted F B G lifted reduced

end SymPlGH.Structure
