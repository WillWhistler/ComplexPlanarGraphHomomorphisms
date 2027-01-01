module

public import SymPlGH.Evaluation.Ordinary.Record.ProbeZeroPhys
public import SymPlGH.Evaluation.Ordinary.Record.RolesPinchClosed
public import SymPlGH.Paper.GadgetsNeutral

/-!
# Lemma 17.9 (vanishing; summands) as printed

* `RunEmptiable c l`: the list `l` can be emptied by removing, one after the other, runs of consecutive
  members of the remaining list, each nonempty run having at most as many members as the group has
  elements and members whose images under `c` multiply to one.
* `runEmptiable_iff`: in a finite commutative group, a list can be emptied in this way if and only if
  the product of its images is one (by the pigeonhole principle on the prefix products).
* `value_eq_zero_of_moment`: a graph with a vertex at whose degree the moment vector is zero has the
  value zero.
* `lemma_17_9_printed`: Lemma 17.9 as printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB2

open scoped BigOperators

/-! ### Emptying a list by runs -/

section Runs

variable {α G : Type} [CommGroup G] (c : α → G)

/-- A list can be emptied by removing, one after the other, runs of consecutive members of the
remaining list, each nonempty, of at most `Nat.card G` members, with images multiplying to one. -/
inductive RunEmptiable : List α → Prop
  | nil : RunEmptiable []
  | remove (a r b : List α) : r ≠ [] → (r.map c).prod = 1 → r.length ≤ Nat.card G →
      RunEmptiable (a ++ b) → RunEmptiable (a ++ r ++ b)

theorem RunEmptiable.prod_eq_one {l : List α} (h : RunEmptiable c l) : (l.map c).prod = 1 := by
  induction h with
  | nil => simp
  | remove a r b _ hr _ _ ih =>
    simp only [List.map_append, List.prod_append] at ih ⊢
    rw [hr, mul_one, ih]

theorem runEmptiable_of_prod_eq_one [Finite G] :
    ∀ (n : ℕ) (l : List α), l.length = n → (l.map c).prod = 1 → RunEmptiable c l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hprod
    by_cases hshort : l.length ≤ Nat.card G
    · by_cases h0 : l = []
      · subst h0; exact RunEmptiable.nil
      · have e : l = [] ++ l ++ [] := by simp
        rw [e]
        exact RunEmptiable.remove [] l [] h0 hprod hshort (by simpa using RunEmptiable.nil)
    · push Not at hshort
      let := Fintype.ofFinite G
      have hcard : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
      let f : Fin (Fintype.card G + 1) → G := fun i => ((l.take i).map c).prod
      obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
      have key : ∀ i j : Fin (Fintype.card G + 1), (i : ℕ) < j → f i = f j → RunEmptiable c l := by
        intro i j hlt hfe
        have hj : (j : ℕ) ≤ Nat.card G := by rw [← hcard]; exact Nat.lt_succ_iff.mp j.2
        have hjl : (j : ℕ) ≤ l.length := by omega
        set a := l.take i with ha
        set r := (l.drop i).take (j - i) with hr
        set b := l.drop j with hb
        have hsplit : l = a ++ r ++ b := by
          have h1 : (l.drop i).drop (j - i) = l.drop j := by
            rw [List.drop_drop]; congr 1; omega
          rw [List.append_assoc, hb, ← h1, hr, List.take_append_drop, ha, List.take_append_drop]
        have hrlen : r.length = j - i := by
          rw [hr, List.length_take, List.length_drop]; omega
        have halen : a.length = i := by
          rw [ha, List.length_take]; omega
        have htake : l.take j = a ++ r := by
          conv_lhs => rw [hsplit]
          rw [List.append_assoc, List.take_append, halen, List.take_of_length_le (by omega),
            List.append_cancel_left_eq, List.take_append, hrlen,
            List.take_of_length_le (by omega)]
          have : (j : ℕ) - i - (j - i) = 0 := by omega
          rw [this, List.take_zero, List.append_nil]
        have hr1 : (r.map c).prod = 1 := by
          have e : f j = f i * (r.map c).prod := by
            simp only [f]
            rw [htake, List.map_append, List.prod_append]
          rw [← hfe] at e
          exact mul_eq_left.mp e.symm
        have hab : ((a ++ b).map c).prod = 1 := by
          have h2 := hprod
          rw [hsplit] at h2
          simp only [List.map_append, List.prod_append, hr1, mul_one] at h2 ⊢
          exact h2
        rw [hsplit]
        refine RunEmptiable.remove a r b ?_ hr1 (by omega) ?_
        · intro h0
          have := congrArg List.length h0
          rw [hrlen] at this
          simp at this
          omega
        · have hlen := congrArg List.length hsplit
          simp only [List.length_append] at hlen
          exact ih (a ++ b).length (by rw [List.length_append]; omega) (a ++ b) rfl hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact key i j h hf
      · exact key j i h hf.symm

/-- **A list can be emptied by runs** if and only if the product of its images is one. -/
theorem runEmptiable_iff [Finite G] (l : List α) : RunEmptiable c l ↔ (l.map c).prod = 1 :=
  ⟨fun h => h.prod_eq_one c, runEmptiable_of_prod_eq_one c l.length l rfl⟩

end Runs

/-! ### A moment vector that is zero -/

section Moment

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper SymPlGH.Paper.TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M}

open scoped Classical in
theorem gadgetValue_eq_zero_of_moment {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (v : V) (hv : ∀ a, T.moment a (vertexDegree G (.inr v)) = 0)
    (x : Fin n → Fin q) : gadgetValue (Matrix.of M) G x = 0 := by
  rw [T.gadgetValue_eq_classValue]
  convert mul_zero _
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (hv _), zero_mul]

open scoped Classical in
theorem closedValue_eq_zero_of_moment {W E : Type} [Fintype W] [Fintype E] (G : MultiGraph W E) (w : W)
    (hw : ∀ a, T.moment a (vertexDegree G w) = 0) :
    ∑ σ : W → Fin q, ∏ e, M (σ (G.src e)) (σ (G.dst e)) = 0 := by
  have := gadgetValue_eq_zero_of_moment (T := T) (closedGadget G) w
    (by rwa [vertexDegree_closedGadget]) Fin.elim0
  rw [← this]
  rfl

/-- **A zero moment vector gives the value zero**: if the moments of a twinned Hadamard matrix vanish
at every class at the degree of some vertex of a plane graph, the value of the graph is zero. -/
theorem value_eq_zero_of_moment {q : ℕ} (P : Presentation q) (T : TwinnedHadamard P.denotation.table)
    (input : PlaneGraphInput) (h : input.val.Valid) (w : Fin input.val.vertices)
    (hw : ∀ a, T.moment a (vertexDegree (input.val.toGraph h) w) = 0) : value P input = 0 := by
  apply P.field.intoQbar.injective
  rw [map_zero, ← closedValue_eq_zero_of_moment (T := T) (input.val.toGraph h) w hw]
  unfold value
  rw [map_sum]
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun σ _ => ?_
  rw [map_prod]
  rfl

end Moment

/-! ### Lemma 17.9 -/

section Vanishing

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Paper

/-- **Lemma 17.9 (vanishing; summands)**, as printed. If the moment vector at the degree of some vertex of a
plane graph is zero, its value is zero. On an ordinary sheet with unit diagonal, scale one and finite
type, with an odd residue `r₀` below the period at which a moment does not vanish: for every connected
plane graph with an edge, read by a correct plane tree code, if the composite of the translations of
the moment vectors of its vertices (the lines consumed by the code, in any order: the group of
translations is commutative) is not the identity, the value is zero; and otherwise (for every list of
moment vectors whose translations compose to the identity) the list can be emptied by removing, one
after the other, runs of consecutive members of the remaining list, each with at most as many members
as the group of translations has elements and with translations composing to the identity. -/
theorem lemma_17_9_printed_core :
    -- a zero moment vector
    (∀ {q : ℕ} (P : Presentation q) (T : TwinnedHadamard P.denotation.table) (input : PlaneGraphInput)
      (h : input.val.Valid) (w : Fin input.val.vertices),
      (∀ a, T.moment a (vertexDegree (input.val.toGraph h) w) = 0) → value P input = 0) ∧
    -- the translations, and the runs
    (∀ {q : ℕ} (P : Presentation q)
      (Lf : SymPlGH.Assembly.OrdinaryLift fun x y =>
        P.field.complexEmbedding (Matrix.of P.interaction.table x y))
      (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
      (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
      {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0),
      letI := lineProbeCommGroup P Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀
      (∀ (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode),
        (∀ G : NonemptyConnectedPublicGraphInput,
          PlaneTreeCorrectOn (farOne G.val.val.val.edges)
            ((List.range G.val.val.val.vertices).map fun i => (false, i))
            G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G)) →
        ∀ G', chargeOf (lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀)
            (consumedLines Lf.toPeriodicLift.period_pos (code G').2.1) ≠ 1 →
          value P G'.val.val = 0) ∧
      (∀ l : List (LineLetter Lf.period),
        chargeOf (lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀) l = 1 →
          RunEmptiable (lineProbeChargeOf Lf hdiag scale frt hr₀ hrh₀ hW₀) l)) := by
  refine ⟨fun P T input h w hw => value_eq_zero_of_moment P T input h w hw,
    fun P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ => ?_⟩
  let := lineProbeCommGroup P Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀
  have : Finite (lineProbeGroup Lf hdiag scale frt (N := Lf.period) hr₀ hrh₀ hW₀) :=
    lineProbeGroup_finite_lift Lf hdiag scale frt hr₀ hrh₀ hW₀
  refine ⟨fun code hcode => hzero_probeCharge_of_roles P Lf hdiag scale frt hr₀ hrh₀ hW₀
    Lf.toPeriodicLift.period_pos (lift_period_even Lf) (lift_rowPhase_pow_period Lf) code hcode
    (rolesPass_pinch_lift P Lf hdiag scale frt hr₀ hrh₀ hW₀), fun l hl => ?_⟩
  exact runEmptiable_of_prod_eq_one _ l.length l rfl hl

end Vanishing

end SymPlGH.Paper.PrintedFirstB2
