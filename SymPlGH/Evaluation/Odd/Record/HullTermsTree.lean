module

public import SymPlGH.Evaluation.Odd.Record.HullTerms
public import SymPlGH.Evaluation.Odd.Record.HullTreeGroups
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocksFlat
public import SymPlGH.Evaluation.Odd.Record.BendingShape
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotLabelMoves

/-!
# The term of a tree state factors through the interval of every group

See Section 15.

`HullFact t ℓ lo len`: the term of a tree state without grows factors as the term of a tree state without grows on the
interval `[lo, lo + len)` of its word, put in the gap between the outer words, after a right-linear map. Every group
of the vertices of a tree state without grows has this factorization at its hull (`hullFact_of_flat`): a state is its
own interval; a later operation outside the interval exchanges with it, the operation on the left moved by the twist of
the one on the right (`step_left`, `step_right`); an operation inside the interval extends the interval term
(`step_inside`); a juxtaposition keeps the factor in its gap (`step_jux_left`, `step_jux_right`); inconsistent labels
give the zero term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The term of a tree state factors through an interval**: the term of a tree state without grows on the
interval `[lo, lo + len)`, put in the gap between the outer words, after a right-linear map. -/
def HullFact {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (lo len : ℕ) : Prop :=
  ∃ (a₁ M a₂ : List (Fin R.letters)) (tb : Expr R.signature [] M) (ℓb : Expr.Labels R.Perms R.readerCount tb)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)),
    IsFlatTreeState tb ∧ a₁.length = lo ∧ M.length = len ∧ a₁ ++ M ++ a₂ = w ∧ R.OLin laws y ∧
      HEq (termOf R laws t ℓ) (ocomp laws (gapIns laws a₁ a₂ (termOf R laws tb ℓb)) y)

variable {laws}

/-! ## Terms -/

/-- The term of an expression is twisted by its top label at the unit. -/
theorem twisted_termOf {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.Twisted laws (R.topLabel e ℓ) (atUnit (R.regAlgebra laws) (termOf R laws e ℓ)) :=
  fun x => R.term_twistedLeft laws e ℓ x

/-- The term of an expression with its reference moved is linear. -/
theorem olin_moveRef_termOf (x : R.Perms) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.OLin laws (R.moveRef x (termOf R laws e ℓ)) := by
  rw [← R.termOf_movedLabels laws x e ℓ]
  exact olin_termOf laws e _

/-- The zero map is linear. -/
theorem olin_zero {u v : List (Fin R.letters)} : R.OLin laws (0 : R.OMap u v) := by
  intro z
  have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap u v) = 0 := by
    ext p q
    simp [atUnit]
  rw [h0, Matrix.zero_mul, Matrix.mul_zero]

/-- The term of a consistent operation in a gap after a tree state. -/
theorem termOf_gap_of {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    (hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ) :
    termOf R laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ =
      ocomp laws (gapIns laws l r (termOf R laws c ℓ.2.2.2.1.2.2)) (termOf R laws s ℓ.2.1) := by
  rw [termOf_comp_of laws s _ ℓ hc, termOf_tensor_of laws _ _ ℓ.2.2 hc.2.1,
    termOf_tensor_of laws _ _ ℓ.2.2.2.1 hc.2.1.1, termOf_id_of laws l _ hc.2.1.1.1, termOf_id_of laws r _ hc.2.1.2.1]
  rfl

/-- **A zero term factors through every interval of its word.** -/
theorem hullFact_of_zero {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (h0 : termOf R laws t ℓ = 0) {a₁ M a₂ : List (Fin R.letters)}
    (tb : Expr R.signature [] M) (ℓb : Expr.Labels R.Perms R.readerCount tb) (htb : IsFlatTreeState tb)
    (hw : a₁ ++ M ++ a₂ = w) : HullFact laws t ℓ a₁.length M.length := by
  refine ⟨a₁, M, a₂, tb, ℓb, 0, htb, rfl, rfl, hw, olin_zero, ?_⟩
  rw [h0, ocomp_zero_right]
  subst hw
  exact HEq.rfl

/-- A left linear map inserted in the empty gap is the map. -/
theorem heq_gapIns_nil {u v : List (Fin R.letters)} (V : R.OMap u v) (hV : R.LeftLinear V) :
    HEq (gapIns laws [] [] V) V := by
  unfold gapIns
  rw [oid_nil_otensor laws V hV, otensor_oid_nil laws V hV]
  exact heq_ocast _ _ _

/-- A cast expression has labels with the cast term, consistent exactly when the original labels are. -/
theorem exists_labels_castExpr {u u' : List (Fin R.letters)} (hu : u = u') (e : Expr R.signature [] u)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    ∃ ℓ' : Expr.Labels R.Perms R.readerCount (castExpr rfl hu e),
      termOf R laws (castExpr rfl hu e) ℓ' = ocast R rfl hu (termOf R laws e ℓ) ∧
        (R.ConsistentNode laws (castExpr rfl hu e) ℓ' ↔ R.ConsistentNode laws e ℓ) := by
  subst hu
  exact ⟨ℓ, rfl, Iff.rfl⟩

/-! ## Splitting a word at an interval -/

/-- When `l ++ X` ends before `M` in `a₁ ++ M ++ a₂ = l ++ X ++ r`, the list `a₁` splits around `X`. -/
theorem split_left {α : Type} {a₁ M a₂ l X r : List α} (E : a₁ ++ M ++ a₂ = l ++ X ++ r)
    (h : l.length + X.length ≤ a₁.length) :
    a₁ = l ++ X ++ a₁.drop (l.length + X.length) ∧ r = a₁.drop (l.length + X.length) ++ M ++ a₂ := by
  have hn : (l ++ X).length = l.length + X.length := List.length_append
  have e1 := congrArg (List.take (l.length + X.length)) E
  have e2 := congrArg (List.drop (l.length + X.length)) E
  rw [List.append_assoc a₁ M a₂, List.take_append_of_le_length h, List.take_left' hn] at e1
  rw [List.append_assoc a₁ M a₂, List.drop_append_of_le_length h, List.drop_left' hn] at e2
  refine ⟨?_, by rw [← e2, List.append_assoc]⟩
  conv_lhs => rw [← List.take_append_drop (l.length + X.length) a₁]
  rw [e1]

/-- When `M` ends before `X` in `a₁ ++ M ++ a₂ = l ++ X ++ r`, the list `l` contains `M` and `a₂` splits around `X`.
-/
theorem split_right {α : Type} {a₁ M a₂ l X r : List α} (E : a₁ ++ M ++ a₂ = l ++ X ++ r)
    (h : a₁.length + M.length ≤ l.length) :
    l = a₁ ++ M ++ l.drop (a₁.length + M.length) ∧ a₂ = l.drop (a₁.length + M.length) ++ (X ++ r) := by
  have e1 := congrArg (List.take (a₁.length + M.length)) E
  have e2 := congrArg (List.drop (a₁.length + M.length)) E
  rw [List.take_left' (by simp), List.append_assoc l X r, List.take_append_of_le_length h] at e1
  rw [List.drop_left' (by simp), List.append_assoc l X r, List.drop_append_of_le_length h] at e2
  refine ⟨?_, e2⟩
  conv_lhs => rw [← List.take_append_drop (a₁.length + M.length) l]
  rw [e1]

/-- When `X` lies inside `M` in `a₁ ++ M ++ a₂ = l ++ X ++ r`, the list `M` splits around `X`. -/
theorem split_inside {α : Type} {a₁ M a₂ l X r : List α} (E : a₁ ++ M ++ a₂ = l ++ X ++ r)
    (h1 : a₁.length ≤ l.length) (h2 : l.length + X.length ≤ a₁.length + M.length) :
    l = a₁ ++ l.drop a₁.length ∧
      M = l.drop a₁.length ++ X ++ M.drop (l.length - a₁.length + X.length) ∧
        r = M.drop (l.length - a₁.length + X.length) ++ a₂ := by
  have hl : l = a₁ ++ l.drop a₁.length := by
    have e1 := congrArg (List.take a₁.length) E
    rw [List.append_assoc, List.take_left' rfl, List.append_assoc l X r,
      List.take_append_of_le_length h1] at e1
    conv_lhs => rw [← List.take_append_drop a₁.length l]
    rw [← e1]
  refine ⟨hl, ?_⟩
  set M₁ := l.drop a₁.length with hM₁
  have E' : M ++ a₂ = M₁ ++ X ++ r := by
    have e := E
    rw [hl, List.append_assoc, List.append_assoc a₁ M₁, List.append_assoc a₁] at e
    have := List.append_cancel_left e
    rw [this, List.append_assoc]
  have hlen1 : M₁.length = l.length - a₁.length := by simp [hM₁]
  have h3 : M₁.length + X.length ≤ M.length := by omega
  have e1 := congrArg (List.take (M₁.length + X.length)) E'
  have e2 := congrArg (List.drop (M₁.length + X.length)) E'
  rw [List.take_append_of_le_length h3, List.append_assoc M₁ X r, ← List.append_assoc,
    List.take_left' (by simp)] at e1
  rw [List.drop_append_of_le_length h3, List.append_assoc M₁ X r, ← List.append_assoc,
    List.drop_left' (by simp)] at e2
  rw [← hlen1]
  refine ⟨?_, e2.symm⟩
  conv_lhs => rw [← List.take_append_drop (M₁.length + X.length) M]
  rw [e1]

/-! ## The cases of the factorization -/

/-- **The whole word of a tree state without grows is an interval of its term.** -/
theorem hullFact_self {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (ht : IsFlatTreeState t) : HullFact laws t ℓ 0 w.length := by
  refine ⟨[], w, [], t, ℓ, oid laws [], ht, rfl, rfl, by simp, olin_oid [], ?_⟩
  have e : ocomp laws (gapIns laws [] [] (termOf R laws t ℓ)) (oid laws []) = gapIns laws [] [] (termOf R laws t ℓ) :=
    ocomp_oid_right laws _
  rw [e]
  exact (heq_gapIns_nil _ (R.term_leftLinear laws t ℓ)).symm

/-- A hull factorisation of the left factor gives one of the tensor product at the same window. -/
theorem hullFact_jux_left {w w' : List (Fin R.letters)} (s : Expr R.signature [] w) (s' : Expr R.signature [] w')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) {lo len : ℕ} (hf : HullFact laws s ℓ.2.1 lo len) :
    HullFact laws (Expr.tensor s s') ℓ lo len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hf
  have hw' : a₁ ++ M ++ (a₂ ++ w') = w ++ w' := by rw [← hw]; simp
  by_cases hc : R.ConsistentNode laws (Expr.tensor s s') ℓ
  · obtain ⟨y', hy', hT'⟩ := step_jux_left (termOf R laws tb ℓb) hw y hy (termOf R laws s ℓ.2.1) hT
      (termOf R laws s' ℓ.2.2) (olin_termOf laws s' _) (R.term_leftLinear laws s' _)
    refine ⟨a₁, M, a₂ ++ w', tb, ℓb, y', htb, h1, h2, hw', hy', ?_⟩
    rw [termOf_tensor_of laws s s' ℓ hc]
    exact hT'
  · have h := hullFact_of_zero (Expr.tensor s s') ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb htb hw'
    rwa [h1, h2] at h

/-- A hull factorisation of the right factor gives one of the tensor product at the moved window. -/
theorem hullFact_jux_right {w w' : List (Fin R.letters)} (s : Expr R.signature [] w) (s' : Expr R.signature [] w')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) {lo len : ℕ} (hf : HullFact laws s' ℓ.2.2 lo len) :
    HullFact laws (Expr.tensor s s') ℓ (w.length + lo) len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hf
  have hw' : (w ++ a₁) ++ M ++ a₂ = w ++ w' := by rw [← hw]; simp
  have hl : (w ++ a₁).length = w.length + lo := by rw [List.length_append, h1]
  by_cases hc : R.ConsistentNode laws (Expr.tensor s s') ℓ
  · obtain ⟨y', hy', hT'⟩ := step_jux_right (termOf R laws tb ℓb) (twisted_termOf tb ℓb) hw y hy
      (termOf R laws s' ℓ.2.2) hT (termOf R laws s ℓ.2.1) (olin_moveRef_termOf _ s _) (R.term_leftLinear laws s _)
    refine ⟨w ++ a₁, M, a₂, tb, ℓb, y', htb, hl, h2, hw', hy', ?_⟩
    rw [termOf_tensor_of laws s s' ℓ hc]
    exact hT'
  · have h := hullFact_of_zero (Expr.tensor s s') ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb htb hw'
    rwa [hl, h2] at h

/-- **An operation before an interval**: the interval keeps its term and moves by the change of length. -/
theorem hullFact_op_left {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    {lo len : ℕ} (hf : HullFact laws s ℓ.2.1 lo len) (hpos : l.length + Xi.length ≤ lo) :
    HullFact laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
      (lo - Xi.length + O.length) len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨ha₁, hr⟩ := split_left hw hpos
  set d := a₁.drop (l.length + Xi.length)
  have hl' : (l ++ O ++ d).length = a₁.length - Xi.length + O.length := by
    have := congrArg List.length ha₁
    simp only [List.length_append] at this ⊢
    omega
  have hw' : (l ++ O ++ d) ++ M ++ a₂ = l ++ O ++ r := by rw [hr]; simp
  by_cases hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
  · obtain ⟨y', hy', hT'⟩ := step_left (termOf R laws c ℓ.2.2.2.1.2.2) (termOf R laws tb ℓb)
      (olin_moveRef_termOf _ c _) (twisted_termOf tb ℓb) ha₁ hr y hy (termOf R laws s ℓ.2.1) hT
    refine ⟨l ++ O ++ d, M, a₂, tb, ℓb, y', htb, hl', rfl, hw', hy', ?_⟩
    rw [termOf_gap_of s c ℓ hc]
    exact hT'
  · have h := hullFact_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb htb hw'
    rwa [hl'] at h

/-- **An operation after an interval**: the interval keeps its place, its term moved by the twist of the
operation. -/
theorem hullFact_op_right {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    {lo len : ℕ} (hf : HullFact laws s ℓ.2.1 lo len) (hpos : lo + len ≤ l.length) :
    HullFact laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ lo len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨hl, ha₂⟩ := split_right hw hpos
  set c' := l.drop (a₁.length + M.length)
  have hw' : a₁ ++ M ++ (c' ++ (O ++ r)) = l ++ O ++ r := by
    conv_rhs => rw [hl]
    simp
  set ℓb' := VerificationInput.movedLabels (R.topLabel c ℓ.2.2.2.1.2.2) tb ℓb
  by_cases hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
  · obtain ⟨y', hy', hT'⟩ := step_right (termOf R laws c ℓ.2.2.2.1.2.2) (termOf R laws tb ℓb)
      (twisted_termOf c _) (olin_termOf laws c _) (olin_termOf laws tb ℓb) hl ha₂ y hy (termOf R laws s ℓ.2.1) hT
    refine ⟨a₁, M, c' ++ (O ++ r), tb, ℓb', y', htb, rfl, rfl, hw', hy', ?_⟩
    rw [termOf_gap_of s c ℓ hc, R.termOf_movedLabels laws]
    exact hT'
  · exact hullFact_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb' htb hw'

/-- **An operation inside an interval**: the interval term is extended by the operation. -/
theorem hullFact_op_inside {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    (hflat : ∀ {M₁ M₂ : List (Fin R.letters)} (tb : Expr R.signature [] (M₁ ++ Xi ++ M₂)), IsFlatTreeState tb →
      IsFlatTreeState (Expr.comp tb (Expr.tensor (Expr.tensor (Expr.id M₁) c) (Expr.id M₂))))
    {lo len : ℕ} (hf : HullFact laws s ℓ.2.1 lo len) (hpos1 : lo ≤ l.length)
    (hpos2 : l.length + Xi.length ≤ lo + len) :
    HullFact laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ lo
      (len - Xi.length + O.length) := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨hl, hM, hr⟩ := split_inside hw hpos1 hpos2
  set M₁ := l.drop a₁.length
  set M₂ := M.drop (l.length - a₁.length + Xi.length)
  obtain ⟨ℓcast, hcastT, hcastC⟩ := exists_labels_castExpr (laws := laws) hM tb ℓb
  set B' := Expr.tensor (Expr.tensor (Expr.id M₁) c) (Expr.id M₂) with hB'
  set tb' := Expr.comp (castExpr rfl hM tb) B' with htb'
  set ℓb' : Expr.Labels R.Perms R.readerCount tb' :=
    (R.topLabel B' ℓ.2.2 * R.topLabel (castExpr rfl hM tb) ℓcast, ℓcast, ℓ.2.2) with hℓb'
  have hflat' : IsFlatTreeState tb' := hflat _ (IsFlatTreeState.cast_cod hM htb)
  have hlen' : (M₁ ++ O ++ M₂).length = M.length - Xi.length + O.length := by
    have := congrArg List.length hM
    simp only [List.length_append] at this ⊢
    omega
  have hw' : a₁ ++ (M₁ ++ O ++ M₂) ++ a₂ = l ++ O ++ r := by
    conv_rhs => rw [hl, hr]
    simp
  by_cases hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
  · by_cases hcb : R.ConsistentNode laws tb ℓb
    · have hcb' : R.ConsistentNode laws tb' ℓb' := ⟨hcastC.mpr hcb, hc.2.1, rfl⟩
      have hT' := step_inside (termOf R laws c ℓ.2.2.2.1.2.2) (termOf R laws tb ℓb) (twisted_termOf c _)
        (olin_termOf laws tb ℓb) hM hl hr y (termOf R laws s ℓ.2.1) hT
      refine ⟨a₁, M₁ ++ O ++ M₂, a₂, tb', ℓb', y, hflat', rfl, hlen', hw', hy, ?_⟩
      rw [termOf_gap_of s c ℓ hc, termOf_gap_of (castExpr rfl hM tb) c ℓb' hcb', hcastT]
      exact hT'
    · have h0 : termOf R laws s ℓ.2.1 = 0 := by
        have e := hT
        rw [R.term_eq_zero_of_not_consistentNode laws tb ℓb hcb] at e
        have hz : gapIns laws a₁ a₂ (0 : R.OMap [] M) = 0 := by
          have h0 : atUnit (R.regAlgebra laws) (0 : R.OMap [] M) = 0 := by
            ext p q
            simp [atUnit]
          have hr0 : otensor laws (oid laws a₁) (0 : R.OMap [] M) = 0 := by
            ext p q
            simp [otensor, tensorNode, tensorConj, leftExtend, h0]
          unfold gapIns
          rw [hr0, otensor_zero_left]
        have hl0 : ∀ f : R.OMap [] (a₁ ++ [] ++ a₂), ocomp laws (0 : R.OMap (a₁ ++ [] ++ a₂) (a₁ ++ M ++ a₂)) f = 0 :=
          fun f => by
            ext p q
            simp [ocomp, compNode]
        rw [hz, hl0] at e
        have key : ∀ {W W' : List (Fin R.letters)} (hW : W = W') (f : R.OMap [] W'),
            HEq f (0 : R.OMap [] W) → f = 0 := by
          intro W W' hW f hf
          subst hW
          exact eq_of_heq hf
        exact key hw _ e
      have ht0 : termOf R laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ = 0 := by
        rw [termOf_gap_of s c ℓ hc, h0, ocomp_zero_right]
      have h := hullFact_of_zero _ ℓ ht0 tb' ℓb' hflat' hw'
      rwa [hlen'] at h
  · have h := hullFact_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb' ℓb' hflat' hw'
    rwa [hlen'] at h

/-- **A new state in a gap is an interval of the term.** -/
theorem hullFact_op_new {l r O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ [] ++ r))
    (c : Expr R.signature [] O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    (hcf : IsFlatTreeState c) :
    HullFact laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ l.length O.length := by
  by_cases hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
  · refine ⟨l, O, r, c, ℓ.2.2.2.1.2.2, termOf R laws s ℓ.2.1, hcf, rfl, rfl, rfl, olin_termOf laws s _, ?_⟩
    rw [termOf_gap_of s c ℓ hc]
  · exact hullFact_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) c ℓ.2.2.2.1.2.2 hcf rfl

/-! ## The factorization at the hull of every group -/

open HullProduct

/-- The first position of a mapped nonempty group is the image of its first position. -/
theorem lo_map_of_ne {f : ℕ → ℕ} {q : List ℕ} (hq : q ≠ []) : lo (q.map f) = f (lo q) :=
  headD_map f q hq

/-- The hull length of a mapped nonempty group is from the image of its first to the image of its last position. -/
theorem len_map_of_ne {f : ℕ → ℕ} {q : List ℕ} (hq : q ≠ []) :
    len (q.map f) = f (q.getLastD 0) + 1 - f (lo q) := by
  unfold len lo
  rw [getLastD_map f q hq, headD_map f q hq]

/-- The last position of a sorted group is its first position plus its hull length minus one. -/
theorem getLastD_eq_lo_len {q : List ℕ} (hs : q.Pairwise (· < ·)) :
    q.getLastD 0 = lo q + len q - 1 := by
  have := headD_le_getLastD q hs
  unfold len lo
  omega

/-- The hull of a sorted group has length at least one. -/
theorem one_le_len {q : List ℕ} (hs : q.Pairwise (· < ·)) : 1 ≤ len q := by
  have := headD_le_getLastD q hs
  unfold len
  omega

variable (act : R.Perms → Fin R.letters → ℕ → ℕ)

/-- **The term of a tree state without grows factors through the hull of every nonempty group of its vertices**
(Theorem 15.20: the subtree of a vertex is an actual map onto the interval of its external positions). -/
theorem hullFact_of_flat {w : List (Fin R.letters)} {t : Expr R.signature [] w} (ht : IsFlatTreeState t) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount t), ∀ x ∈ treeVertices act t ℓ, x.positions ≠ [] →
      HullFact laws t ℓ (lo x.positions) (len x.positions) := by
  induction ht with
  | state k h =>
    intro ℓ x hx hne
    obtain ⟨ℓ₀, he⟩ := treeVertices_cast act h (Expr.coupon k) ℓ
    rw [he] at hx
    simp only [treeVertices, List.mem_singleton] at hx
    subst hx
    rw [positions_freshVertex] at hne ⊢
    have hm : 0 < (R.signature.output k).length := by
      rcases Nat.eq_zero_or_pos (R.signature.output k).length with h0 | h0
      · exact absurd (by rw [h0]; rfl) hne
      · exact h0
    rw [lo_range' 0 _ hm, len_range' 0 _ hm]
    exact hullFact_self _ ℓ (IsFlatTreeState.state k h)
  | @insert l r s k h hs ih =>
    intro ℓ x hx hne
    obtain ⟨ℓB, he⟩ := stepVertices_cast act (treeVertices act s ℓ.2.1) ℓ.1 h (Expr.coupon k) ℓ.2.2
    change x ∈ stepVertices act (treeVertices act s ℓ.2.1) ℓ.1 _ ℓ.2.2 at hx
    rw [he, stepVertices_insert act _ _ k h] at hx
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hx
    rcases hx with ⟨x₀, hx₀, rfl⟩ | rfl
    · rw [positions_movePositions, positions_transportBefore] at hne ⊢
      have hne₀ : x₀.positions ≠ [] := fun h0 => hne (by rw [h0]; rfl)
      have hf : HullFact laws s ℓ.2.1 (lo x₀.positions) (len x₀.positions) := ih ℓ.2.1 x₀ hx₀ hne₀
      have hs₀ : x₀.positions.Pairwise (· < ·) :=
        (built_treeVertices act hs ℓ.2.1).sorted _ (List.mem_map_of_mem hx₀)
      have hlast := getLastD_eq_lo_len hs₀
      have h1 := one_le_len hs₀
      rw [lo_map_of_ne hne₀, len_map_of_ne hne₀, hlast]
      generalize lo x₀.positions = p at hf h1 ⊢
      generalize len x₀.positions = n at hf h1 ⊢
      by_cases hL : l.length ≤ p
      · have hL' : l.length ≤ p + n - 1 := by omega
        simp only [hL, hL', ↓reduceIte]
        rw [show p + n - 1 + (R.signature.output k).length + 1 - (p + (R.signature.output k).length) = n by omega]
        have e := hullFact_op_left s _ ℓ hf (by simpa using hL)
        simpa using e
      · by_cases hR : p + n ≤ l.length
        · have hq : ¬ l.length ≤ p + n - 1 := by omega
          simp only [hL, hq, ↓reduceIte]
          rw [show p + n - 1 + 1 - p = n by omega]
          exact hullFact_op_right s _ ℓ hf hR
        · have hq : l.length ≤ p + n - 1 := by omega
          simp only [hL, hq, ↓reduceIte]
          rw [show p + n - 1 + (R.signature.output k).length + 1 - p =
              n - ([] : List (Fin R.letters)).length + (R.signature.output k).length by
            simp only [List.length_nil]; omega]
          exact hullFact_op_inside s _ ℓ (fun tb htb => IsFlatTreeState.insert tb k h htb) hf (by omega)
            (by simp only [List.length_nil]; omega)
    · rw [positions_freshVertex] at hne ⊢
      have hm : 0 < (R.signature.output k).length := by
        rcases Nat.eq_zero_or_pos (R.signature.output k).length with h0 | h0
        · exact absurd (by rw [h0]; rfl) hne
        · exact h0
      rw [lo_range' _ _ hm, len_range' _ _ hm]
      exact hullFact_op_new s _ ℓ (IsFlatTreeState.state k h)
  | @read l r a s hs ih =>
    intro ℓ x hx hne
    change x ∈ (treeVertices act s ℓ.2.1).map (fun x => x.readAt l.length ℓ.2.2.2.1.2.2.2.val) at hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    rw [positions_readAt] at hne ⊢
    have hf := ih ℓ.2.1 x₀ hx₀ hne
    have hs₀ := (built_treeVertices act hs ℓ.2.1).sorted _ (List.mem_map_of_mem hx₀)
    have h1 := one_le_len hs₀
    generalize lo x₀.positions = p at hf h1 ⊢
    generalize len x₀.positions = n at hf h1 ⊢
    by_cases hL : l.length + 1 ≤ p
    · have e := hullFact_op_left s (Expr.read a) ℓ hf (by simpa using hL)
      rwa [show p - [a].length + [a].length = p by simp only [List.length_singleton]; omega] at e
    · by_cases hR : p + n ≤ l.length
      · exact hullFact_op_right s (Expr.read a) ℓ hf hR
      · have e := hullFact_op_inside s (Expr.read a) ℓ (fun tb htb => IsFlatTreeState.read tb htb) hf (by omega)
          (by simp only [List.length_singleton]; omega)
        rwa [show n - [a].length + [a].length = n by simp only [List.length_singleton]; omega] at e
  | @juxtapose w w' s s' hs hs' ih ih' =>
    intro ℓ x hx hne
    change x ∈ treeVertices act s ℓ.2.1 ++
      (treeVertices act s' ℓ.2.2).map (fun x => x.movePositions fun q => q + w.length) at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hullFact_jux_left s s' ℓ (ih ℓ.2.1 x hx hne)
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      rw [positions_movePositions] at hne ⊢
      have hne₀ : x₀.positions ≠ [] := fun h0 => hne (by rw [h0]; rfl)
      have hs₀ := (built_treeVertices act hs' ℓ.2.2).sorted _ (List.mem_map_of_mem hx₀)
      have hlast := getLastD_eq_lo_len hs₀
      have h1 := one_le_len hs₀
      have e := hullFact_jux_right s s' ℓ (ih' ℓ.2.2 x₀ hx₀ hne₀)
      rw [lo_map_of_ne hne₀, len_map_of_ne hne₀, hlast]
      generalize lo x₀.positions = p at e h1 ⊢
      generalize len x₀.positions = n at e h1 ⊢
      rw [show p + n - 1 + w.length + 1 - (p + w.length) = n by omega, Nat.add_comm p]
      exact e

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
