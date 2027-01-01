module

public import SymPlGH.Paper.Section15Theorem1520TreeMaps
public import SymPlGH.Evaluation.Odd.Record.HullTermsTree

/-!
# The clusters of a tree map and the interval of every subtree (Theorem 15.20, Steps 1 and 3)

The clusters of a tree of realisable nodes (`PrintedTree.clusters`) are a built family on its word
(`PrintedTree.built`; the nonempty ones too, `PrintedTree.built_filter`): the points of every subtree are an interval
(Step 1).

The term of the tree factors through the hull of every nonempty cluster: it is the term of a state on the interval
`[lo, lo + len)` (the subtree hanging from the edge above the node, a state of any shape), put in the gap between the
outer words, after a linear map (`HullFactAny`, `printedTree_hullFactAny`), and the readers at every position keep
the factorization (`printedTree_hullFactAny_readAll`). This is the factorization `u = (1 ⊗ f ⊗ 1) u'` of Step 1 that
Step 3 uses.

* `PrintedTree.built`, `PrintedTree.built_filter`: the clusters are a built family on the word;
* `HullFactAny`, `printedTree_hullFactAny`, `printedTree_hullFactAny_readAll`: the factorization of the term through
  the hull of every nonempty cluster.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.Bend
open SymPlGH.Evaluation.Odd.Record.HullProduct
open PlanarCounting.Statement (ExactFieldPresentation)

section Clusters

variable {n : ℕ} {S : CouponSignature n} {N : ℕ}

/-- **The nonempty groups of a built family are a built family.** -/
theorem built_filter_ne_nil : ∀ {m : ℕ} {ps : List (List ℕ)}, Built m ps →
    Built m (ps.filter fun q => decide (0 < q.length))
  | _, _, .nil => Built.nil
  | _, _, .ins (n := m) (ps := ps) l k hl hB => by
    have ih := built_filter_ne_nil hB
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have e : ps.map (List.map (gapMove l 0)) = ps := by
        refine (List.map_congr_left fun q _ => ?_).trans (List.map_id _)
        refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
        simp [gapMove]
      rw [e, List.filter_append]
      simpa using ih
    · have h := Built.ins l k hl ih
      rw [List.filter_append, List.filter_map]
      have e : ((fun q : List ℕ => decide (0 < q.length)) ∘ List.map (gapMove l k)) =
          fun q => decide (0 < q.length) := funext fun q => by simp
      rw [e]
      have e2 : [List.range' l k].filter (fun q => decide (0 < q.length)) = [List.range' l k] := by
        simp [hk]
      rw [e2]
      exact h

/-- The cluster of an inserted node is the interval of the gap. -/
theorem map_range_add (l m : ℕ) : (List.range m).map (l + ·) = List.range' l m :=
  List.range'_eq_map_range.symm

/-- **The clusters of a tree are a built family on its word** (Step 1: the points of every subtree are an
interval). -/
theorem PrintedTree.built : ∀ {w : List (Fin n)} (t : PrintedTree S N w), Built w.length t.clusters
  | _, .node (w := w) _ _ => by
    have hb := Built.ins 0 w.length (le_refl 0) Built.nil
    simpa [PrintedTree.clusters, List.range_eq_range'] using hb
  | _, .insert (l := l) (r := r) (w := w) s _ _ => by
    have hl : l.length ≤ (l ++ [] ++ r).length := by simp
    have h2 := Built.ins l.length w.length hl s.built
    have hlen : (l ++ w ++ r).length = (l ++ [] ++ r).length + w.length := by
      simp only [List.length_append, List.length_nil]
      omega
    rw [hlen]
    simp only [PrintedTree.clusters, map_range_add]
    exact h2
  | _, .read s => by simpa [PrintedTree.clusters] using s.built
  | _, .juxtapose s s' => by
    rw [List.length_append]
    exact Built.append s.built s'.built

/-- **The nonempty clusters of a tree are a built family on its word.** -/
theorem PrintedTree.built_filter {w : List (Fin n)} (t : PrintedTree S N w) :
    Built w.length (t.clusters.filter fun q => decide (0 < q.length)) :=
  built_filter_ne_nil t.built

end Clusters

end SymPlGH.Paper.EntryForm

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open Bend
open PlanarCounting.Statement (ExactFieldPresentation)

section Hull

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The term of a tree factors through an interval** (Theorem 15.20, Step 1): the term of a state of any shape on
the interval `[lo, lo + len)`, put in the gap between the outer words, after a linear map. -/
def HullFactAny {w : List (Fin R.letters)} (t : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount t)
    (lo len : ℕ) : Prop :=
  ∃ (a₁ M a₂ : List (Fin R.letters)) (tb : Expr R.signature [] M) (ℓb : Expr.Labels R.Perms R.readerCount tb)
    (y : R.OMap [] (a₁ ++ [] ++ a₂)),
    a₁.length = lo ∧ M.length = len ∧ a₁ ++ M ++ a₂ = w ∧ R.OLin laws y ∧
      HEq (termOf R laws t ℓ) (ocomp laws (gapIns laws a₁ a₂ (termOf R laws tb ℓb)) y)

variable {laws}

/-- A zero term factors through every interval of its word. -/
theorem hullFactAny_of_zero {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) (h0 : termOf R laws t ℓ = 0) {a₁ M a₂ : List (Fin R.letters)}
    (tb : Expr R.signature [] M) (ℓb : Expr.Labels R.Perms R.readerCount tb)
    (hw : a₁ ++ M ++ a₂ = w) : HullFactAny laws t ℓ a₁.length M.length := by
  refine ⟨a₁, M, a₂, tb, ℓb, 0, rfl, rfl, hw, olin_zero, ?_⟩
  rw [h0, ocomp_zero_right]
  subst hw
  exact HEq.rfl

/-- The whole word of a state is an interval of its term. -/
theorem hullFactAny_self {w : List (Fin R.letters)} (t : Expr R.signature [] w)
    (ℓ : Expr.Labels R.Perms R.readerCount t) : HullFactAny laws t ℓ 0 w.length := by
  refine ⟨[], w, [], t, ℓ, oid laws [], rfl, rfl, by simp, olin_oid [], ?_⟩
  have e : ocomp laws (gapIns laws [] [] (termOf R laws t ℓ)) (oid laws []) = gapIns laws [] [] (termOf R laws t ℓ) :=
    ocomp_oid_right laws _
  rw [e]
  exact (heq_gapIns_nil _ (R.term_leftLinear laws t ℓ)).symm

/-- A factorization of the left factor gives one of the tensor product at the same window. -/
theorem hullFactAny_jux_left {w w' : List (Fin R.letters)} (s : Expr R.signature [] w) (s' : Expr R.signature [] w')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) {lo len : ℕ} (hf : HullFactAny laws s ℓ.2.1 lo len) :
    HullFactAny laws (Expr.tensor s s') ℓ lo len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
  have hw' : a₁ ++ M ++ (a₂ ++ w') = w ++ w' := by rw [← hw]; simp
  by_cases hc : R.ConsistentNode laws (Expr.tensor s s') ℓ
  · obtain ⟨y', hy', hT'⟩ := step_jux_left (termOf R laws tb ℓb) hw y hy (termOf R laws s ℓ.2.1) hT
      (termOf R laws s' ℓ.2.2) (olin_termOf laws s' _) (R.term_leftLinear laws s' _)
    refine ⟨a₁, M, a₂ ++ w', tb, ℓb, y', h1, h2, hw', hy', ?_⟩
    rw [termOf_tensor_of laws s s' ℓ hc]
    exact hT'
  · have h := hullFactAny_of_zero (Expr.tensor s s') ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb hw'
    rwa [h1, h2] at h

/-- A factorization of the right factor gives one of the tensor product at the moved window. -/
theorem hullFactAny_jux_right {w w' : List (Fin R.letters)} (s : Expr R.signature [] w) (s' : Expr R.signature [] w')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) {lo len : ℕ} (hf : HullFactAny laws s' ℓ.2.2 lo len) :
    HullFactAny laws (Expr.tensor s s') ℓ (w.length + lo) len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
  have hw' : (w ++ a₁) ++ M ++ a₂ = w ++ w' := by rw [← hw]; simp
  have hl : (w ++ a₁).length = w.length + lo := by rw [List.length_append, h1]
  by_cases hc : R.ConsistentNode laws (Expr.tensor s s') ℓ
  · obtain ⟨y', hy', hT'⟩ := step_jux_right (termOf R laws tb ℓb) (twisted_termOf tb ℓb) hw y hy
      (termOf R laws s' ℓ.2.2) hT (termOf R laws s ℓ.2.1) (olin_moveRef_termOf _ s _) (R.term_leftLinear laws s _)
    refine ⟨w ++ a₁, M, a₂, tb, ℓb, y', hl, h2, hw', hy', ?_⟩
    rw [termOf_tensor_of laws s s' ℓ hc]
    exact hT'
  · have h := hullFactAny_of_zero (Expr.tensor s s') ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb hw'
    rwa [hl, h2] at h

/-- An operation before an interval: the interval keeps its term and moves by the change of length. -/
theorem hullFactAny_op_left {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    {lo len : ℕ} (hf : HullFactAny laws s ℓ.2.1 lo len) (hpos : l.length + Xi.length ≤ lo) :
    HullFactAny laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
      (lo - Xi.length + O.length) len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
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
    refine ⟨l ++ O ++ d, M, a₂, tb, ℓb, y', hl', rfl, hw', hy', ?_⟩
    rw [termOf_gap_of s c ℓ hc]
    exact hT'
  · have h := hullFactAny_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb hw'
    rwa [hl'] at h

/-- An operation after an interval: the interval keeps its place, its term moved by the twist of the operation. -/
theorem hullFactAny_op_right {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    {lo len : ℕ} (hf : HullFactAny laws s ℓ.2.1 lo len) (hpos : lo + len ≤ l.length) :
    HullFactAny laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ lo len := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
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
    refine ⟨a₁, M, c' ++ (O ++ r), tb, ℓb', y', rfl, rfl, hw', hy', ?_⟩
    rw [termOf_gap_of s c ℓ hc, R.termOf_movedLabels laws]
    exact hT'
  · exact hullFactAny_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb ℓb' hw'

/-- An operation inside an interval: the interval term is extended by the operation. -/
theorem hullFactAny_op_inside {l r Xi O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ Xi ++ r))
    (c : Expr R.signature Xi O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))))
    {lo len : ℕ} (hf : HullFactAny laws s ℓ.2.1 lo len) (hpos1 : lo ≤ l.length)
    (hpos2 : l.length + Xi.length ≤ lo + len) :
    HullFactAny laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ lo
      (len - Xi.length + O.length) := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, h1, h2, hw, hy, hT⟩ := hf
  subst h1 h2
  obtain ⟨hl, hM, hr⟩ := split_inside hw hpos1 hpos2
  set M₁ := l.drop a₁.length
  set M₂ := M.drop (l.length - a₁.length + Xi.length)
  obtain ⟨ℓcast, hcastT, hcastC⟩ := exists_labels_castExpr (laws := laws) hM tb ℓb
  set B' := Expr.tensor (Expr.tensor (Expr.id M₁) c) (Expr.id M₂) with hB'
  set tb' := Expr.comp (castExpr rfl hM tb) B' with htb'
  set ℓb' : Expr.Labels R.Perms R.readerCount tb' :=
    (R.topLabel B' ℓ.2.2 * R.topLabel (castExpr rfl hM tb) ℓcast, ℓcast, ℓ.2.2) with hℓb'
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
      refine ⟨a₁, M₁ ++ O ++ M₂, a₂, tb', ℓb', y, rfl, hlen', hw', hy, ?_⟩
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
      have h := hullFactAny_of_zero _ ℓ ht0 tb' ℓb' hw'
      rwa [hlen'] at h
  · have h := hullFactAny_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) tb' ℓb' hw'
    rwa [hlen'] at h

/-- A new node in a gap is an interval of the term. -/
theorem hullFactAny_op_new {l r O : List (Fin R.letters)} (s : Expr R.signature [] (l ++ [] ++ r))
    (c : Expr R.signature [] O)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r)))) :
    HullFactAny laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ l.length O.length := by
  by_cases hc : R.ConsistentNode laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) c) (Expr.id r))) ℓ
  · refine ⟨l, O, r, c, ℓ.2.2.2.1.2.2, termOf R laws s ℓ.2.1, rfl, rfl, rfl, olin_termOf laws s _, ?_⟩
    rw [termOf_gap_of s c ℓ hc]
  · exact hullFactAny_of_zero _ ℓ (R.term_eq_zero_of_not_consistentNode laws _ ℓ hc) c ℓ.2.2.2.1.2.2 rfl

open HullProduct in
/-- A reader keeps the factorization through a nonempty window. -/
theorem hullFactAny_read {l r : List (Fin R.letters)} {a : Fin R.letters} (s : Expr R.signature [] (l ++ [a] ++ r))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))))
    {p n : ℕ} (hf : HullFactAny laws s ℓ.2.1 p n) (h1 : 1 ≤ n) :
    HullFactAny laws (Expr.comp s (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))) ℓ p n := by
  by_cases hL : l.length + 1 ≤ p
  · have e := hullFactAny_op_left s (Expr.read a) ℓ hf (by simpa using hL)
    rwa [show p - [a].length + [a].length = p by simp only [List.length_singleton]; omega] at e
  · by_cases hR : p + n ≤ l.length
    · exact hullFactAny_op_right s (Expr.read a) ℓ hf hR
    · have e := hullFactAny_op_inside s (Expr.read a) ℓ hf (by omega)
        (by simp only [List.length_singleton]; omega)
      rwa [show n - [a].length + [a].length = n by simp only [List.length_singleton]; omega] at e

/-- A cast reader block keeps the factorization through a nonempty window. -/
theorem hullFactAny_cast_read (l r : List (Fin R.letters)) (a : Fin R.letters) {w : List (Fin R.letters)}
    (h : l ++ [a] ++ r = w) {t : Expr R.signature [] w} {p n : ℕ}
    (hf : ∀ ℓ : Expr.Labels R.Perms R.readerCount t, HullFactAny laws t ℓ p n) (h1 : 1 ≤ n)
    (ℓ : Expr.Labels R.Perms R.readerCount (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))))) :
    HullFactAny laws (castExpr rfl h (Expr.comp (castExpr rfl h.symm t)
      (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r)))) ℓ p n := by
  subst h
  exact hullFactAny_read t ℓ (hf ℓ.2.1) h1

/-- **A reader at every position keeps the factorization through a nonempty window.** -/
theorem hullFactAny_readAll {w : List (Fin R.letters)} {t : Expr R.signature [] w} {p n : ℕ}
    (hf : ∀ ℓ : Expr.Labels R.Perms R.readerCount t, HullFactAny laws t ℓ p n) (h1 : 1 ≤ n) :
    ∀ ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t), HullFactAny laws (Bend.readAll t) ℓ p n := by
  unfold Bend.readAll
  generalize List.range w.length = qs
  induction qs generalizing t with
  | nil => exact hf
  | cons q qs ih =>
    refine ih (t := readStep q t) ?_
    intro ℓ
    by_cases hq : q < w.length
    · revert ℓ
      rw [readStep_of_lt q t hq]
      exact hullFactAny_cast_read _ _ _ _ hf h1
    · revert ℓ
      rw [readStep_of_not_lt q t hq]
      exact hf

open HullProduct in
/-- **The term of a tree of realisable nodes factors through the hull of every nonempty cluster** (Theorem 15.20,
Step 1: `u = (1 ⊗ f ⊗ 1) u'` for the subtree `f` hanging from the edge above the node). -/
theorem printedTree_hullFactAny {N : ℕ} :
    ∀ {w : List (Fin R.letters)} (t : SymPlGH.Paper.EntryForm.PrintedTree R.signature N w)
      (ℓ : Expr.Labels R.Perms R.readerCount t.toExpr), ∀ q ∈ t.clusters, q ≠ [] →
        HullFactAny laws t.toExpr ℓ (lo q) (len q)
  | _, .node (w := w) e hw, ℓ, q, hq, hne => by
    simp only [SymPlGH.Paper.EntryForm.PrintedTree.clusters, List.mem_singleton] at hq
    subst hq
    have hm : 0 < w.length := by
      rcases Nat.eq_zero_or_pos w.length with h0 | h0
      · exact absurd (by rw [h0]; rfl) hne
      · exact h0
    rw [List.range_eq_range', lo_range' 0 _ hm, len_range' 0 _ hm]
    exact hullFactAny_self _ ℓ
  | _, .insert (l := l) (r := r) (w := w') s e hw, ℓ, q, hq, hne => by
    show HullFactAny laws (Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r))) ℓ (lo q) (len q)
    simp only [SymPlGH.Paper.EntryForm.PrintedTree.clusters, SymPlGH.Paper.EntryForm.map_range_add] at hq
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hq
    rcases hq with ⟨q₀, hq₀, rfl⟩ | rfl
    · have hne₀ : q₀ ≠ [] := fun h0 => hne (by rw [h0]; rfl)
      have hf : HullFactAny laws s.toExpr ℓ.2.1 (lo q₀) (len q₀) :=
        printedTree_hullFactAny s ℓ.2.1 q₀ hq₀ hne₀
      have hs₀ : q₀.Pairwise (· < ·) := s.built.sorted _ hq₀
      have hlast := getLastD_eq_lo_len hs₀
      have h1 := one_le_len hs₀
      rw [lo_map_of_ne hne₀, len_map_of_ne hne₀, hlast]
      generalize lo q₀ = p at hf h1 ⊢
      generalize len q₀ = n at hf h1 ⊢
      by_cases hL : l.length ≤ p
      · have hL' : l.length ≤ p + n - 1 := by omega
        simp only [hL, hL', ↓reduceIte]
        rw [show p + n - 1 + w'.length + 1 - (p + w'.length) = n by omega]
        have e := hullFactAny_op_left s.toExpr _ ℓ hf (by simpa using hL)
        simpa using e
      · by_cases hR : p + n ≤ l.length
        · have hq : ¬ l.length ≤ p + n - 1 := by omega
          simp only [hL, hq, ↓reduceIte]
          rw [show p + n - 1 + 1 - p = n by omega]
          exact hullFactAny_op_right s.toExpr _ ℓ hf hR
        · have hq : l.length ≤ p + n - 1 := by omega
          simp only [hL, hq, ↓reduceIte]
          rw [show p + n - 1 + w'.length + 1 - p =
              n - ([] : List (Fin R.letters)).length + w'.length by
            simp only [List.length_nil]; omega]
          exact hullFactAny_op_inside s.toExpr _ ℓ hf (by omega) (by simp only [List.length_nil]; omega)
    · have hm : 0 < w'.length := by
        rcases Nat.eq_zero_or_pos w'.length with h0 | h0
        · exact absurd (by rw [h0]; rfl) hne
        · exact h0
      rw [lo_range' _ _ hm, len_range' _ _ hm]
      exact hullFactAny_op_new s.toExpr _ ℓ
  | _, .read (l := l) (r := r) (a := a) s, ℓ, q, hq, hne => by
    simp only [SymPlGH.Paper.EntryForm.PrintedTree.clusters] at hq
    have hf := printedTree_hullFactAny s ℓ.2.1 q hq hne
    exact hullFactAny_read s.toExpr ℓ hf (one_le_len (s.built.sorted _ hq))
  | _, .juxtapose (w := w) (w' := w') s s', ℓ, q, hq, hne => by
    simp only [SymPlGH.Paper.EntryForm.PrintedTree.clusters] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hullFactAny_jux_left s.toExpr s'.toExpr ℓ
        (printedTree_hullFactAny s ℓ.2.1 q hq hne)
    · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      have hne₀ : q₀ ≠ [] := fun h0 => hne (by rw [h0]; rfl)
      have hs₀ := s'.built.sorted _ hq₀
      have hlast := getLastD_eq_lo_len hs₀
      have h1 := one_le_len hs₀
      have e := hullFactAny_jux_right s.toExpr s'.toExpr ℓ
        (printedTree_hullFactAny s' ℓ.2.2 q₀ hq₀ hne₀)
      rw [lo_map_of_ne hne₀, len_map_of_ne hne₀, hlast]
      generalize lo q₀ = p at e h1 ⊢
      generalize len q₀ = n at e h1 ⊢
      rw [show p + n - 1 + w.length + 1 - (p + w.length) = n by omega, Nat.add_comm p]
      exact e

open HullProduct in
/-- **The map of a tree map factors through the hull of every nonempty cluster**: the readers at every position keep
the factorization. -/
theorem printedTree_hullFactAny_readAll {N : ℕ} {w : List (Fin R.letters)}
    (t : SymPlGH.Paper.EntryForm.PrintedTree R.signature N w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t.toExpr)) (q : List ℕ) (hq : q ∈ t.clusters)
    (hne : q ≠ []) : HullFactAny laws (Bend.readAll t.toExpr) ℓ (lo q) (len q) :=
  hullFactAny_readAll (fun ℓ' => printedTree_hullFactAny t ℓ' q hq hne) (one_le_len (t.built.sorted _ hq)) ℓ

end Hull

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
