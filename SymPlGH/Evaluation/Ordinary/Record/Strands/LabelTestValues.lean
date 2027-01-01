module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelTestTemplates
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of the tests of a step

See Section 17: the test of a prefix is a positive matrix in blocks indexed by its two ends, and in a comparison the
template selects one `y` at each fixed `x`, so that one loop around the whole comparison gives the trace of the
product of the two reduced operators, up to the factor `|J_0|`.

* **States in propagated form** (`PropForm`): at every exterior label a state is a strand state at the propagated label
  list of its parts `L`, `U`, `R`, and zero at the other label lists. Its coefficients over all exteriors
  (`stateCoefAll_propForm`) and its reduced operator on `U` (`redOpK_propForm`) are then sums over the exterior labels
  of the strand operators at the propagated paths of `U`. The trace of a product of two such operators sums the strand
  traces over the pairs of exterior labels whose paths of `U` agree (`trace_redOpK_propForm`); the trace of one sums
  them over the exterior labels (`trace_redOpK_propForm_self`).
* **Strand traces**: the comparison program of two states is the trace of the product of their strand operators
  (`value_compareW_eq_trace`), and a state followed by its mirror is the trace of its strand operator
  (`value_test_eq_trace`).
* **Homogeneity at every exterior label** (`HomogEveryL`) passes to the comparison and norm templates, so the strand
  evaluation program reads them as the comparison and test programs (`strandValue_compareTL`, `strandValue_normTL`).
* **Compiled prefix states**: the decorated prefix state of the first groups is in propagated form
  (`propForm_prefixExpr`). Its propagated labels of an interval at two tuples agree exactly at the exterior label of the
  second copy of the comparison, when the label references of the interval resolve alike at the two tuples
  (`propLabs_piece_eq_iff`). So the comparison template summed over the exterior labels is the trace of the product of
  the reduced operators at the two tuples (`trace_redOpK_prefix_compareTL`), and the norm template summed over the
  exterior labels is the trace of the reduced operator (`trace_redOpK_prefix_normTL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Propagated

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **A state in propagated form**: at every exterior label `x` it is the strand state `S x` at the propagated label
list glued from `lam x`, `mu x`, `nu x` on the parts `L`, `U`, `R`, and zero at the other label lists. -/
def PropForm (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {M : List (Fin n)}
    (Q : PExpr A inp out [] M) (L U R : List (Fin n)) (lam mu nu : Λ → List Λ) (S : Λ → List (Fin d) → K) : Prop :=
  (∀ x, (lam x).length = L.length + 1 ∧ (mu x).length = U.length + 1 ∧ (nu x).length = R.length + 1 ∧
    (lam x).head? = some x ∧ (lam x).getLast? = (mu x).head? ∧ (mu x).getLast? = (nu x).head?) ∧
  ∀ x (ql : List Λ) (ys : List (Fin d)), ql.length = M.length + 1 → ys.length = strandLen s M →
    PExpr.lkval s f Q ql ys [x] [] = if ql = glueP (glueP (lam x) (mu x)) (nu x) then S x ys else 0

variable {s} {f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K}

/-- A list of length `k + 1` is nonempty. -/
theorem ne_nil_of_length_succ {α : Type} {l : List α} {k : ℕ} (h : l.length = k + 1) : l ≠ [] :=
  List.ne_nil_of_length_pos (by omega)

/-- **The coefficients of a state in propagated form**: the strand state where the paths of the three parts are the
propagated ones from the first label, zero elsewhere. -/
theorem stateCoefAll_propForm {M L U R : List (Fin n)} (hM : M = L ++ (U ++ R)) {Q : PExpr A inp out [] M}
    {lam mu nu : Λ → List Λ} {S : Λ → List (Fin d) → K} (hQ : PropForm s f Q L U R lam mu nu S)
    (pl : Fin (L.length + 1) → Λ) (dl : Fin (strandLen s L) → Fin d) (pu : Fin (U.length + 1) → Λ)
    (du : Fin (strandLen s U) → Fin d) (pr : Fin (R.length + 1) → Λ) (dr : Fin (strandLen s R) → Fin d) :
    stateCoefAll s f Q L U R ((pl, dl), (pu, du), (pr, dr)) =
      if List.ofFn pl = lam (pl 0) ∧ List.ofFn pu = mu (pl 0) ∧ List.ofFn pr = nu (pl 0) then
        S (pl 0) (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr))
      else 0 := by
  subst hM
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6⟩ := hQ.1 (pl 0)
  rw [stateCoefAll_apply]
  have hpieces : glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr) =
      glueP (glueP (lam (pl 0)) (mu (pl 0))) (nu (pl 0)) →
      pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0 →
      List.ofFn pl = lam (pl 0) ∧ List.ofFn pu = mu (pl 0) ∧ List.ofFn pr = nu (pl 0) := by
    intro h hj
    have j1 : (List.ofFn pl).getLast? = (List.ofFn pu).head? := by
      rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.1]
    have j2 : (List.ofFn pu).getLast? = (List.ofFn pr).head? := by
      rw [getLast?_ofFn_succ, head?_ofFn_succ, hj.2]
    have hpu : List.ofFn pu ≠ [] := ne_nil_of_length_succ List.length_ofFn
    have hpr : List.ofFn pr ≠ [] := ne_nil_of_length_succ List.length_ofFn
    have e1 := (glueP_eq_iff (by rw [length_glueP _ _ List.length_ofFn, List.length_ofFn,
        length_glueP _ _ hl2, hl1]) (by rw [getLast?_glueP j1]; exact j2) (by rw [getLast?_glueP hl5]; exact hl6) hpr
      (ne_nil_of_length_succ hl3)).mp h
    obtain ⟨e2, e3⟩ := (glueP_eq_iff (by rw [List.length_ofFn, hl1]) j1 hl5 hpu (ne_nil_of_length_succ hl2)).mp e1.1
    exact ⟨e2, e3, e1.2⟩
  by_cases hj : pl (Fin.last _) = pu 0 ∧ pu (Fin.last _) = pr 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), hQ.2 (pl 0) _ _ (by
      rw [length_glueP _ _ List.length_ofFn, length_glueP _ _ List.length_ofFn, List.length_ofFn,
        List.length_append, List.length_append]; omega) (by
      rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn, List.length_ofFn,
        strandLen_append, strandLen_append])]
    by_cases h : glueP (glueP (List.ofFn pl) (List.ofFn pu)) (List.ofFn pr) =
        glueP (glueP (lam (pl 0)) (mu (pl 0))) (nu (pl 0))
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hpieces h hj))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (by
        rw [h'.1, h'.2.1, h'.2.2]))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), ite_eq_right_of_eq_false _ _ (eq_false fun h' => hj (by
      have j1 : (List.ofFn pl).getLast? = (List.ofFn pu).head? := by rw [h'.1, h'.2.1]; exact hl5
      have j2 : (List.ofFn pu).getLast? = (List.ofFn pr).head? := by rw [h'.2.1, h'.2.2]; exact hl6
      rw [getLast?_ofFn_succ, head?_ofFn_succ, Option.some.injEq] at j1 j2
      exact ⟨j1, j2⟩))]

/-- **A sum over label paths propagated from their first label** is a sum over the first labels. -/
theorem sum_ofFn_propagated {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (lam : α → List α)
    (hlam : ∀ x, (lam x).length = k + 1 ∧ (lam x).head? = some x) (G : α → K) :
    ∑ p : Fin (k + 1) → α, (if List.ofFn p = lam (p 0) then G (p 0) else 0) = ∑ x, G x := by
  have key : ∀ p : Fin (k + 1) → α, (if List.ofFn p = lam (p 0) then G (p 0) else 0) =
      ∑ x, if List.ofFn p = lam x then G x else 0 := by
    intro p
    rw [Finset.sum_eq_single (p 0)]
    · intro x _ hx
      refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hx ?_)
      have e := (hlam x).2
      rw [← h, head?_ofFn_succ, Option.some.injEq] at e
      exact e.symm
    · simp
  simp only [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ofFnL_ite (lam x) (k + 1) (fun _ => G x), ite_eq_left_of_eq_true _ _ (eq_true (hlam x).1)]

variable (σ : K →+* K)

/-- **The strand operator of a strand state** on the strands of `U`, between the strands of `L` and of `R`. -/
def strandOp (S : List (Fin d) → K) (i w r : ℕ) : Matrix (Fin w → Fin d) (Fin w → Fin d) K :=
  Matrix.of fun du dv => ∑ dl : Fin i → Fin d, ∑ dr : Fin r → Fin d,
    S (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) * σ (S (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr)))

/-- **The reduced operator of a state in propagated form** is the sum over the exterior labels of the strand operators
at the propagated paths of `U`. -/
theorem redOpK_propForm {M L U R : List (Fin n)} (hM : M = L ++ (U ++ R)) {Q : PExpr A inp out [] M}
    {lam mu nu : Λ → List Λ} {S : Λ → List (Fin d) → K} (hQ : PropForm s f Q L U R lam mu nu S)
    (u v : PathIdx Λ s d U) :
    redOpK σ (stateCoefAll s f Q L U R) u v =
      ∑ x, if List.ofFn u.1 = mu x ∧ List.ofFn v.1 = mu x then
        strandOp σ (S x) (strandLen s L) (strandLen s U) (strandLen s R) u.2 v.2 else 0 := by
  obtain ⟨pu, du⟩ := u
  obtain ⟨pv, dv⟩ := v
  simp only [redOpK, Matrix.of_apply, Fintype.sum_prod_type]
  have hlam : ∀ x, (lam x).length = L.length + 1 ∧ (lam x).head? = some x :=
    fun x => ⟨(hQ.1 x).1, (hQ.1 x).2.2.2.1⟩
  have key : ∀ (pl : Fin (L.length + 1) → Λ) (dl : Fin (strandLen s L) → Fin d),
      ∑ pr : Fin (R.length + 1) → Λ, ∑ dr : Fin (strandLen s R) → Fin d,
        stateCoefAll s f Q L U R ((pl, dl), (pu, du), (pr, dr)) *
          σ (stateCoefAll s f Q L U R ((pl, dl), (pv, dv), (pr, dr))) =
        if List.ofFn pl = lam (pl 0) then
          (if List.ofFn pu = mu (pl 0) ∧ List.ofFn pv = mu (pl 0) then ∑ dr : Fin (strandLen s R) → Fin d,
            S (pl 0) (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) *
              σ (S (pl 0) (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr))) else 0) else 0 := by
    intro pl dl
    simp only [stateCoefAll_propForm hM hQ]
    have e : ∀ (pr : Fin (R.length + 1) → Λ) (dr : Fin (strandLen s R) → Fin d),
        (if List.ofFn pl = lam (pl 0) ∧ List.ofFn pu = mu (pl 0) ∧ List.ofFn pr = nu (pl 0) then
          S (pl 0) (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) else 0) *
          σ (if List.ofFn pl = lam (pl 0) ∧ List.ofFn pv = mu (pl 0) ∧ List.ofFn pr = nu (pl 0) then
            S (pl 0) (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr)) else 0) =
        if List.ofFn pr = nu (pl 0) then
          (if List.ofFn pl = lam (pl 0) then (if List.ofFn pu = mu (pl 0) ∧ List.ofFn pv = mu (pl 0) then
            S (pl 0) (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) *
              σ (S (pl 0) (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr))) else 0) else 0) else 0 := by
      intro pr dr
      by_cases h1 : List.ofFn pr = nu (pl 0) <;> by_cases h2 : List.ofFn pl = lam (pl 0) <;>
        by_cases h3 : List.ofFn pu = mu (pl 0) <;> by_cases h4 : List.ofFn pv = mu (pl 0) <;>
        simp only [h1, h2, h3, h4, and_true, and_false, and_self, ↓reduceIte, map_zero, mul_zero, zero_mul]
    simp only [e, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [sum_ofFnL_ite (nu (pl 0)) (R.length + 1) (fun _ => if List.ofFn pl = lam (pl 0) then
      (if List.ofFn pu = mu (pl 0) ∧ List.ofFn pv = mu (pl 0) then ∑ dr : Fin (strandLen s R) → Fin d,
        S (pl 0) (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) *
          σ (S (pl 0) (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr))) else 0) else 0),
      ite_eq_left_of_eq_true _ _ (eq_true (hQ.1 (pl 0)).2.2.1)]
  simp only [key, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_ofFn_propagated lam hlam (fun x => if List.ofFn pu = mu x ∧ List.ofFn pv = mu x then
    ∑ dl : Fin (strandLen s L) → Fin d, ∑ dr : Fin (strandLen s R) → Fin d,
      S x (List.ofFn dl ++ (List.ofFn du ++ List.ofFn dr)) * σ (S x (List.ofFn dl ++ (List.ofFn dv ++ List.ofFn dr)))
    else 0)]
  rfl

/-- A sum over tuples restricted to two lists. -/
theorem sum_ofFn_two_ind {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (a b : List α) (ha : a.length = k + 1)
    (X : K) : ∑ p : Fin (k + 1) → α, (if List.ofFn p = a ∧ List.ofFn p = b then X else 0) = if a = b then X else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [and_self, ↓reduceIte]
    rw [sum_ofFnL_ite a (k + 1) (fun _ => X), ite_eq_left_of_eq_true _ _ (eq_true ha)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
    exact Finset.sum_eq_zero fun p _ => ite_eq_right_of_eq_false _ _ (eq_false fun h => hab (h.1.symm.trans h.2))

/-- **The trace of the product of the reduced operators of two states in propagated form** sums the strand traces
over the pairs of exterior labels whose propagated paths of `U` agree. -/
theorem trace_redOpK_propForm {M L U R : List (Fin n)} (hM : M = L ++ (U ++ R))
    {fa fb : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K} {Qa Qb : PExpr A inp out [] M}
    {lama mua nua lamb mub nub : Λ → List Λ} {Sa Sb : Λ → List (Fin d) → K}
    (ha : PropForm s fa Qa L U R lama mua nua Sa) (hb : PropForm s fb Qb L U R lamb mub nub Sb) :
    (redOpK σ (stateCoefAll s fa Qa L U R) * redOpK σ (stateCoefAll s fb Qb L U R)).trace =
      ∑ x, ∑ y, if mua x = mub y then
        (strandOp σ (Sa x) (strandLen s L) (strandLen s U) (strandLen s R) *
          strandOp σ (Sb y) (strandLen s L) (strandLen s U) (strandLen s R)).trace else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, redOpK_propForm σ hM ha, redOpK_propForm σ hM hb,
    Finset.sum_mul_sum]
  rw [sum_comm22]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Fintype.sum_prod_type]
  have e : ∀ (pu : Fin (U.length + 1) → Λ) (du : Fin (strandLen s U) → Fin d) (pv : Fin (U.length + 1) → Λ)
      (dv : Fin (strandLen s U) → Fin d),
      (if List.ofFn pu = mua x ∧ List.ofFn pv = mua x then
          strandOp σ (Sa x) (strandLen s L) (strandLen s U) (strandLen s R) du dv else 0) *
        (if List.ofFn pv = mub y ∧ List.ofFn pu = mub y then
          strandOp σ (Sb y) (strandLen s L) (strandLen s U) (strandLen s R) dv du else 0) =
        if List.ofFn pu = mua x ∧ List.ofFn pu = mub y then
          (if List.ofFn pv = mua x ∧ List.ofFn pv = mub y then
            strandOp σ (Sa x) (strandLen s L) (strandLen s U) (strandLen s R) du dv *
              strandOp σ (Sb y) (strandLen s L) (strandLen s U) (strandLen s R) dv du else 0) else 0 := by
    intro pu du pv dv
    rw [ite_zero_mul_ite_zero, ← ite_and]
    exact if_congr (by tauto) rfl rfl
  simp only [e, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_ofFn_two_ind (mua x) (mub y) (ha.1 x).2.1]
  rw [Finset.sum_congr rfl fun du _ => sum_ofFn_two_ind (mua x) (mub y) (ha.1 x).2.1 _]
  by_cases hxy : mua x = mub y
  · simp only [hxy, ↓reduceIte]
  · simp only [hxy, ↓reduceIte]

/-- **The trace of the reduced operator of a state in propagated form** sums the traces of the strand operators over
the exterior labels. -/
theorem trace_redOpK_propForm_self {M L U R : List (Fin n)} (hM : M = L ++ (U ++ R)) {Q : PExpr A inp out [] M}
    {lam mu nu : Λ → List Λ} {S : Λ → List (Fin d) → K} (hQ : PropForm s f Q L U R lam mu nu S) :
    (redOpK σ (stateCoefAll s f Q L U R)).trace =
      ∑ x, (strandOp σ (S x) (strandLen s L) (strandLen s U) (strandLen s R)).trace := by
  simp only [Matrix.trace, Matrix.diag, redOpK_propForm σ hM hQ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_ofFn_two_ind (mu x) (mu x) (hQ.1 x).2.1, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- A sum of terms supported where a predicate holds, the predicate holding at one point. -/
theorem sum_ite_eq_of_iff {α : Type} [Fintype α] {c : α} {p : α → Prop} [DecidablePred p] (h : ∀ y, p y ↔ y = c)
    (F : α → K) : ∑ y, (if p y then F y else 0) = F c := by
  rw [Finset.sum_eq_single c (fun y _ hy => ite_eq_right_of_eq_false _ _ (eq_false fun hp => hy ((h y).mp hp)))
    (fun hc => absurd (Finset.mem_univ c) hc), ite_eq_left_of_eq_true _ _ (eq_true ((h c).mpr rfl))]

end Propagated

section StrandTraces

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-- A permutation of a sixfold sum. -/
theorem sum_perm6 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype ζ]
    (F : α → β → γ → δ → ε → ζ → K) :
    ∑ a, ∑ b, ∑ c, ∑ dd, ∑ e, ∑ f, F a b c dd e f = ∑ e, ∑ b, ∑ a, ∑ f, ∑ dd, ∑ c, F a b c dd e f := by
  calc ∑ a, ∑ b, ∑ c, ∑ dd, ∑ e, ∑ f, F a b c dd e f
      = ∑ a, ∑ b, ∑ c, ∑ e, ∑ dd, ∑ f, F a b c dd e f :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ dd, ∑ f, F a b c dd e f :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ c, ∑ dd, ∑ f, F a b c dd e f := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ b, ∑ c, ∑ dd, ∑ f, F a b c dd e f := Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, ∑ c, ∑ dd, ∑ f, F a b c dd e f := Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, ∑ c, ∑ f, ∑ dd, F a b c dd e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, ∑ f, ∑ c, ∑ dd, F a b c dd e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ a, ∑ f, ∑ dd, ∑ c, F a b c dd e f :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-- **The comparison program of two states is the trace of the product of their strand operators** on the block of
legs `i, …, i + w - 1`. -/
theorem value_compareW_eq_trace (Sz Sw : List (Move K d)) {W i w : ℕ} (hz : InRange Sz 0) (hzW : widthOut Sz 0 = W)
    (hw : InRange Sw 0) (hwW : widthOut Sw 0 = W) (hi : i + w ≤ W) (hw0 : 0 < w) :
    Strand.value par (compareProgW σ Sz Sw i w) =
      (strandOp σ (Strand.stateOf par Sz) i w (W - i - w) *
        strandOp σ (Strand.stateOf par Sw) i w (W - i - w)).trace := by
  rw [Strand.value_compareW par σ Sz Sw hz hzW hw hwW hi hw0, sum_perm6]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, strandOp, Matrix.of_apply, Finset.sum_mul_sum,
    List.append_assoc]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun C' _ => ?_
  ring

/-- **The state followed by its mirror is the trace of its strand operator.** -/
theorem value_test_eq_trace (S : List (Move K d)) (hS : InRange S 0) {i w r : ℕ} (hW : widthOut S 0 = i + (w + r)) :
    Strand.value par (S ++ mirror σ S) = (strandOp σ (Strand.stateOf par S) i w r).trace := by
  rw [Strand.value_test par σ S hS]
  rw [sum_ofFnL_cast hW (fun l => σ (Strand.stateOf par S l) * Strand.stateOf par S l),
    sum_ofFnL_split3 i w r (fun l => σ (Strand.stateOf par S l) * Strand.stateOf par S l)]
  simp only [Matrix.trace, Matrix.diag, strandOp, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun du _ => Finset.sum_congr rfl fun dl _ => Finset.sum_congr rfl fun dr _ => ?_
  ring

end StrandTraces

section Homog

variable {m R D nA nC : ℕ} [NeZero D] [NeZero nA] [NeZero R] [NeZero nC]
  (L : PlanarCounting.Statement.ExactFieldPresentation)
  {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K) (idL : Fin m)
  (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) {G : Type} [_root_.Group G] {J₀ : Type}
  [MulAction G J₀] (tagS : Fin D → G) (codeS : Fin nC → G)
  (cellF : Fin R → Fin nA → Config D → J₀ → LabVal D nC → LabVal D nC → Fin m × ZMod 2)

/-- **Every entry of a template is homogeneous** at every exterior label and every pair of tuples. -/
def HomogEveryL (P : List (RefEntryL m R nA nC)) : Prop :=
  ∀ e ∈ P, ∀ (x : J₀) (z : List (Fin D) × List (Fin D)),
    MoveHomog par (codeMove Tab (instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z e))

variable {L par Tab tagS codeS cellF}

/-- Homogeneous labelled templates are closed under concatenation. -/
theorem homogEveryL_append {P P' : List (RefEntryL m R nA nC)} (h : HomogEveryL L par Tab tagS codeS cellF P)
    (h' : HomogEveryL L par Tab tagS codeS cellF P') : HomogEveryL L par Tab tagS codeS cellF (P ++ P') := by
  intro e he x z
  rcases List.mem_append.mp he with he | he
  · exact h e he x z
  · exact h' e he x z

/-- Selection preserves homogeneity of labelled templates. -/
theorem homogEveryL_which (b : Bool) {P : List (RefEntryL m R nA nC)}
    (h : HomogEveryL L par Tab tagS codeS cellF P) : HomogEveryL L par Tab tagS codeS cellF (P.map (whichEL b)) := by
  intro e he x z
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  rw [instantiateRefL_whichEL]
  exact h e' he' x _

/-- Prepending a context preserves homogeneity of labelled templates. -/
theorem homogEveryL_prepend (ctx : List (LabRef nC)) {P : List (RefEntryL m R nA nC)}
    (h : HomogEveryL L par Tab tagS codeS cellF P) :
    HomogEveryL L par Tab tagS codeS cellF (P.map (prependL ctx)) := by
  intro e he x z
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  rw [instantiateRefL_prependL tagS codeS]
  exact h e' he' _ z

/-- The move code of a shifted labelled entry. -/
theorem codeMove_shiftRefL' (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2) (z : List (Fin D) × List (Fin D))
    (k : ℕ) (e : RefEntryL m R nA nC) :
    codeMove Tab (instantiateRefL tabL z (shiftRefL k e)) =
      (shiftMove k (codeMove Tab (instantiateRefL tabL z e)).1, (codeMove Tab (instantiateRefL tabL z e)).2) := by
  obtain ⟨⟨kind, i, a, sh⟩, b, at', κ⟩ := e
  fin_cases kind <;> cases b <;> rfl

/-- Shifting preserves homogeneity of labelled templates. -/
theorem homogEveryL_shift (k : ℕ) {P : List (RefEntryL m R nA nC)} (h : HomogEveryL L par Tab tagS codeS cellF P) :
    HomogEveryL L par Tab tagS codeS cellF (P.map (shiftRefL k)) := by
  intro e he x z
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  rw [codeMove_shiftRefL']
  exact (Ribbon.moveHomog_shiftMove L par k _).mpr (h e' he' x z)

/-- The labelled identity cup is homogeneous. -/
theorem homogEveryL_idCup (hid : Tab idL = 1) (q : ℕ) :
    HomogEveryL L par Tab tagS codeS cellF [idCupEL (R := R) (nA := nA) (nC := nC) idL q] := by
  intro e he x z
  rw [List.mem_singleton] at he
  subst he
  change HomogMat par (Tab idL) 0
  rw [hid]
  exact Ribbon.homogMat_one L par

/-- The labelled identity cap is homogeneous. -/
theorem homogEveryL_idCap (hid : Tab idL = 1) (q : ℕ) :
    HomogEveryL L par Tab tagS codeS cellF [idCapEL (R := R) (nA := nA) (nC := nC) idL q] := by
  intro e he x z
  rw [List.mem_singleton] at he
  subst he
  change HomogMat par (Tab idL) 0
  rw [hid]
  exact Ribbon.homogMat_one L par

/-- Rotation preserves homogeneity of labelled templates. -/
theorem homogEveryL_rotTL (hid : Tab idL = 1) (P : List (RefEntryL m R nA nC))
    (h : HomogEveryL L par Tab tagS codeS cellF P) : ∀ k, HomogEveryL L par Tab tagS codeS cellF (rotTL idL k P)
  | 0 => h
  | k + 1 => by
    rw [rotTL, Function.iterate_succ_apply', ← rotTL, rot1TL]
    exact homogEveryL_append (homogEveryL_append (homogEveryL_idCup idL hid 0)
      (homogEveryL_shift 1 (homogEveryL_rotTL hid P h k))) (homogEveryL_idCap idL hid 0)

variable (σ : L.K →+* L.K) (hadj : ∀ a, Tab (adjLetter a) = ((Tab a).map σ)ᵀ)
  (hconj : ∀ a, Tab (conjLetter a) = (Tab a).map σ)
  (hadjTab : ∀ x κ k τ, Ribbon.tabLab tagS codeS x cellF (adjTab κ) k τ =
    (adjLetter (Ribbon.tabLab tagS codeS x cellF κ k τ).1, (Ribbon.tabLab tagS codeS x cellF κ k τ).2))
  (hconjTab : ∀ x κ k τ, Ribbon.tabLab tagS codeS x cellF (conjTab κ) k τ =
    (conjLetter (Ribbon.tabLab tagS codeS x cellF κ k τ).1, (Ribbon.tabLab tagS codeS x cellF κ k τ).2))

include hadj hconj hadjTab hconjTab in
/-- Mirroring preserves homogeneity of labelled templates. -/
theorem homogEveryL_mirror {P : List (RefEntryL m R nA nC)} (h : HomogEveryL L par Tab tagS codeS cellF P) :
    HomogEveryL L par Tab tagS codeS cellF (mirrorTL adjLetter conjLetter adjTab conjTab P) := by
  intro e he x z
  simp only [mirrorTL, List.mem_reverse, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  have h0 := h e' he' x z
  obtain ⟨⟨kind, i, a, sh⟩, b, ak, κ⟩ := e'
  fin_cases kind <;> cases b <;>
    simp_all [mirrorEL, instantiateRefL, codeMove, MoveCode.decode, SMove.toMove, MoveHomog,
      Ribbon.homogMat_adj, Ribbon.homogMat_conj]

include hadj hconj hadjTab hconjTab in
/-- The comparison templates of homogeneous labelled templates are homogeneous. -/
theorem homogEveryL_compareTL (hid : Tab idL = 1) {P : List (RefEntryL m R nA nC)}
    (h : HomogEveryL L par Tab tagS codeS cellF P) (Ls Us : List (LabRef nC)) (i w : ℕ) :
    HomogEveryL L par Tab tagS codeS cellF (compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w) := by
  have hw := homogEveryL_which true h
  have hz := homogEveryL_which false h
  exact homogEveryL_append (homogEveryL_append (homogEveryL_append hz
    (homogEveryL_shift i (homogEveryL_rotTL idL hid _ (homogEveryL_prepend _ hw) i)))
    (homogEveryL_shift (i + w) (homogEveryL_mirror adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab
      hconjTab (homogEveryL_rotTL idL hid _ (homogEveryL_prepend _ hw) (i + w)))))
    (homogEveryL_mirror adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab hz)

include hadj hconj hadjTab hconjTab in
/-- The norm templates of homogeneous labelled templates are homogeneous. -/
theorem homogEveryL_normTL {P : List (RefEntryL m R nA nC)} (h : HomogEveryL L par Tab tagS codeS cellF P) :
    HomogEveryL L par Tab tagS codeS cellF (normTL adjLetter conjLetter adjTab conjTab P) :=
  homogEveryL_append h (homogEveryL_mirror adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab h)

variable (hid : Tab idL = 1)

include hid hadj hconj hadjTab hconjTab in
/-- **The strand evaluation program on the comparison template** is the value of the comparison program of the two
states, when the states have the same strand widths. -/
theorem strandValue_compareTL {P : List (RefEntryL m R nA nC)} (hP : HomogEveryL L par Tab tagS codeS cellF P)
    (x : J₀) (z : List (Fin D) × List (Fin D)) (Ls Us : List (LabRef nC)) {W i w : ℕ}
    (hz : InRange (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) (z.1, z.1))) 0)
    (hzW : widthOut (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) (z.1, z.1))) 0 = W)
    (hw : InRange (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS (cmpExt tagS codeS x z Ls) cellF) (z.2, z.2))) 0)
    (hwW : widthOut (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS (cmpExt tagS codeS x z Ls) cellF) (z.2, z.2)))
      0 = W) (hi : i + w ≤ W) (hw0 : 0 < w) :
    (strandValueProgram L par Tab).run ((compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w).map
        (instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z)) =
      Strand.value par (compareProgW σ (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) (z.1, z.1)))
        (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS (cmpExt tagS codeS x z Ls) cellF) (z.2, z.2))) i w) := by
  have e : (((compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w).map
      (instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z)).map MoveCode.decode).map (fun μ => μ.1.toMove Tab) =
      (compareTL idL adjLetter conjLetter adjTab conjTab P Ls Us i w).map
        (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) := by
    simp only [List.map_map]
    rfl
  have hc := refMoves_compareTL Tab idL adjLetter conjLetter adjTab conjTab tagS codeS cellF σ hid hadj hconj hadjTab
    hconjTab x z P Ls Us i w
  obtain ⟨hr, hrw⟩ := Ribbon.compareProg_rangeW L σ _ _ hz hzW hw hwW hi hw0
  rw [Ribbon.strandValue_of_valid L par Tab _ (by rw [e, hc]; exact hr) (by rw [e, hc]; exact hrw) (fun μ hμ => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hμ
    exact homogEveryL_compareTL idL adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab hid hP Ls Us i w
      e' he' x z), e, hc]

include hadj hconj hadjTab hconjTab in
/-- **The strand evaluation program on the norm template** is the value of the state followed by its mirror. -/
theorem strandValue_normTL {P : List (RefEntryL m R nA nC)} (hP : HomogEveryL L par Tab tagS codeS cellF P)
    (x : J₀) (z : List (Fin D) × List (Fin D))
    (hS : InRange (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z)) 0) :
    (strandValueProgram L par Tab).run ((normTL adjLetter conjLetter adjTab conjTab P).map
        (instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z)) =
      Strand.value par (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) ++
        mirror σ (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z))) := by
  have e : (((normTL adjLetter conjLetter adjTab conjTab P).map
      (instantiateRefL (Ribbon.tabLab tagS codeS x cellF) z)).map MoveCode.decode).map (fun μ => μ.1.toMove Tab) =
      (normTL adjLetter conjLetter adjTab conjTab P).map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z) := by
    simp only [List.map_map]
    rfl
  have hc := refMoves_normTL Tab adjLetter conjLetter adjTab conjTab tagS codeS cellF σ hadj hconj hadjTab hconjTab x z
    P
  obtain ⟨hm, hmW⟩ := inRange_mirror σ (P.map (refMoveL Tab (Ribbon.tabLab tagS codeS x cellF) z)) hS
  rw [Ribbon.strandValue_of_valid L par Tab _ (by rw [e, hc]; exact inRange_append _ _ _ hS hm)
    (by rw [e, hc, widthOut_append, hmW]) (fun μ hμ => by
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hμ
      exact homogEveryL_normTL adjLetter conjLetter adjTab conjTab σ hadj hconj hadjTab hconjTab hP e' he' x z),
    e, hc]

end Homog

section Pieces

variable {D nC : ℕ} [NeZero D] [NeZero nC] {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀]
  (tagS : Fin D → G) (codeS : Fin nC → G)

/-- A slice of `List.ofFn f`. -/
theorem drop_take_ofFn {α : Type} {m : ℕ} (f : Fin (m + 1) → α) (l u : ℕ) (h : l + u ≤ m) :
    ((List.ofFn f).drop l).take (u + 1) = List.ofFn fun k : Fin (u + 1) => f ⟨l + k, by omega⟩ := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

/-- **The labels along an interval of wires** start from the label after the wires to its left. -/
theorem wiresLabel_take_add (x : J₀) (vs : List (LabVal D nC)) (l u : ℕ) (k : Fin (u + 1)) :
    wiresLabel tagS codeS x (vs.take (l + k)) =
      wiresLabel tagS codeS (wiresLabel tagS codeS x (vs.take l)) (((vs.drop l).take u).take k) := by
  rw [List.take_add, wiresLabel_append, List.take_take, Nat.min_eq_left (Nat.lt_succ_iff.mp k.isLt)]

/-- **The labels along an interval agree**, when the label references of the interval agree, exactly when the labels
at its start agree. -/
theorem ofFn_wiresLabel_eq_iff (x y : J₀) (va vb : List (LabVal D nC)) (l u : ℕ)
    (hU : (va.drop l).take u = (vb.drop l).take u) :
    (List.ofFn fun k : Fin (u + 1) => wiresLabel tagS codeS x (va.take (l + k))) =
        List.ofFn (fun k : Fin (u + 1) => wiresLabel tagS codeS y (vb.take (l + k))) ↔
      wiresLabel tagS codeS x (va.take l) = wiresLabel tagS codeS y (vb.take l) := by
  simp only [wiresLabel_take_add tagS codeS _ _ l u, hU]
  constructor
  · intro h
    have h0 := congrFun (List.ofFn_injective h) 0
    simpa only [Fin.val_zero, List.take_zero, wiresLabel_nil] using h0
  · intro h
    rw [h]

/-- **The exterior label of the second copy of the comparison** is the label whose label after the wires to the left
agrees with that of the first copy. -/
theorem eq_cmpExt_iff (x y : J₀) (za zb : List (Fin D)) (Ls : List (LabRef nC)) :
    y = cmpExt tagS codeS x (za, zb) Ls ↔
      wiresLabel tagS codeS x (Ls.map (refLab (za, za))) = wiresLabel tagS codeS y (Ls.map (refLab (zb, zb))) := by
  constructor
  · rintro rfl
    exact (wiresLabel_bentLabs tagS codeS (wiresLabel tagS codeS x (Ls.map (refLab (za, za)))) (zb, zb) Ls).symm
  · intro h
    show y = wiresLabel tagS codeS (wiresLabel tagS codeS x (Ls.map (refLab (za, za))))
      ((bentLabs Ls).map (refLab (zb, zb)))
    rw [h, wiresLabel_then_bent]

end Pieces

namespace Ribbon

/-- `closedSlots N T` is nonzero. -/
instance neZero_closedSlots {Lp : PlanarCounting.Statement.ExactFieldPresentation} {N : ℕ}
    {T : TypedRecordTables Lp} : NeZero (closedSlots N T) :=
  ⟨by
    have : Nonempty (Fin (slotCount N T.letters T.signature.coupons)) := ⟨0⟩
    exact Fintype.card_ne_zero⟩

/-- `(withReaders T.signature).coupons` is nonzero. -/
instance neZero_withReaders_coupons {Lp : PlanarCounting.Statement.ExactFieldPresentation}
    {T : TypedRecordTables Lp} [NeZero T.letters] : NeZero (withReaders T.signature).coupons :=
  ⟨by
    have := NeZero.ne T.letters
    show T.signature.coupons + T.letters ≠ 0
    omega⟩

section Compiled

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2) (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  (cfg : ConfigRule N W)

/-- **The propagated label list of a word from an exterior label**: the labels to the right of the initial segments of
the resolved label references of its positions. -/
def propLabs {kt : ℕ} (t : Fin kt → Fin d) (M : List (Fin T.letters)) (vs : List (LabRef (1 + 2 * N))) (x : J₀) :
    List J₀ :=
  List.ofFn (wiresPath (tagSteps tagTr) (codeTrOf lineR) x (vs.map (refLab (List.ofFn t, List.ofFn t))) (w := M))

include hinj hcov in
/-- **The decorated prefix state of the first groups is in propagated form**, with the propagated label list of the
label references of its word cut at the parts `L`, `U`, `R`, and the states of its labelled template at the exterior
labels. -/
theorem propForm_prefixExpr {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (L U R : List (Fin T.letters)) (hLUR : w.map ρ.letter = L ++ (U ++ R)) :
    PropForm (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U R
      (fun x => (propLabs tagTr lineR t (w.map ρ.letter) ((layersStateSL ρ cfg ((groups.take j).flatMap
        (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0).2.2.1) x).take (L.length + 1))
      (fun x => ((propLabs tagTr lineR t (w.map ρ.letter) ((layersStateSL ρ cfg ((groups.take j).flatMap
        (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0).2.2.1) x).drop L.length).take
          (U.length + 1))
      (fun x => (propLabs tagTr lineR t (w.map ρ.letter) ((layersStateSL ρ cfg ((groups.take j).flatMap
        (Group.layers ρ.words)) [.even] [(false, 0)] [codeLab unitTrCode] 0).2.2.1) x).drop (L.length + U.length))
      (fun x => Strand.stateOf par ((RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ))
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0)).map
          (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
            (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) (List.ofFn t, List.ofFn t)))) := by
  set vs := (layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
    [codeLab unitTrCode] 0).2.2.1 with hvs
  have hlen : ∀ x, (propLabs tagTr lineR t (w.map ρ.letter) vs x).length = L.length + U.length + R.length + 1 := by
    intro x
    rw [propLabs, List.length_ofFn, hLUR, List.length_append, List.length_append]
    omega
  refine ⟨fun x => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun x ql ys hql hys => ?_⟩
  · rw [List.length_take, hlen]; omega
  · rw [List.length_take, List.length_drop, hlen]; omega
  · rw [List.length_drop, hlen]; omega
  · rw [List.head?_take, propLabs, head?_ofFn_succ]
    simp [wiresPath_apply]
  · exact glue3_split_junction₁ _ _ _ _ (hlen x)
  · exact glue3_split_junction₂ _ _ _ _ (hlen x)
  · have hql' : ql.length = (w.map ρ.letter).length + 1 := hql
    obtain ⟨q', rfl⟩ : ∃ q' : LabelProp.Path J₀ (w.map ρ.letter), List.ofFn q' = ql :=
      ⟨fun i => ql.get (Fin.cast hql'.symm i), by
        apply List.ext_getElem (by rw [List.length_ofFn, hql'])
        intro i h1 h2
        simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]⟩
    obtain ⟨y, rfl⟩ := exists_toListS (sOf ρ) _ ys hys
    have h1 := lvalB_compiledMLP_eq_lkval ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t
      (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) q' y
      (atLabel x) ()
    have hx : List.ofFn (atLabel x : LabelProp.Path J₀ ([] : List (Fin T.letters))) = [x] := rfl
    rw [hx] at h1
    rw [← show toListS (sOf ρ) ([] : List (Fin T.letters)) () = ([] : List (Fin sd)) from rfl, ← h1,
      lvalB_prefixExpr ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par hinj cfg t groups j e hb q' y,
      value_eq_stateOf_template ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par hcov t _ y,
      glue3_split]
    have hiff : q' = wiresPath (tagSteps tagTr) (codeTrOf lineR) x (vs.map (refLab (List.ofFn t, List.ofFn t))) ↔
        List.ofFn q' = propLabs tagTr lineR t (w.map ρ.letter) vs x :=
      ⟨fun h => by rw [h]; rfl, fun h => List.ofFn_injective h⟩
    by_cases h : List.ofFn q' = propLabs tagTr lineR t (w.map ρ.letter) vs x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => h (hiff.mp h')),
        ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- **The propagated labels of an interval at two tuples agree**, when the label references of the interval resolve
alike at the two tuples, exactly at the exterior label of the second copy of the comparison. -/
theorem propLabs_piece_eq_iff {kt : ℕ} (a b : Fin kt → Fin d) (M : List (Fin T.letters))
    (vs : List (LabRef (1 + 2 * N))) (l u : ℕ) (hlu : l + u ≤ M.length)
    (hU : ((vs.drop l).take u).map (refLab (List.ofFn a, List.ofFn a)) =
      ((vs.drop l).take u).map (refLab (List.ofFn b, List.ofFn b))) (x y : J₀) :
    ((propLabs tagTr lineR a M vs x).drop l).take (u + 1) = ((propLabs tagTr lineR b M vs y).drop l).take (u + 1) ↔
      y = cmpExt (tagSteps tagTr) (codeTrOf lineR) x (List.ofFn a, List.ofFn b) (vs.take l) := by
  rw [propLabs, propLabs, drop_take_ofFn _ l u hlu, drop_take_ofFn _ l u hlu, eq_cmpExt_iff, List.map_take,
    List.map_take]
  rw [List.map_take, List.map_drop, List.map_take, List.map_drop] at hU
  exact ofFn_wiresLabel_eq_iff (tagSteps tagTr) (codeTrOf lineR) x y _ _ l u hU

/-- The identity letter of the labelled template. -/
def oneLc : Fin (lettersOfL 2 (closedSlots N T) d nJ) := constOfL 0

/-- The table of the unit letter is the identity. -/
theorem TabLc_oneLc : TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc (oneLc (N := N) (T := T)) = 1 := by
  simp [TabLc, oneLc, TabOfL_constOfL, constLc]

/-- The closed labelled table at a label is the labelled table. -/
theorem tabLabc_eq_tabLab (x : J₀) :
    tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc =
      tabLab (tagSteps tagTr) (codeTrOf lineR) x (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) :=
  rfl

include par hcov in
/-- **The labelled template of a state is in range and has the strand width of its word** at every exterior label
and every pair of tuples. -/
theorem prefixTemplate_range (x : J₀) (zz : List (Fin d) × List (Fin d)) {v : List (Fin T.letters)}
    (E : RefExprL (withReaders T.signature) (1 + 2 * N) [] v) :
    InRange ((RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) E).map
      (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) zz)) 0 ∧
    widthOut ((RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) E).map
      (refMoveL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc) zz)) 0 = strandLen (sOf ρ) v := by
  rw [template_map_refMoveL]
  obtain ⟨h1, h2, -⟩ := PExpr.flatten_spec par (atomFormL_of_ribbonFormAtL _ (sOf ρ) _ _ par _
    (ribbonFormAtL_cells ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par hcov) zz) E
  exact ⟨h1, h2⟩

variable (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))

include hpar hfrL hfrRL hplainL in
/-- **The labelled template of an expression is homogeneous at every exterior label.** -/
theorem homogEveryL_prefix {u v : List (Fin T.letters)} (E : RefExprL (withReaders T.signature) (1 + 2 * N) u v) :
    HomogEveryL Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc) (tagSteps tagTr) (codeTrOf lineR)
      (cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ)) E) := fun e he x z =>
  homogAllL_template (sOf ρ) (progsLc ρ roleOf) Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
    (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc)
    (progsLc_homog ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL
        hplainL) E e he z

/-- A nonempty word has positive strand length. -/
theorem strandLen_pos_of_ne_nil {U : List (Fin T.letters)} (hU : U ≠ []) : 0 < strandLen (sOf ρ) U := by
  obtain ⟨u, U', rfl⟩ := List.exists_cons_of_ne_nil hU
  rw [strandLen_cons]
  have : 0 < sOf ρ u := by unfold sOf; split <;> omega
  omega

variable (hσ : ∀ x, σc (σc x) = x)

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The trace of the product of the reduced operators of a prefix state at two tuples** on the interval `U` is the
comparison template summed over the exterior labels, when the label references of `U` resolve alike at the two
tuples. -/
theorem trace_redOpK_prefix_compareTL [NeZero T.letters] {kt : ℕ} (a b : Fin kt → Fin d) (groups : List (Group N W))
    (j : ℕ) {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (L U R : List (Fin T.letters)) (hLUR : w.map ρ.letter = L ++ (U ++ R)) (hU0 : U ≠ [])
    (hU : (((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0).2.2.1.drop L.length).take U.length).map (refLab (List.ofFn a, List.ofFn a)) =
      (((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
        [codeLab unitTrCode] 0).2.2.1.drop L.length).take U.length).map (refLab (List.ofFn b, List.ofFn b))) :
    (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par a)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U R) *
      redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par b)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U R)).trace =
      ∑ x : J₀, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((compareTL oneLc adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf)
          (RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ))
            (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0))
          ((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.take L.length)
          (((layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
            [codeLab unitTrCode] 0).2.2.1.drop L.length).take U.length)
          (strandLen (sOf ρ) L) (strandLen (sOf ρ) U)).map
          (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc)
            (List.ofFn a, List.ofFn b))) := by
  set vs := (layersStateSL ρ cfg ((groups.take j).flatMap (Group.layers ρ.words)) [.even] [(false, 0)]
    [codeLab unitTrCode] 0).2.2.1 with hvs
  set Q := decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0 with hQ
  have hpa := propForm_prefixExpr ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg a groups
      j
    e hb L U R hLUR
  have hpb := propForm_prefixExpr ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg b groups
      j
    e hb L U R hLUR
  rw [trace_redOpK_propForm σc hLUR hpa hpb]
  have hlen : L.length + U.length ≤ (w.map ρ.letter).length := by
    rw [hLUR, List.length_append, List.length_append]
    omega
  have hsl : strandLen (sOf ρ) (w.map ρ.letter) = strandLen (sOf ρ) L + (strandLen (sOf ρ) U + strandLen (sOf ρ) R) :=
    by rw [hLUR, strandLen_append, strandLen_append]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq_of_iff (fun y => propLabs_piece_eq_iff tagTr lineR a b (w.map ρ.letter) vs L.length U.length hlen
    hU x y)]
  have hrx := prefixTemplate_range ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov x
    (List.ofFn a, List.ofFn a) Q
  have hry := prefixTemplate_range ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov
    (cmpExt (tagSteps tagTr) (codeTrOf lineR) x (List.ofFn a, List.ofFn b) (vs.take L.length))
    (List.ofFn b, List.ofFn b) Q
  rw [tabLabc_eq_tabLab] at hrx hry ⊢
  rw [strandValue_compareTL (L := Lp) (par := par) (Tab := TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
      (cellF := cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) oneLc adjLetterLc conjLetterLc
      (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) σc
      (fun a => TabLc_adjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun a => TabLc_conjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun x κ k τ => tabLabc_adjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (fun x κ k τ => tabLabc_conjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (TabLc_oneLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (homogEveryL_prefix ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL
          Q) x
      (List.ofFn a, List.ofFn b) _ _ hrx.1 hrx.2 hry.1 hry.2 (by rw [hsl]; omega)
      (strandLen_pos_of_ne_nil ρ hU0),
    value_compareW_eq_trace par σc _ _ hrx.1 hrx.2 hry.1 hry.2 (by rw [hsl]; omega) (strandLen_pos_of_ne_nil ρ hU0),
    show strandLen (sOf ρ) (w.map ρ.letter) - strandLen (sOf ρ) L - strandLen (sOf ρ) U = strandLen (sOf ρ) R by
      rw [hsl]; omega]
  rfl

include hinj hcov hσ hpar hfrL hfrRL hplainL in
/-- **The trace of the reduced operator of a prefix state** is the norm template summed over the exterior labels. -/
theorem trace_redOpK_prefix_normTL [NeZero T.letters] {kt : ℕ} (t : Fin kt → Fin d) (groups : List (Group N W)) (j : ℕ)
    {w : List (CompiledLetter N)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr T.signature ([CompiledLetter.even].map ρ.letter) (w.map ρ.letter))
    (hb : buildLayers ρ [.even] ((groups.take j).flatMap (Group.layers ρ.words)) = some ⟨w, e⟩)
    (L U R : List (Fin T.letters)) (hLUR : w.map ρ.letter = L ++ (U ++ R)) :
    (redOpK σc (stateCoefAll (sOf ρ) (compiledKerL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t)
        (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0) L U R)).trace =
      ∑ x : J₀, (strandValueProgram Lp par (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)).run
        ((normTL adjLetterLc conjLetterLc (adjTabLc ρ roleOf) (conjTabLc ρ roleOf)
          (RefExprL.template (sOf ρ) (progsLc ρ roleOf (d := d) (nJ := nJ))
            (decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0))).map
          (instantiateRefL (tabLabc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc)
            (List.ofFn t, List.ofFn t))) := by
  set Q := decorateL (compiledRefsL ρ cfg groups) (compiledReaderRefsL ρ cfg groups) (prefixExpr ρ e) 0 0 with hQ
  have hp := propForm_prefixExpr ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hinj hcov cfg t groups j
    e hb L U R hLUR
  rw [trace_redOpK_propForm_self σc hLUR hp]
  have hsl : strandLen (sOf ρ) (w.map ρ.letter) = strandLen (sOf ρ) L + (strandLen (sOf ρ) U + strandLen (sOf ρ) R) :=
    by rw [hLUR, strandLen_append, strandLen_append]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrx := prefixTemplate_range ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par hcov x
    (List.ofFn t, List.ofFn t) Q
  rw [tabLabc_eq_tabLab] at hrx ⊢
  rw [strandValue_normTL (L := Lp) (par := par) (Tab := TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
      (tagS := tagSteps tagTr) (codeS := codeTrOf lineR)
      (cellF := cellLc ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc) adjLetterLc conjLetterLc
      (adjTabLc ρ roleOf) (conjTabLc ρ roleOf) σc
      (fun a => TabLc_adjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun a => TabLc_conjLetterLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc hσ a)
      (fun x κ k τ => tabLabc_adjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (fun x κ k τ => tabLabc_conjTabLc ρ roleOf tagTr lineR trXL eJ x crd frL frRL frSh plainML σc hσ κ k τ)
      (homogEveryL_prefix ρ roleOf tagTr lineR trXL eJ crd frL frRL frSh plainML σc par parI hpar hfrL hfrRL hplainL
          Q) x
      (List.ofFn t, List.ofFn t) hrx.1,
    value_test_eq_trace par σc _ hrx.1 (hrx.2.trans hsl)]

end Compiled

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
