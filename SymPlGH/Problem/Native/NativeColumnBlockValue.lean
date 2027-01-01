module

public import SymPlGH.Problem.Native.NativeColumnBlockWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedPhysicalSum
public import PlanarHom.RootedHomogeneousSemantics

/-!
# Exact value of the sorted forward block

An ordinary incoming or outgoing edge forces each vertex onto
its declared shore. Reindexing the vertex product by the two shore
lists therefore gives the literal bare block value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeColumnCoupon

open PlanarCounting.Statement (PlaneGraphInput)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators

private theorem forwardTerm_shores {L R K : Type} [CommSemiring K]
    (A : Matrix L R K) (x y : L ⊕ R) (nonzero : forwardShoreTable A x y ≠ 0) :
    (∃ a : L, x = .inl a) ∧ ∃ b : R, y = .inr b := by
  cases x <;> cases y <;> simp_all [forwardShoreTable]

/-- If both ends of every colour variable are accounted for by
the ordered edge columns, the forward sparse sum reads exactly the
two-sorted sum over assignments. -/
theorem forwardSum_eq_sorted
    {V W E L R K : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq V] [DecidableEq W] [CommSemiring K]
    (A : Matrix L R K) (left : E → V) (right : E → W)
    (coversLeft : Function.Surjective left) (coversRight : Function.Surjective right) :
    (∑ colour : V ⊕ W → L ⊕ R,
      ∏ e, forwardShoreTable A (colour (.inr (right e))) (colour (.inl (left e)))) =
      ∑ a : V → R, ∑ b : W → L, ∏ e, A (b (right e)) (a (left e)) := by
  let weight (colour : V ⊕ W → L ⊕ R) :=
    ∏ e, forwardShoreTable A (colour (.inr (right e))) (colour (.inl (left e)))
  let respects (colour : V ⊕ W → L ⊕ R) : Prop :=
    (∀ v, ∃ c : R, colour (.inl v) = .inr c) ∧
      (∀ v, ∃ c : L, colour (.inr v) = .inl c)
  let colour (pair : (V → R) × (W → L)) : V ⊕ W → L ⊕ R :=
    Sum.elim (Sum.inr ∘ pair.1) (Sum.inl ∘ pair.2)
  have wrongZero (f : V ⊕ W → L ⊕ R) (wrong : ¬ respects f) : weight f = 0 := by
    by_contra nonzero
    have reads (e : E) :=
      forwardTerm_shores A (f (.inr (right e))) (f (.inl (left e))) (by
        intro zero
        exact nonzero (Finset.prod_eq_zero (Finset.mem_univ e) zero))
    apply wrong
    exact ⟨fun v => by obtain ⟨e, rfl⟩ := coversLeft v; exact (reads e).2,
      fun v => by obtain ⟨e, rfl⟩ := coversRight v; exact (reads e).1⟩
  change (∑ f, weight f) = _
  calc
    _ = ∑ f ∈ Finset.univ.filter respects, weight f := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      by_cases good : respects f
      · rw [ite_eq_left good]
      · rw [ite_eq_right good, wrongZero f good]
    _ = ∑ pair, weight (colour pair) := by
      symm
      refine Finset.sum_bij (fun pair _ => colour pair) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro pair _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun v => ⟨pair.1 v, rfl⟩,
          fun v => ⟨pair.2 v, rfl⟩⟩⟩
      · intro a _ b _ equal
        apply Prod.ext <;> funext v
        · exact Sum.inr.inj (congrFun equal (.inl v))
        · exact Sum.inl.inj (congrFun equal (.inr v))
      · intro f mem
        have native := (Finset.mem_filter.mp mem).2
        choose a ha using native.1
        choose b hb using native.2
        refine ⟨(a, b), Finset.mem_univ _, ?_⟩
        funext v
        cases v with
        | inl v => exact (ha v).symm
        | inr v => exact (hb v).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

variable {permitted : Bool → ℕ → Prop}

end SymPlGH.TwoSorted.NativeColumnCoupon
