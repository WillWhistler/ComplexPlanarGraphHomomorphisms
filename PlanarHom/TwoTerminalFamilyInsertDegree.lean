module

public import PlanarHom.PlanarHeterogeneousGadgetInsertion
public import PlanarHom.TwoTerminalParallelDegree

/-!
# Incidence degrees after heterogeneous two-terminal insertion

The gadget used at an edge occurrence may depend on that occurrence. An
odd-type gadget at every occurrence preserves the even-degree promise.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

variable {V E : Type*} {I F : E → Type*}
  [Fintype E] [∀ e, Fintype (F e)]

noncomputable section

local instance (priority := 10000) familyDecidableEq
    (α : Type*) : DecidableEq α :=
  Classical.decEq α

private theorem degree_eq_endpoint_sum {W T : Type*}
    [Fintype T] (G : MultiGraph W T) (v : W) :
    G.degree v =
      ∑ e : T, ((if G.src e = v then 1 else 0) +
        (if G.dst e = v then 1 else 0)) := by
  classical
  rw [degree, Finset.card_filter, Finset.card_filter]
  exact (Finset.sum_add_distrib).symm

omit [Fintype E] in
private theorem insertFamilyVertex_old_indicator
    (G : MultiGraph V E) (e : E) (x : Bool ⊕ I e) (v : V) :
    (if G.insertFamilyVertex e x = Sum.inl v then 1 else 0) =
      (if G.src e = v ∧ x = Sum.inl false then 1 else 0) +
      (if G.dst e = v ∧ x = Sum.inl true then 1 else 0) := by
  cases x with
  | inl b => cases b <;> simp [insertFamilyVertex]
  | inr i => simp [insertFamilyVertex]

omit [Fintype E] in
private theorem insertFamily_end_sum (G : MultiGraph V E)
    (K : ∀ e, TwoTerminal (I e) (F e)) (e : E) (v : V) :
    (∑ f : F e,
      ((if G.insertFamilyVertex e ((K e).src f) = Sum.inl v then 1 else 0) +
       (if G.insertFamilyVertex e ((K e).dst f) = Sum.inl v then 1 else 0))) =
      (if G.src e = v then (K e).degree (Sum.inl false) else 0) +
      (if G.dst e = v then (K e).degree (Sum.inl true) else 0) := by
  classical
  rw [degree_eq_endpoint_sum (K e) (Sum.inl false),
    degree_eq_endpoint_sum (K e) (Sum.inl true)]
  simp_rw [insertFamilyVertex_old_indicator]
  by_cases hs : G.src e = v
  · by_cases ht : G.dst e = v
    · simp [hs, ht, Finset.sum_add_distrib,
        Nat.add_assoc, Nat.add_left_comm]
    · simp [hs, ht, Finset.sum_add_distrib]
  · by_cases ht : G.dst e = v
    · simp [hs, ht, Finset.sum_add_distrib]
    · simp [hs, ht]

theorem insertFamily_degree_old (G : MultiGraph V E)
    (K : ∀ e, TwoTerminal (I e) (F e)) (v : V) :
    (G.insertFamily K).degree (Sum.inl v) =
      ∑ e : E,
        ((if G.src e = v then (K e).degree (Sum.inl false) else 0) +
         (if G.dst e = v then (K e).degree (Sum.inl true) else 0)) := by
  classical
  rw [degree_eq_endpoint_sum (G.insertFamily K) (Sum.inl v),
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  change (∑ f : F e,
    ((if G.insertFamilyVertex e ((K e).src f) = Sum.inl v then 1 else 0) +
     (if G.insertFamilyVertex e ((K e).dst f) = Sum.inl v then 1 else 0))) = _
  exact insertFamily_end_sum G K e v

theorem insertFamily_degree_private (G : MultiGraph V E)
    (K : ∀ e, TwoTerminal (I e) (F e))
    (e : E) (i : I e) :
    (G.insertFamily K).degree (Sum.inr ⟨e, i⟩) =
      (K e).degree (Sum.inr i) := by
  classical
  rw [degree_eq_endpoint_sum (G.insertFamily K) (Sum.inr ⟨e, i⟩),
    Fintype.sum_sigma]
  have hsingle :
      (∑ e' : E, ∑ f : F e',
        ((if G.insertFamilyVertex e' ((K e').src f) = Sum.inr ⟨e, i⟩ then 1 else 0) +
         (if G.insertFamilyVertex e' ((K e').dst f) = Sum.inr ⟨e, i⟩ then 1 else 0))) =
      ∑ f : F e,
        ((if G.insertFamilyVertex e ((K e).src f) = Sum.inr ⟨e, i⟩ then 1 else 0) +
         (if G.insertFamilyVertex e ((K e).dst f) = Sum.inr ⟨e, i⟩ then 1 else 0)) := by
    apply Finset.sum_eq_single e
    · intro e' _ hne
      apply Finset.sum_eq_zero
      intro f _
      have hs : G.insertFamilyVertex e' ((K e').src f) ≠ Sum.inr ⟨e, i⟩ := by
        cases h : (K e').src f with
        | inl b =>
            cases b <;> simp [insertFamilyVertex]
        | inr j =>
            intro hh
            have hp : (⟨e', j⟩ : Σ e, I e) = ⟨e, i⟩ :=
              Sum.inr.inj (show (Sum.inr (⟨e', j⟩ : Σ e, I e) :
                V ⊕ (Σ e, I e)) = Sum.inr ⟨e, i⟩ by
                  simpa only [insertFamilyVertex] using hh)
            exact hne (congrArg Sigma.fst hp)
      have ht : G.insertFamilyVertex e' ((K e').dst f) ≠ Sum.inr ⟨e, i⟩ := by
        cases h : (K e').dst f with
        | inl b =>
            cases b <;> simp [insertFamilyVertex]
        | inr j =>
            intro hh
            have hp : (⟨e', j⟩ : Σ e, I e) = ⟨e, i⟩ :=
              Sum.inr.inj (show (Sum.inr (⟨e', j⟩ : Σ e, I e) :
                V ⊕ (Σ e, I e)) = Sum.inr ⟨e, i⟩ by
                  simpa only [insertFamilyVertex] using hh)
            exact hne (congrArg Sigma.fst hp)
      simp [hs, ht]
    · intro hne
      exact False.elim (hne (Finset.mem_univ e))
  change (∑ e' : E, ∑ f : F e',
      ((if G.insertFamilyVertex e' ((K e').src f) = Sum.inr ⟨e, i⟩ then 1 else 0) +
       (if G.insertFamilyVertex e' ((K e').dst f) = Sum.inr ⟨e, i⟩ then 1 else 0))) = _
  rw [hsingle]
  rw [degree_eq_endpoint_sum (K e) (Sum.inr i)]
  apply Finset.sum_congr rfl
  intro f _
  have hs :
      (G.insertFamilyVertex e ((K e).src f) = Sum.inr ⟨e, i⟩) ↔
        (K e).src f = Sum.inr i := by
    cases h : (K e).src f with
    | inl b =>
        cases b <;> simp [insertFamilyVertex]
    | inr j =>
        simp [insertFamilyVertex]
  have ht :
      (G.insertFamilyVertex e ((K e).dst f) = Sum.inr ⟨e, i⟩) ↔
        (K e).dst f = Sum.inr i := by
    cases h : (K e).dst f with
    | inl b =>
        cases b <;> simp [insertFamilyVertex]
    | inr j =>
        simp [insertFamilyVertex]
  simp only [hs, ht]

theorem insertFamily_evenDegree_old_of_oddType
    (G : MultiGraph V E) (K : ∀ e, TwoTerminal (I e) (F e))
    (hG : ∀ v : V, Even (G.degree v))
    (hK : ∀ e, TwoTerminal.OddType (K e)) (v : V) :
    Even ((G.insertFamily K).degree (Sum.inl v)) := by
  rw [insertFamily_degree_old]
  let kterm (e : E) : ℕ :=
    (if G.src e = v then (K e).degree (Sum.inl false) else 0) +
    (if G.dst e = v then (K e).degree (Sum.inl true) else 0)
  let gterm (e : E) : ℕ :=
    (if G.src e = v then 1 else 0) +
    (if G.dst e = v then 1 else 0)
  have hterm (e : E) : kterm e % 2 = gterm e % 2 := by
    have hl : (K e).degree (Sum.inl false) % 2 = 1 :=
      Nat.odd_iff.mp ((hK e).1 false)
    have hr : (K e).degree (Sum.inl true) % 2 = 1 :=
      Nat.odd_iff.mp ((hK e).1 true)
    by_cases hs : G.src e = v <;>
      by_cases ht : G.dst e = v <;>
      simp [kterm, gterm, hs, ht, Nat.add_mod, hl, hr]
  have hsum : (∑ e : E, kterm e) % 2 =
      (∑ e : E, gterm e) % 2 := by
    calc
      _ = (∑ e : E, kterm e % 2) % 2 := Finset.sum_nat_mod _ _ _
      _ = (∑ e : E, gterm e % 2) % 2 := by
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        apply Finset.sum_congr rfl
        intro e _
        exact hterm e
      _ = _ := (Finset.sum_nat_mod _ _ _).symm
  have hhost : Even (∑ e : E, gterm e) := by
    simpa only [degree_eq_endpoint_sum G v] using hG v
  exact Nat.even_iff.mpr (hsum.trans (Nat.even_iff.mp hhost))

theorem insertFamily_evenDegree_of_oddType
    (G : MultiGraph V E) (K : ∀ e, TwoTerminal (I e) (F e))
    (hG : ∀ v : V, Even (G.degree v))
    (hK : ∀ e, TwoTerminal.OddType (K e)) :
    ∀ v : V ⊕ (Σ e, I e), Even ((G.insertFamily K).degree v) := by
  intro v
  cases v with
  | inl old => exact G.insertFamily_evenDegree_old_of_oddType K hG hK old
  | inr fresh =>
      rcases fresh with ⟨e, i⟩
      rw [insertFamily_degree_private]
      exact (hK e).2 i

end
end PlanarHom.MultiGraph
