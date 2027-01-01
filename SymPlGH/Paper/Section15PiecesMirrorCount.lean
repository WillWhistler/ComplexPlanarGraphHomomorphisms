module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Matching the mirror summands by their counts

Each nonzero summand on the first side chooses a nonzero summand on the
second side in its own fibre. Orthogonality makes the choice injective.
Counting over all fibres makes it surjective and forces each choice to
be unique.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

/-- Equal support counts turn absorption of nonzero summands into equality. -/
theorem mirror_of_equal_counts {I X D : Type} [Fintype I] [Fintype X] [Fintype D]
    (A B : X → I → Matrix D D ℂ)
    (hi : ∀ x i, A x i * A x i = A x i)
    (ho : ∀ x i j, i ≠ j → A x i * A x j = 0)
    (hs : ∀ x, ∑ i, A x i = ∑ i, B x i)
    (hab : ∀ x i j, A x i * B x j = 0 ∨ A x i * B x j = B x j)
    (hc : ∀ i, Nat.card {x // A x i ≠ 0} = Nat.card {x // B x i ≠ 0})
    (x : X) (j : I) (hn : B x j ≠ 0) : ∃ i, A x i = B x j := by
  classical
  have hsum (y : X) (i : I) : ∑ l, A y i * B y l = A y i := by
    rw [← Matrix.mul_sum, ← hs y, Matrix.mul_sum,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun l _ hl => ho y i l hl.symm), hi]
  let SA := Σ i, {y // A y i ≠ 0}
  let SB := Σ i, {y // B y i ≠ 0}
  let hits : SA → SB → Prop := fun u v =>
    u.2.val = v.2.val ∧ A v.2.val u.1 * B v.2.val v.1 = B v.2.val v.1
  have cover (u : SA) : ∃ v, hits u v := by
    obtain ⟨i,y,hy⟩ := u
    have hne : ∑ l, A y i * B y l ≠ 0 := (hsum y i).trans_ne hy
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hb : B y l ≠ 0 := fun e => hl (by rw [e, Matrix.mul_zero])
    exact ⟨⟨l,y,hb⟩, rfl, (hab y i l).resolve_left hl⟩
  have unique {u u' : SA} {v : SB} (h : hits u v) (h' : hits u' v) : u = u' := by
    have he : u.1 = u'.1 := by
      by_contra hne
      have hz : A v.2.val u.1 * (A v.2.val u'.1 * B v.2.val v.1) = 0 := by
        rw [← Matrix.mul_assoc, ho _ _ _ hne, Matrix.zero_mul]
      rw [h'.2, h.2] at hz
      exact v.2.property hz
    have hx : u.2.val = u'.2.val := h.1.trans h'.1.symm
    obtain ⟨i,y,hy⟩ := u
    obtain ⟨i',y',hy'⟩ := u'
    change i = i' at he
    change y = y' at hx
    subst i' y'
    rfl
  let f : SA → SB := fun u => Classical.choose (cover u)
  have hf (u : SA) : hits u (f u) := Classical.choose_spec (cover u)
  have hinj : Function.Injective f := fun u u' h => unique (h ▸ hf u : hits u (f u')) (hf u')
  have hcard : Nat.card SA = Nat.card SB := by
    unfold SA SB
    rw [Nat.card_sigma, Nat.card_sigma]
    exact Finset.sum_congr rfl fun i _ => hc i
  have hsur := ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩).2
  have forced {u : SA} {v : SB} (h : hits u v) : f u = v := by
    obtain ⟨u', rfl⟩ := hsur v
    exact congrArg f (unique h (hf u'))
  obtain ⟨u, hu⟩ := hsur (⟨j,x,hn⟩ : SB)
  have hj : hits u ⟨j,x,hn⟩ := hu ▸ hf u
  refine ⟨u.1, ?_⟩
  rw [← hsum x u.1, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) ?_]
  · exact hj.2
  intro l _ hlj
  by_contra hne
  have hl : B x l ≠ 0 := fun e => hne (by rw [e, Matrix.mul_zero])
  have hh : hits u ⟨l,x,hl⟩ := ⟨hj.1, (hab x u.1 l).resolve_left hne⟩
  exact hlj (congrArg Sigma.fst ((forced hh).symm.trans hu))

end SymPlGH.Paper.Section15Steps
