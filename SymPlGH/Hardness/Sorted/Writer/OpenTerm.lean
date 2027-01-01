module

public import SymPlGH.Hardness.Sorted.CyclesRealize
public import SymPlGH.Geometry.PlanarBoundaryValue

/-!
# Realized tensors form a term class

Theorem 27.1 and Lemma 21.5: the tensors realized, up to a
nonzero scalar, by one-shore plane gadgets over a palette holding `eq3` on
the left and the identity binary on the right are closed under the plane
operations (`realized_term_class`): the unit and the cup are drawn from `eq3`
and its closed loop, the other operations are realized by gluing the gadgets. The equality of
every arity is realized (`realized_allEq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.Boolean (Cube)
open scoped Classical

variable {d e : ℕ} {F : Type} [Field F] {cube : Fin d ≃ Cube e} {emb : F →+* ℂ}
  {palette : Palette F d}

/-- The all-equal tensor: one on lists whose entries are all equal. -/
def allEq (l : List (Cube e)) : ℂ := if ∀ x ∈ l, ∀ y ∈ l, x = y then 1 else 0

/-- With the identity on the right and `eq3` on the left, the constant one unary is realized. -/
theorem realized_ones (I : IdentityRight palette) (heq : LeftHas cube emb palette 3 eq3) :
    Realized cube emb palette 1 (fun _ => 1) := by
  refine ((Realized.of_leftHas heq).contract_first I).congr fun l hl => ?_
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
  simp only [eq3, List.getD_cons_zero, List.getD_cons_succ, true_and]
  rw [Finset.sum_ite_eq']
  simp

/-- With the identity on the right and `eq3` on the left, the constant one nullary is realized. -/
theorem realized_unit (I : IdentityRight palette) (heq : LeftHas cube emb palette 3 eq3) :
    Realized cube emb palette 0 (fun _ => 1) := by
  have h1 := realized_ones I heq
  have h0 := (h1.juxt h1).contract_first (m := 0) I
  have hN : ((Fintype.card (Cube e) : ℕ) : F) ≠ 0 := by
    intro h
    have := congrArg emb h
    simp only [map_natCast, map_zero, Nat.cast_eq_zero, Fintype.card_ne_zero] at this
  refine (h0.smul _ (inv_ne_zero hN)).congr fun l _ => ?_
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, map_inv₀, map_natCast]
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- With the identity on the right and `eq3` on the left, the cup binary is realized. -/
theorem realized_cup (I : IdentityRight palette) (heq : LeftHas cube emb palette 3 eq3) :
    Realized cube emb palette 2 (fun l => match l with
      | [a, b] => if a = b then 1 else 0
      | _ => 0) := by
  have h := (((Realized.of_leftHas heq).juxt (realized_ones I heq)).cast
    (show 3 + 1 = 2 + 2 + 0 by rfl)).contract (m := 2) (k := 0) I
  refine h.congr fun l hl => ?_
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  simp only [List.take, List.drop, List.cons_append, List.nil_append, mul_one, eq3,
    List.getD_cons_zero, List.getD_cons_succ]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hz; simp [Ne.symm hz]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hab]
    · intro z _; simp only [hab, false_and, ↓reduceIte]

/-- **Realized tensors form a term class.** -/
theorem realized_term_class (I : IdentityRight palette) (heq : LeftHas cube emb palette 3 eq3) :
    SymPlGH.Geometry.TermClass (fun n (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e) => Realized cube emb palette n f) where
  congr hf h := hf.congr h
  unit := realized_unit I heq
  cup := (realized_cup I heq).congr fun l _ => by rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | rfl | (dsimp only; convert rfl)
  rotate hf := hf.rotate
  juxt hf hg := hf.juxt hg
  contract hf := hf.contract I

/-- Summing the all-equal tensor against `eq3` on a new pair extends it by the pair. -/
theorem allEq_append_pair (p : List (Cube e)) (a b : Cube e) :
    (∑ z : Cube e, allEq (p ++ [z]) * eq3 [z, a, b]) = allEq (p ++ [a, b]) := by
  rw [Finset.sum_eq_single a]
  · simp only [eq3, List.getD_cons_zero, List.getD_cons_succ, true_and]
    unfold allEq
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      congr 1
      apply propext
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h x hx y hy
        exact h x (by rcases hx with hx | hx | hx <;> simp_all) y (by rcases hy with hy | hy | hy <;> simp_all)
      · intro h x hx y hy
        exact h x (by rcases hx with hx | hx <;> simp_all) y (by rcases hy with hy | hy <;> simp_all)
    · simp only [hab, ↓reduceIte, mul_zero]
      symm
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro h
      exact hab (h a (by simp) b (by simp))
  · intro z _ hz
    simp [eq3, hz]
  · simp

/-- **The equality of every arity is realized.** -/
theorem realized_allEq (I : IdentityRight palette) (heq : LeftHas cube emb palette 3 eq3) :
    ∀ n, Realized cube emb palette n allEq
  | 0 => (realized_unit I heq).congr fun l hl => by
      rw [List.length_eq_zero_iff.mp hl]; simp [allEq]
  | 1 => (realized_ones I heq).congr fun l hl => by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl; simp [allEq]
  | n + 2 => by
      have hp := realized_allEq I heq (n + 1)
      have h := ((hp.juxt (Realized.of_leftHas heq)).cast
        (show n + 1 + 3 = n + 2 + 2 by omega)).contract (m := n) (k := 2) I
      refine h.congr fun l hl => ?_
      obtain ⟨p, q, hpq, hq⟩ : ∃ p q, l = p ++ q ∧ q.length = 2 :=
        ⟨l.take n, l.drop n, (List.take_append_drop _ _).symm, by simp [hl]⟩
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hq
      subst hpq
      have hpl : p.length = n := by simpa using hl
      rw [← allEq_append_pair]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [List.take_left' hpl, List.drop_left' hpl]
      have hlen : (p ++ [z]).length = n + 1 := by simp [hpl]
      rw [show p ++ z :: z :: [a, b] = (p ++ [z]) ++ [z, a, b] by simp,
        List.take_left' hlen, List.drop_left' hlen]

end SymPlGH.Hardness.Sorted.Writer
