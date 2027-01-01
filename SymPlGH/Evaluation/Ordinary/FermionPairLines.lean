module

public import SymPlGH.Evaluation.Ordinary.FermionJ0Fibre
public import SymPlGH.Evaluation.Ordinary.FermionicPalette

/-!
# Field lines on the fibre over the pairs

Theorem 17.23 (for `b` in `J_0`, `tau(b)` is the left label of the one-dimensional fibre of `L` over the right
label `b`), Lemma 17.16 (for an invertible simple `L` and each right label `b`, `F'(L)_(*,b)` is one
dimensional; labels read on `J₀ = J / ⟨f⟩`).

A letter with one coordinate at each pair of labels joined by a permutation of the labels of the regular fibre with
the move of a fermion is carried by the move: its permutation commutes with the flip of the exponent
(`linePerm_flip`). On the fibre over the pairs it has one coordinate at each pair of pairs joined by the permutation
of the pairs it induces (`pairLinePerm`, `pairLine_card`), and the inverse permutations of the regular fibre induce
inverse permutations of the pairs (`pairLinePerm_inv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀) {W : Word L} (p : Equiv.Perm (J₀ × Bool))
  (hp : ∀ b c, Fintype.card (R.Idx W b c) = if c = p b then 1 else 0)
include hp

/-- **The permutation of a line commutes with the flip of the exponent.** -/
theorem linePerm_flip (b : J₀ × Bool) : p (flipLabel b) = flipLabel (p b) := by
  have h := R.card_flip W b (p b)
  rw [hp, hp, ite_eq_left rfl] at h
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h
  exact absurd h (by norm_num)

/-- The line permutation on even exponents is injective in the pair label. -/
theorem linePerm_fst_injective : Function.Injective fun b : J₀ => (p (b, false)).1 := by
  intro b b' h
  simp only at h
  by_cases e : (p (b, false)).2 = (p (b', false)).2
  · have := p.injective (Prod.ext h e)
    simpa using this
  · have hf : p (b, false) = p (flipLabel (b', false)) := by
      rw [linePerm_flip R p hp]
      refine Prod.ext h ?_
      show (p (b, false)).2 = !(p (b', false)).2
      cases hx : (p (b, false)).2 <;> cases hy : (p (b', false)).2 <;> simp_all
    have := p.injective hf
    simp [flipLabel] at this

/-- **The permutation of the pairs induced by a line.** -/
def pairLinePerm : Equiv.Perm J₀ :=
  Equiv.ofBijective (fun b : J₀ => (p (b, false)).1)
    (Finite.injective_iff_bijective.mp (linePerm_fst_injective R p hp))

/-- The line permutation on the pairs is the first component of the line permutation. -/
theorem pairLinePerm_apply (b : J₀) : pairLinePerm R p hp b = (p (b, false)).1 := rfl

/-- **A line has one coordinate on the fibre over the pairs at each pair of pairs joined by its permutation.** -/
theorem pairLine_card (b c : J₀) :
    Fintype.card (R.pairFibre.Idx W b c) = if c = pairLinePerm R p hp b then 1 else 0 := by
  rw [show Fintype.card (R.pairFibre.Idx W b c) =
      Fintype.card (R.Idx W (b, false) (c, false)) + Fintype.card (R.Idx W (b, false) (c, true))
    from R.card_fermionIdx W b c, hp, hp, pairLinePerm_apply]
  obtain ⟨c', s⟩ := p (b, false)
  cases s <;> by_cases h : c = c' <;> simp [h]

omit hp in
/-- **Inverse permutations of lines induce inverse permutations of the pairs.** -/
theorem pairLinePerm_inv {W' : Word L} (p' : Equiv.Perm (J₀ × Bool))
    (hp' : ∀ b c, Fintype.card (R.Idx W' b c) = if c = p' b then 1 else 0)
    (hp : ∀ b c, Fintype.card (R.Idx W b c) = if c = p b then 1 else 0)
    (hinv : ∀ m, p' (p m) = m) (m : J₀) : pairLinePerm R p' hp' (pairLinePerm R p hp m) = m := by
  rw [pairLinePerm_apply, pairLinePerm_apply]
  rcases hq : p (m, false) with ⟨c, s⟩
  cases s with
  | false =>
    have := hinv (m, false)
    rw [hq] at this
    rw [this]
  | true =>
    have e : ((c, false) : J₀ × Bool) = flipLabel (p (m, false)) := by rw [hq]; rfl
    rw [e, linePerm_flip R p' hp', hinv]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
