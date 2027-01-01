module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupMatchAlg
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A self-dual letter: bases diagonalizing the tags and matched by the cup

See Lemma 17.27. On a self-dual letter the cup pairs the coordinates at `(a, b)` with those at `(b, a)` by a
unitary matrix `c a b`, the pairings at `(a, b)` and `(b, a)` are transposes of each other, and the cup carries the
tags at `(a, b)` to the transposed tags at `(b, a)` through an involution of the tags. Given complete families of
orthogonal tag projections of rank at most one with algebraic entries, there are algebraic orthonormal bases at every
pair of labels diagonalizing the tags in which every cup is the matching of the coordinates whose tags correspond
under the involution (`exists_cupGaugeA`): at `a < b` an algebraic basis diagonalizing the tags (`exists_algDiag`), at
`a > b` the partner basis across the cup (`partnerGauge`), at `a = b` phases matching the self-pairing
(`exists_selfGauge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {X : J₀ → J₀ → Type} [∀ a b, Fintype (X a b)]
  [∀ a b, DecidableEq (X a b)] {G : Type} [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- **The indices of a basis diagonalizing projections of rank at most one are injective.** -/
theorem fam_injective_of_rank {α : Type} [Fintype α] [DecidableEq α] (T : G → Matrix α α ℂ) (W : Matrix α α ℂ)
    (fam : α → G)
    (hdiag : ∀ g, W * T g * Wᴴ = diagonal fun i => if fam i = g then 1 else 0) (hrank : ∀ g, (T g).rank ≤ 1) :
    Function.Injective fam := by
  classical
  intro i j hij
  by_contra hne
  have hr : (W * T (fam i) * Wᴴ).rank ≤ 1 := by
    refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (hrank (fam i)))
  rw [hdiag, rank_diagonal] at hr
  have h2 : 2 ≤ Fintype.card {k // (if fam k = fam i then (1 : ℂ) else 0) ≠ 0} := by
    have : ({⟨i, by simp⟩, ⟨j, by simp [hij]⟩} : Finset {k // (if fam k = fam i then (1 : ℂ) else 0) ≠ 0}).card = 2 :=
      Finset.card_pair (fun e => hne (congrArg Subtype.val e))
    rw [← this]
    exact Finset.card_le_univ _
  omega

omit [Fintype J₀] [DecidableEq J₀] [∀ a b, Fintype (X a b)] [∀ a b, DecidableEq (X a b)] [Fintype G]
  [DecidableEq G] in
/-- The partner basis of algebraic data is algebraic. -/
theorem partnerGauge_alg {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (π : α ≃ β)
    (W : Matrix α α ℂ) (c : Matrix β α ℂ) (hW : ∀ i j, W i j ∈ algNum) (hc : ∀ i j, c i j ∈ algNum) (j j' : β) :
    partnerGauge π W c j j' ∈ algNum := by
  simp only [partnerGauge, Matrix.mul_apply, matchMat, map_apply, conjTranspose_apply]
  refine sum_mem fun i _ => mul_mem (sum_mem fun k _ => mul_mem ?_ (star_mem_algNum (hW _ _)))
    (star_mem_algNum (hc _ _))
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- **Bases of a self-dual letter diagonalizing the tags and matched by the cup** (Lemma 17.27): at every pair of labels
an algebraic orthonormal basis diagonalizing the tags, with injective tag indices, in which the cup pairing the
coordinates at `(a, b)` with those at `(b, a)` is the matching of the coordinates whose tags correspond under the
involution. -/
theorem exists_cupGaugeA (T : G → ∀ a b, Matrix (X a b) (X a b) ℂ)
    (hH : ∀ g a b, (T g a b)ᴴ = T g a b) (hidem : ∀ g a b, T g a b * T g a b = T g a b)
    (horth : ∀ g h a b, g ≠ h → T g a b * T h a b = 0) (hsum : ∀ a b, ∑ g, T g a b = 1)
    (hrank : ∀ g a b, (T g a b).rank ≤ 1) (halg : ∀ g a b i j, T g a b i j ∈ algNum)
    (c : ∀ a b, Matrix (X a b) (X b a) ℂ) (hc : ∀ a b, (c a b)ᴴ * c a b = 1 ∧ c a b * (c a b)ᴴ = 1)
    (hsym : ∀ a b, c b a = (c a b)ᵀ) (ι : G → G) (hι : Function.Involutive ι)
    (hcomm : ∀ g a b, T g a b * c a b = c a b * (T (ι g) b a)ᵀ) (hcalg : ∀ a b i j, c a b i j ∈ algNum) :
    ∃ (V : ∀ a b, Matrix (X a b) (X a b) ℂ) (fam : ∀ a b, X a b → G),
      (∀ a b, (V a b)ᴴ * V a b = 1 ∧ V a b * (V a b)ᴴ = 1) ∧
      (∀ g a b, V a b * T g a b * (V a b)ᴴ = diagonal fun i => if fam a b i = g then 1 else 0) ∧
      (∀ a b i' i, (V a b * c a b * (V b a)ᵀ) i' i = if fam a b i' = ι (fam b a i) then 1 else 0) ∧
      (∀ a b i j, V a b i j ∈ algNum) ∧ (∀ a b, Function.Injective (fam a b)) := by
  classical
  choose W famW hWu hWd hWa using fun a b => exists_algDiag (fun g => T g a b) (fun g => hH g a b)
    (fun g => hidem g a b) (fun g h => horth g h a b) (hsum a b) (fun g => halg g a b)
  have hinjW : ∀ a b, Function.Injective (famW a b) := fun a b =>
    fam_injective_of_rank (fun g => T g a b) (W a b) (famW a b) (hWd a b) (fun g => hrank g a b)
  have hcard : ∀ a b, Fintype.card (X b a) = Fintype.card (X a b) := fun a b =>
    card_eq_of_unitary (c a b) (hc a b).1 (hc a b).2
  let π : ∀ a b, X b a ≃ X a b := fun a b => Fintype.equivOfCardEq (hcard a b)
  choose S p hSu hSd hpf hSc hSa using fun a => exists_selfGauge (W a a) (c a a) (hWu a a) (hc a a)
    (hsym a a).symm ι hι (fun g => T g a a) (famW a a) (hinjW a a) (hWd a a) (fun g => hcomm g a a)
  let e := Fintype.equivFin J₀
  let V : ∀ a b, Matrix (X a b) (X a b) ℂ := fun a b =>
    if hab : a = b then hab ▸ S a else if (e a : ℕ) < e b then W a b else partnerGauge (π a b) (W b a) (c a b)
  let fam : ∀ a b, X a b → G := fun a b =>
    if a = b ∨ (e a : ℕ) < e b then famW a b else fun i' => ι (famW b a ((π a b).symm i'))
  have hVs : ∀ a, V a a = S a := fun a => by simp only [V, dite_eq_left rfl]
  have hfs : ∀ a, fam a a = famW a a := fun a => by simp only [fam, ite_eq_left (Or.inl rfl)]
  have hVl : ∀ a b, (e a : ℕ) < e b → V a b = W a b := fun a b h => by
    have hab : a ≠ b := fun e' => by subst e'; exact lt_irrefl _ h
    simp only [V, dite_eq_right hab, ite_eq_left h]
  have hfl : ∀ a b, (e a : ℕ) < e b → fam a b = famW a b := fun a b h => by
    simp only [fam, ite_eq_left (Or.inr h)]
  have hVg : ∀ a b, (e b : ℕ) < e a → V a b = partnerGauge (π a b) (W b a) (c a b) := fun a b h => by
    have hab : a ≠ b := fun e' => by subst e'; exact lt_irrefl _ h
    simp only [V, dite_eq_right hab, ite_eq_right (show ¬ (e a : ℕ) < e b by omega)]
  have hfg : ∀ a b, (e b : ℕ) < e a → fam a b = fun i' => ι (famW b a ((π a b).symm i')) := fun a b h => by
    have hab : a ≠ b := fun e' => by subst e'; exact lt_irrefl _ h
    simp only [fam, ite_eq_right (show ¬ (a = b ∨ (e a : ℕ) < e b) from fun h' => h'.elim hab (by omega))]
  have htri : ∀ a b, a = b ∨ (e a : ℕ) < e b ∨ (e b : ℕ) < e a := fun a b => by
    rcases lt_trichotomy (e a : ℕ) (e b) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (e.injective (Fin.ext h))
    · exact Or.inr (Or.inr h)
  refine ⟨V, fam, fun a b => ?_, fun g a b => ?_, fun a b i' i => ?_, fun a b i j => ?_, fun a b => ?_⟩
  · rcases htri a b with rfl | h | h
    · rw [hVs]; exact hSu a
    · rw [hVl a b h]; exact hWu a b
    · rw [hVg a b h]; exact partnerGauge_unitary (π a b) (W b a) (c a b) (hWu b a) (hc a b)
  · rcases htri a b with rfl | h | h
    · rw [hVs, hfs]; exact hSd a g
    · rw [hVl a b h, hfl a b h]; exact hWd a b g
    · rw [hVg a b h, hfg a b h]
      exact partnerGauge_diag (π a b) (W b a) (c a b) (hc a b).1 ι hι (fun g => T g b a) (fun g => T g a b)
        (famW b a) (hWd b a) (fun g => hcomm g a b) g
  · rcases htri a b with rfl | h | h
    · rw [hVs, hfs, hSc a]
      exact if_congr ⟨fun e' => by rw [e', hpf, hι], fun e' => (hinjW a a (by rw [hpf, e', hι])).symm⟩ rfl rfl
    · rw [hVl a b h, hVg b a h, hfl a b h, hfg b a h, hsym b a,
        partnerGauge_cup_rev (π b a) (W a b) (c b a) (hWu a b).2 (hc b a).1]
      simp only [transpose_apply, matchMat]
      refine if_congr ⟨fun e' => ?_, fun e' => ?_⟩ rfl rfl
      · rw [e', Equiv.symm_apply_apply, hι]
      · rw [hι] at e'
        rw [hinjW a b e', Equiv.apply_symm_apply]
    · rw [hVg a b h, hVl b a h, hfg a b h, hfl b a h,
        partnerGauge_cup (π a b) (W b a) (c a b) (hWu b a).2 (hc a b).1]
      simp only [matchMat]
      refine if_congr ⟨fun e' => by rw [e', Equiv.symm_apply_apply], fun e' => ?_⟩ rfl rfl
      have := hinjW b a (hι.injective e')
      rw [← this, Equiv.apply_symm_apply]
  · rcases htri a b with rfl | h | h
    · rw [hVs]; exact hSa a (hWa a a) (hcalg a a) i j
    · rw [hVl a b h]; exact hWa a b i j
    · rw [hVg a b h]; exact partnerGauge_alg (π a b) (W b a) (c a b) (hWa b a) (hcalg a b) i j
  · rcases htri a b with rfl | h | h
    · rw [hfs]; exact hinjW a a
    · rw [hfl a b h]; exact hinjW a b
    · rw [hfg a b h]
      exact hι.injective.comp ((hinjW b a).comp (π a b).symm.injective)

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
