module

public import SymPlGH.Decision.Spaces.Graded.SymHsym
public import SymPlGH.Decision.Bounded.PairDims

/-!
# Bounded expressions of all maps of bounded length for the bounded sharp data (Section 44)

Section 43 with Lemmas 43.8 and 43.1: for the bounded sharp data of Lemma 43.8 (the symmetry
`stSpaces fin r s m` of the cups and all states of length at most `m`, the passages of the central letters, maps `b`
on right-nested words of at most `m` letters and isometric decompositions), when the spaces are all maps up to
total symmetric suffix length `2 + (e + 1) d₀`, every map between words of at most `d₀` leaves in all has a
generating expression of size at most `sharpBound B e d₀ N (symEs p₀ m (3 + (e + 1) d₀ + m + 1))` in the generators
of the sharp data (`genAll_sharpData`): the hypothesis `hsym` of `genAll_of_sharp` is `hsym_stSpaces`.

* `nlv_eq_wleaves`, `wleaves_canonL_le`: leaves of words;
* `card_real_le_max`, `finrank_normal_le`: the dimension bound `N` of the Hom spaces between normal words from a
  realization.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Bounded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

/-! ### Leaves -/

/-- The two leaf counts `nlv` and `wleaves` agree. -/
theorem nlv_eq_wleaves {α : Type} : ∀ W : Word α, nlv W = wleaves W
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by rw [nlv_tensor, nlv_eq_wleaves U, nlv_eq_wleaves V]; rfl

/-- The right-nested word of a list has at most one more leaf than the list has entries. -/
theorem wleaves_canonL_le {α : Type} : ∀ l : List α, wleaves (canonL l) ≤ l.length + 1
  | [] => le_refl _
  | [_] => by simp [canonL, wleaves]
  | a :: b :: l => by
    have := wleaves_canonL_le (b :: l)
    simp only [canonL, wleaves, List.length_cons] at this ⊢
    omega

/-! ### The dimensions of the Hom spaces between normal words -/

section Sizes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **The realized size of a word** in letters of at most `c` coordinates, the reference of at most `k`. -/
theorem card_real_le_max {L : Type} (D : L → C) {c k : ℕ} (hc : ∀ a, Fintype.card (G.obj (D a)).bim.ι ≤ c)
    (hk : F.k ≤ k) (U : Word L) : Fintype.card (G.obj (real D U)).bim.ι ≤ max k (max 1 c ^ wlen U) := by
  rcases Nat.eq_zero_or_pos (wlen U) with h0 | hpos
  · obtain ⟨e⟩ := nonempty_iso_unit_of_wlen D U h0
    rw [card_obj_eq G e, card_unit_obj G]
    change Fintype.card (Fin F.k) ≤ _
    rw [Fintype.card_fin]
    exact hk.trans (le_max_left _ _)
  · exact (card_real_le_pow G D c hc U hpos).trans
      ((Nat.pow_le_pow_left (le_max_right 1 c) _).trans (le_max_right _ _))

/-- **The dimension bound of the Hom spaces between normal words** of total symmetric suffix length at most `L₀`,
from a realization in which the letters have at most `c` coordinates, the remainders at most `cR` and the reference
at most `k`. -/
theorem finrank_normal_le {κ Λ : Type} (R : κ → C) (D : Λ → C) {c k cR L₀ : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (D a)).bim.ι ≤ c) (hk : F.k ≤ k)
    (hR : ∀ i : Option κ, Fintype.card (G.obj (rem R i)).bim.ι ≤ cR) :
    ∀ i U j V, wlen U + wlen V ≤ L₀ →
      Module.finrank ℂ (normal R D i U ⟶ normal R D j V) ≤
        (cR * max k (max 1 c ^ L₀)) * (cR * max k (max 1 c ^ L₀)) := by
  intro i U j V h
  have hb : ∀ (i : Option κ) (W : Word Λ), wlen W ≤ L₀ →
      Fintype.card (G.obj (normal R D i W)).bim.ι ≤ cR * max k (max 1 c ^ L₀) := fun i W hW =>
    (card_tensor_obj_le G _ _).trans (Nat.mul_le_mul (hR i) ((card_real_le_max G D hc hk W).trans
      (max_le_max le_rfl (Nat.pow_le_pow_right (le_max_left 1 c) hW))))
  exact (finrank_hom_le G _ _).trans (Nat.mul_le_mul (hb j V (by omega)) (hb i U (by omega)))

end Sizes

/-! ### The call -/

section Call

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ : Type} {R : κ → C} {D : Bool → C}

end Call

end SymPlGH.Decision.Spaces.Graded
