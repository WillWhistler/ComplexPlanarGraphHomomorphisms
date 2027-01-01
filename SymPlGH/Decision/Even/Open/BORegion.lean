module

public import SymPlGH.Decision.Even.Open.BBRegion

/-!
# The outer region under an outer black bigon

Lemma 14.9 (the same calculation applies if the exterior connects two boundary points to each
other) and Theorem 42.1 (BO: the old exterior contraction is kept across the two new pieces, even if one side
is now an isolated marked tree. It need not factor; the outer region is read from the marks). The decorations
change as at a black bigon (`BBChange`); the outer face `O`, listed `re₁ :: A ++ re₂ :: Bs` (the run `A` on the side of
`x`, the run `Bs` on the side of `y`), splits into the faces `A` and `Bs`.

* `bo_reading_old`, `bo_reading_side`: the reading of `O` is `Bc ++ (J ++ seg h₂) ++ Ac ++ (I ++ seg h₁)` (`Ac`, `Bc`
  the entries of the two runs); the new face `A` reads `Ac ++ xgItems ++ seg h₂` and the new face `Bs` reads
  `Bc ++ ygItems ++ seg h₁`. Cyclically, the part of `O` on the side of `x` is followed by the cup legs `zLx`, `zpx`
  of the graft at `P_x`, and the part on the side of `y` by the cup legs `zpy`, `zLy` of the graft at `Q_y`.
* `boMerge`, `boMerge_value`: read from the marks, the old outer reading is `U₂ V₁ m₂ V₂ U₁ m₁` (`U` the part of the
  side of the first mark, `V` the other part) and the new one is `U₂ c₁ c₂ᵣ U₁ m₁ V₂ d₁ d₂ᵣ V₁ m₂`; the new map reads the
  old one on the old legs times the two indicators joining `c₂` to `d₁` and `c₁` to `d₂` (`bo_outer_value`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable {D : Type}

/-! ### The readings of the outer face and of its two parts -/

/-- **The reading of the outer face at BO** (Section 14): listed `re₁ :: A ++ re₂ :: b₀ :: B'`, the entries of the run
`b₀ :: B'` (side of `y`), the fringes of `e₂` with the corner `h₂` of `x`, the entries of the run `A` (side of `x`), and
the fringes of `e₁` with the corner `h₁` of `y`. -/
theorem bo_reading_old (dc : Deco D) {e₁ e₂ h₁ h₂ re₁ re₂ b₀ : D} (A B' : List D)
    (hre₁ : dc.right re₁ = e₁) (hre₂ : dc.right re₂ = e₂)
    (hl₂ : dc.right ((re₁ :: A).getLast (List.cons_ne_nil _ _)) = h₂)
    (hl₁ : dc.right ((b₀ :: B').getLast (List.cons_ne_nil _ _)) = h₁) :
    dc.reading (re₁ :: A ++ re₂ :: b₀ :: B') =
      dc.chain re₂ (b₀ :: B') ++ ((dc.fringeLegs e₂).map Sum.inl ++ dc.seg h₂) ++ dc.chain re₁ A ++
        ((dc.fringeLegs e₁).map Sum.inl ++ dc.seg h₁) := by
  have hne : (re₂ :: b₀ :: B') ≠ [] := List.cons_ne_nil _ _
  have hlast : ((re₁ :: A) ++ re₂ :: b₀ :: B').getLast? = some ((b₀ :: B').getLast (List.cons_ne_nil _ _)) := by
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne,
      List.getLast_cons (List.cons_ne_nil b₀ B')]
  have hA : (re₁ :: A).getLast?.getD ((b₀ :: B').getLast (List.cons_ne_nil _ _)) =
      (re₁ :: A).getLast (List.cons_ne_nil _ _) := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl
  simp only [Deco.reading, hlast]
  rw [Deco.chain_append, hA, Deco.chain_cons dc _ re₂ (b₀ :: B'), Deco.chain_cons dc _ re₁ A]
  simp only [Deco.entry, hre₁, hre₂, hl₁, hl₂, List.append_assoc]

/-- **The reading of one part of `O` after BO**: a run `a₀ :: A'` of the face walk, read again as a face after the
corner `h` at its end became the merged corner `seg e ++ items ++ seg h`, reads its old entries (from `r`, the far dart
of the bigon edge `e` before it) followed by `items ++ seg h`. -/
theorem bo_reading_side {dc dc' : Deco D} {e h r a₀ : D} (A' : List D) (items : List Item)
    (hright : dc'.right = dc.right) (hre : dc.right r = e)
    (hl : dc.right ((a₀ :: A').getLast (List.cons_ne_nil _ _)) = h)
    (hseg : dc'.seg h = dc.seg e ++ items ++ dc.seg h)
    (hrun : dc'.chain a₀ A' = dc.chain a₀ A') (ha : dc'.fringeLegs (dc.right a₀) = dc.fringeLegs (dc.right a₀)) :
    dc'.reading (a₀ :: A') = dc.chain r (a₀ :: A') ++ items ++ dc.seg h := by
  have g : A'.getLast?.getD a₀ = (a₀ :: A').getLast (List.cons_ne_nil _ _) := by
    rw [getLast_cons_eq_getD]
  rw [Deco.reading_cons, Deco.chain_cons, hrun, g]
  simp only [Deco.entry, hright, hl, ha, hseg, hre, List.append_assoc]

/-! ### The outer map after BO -/

/-- **The outer map after BO**: on the legs `U₂ ++ c₁ ++ c₂ᵣ ++ U₁ ++ V₂ ++ d₁ ++ d₂ᵣ ++ V₁` of the two readings from
the marks (the lengths of `U₂`, `c₁`, `c₂`, `U₁`, `V₂` given), the old map `R` on `U₂ ++ V₁ ++ V₂ ++ U₁`, the cup joining
`c₂` to `d₁` and the cup joining `c₁` to `d₂`. -/
def boMerge (R : List ℕ → ℂ) (nU₂ nc₁ nc₂ nU₁ nV₂ : ℕ) (l : List ℕ) : ℂ :=
  let r₁ := l.drop nU₂
  let r₂ := r₁.drop nc₁
  let r₃ := r₂.drop nc₂
  let r₄ := r₃.drop nU₁
  let r₅ := r₄.drop nV₂
  let r₆ := r₅.drop nc₂
  R (l.take nU₂ ++ r₆.drop nc₁ ++ r₄.take nV₂ ++ r₃.take nU₁) *
    ((if (r₂.take nc₂).reverse = r₅.take nc₂ then 1 else 0) * (if r₁.take nc₁ = (r₆.take nc₁).reverse then 1 else 0))

/-- **The value of the outer map after BO** on the new legs: the old map on the old legs and the two indicators. -/
theorem boMerge_value (R : List ℕ → ℂ) (U₂ c₁ c₂ U₁ V₂ d₁ d₂ V₁ : List ℕ) (hc : d₁.length = c₂.length)
    (hd : d₂.length = c₁.length) (ℓ : ℕ → ℕ) :
    boMerge R U₂.length c₁.length c₂.length U₁.length V₂.length
        ((U₂ ++ c₁ ++ c₂.reverse ++ U₁ ++ V₂ ++ d₁ ++ d₂.reverse ++ V₁).map ℓ) =
      R ((U₂ ++ V₁ ++ V₂ ++ U₁).map ℓ) * (joinVal c₂ d₁ ℓ * joinVal c₁ d₂ ℓ) := by
  simp only [boMerge, List.map_append, List.append_assoc]
  have t : ∀ (u v : List ℕ) (n : ℕ), u.length = n → (u ++ v).take n = u ∧ (u ++ v).drop n = v :=
    fun u v n h => ⟨List.take_left' h, List.drop_left' h⟩
  rw [(t (U₂.map ℓ) _ _ (by simp)).2, (t (U₂.map ℓ) _ _ (by simp)).1,
    (t (c₁.map ℓ) _ _ (by simp)).2, (t (c₁.map ℓ) _ _ (by simp)).1,
    (t (c₂.reverse.map ℓ) _ _ (by simp)).2, (t (c₂.reverse.map ℓ) _ _ (by simp)).1,
    (t (U₁.map ℓ) _ _ (by simp)).2, (t (U₁.map ℓ) _ _ (by simp)).1,
    (t (V₂.map ℓ) _ _ (by simp)).2, (t (V₂.map ℓ) _ _ (by simp)).1,
    (t (d₁.map ℓ) _ _ (by simp [hc])).2, (t (d₁.map ℓ) _ _ (by simp [hc])).1,
    (t (d₂.reverse.map ℓ) _ _ (by simp [hd])).2, (t (d₂.reverse.map ℓ) _ _ (by simp [hd])).1]
  congr 1
  simp only [joinVal, List.map_reverse, List.reverse_reverse]

/-- **The outer value after BO, read from the marks**: the old outer reading `U₂ V₁ m₂ V₂ U₁ m₁` and the new one
`U₂ c₁ c₂ᵣ U₁ m₁ V₂ d₁ d₂ᵣ V₁ m₂` (the cup legs as legs) give the old map on the old legs times the two indicators. -/
theorem bo_outer_value (R : List ℕ → ℂ) (U₁ U₂ V₁ V₂ : List Item) (c₁ c₂ d₁ d₂ : List ℕ) (m₁ m₂ : ℕ)
    (hc : d₁.length = c₂.length) (hd : d₂.length = c₁.length) (ℓ : ℕ → ℕ) :
    boMerge R (itemLegs U₂).length c₁.length c₂.length (itemLegs U₁).length (itemLegs V₂).length
        ((itemLegs ((U₂ ++ (c₁ ++ c₂.reverse).map Sum.inl ++ U₁ ++ [Sum.inr m₁]) ++
          (V₂ ++ (d₁ ++ d₂.reverse).map Sum.inl ++ V₁ ++ [Sum.inr m₂]))).map ℓ) =
      R ((itemLegs (U₂ ++ V₁ ++ [Sum.inr m₂] ++ V₂ ++ U₁ ++ [Sum.inr m₁])).map ℓ) *
        (joinVal c₂ d₁ ℓ * joinVal c₁ d₂ ℓ) := by
  have hm : ∀ m : ℕ, itemLegs [Sum.inr m] = [] := fun _ => rfl
  simp only [itemLegs_append, itemLegs_map_inl, hm, List.append_nil]
  have := boMerge_value R (itemLegs U₂) c₁ c₂ (itemLegs U₁) (itemLegs V₂) d₁ d₂ (itemLegs V₁) hc hd ℓ
  simp only [List.append_assoc] at this ⊢
  exact this

end SymPlGH.Decision.Even.Open
