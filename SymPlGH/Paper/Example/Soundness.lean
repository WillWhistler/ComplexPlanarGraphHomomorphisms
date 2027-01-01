module

public import SymPlGH.Paper.Example.TwinSum
public import SymPlGH.Paper.Example.Rules

/-!
# Each rule of the Euler reduction multiplies the sum by its factor

For a proper shore assignment, a pair of parallel edges contributes one, an
isolated vertex contributes `q`, and summing a vertex of degree two contributes
`q [a_u = a_v]` by orthogonality of rows or columns, which identifies its two
neighbours. Hence every run of the reduction gives `∑_a ∏_e H(a_left, a_right)
= q^(r+c)`. Planarity is not used.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}

section Sums

variable {V E : Type}

theorem prod_eq_mul_mul_prod_ne [Fintype E] [DecidableEq E] {M : Type} [CommMonoid M]
    {e f : E} (hef : e ≠ f) (F : E → M) [Fintype {x : E // x ≠ e ∧ x ≠ f}] :
    ∏ x, F x = F e * F f * ∏ x : {x : E // x ≠ e ∧ x ≠ f}, F x.1 := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ e),
    ← Finset.mul_prod_erase (Finset.univ.erase e) F
      (Finset.mem_erase.mpr ⟨hef.symm, Finset.mem_univ f⟩),
    ← mul_assoc,
    Finset.prod_subtype ((Finset.univ.erase e).erase f) (p := fun x => x ≠ e ∧ x ≠ f)
      (by intro x; simp [and_comm])]

/-- Colourings split at one vertex. -/
def splitOne [DecidableEq V] (z : V) :
    (V → Fin q) ≃ ({x : V // x ≠ z} → Fin q) × Fin q where
  toFun a := (fun x => a x.1, a z)
  invFun p x := if h : x = z then p.2 else p.1 ⟨x, h⟩
  left_inv a := by
    funext x
    by_cases h : x = z
    · subst h; simp
    · simp [h]
  right_inv p := by
    obtain ⟨b, c⟩ := p
    ext x
    · simp [x.2]
    · simp

/-- Colourings split at two distinct vertices. -/
def splitTwo [DecidableEq V] (z v : V) (hvz : v ≠ z) :
    (V → Fin q) ≃ ({x : V // x ≠ z ∧ x ≠ v} → Fin q) × Fin q × Fin q where
  toFun a := (fun x => a x.1, a v, a z)
  invFun p x :=
    if h : x = z then p.2.2 else if h' : x = v then p.2.1 else p.1 ⟨x, h, h'⟩
  left_inv a := by
    funext x
    by_cases h : x = z
    · subst h; simp
    · by_cases h' : x = v
      · subst h'; simp [h]
      · simp [h, h']
  right_inv p := by
    obtain ⟨b, d, c⟩ := p
    ext x
    · simp [x.2.1, x.2.2]
    · simp [hvz]
    · simp

end Sums

section Factors

variable {V : Type}

theorem sidedFactor_comm {side : V → Bool} (a : V → Fin q) {x y : V}
    (hxy : side x ≠ side y) :
    sidedFactor H side a y x = sidedFactor H side a x y := by
  unfold sidedFactor
  cases hx : side x <;> cases hy : side y <;> simp_all

theorem sidedFactor_congr {V' : Type} {side : V → Bool} {side' : V' → Bool}
    {a : V → Fin q} {a' : V' → Fin q} {x y : V} {x' y' : V'}
    (hs : side x = side' x') (hx : a x = a' x') (hy : a y = a' y') :
    sidedFactor H side a x y = sidedFactor H side' a' x' y' := by
  simp only [sidedFactor, hs, hx, hy]

end Factors

variable {V E : Type}

/-- The factor of an edge occurrence joining `x` and `y` is the oriented factor
from `x` to `y`. -/
theorem sidedFactor_of_joins {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) (a : V → Fin q) {e : E} {x y : V}
    (h : Joins G e x y) :
    sidedFactor H side a (G.src e) (G.dst e) = sidedFactor H side a x y := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [hs, hd]
  · have hp := hside e
    rw [hs, hd] at hp ⊢
    exact sidedFactor_comm a hp.symm

theorem sidedValue_parallel (hH : IsRealHadamard H) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) {e f : E} (hef : e ≠ f)
    (hsame : Joins G f (G.src e) (G.dst e)) :
    sidedValue G H side = sidedValue (deleteTwo G e f) H side := by
  unfold sidedValue
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_eq_mul_mul_prod_ne hef, sidedFactor_of_joins hside a hsame]
  have h1 : sidedFactor H side a (G.src e) (G.dst e) *
      sidedFactor H side a (G.src e) (G.dst e) = 1 := by
    unfold sidedFactor
    split_ifs <;> exact hH.mul_self _ _
  rw [h1, one_mul]
  rfl

theorem sidedValue_isolated [Fintype V] [DecidableEq V] [Fintype E]
    {G : MultiGraph V E} (side : V → Bool) {z : V}
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) :
    sidedValue G H side =
      q * sidedValue (deleteVertex G z hz) H (fun x => side x.1) := by
  unfold sidedValue
  rw [Fintype.sum_equiv (splitOne z) _
    (fun p => ∏ e, sidedFactor H side ((splitOne z).symm p) (G.src e) (G.dst e))
    (fun a => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type,
    Finset.sum_comm]
  have hpt : ∀ (b : {x : V // x ≠ z} → Fin q) (c : Fin q),
      ∏ e, sidedFactor H side ((splitOne z).symm (b, c)) (G.src e) (G.dst e) =
        ∏ e, sidedFactor H (fun x : {x : V // x ≠ z} => side x.1) b
          ((deleteVertex G z hz).src e) ((deleteVertex G z hz).dst e) := by
    intro b c
    refine Finset.prod_congr rfl fun e _ => sidedFactor_congr rfl ?_ ?_
    · simp [splitOne, deleteVertex, (hz e).1]
    · simp [splitOne, deleteVertex, (hz e).2]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Summing a vertex of degree two with neighbours `u ≠ v` gives `q [a_u = a_v]`. -/
theorem sum_pair_factor (hH : IsRealHadamard H) {side : V → Bool} {z u v : V}
    (a : Fin q → V → Fin q)
    (hz : ∀ c, a c z = c) (hau : ∀ c c', a c u = a c' u)
    (hav : ∀ c c', a c v = a c' v) (c₀ : Fin q) :
    ∑ c, sidedFactor H side (a c) z u * sidedFactor H side (a c) z v =
      if a c₀ u = a c₀ v then (q : ℤ) else 0 := by
  unfold sidedFactor
  by_cases hs : side z = false
  · simp only [hs, ite_true]
    simp_rw [hz, hau _ c₀, hav _ c₀]
    exact hH.sum_col _ _
  · simp only [hs]
    simp_rw [hz, hau _ c₀, hav _ c₀]
    exact hH.sum_row _ _

theorem sidedValue_degreeTwo (hH : IsRealHadamard H) [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : MultiGraph V E} {side : V → Bool}
    (hside : G.ProperSide side) {z u v : V} {e₁ e₂ : E}
    (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) :
    sidedValue G H side =
      q * sidedValue (mergeAt G hinc hu huv) H (fun x => side x.1) := by
  have he := edges_ne_of_joins h₁ h₂ hu hv huv
  have hmerge := side_mergeVertex (side_eq_of_joins hside h₁ h₂) hu huv
  unfold sidedValue
  rw [Fintype.sum_equiv (splitTwo z v hv) _
    (fun p => ∏ e, sidedFactor H side ((splitTwo z v hv).symm p) (G.src e) (G.dst e))
    (fun a => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]
  -- the colour of the representative of `u`
  set bu : Fin q := b ⟨u, hu, huv⟩ with hbu
  have hsplit : ∀ d c, ∏ e, sidedFactor H side ((splitTwo z v hv).symm (b, d, c))
      (G.src e) (G.dst e) =
      sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z u *
        sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z v *
        ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
          ((splitTwo z v hv).symm (b, d, c)) (G.src x.1) (G.dst x.1) := by
    intro d c
    rw [prod_eq_mul_mul_prod_ne he, sidedFactor_of_joins hside _ h₁,
      sidedFactor_of_joins hside _ h₂]
  simp_rw [hsplit]
  have hpair : ∀ d, ∑ c, sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z u *
      sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z v =
      if bu = d then (q : ℤ) else 0 := by
    intro d
    have := sum_pair_factor hH (side := side) (z := z) (u := u) (v := v)
      (fun c => (splitTwo z v hv).symm (b, d, c))
      (fun c => by simp [splitTwo]) (fun c c' => by simp [splitTwo, hu, huv])
      (fun c c' => by simp [splitTwo, hv]) bu
    rw [this]
    simp [splitTwo, hu, huv, hv, hbu]
  -- the remaining product does not depend on `c`
  have hrest : ∀ d c c', ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
      ((splitTwo z v hv).symm (b, d, c)) (G.src x.1) (G.dst x.1) =
      ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
      ((splitTwo z v hv).symm (b, d, c')) (G.src x.1) (G.dst x.1) := by
    intro d c c'
    refine Finset.prod_congr rfl fun x _ => ?_
    have hs := src_ne_of_mergeAt hinc x
    have hd := dst_ne_of_mergeAt hinc x
    exact sidedFactor_congr rfl (by simp [splitTwo, hs]) (by simp [splitTwo, hd])
  have hstep : ∀ d, ∑ c, sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z u *
      sidedFactor H side ((splitTwo z v hv).symm (b, d, c)) z v *
      ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
        ((splitTwo z v hv).symm (b, d, c)) (G.src x.1) (G.dst x.1) =
      (if bu = d then (q : ℤ) else 0) * ∏ x : {x : E // x ≠ e₁ ∧ x ≠ e₂}, sidedFactor H side
        ((splitTwo z v hv).symm (b, d, bu)) (G.src x.1) (G.dst x.1) := by
    intro d
    rw [← hpair d, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by rw [hrest d c bu]
  simp_rw [hstep, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  have hs := src_ne_of_mergeAt hinc x
  have hd := dst_ne_of_mergeAt hinc x
  have hval : ∀ (y : V) (hy : y ≠ z),
      (splitTwo z v hv).symm (b, bu, bu) y = b (mergeVertex hu huv y hy) := by
    intro y hy
    unfold mergeVertex
    by_cases h : y = v
    · subst h; simp [splitTwo, hy, hbu]
    · simp [splitTwo, hy, h]
  refine sidedFactor_congr (hmerge _ hs).symm (hval _ hs) (hval _ hd)

/-- Every run of the Euler reduction gives, for every proper shore assignment,
`∑_a ∏_e H(a_left, a_right) = q^(r+c)`. -/
theorem EulerReduction.sidedValue_eq (hH : IsRealHadamard H) {V E : Type}
    {G : MultiGraph V E} {r c : ℕ} (h : EulerReduction G r c) :
    ∀ [Fintype V] [DecidableEq V] [Fintype E] (side : V → Bool),
      G.ProperSide side → sidedValue G H side = (q : ℤ) ^ (r + c) := by
  induction h with
  | empty G hV =>
    intro _ _ _ side _
    have : IsEmpty _ := hV
    have : IsEmpty _ := (⟨fun e => hV.false (G.src e)⟩ : IsEmpty _)
    simp [sidedValue]
  | parallel G e f hef hsame _ ih =>
    intro _ _ _ side hside
    classical
    rw [sidedValue_parallel hH hside hef hsame]
    exact ih side fun x => hside x.1
  | isolated G z hz _ ih =>
    intro _ _ _ side hside
    classical
    rw [sidedValue_isolated side hz, ih _ fun e => hside e, ← add_assoc, pow_succ,
      mul_comm]
  | degreeTwo G z u v e₁ e₂ h₁ h₂ hinc hu hv huv _ ih =>
    intro _ _ _ side hside
    classical
    rw [sidedValue_degreeTwo hH hside h₁ h₂ hinc hu hv huv]
    rw [ih _ (properSide_mergeAt hside h₁ h₂ hinc hu huv), add_right_comm, pow_succ,
      mul_comm]

end SymPlGH.Paper.Example
