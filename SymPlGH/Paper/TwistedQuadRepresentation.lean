module

public import SymPlGH.Paper.TwistedQuadForm

/-!
# No quadratic representation of `Q_g` at degree four or more

A `±1` matrix `(-1)^F` has a quadratic representation when, after relabelling its rows and its
columns by vectors `u, v ∈ 𝔽₂^(2r)`, its exponent is a polynomial of degree at most two in the
`4r` coordinates of `(u, v)`. Then the sum of two rows, as a function of `v`, is affine, so the
constant `1` and the sums of two rows span a space of affine functions, of dimension at most
`2r + 1`.

For `Q_g` the sums of two rows contain, as functions of the column `(b, l)`: the coordinates
`l_i`; the functions `b_i + g(l) + g(l + e_i)`; and, as the sum of two of them, the second
derivative `g(l) + g(l + e_b) + g(l + e_a) + g(l + e_a + e_b)`. If `g` has a monomial of degree at
least four, some second derivative of `g` is not affine, and these `2r + 2` functions together
with `1` are linearly independent. So no relabelling of the columns makes the sums of two rows
affine: `Q_g` has no quadratic representation, and in particular is not `Q_0` after a relabelling
of its colours.
-/

@[expose] public section

namespace SymPlGH.Paper

open Finset Matrix TwistedQuad

/-- **A polynomial of degree at most two over `𝔽₂`** in the coordinates of `w`: a constant, a
linear form and a quadratic form, `c + ℓ·w + w·(A w)` (a square `w_i²` is `w_i`). -/
def IsQuadraticPoly {κ : Type*} [Fintype κ] (p : (κ → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (ℓ : κ → ZMod 2) (A : Matrix κ κ (ZMod 2)), ∀ w, p w = c + ℓ ⬝ᵥ w + w ⬝ᵥ A *ᵥ w

namespace TwistedQuad

variable {r : ℕ}

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-! ### Affine functions -/

/-- The affine functions `v ↦ c + α·v` on `𝔽₂^κ`, as the range of a linear map. -/
def affineMap (κ : Type*) [Fintype κ] :
    (ZMod 2 × (κ → ZMod 2)) →ₗ[ZMod 2] ((κ → ZMod 2) → ZMod 2) where
  toFun p := fun v => p.1 + p.2 ⬝ᵥ v
  map_add' p q := by
    funext v
    simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, Pi.add_apply]
    ring
  map_smul' c p := by
    funext v
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply,
      Pi.smul_apply]
    ring

theorem mem_range_affineMap {κ : Type*} [Fintype κ] {f : (κ → ZMod 2) → ZMod 2} :
    f ∈ LinearMap.range (affineMap κ) ↔ ∃ c α, ∀ v, f v = c + α ⬝ᵥ v := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.2, fun v => rfl⟩
  · rintro ⟨c, α, h⟩
    exact ⟨(c, α), funext fun v => (h v).symm⟩

theorem finrank_range_affineMap_le (κ : Type*) [Fintype κ] :
    Module.finrank (ZMod 2) (LinearMap.range (affineMap κ)) ≤ Fintype.card κ + 1 := by
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
  omega

/-! ### Sums of two rows of a quadratic polynomial -/

theorem quadForm_sumElim {κ : Type*} [Fintype κ] (A : Matrix (κ ⊕ κ) (κ ⊕ κ) (ZMod 2))
    (u v : κ → ZMod 2) :
    Sum.elim u v ⬝ᵥ A *ᵥ Sum.elim u v =
      (∑ s, ∑ s', u s * A (.inl s) (.inl s') * u s') +
        (fun t => ∑ s, u s * (A (.inl s) (.inr t) + A (.inr t) (.inl s))) ⬝ᵥ v +
        (∑ t, ∑ t', v t * A (.inr t) (.inr t') * v t') := by
  have hmid : (∑ s, ∑ t, u s * (A (.inl s) (.inr t) * v t)) +
      (∑ t, ∑ s, v t * (A (.inr t) (.inl s) * u s)) =
      (fun t => ∑ s, u s * (A (.inl s) (.inr t) + A (.inr t) (.inl s))) ⬝ᵥ v := by
    rw [Finset.sum_comm (f := fun s t => u s * (A (Sum.inl s) (Sum.inr t) * v t)),
      ← Finset.sum_add_distrib]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [← hmid]
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  ring

theorem sumElim_dotProduct {κ : Type*} [Fintype κ] (α β : κ → ZMod 2) (v : κ ⊕ κ → ZMod 2) :
    Sum.elim α β ⬝ᵥ v = α ⬝ᵥ (fun s => v (.inl s)) + β ⬝ᵥ (fun t => v (.inr t)) := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem dotProduct_sumElim {κ : Type*} [Fintype κ] (ℓ : κ ⊕ κ → ZMod 2) (u v : κ → ZMod 2) :
    ℓ ⬝ᵥ Sum.elim u v = (fun s => ℓ (.inl s)) ⬝ᵥ u + (fun t => ℓ (.inr t)) ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- For a polynomial of degree at most two in `(u, v)`, the sum of two rows is affine in `v`. -/
theorem IsQuadraticPoly.rowSum_affine {κ : Type*} [Fintype κ] {p : (κ ⊕ κ → ZMod 2) → ZMod 2}
    (hp : IsQuadraticPoly p) (u u' : κ → ZMod 2) :
    ∃ c α, ∀ v, p (Sum.elim u v) + p (Sum.elim u' v) = c + α ⬝ᵥ v := by
  obtain ⟨c, ℓ, A, h⟩ := hp
  refine ⟨(fun s => ℓ (.inl s)) ⬝ᵥ u + (∑ s, ∑ s', u s * A (.inl s) (.inl s') * u s') +
      (fun s => ℓ (.inl s)) ⬝ᵥ u' + (∑ s, ∑ s', u' s * A (.inl s) (.inl s') * u' s'),
    (fun t => ∑ s, u s * (A (.inl s) (.inr t) + A (.inr t) (.inl s))) +
      (fun t => ∑ s, u' s * (A (.inl s) (.inr t) + A (.inr t) (.inl s))), fun v => ?_⟩
  rw [h, h, quadForm_sumElim, quadForm_sumElim, dotProduct_sumElim, dotProduct_sumElim,
    add_dotProduct]
  ring_nf
  reduce_mod_char

/-! ### Sums of two rows of `Q_g` -/

theorem entryExp_rowSum_coord (g : (Fin r → ZMod 2) → ZMod 2) (i : Fin r) (y : Col r) :
    entryExp g 0 y + entryExp g (unit i, 0) y = y.2 i := by
  simp only [entryExp, Prod.fst_zero, Prod.snd_zero, zero_add, add_dotProduct, single_dotProduct,
    one_mul]
  ring_nf
  reduce_mod_char

theorem entryExp_rowSum_shift (g : (Fin r → ZMod 2) → ZMod 2) (i : Fin r) (y : Col r) :
    entryExp g 0 y + entryExp g (0, unit i) y = y.1 i + g y.2 + g (y.2 + unit i) := by
  simp only [entryExp, Prod.fst_zero, Prod.snd_zero, zero_add, dotProduct_add, dotProduct_single,
    mul_one, add_comm (unit i) y.2]
  ring_nf
  reduce_mod_char

theorem entryExp_rowSum_second (g : (Fin r → ZMod 2) → ZMod 2) (a b : Fin r) (y : Col r) :
    (entryExp g (0, unit a) y + entryExp g (0, unit b + unit a) y) +
        (entryExp g 0 y + entryExp g (0, unit b) y) =
      g y.2 + g (y.2 + unit b) + g (y.2 + unit a) + g (y.2 + unit a + unit b) := by
  simp only [entryExp, Prod.fst_zero, Prod.snd_zero, zero_add, dotProduct_add]
  have e1 : unit a + y.2 = y.2 + unit a := add_comm _ _
  have e2 : unit b + unit a + y.2 = y.2 + unit a + unit b := by abel
  have e3 : unit b + y.2 = y.2 + unit b := add_comm _ _
  rw [e1, e2, e3]
  ring_nf
  reduce_mod_char

theorem iterDeriv_pair (h : (Fin r → ZMod 2) → ZMod 2) {a b : Fin r} (hab : a ≠ b)
    (l : Fin r → ZMod 2) :
    iterDeriv h {a, b} l = h l + h (l + unit b) + h (l + unit a) + h (l + unit a + unit b) := by
  have hb : ({b} : Finset (Fin r)) = insert b ∅ := rfl
  rw [iterDeriv_insert h (by simpa using hab), hb, iterDeriv_insert h (notMem_empty b),
    iterDeriv_insert h (notMem_empty b), iterDeriv_empty, iterDeriv_empty, iterDeriv_empty,
    iterDeriv_empty]
  ring

/-- A second derivative of `g` along two coordinates is not affine, when the derivative along
those two and two further coordinates does not vanish. -/
theorem not_affine_second {g : (Fin r → ZMod 2) → ZMod 2} {a b c d : Fin r} {y₀ : Fin r → ZMod 2}
    (hc : c ∉ ({a, b} : Finset (Fin r))) (hd : d ∉ insert c ({a, b} : Finset (Fin r)))
    (hy : iterDeriv g (insert d (insert c {a, b})) y₀ ≠ 0) :
    ¬ ∃ (κ : ZMod 2) (α : Fin r → ZMod 2), ∀ l, iterDeriv g {a, b} l = κ + α ⬝ᵥ l := by
  rintro ⟨κ, α, h⟩
  apply hy
  rw [iterDeriv_insert g hd, iterDeriv_insert g hc, iterDeriv_insert g hc, h, h, h, h]
  simp only [dotProduct_add]
  ring_nf
  reduce_mod_char

/-! ### The dimension count -/

/-- The `2r + 2` functions of the column `(b, l)` spanned by `1` and the sums of two rows. -/
def rowFamily (g : (Fin r → ZMod 2) → ZMod 2) (a b : Fin r) :
    Option (Option (Fin r ⊕ Fin r)) → Col r → ZMod 2
  | none => fun y => iterDeriv g {a, b} y.2
  | some none => fun _ => 1
  | some (some (.inl i)) => fun y => y.2 i
  | some (some (.inr i)) => fun y => y.1 i + g y.2 + g (y.2 + unit i)

theorem sum_mul_unit (f : Fin r → ZMod 2) (i : Fin r) : ∑ j, f j * unit i j = f i := by
  simp [Pi.single_apply]

theorem rowFamily_independent {g : (Fin r → ZMod 2) → ZMod 2} {a b : Fin r}
    (hq : ¬ ∃ (κ : ZMod 2) (α : Fin r → ZMod 2), ∀ l, iterDeriv g {a, b} l = κ + α ⬝ᵥ l)
    (c : Option (Option (Fin r ⊕ Fin r)) → ZMod 2)
    (H : ∀ y, ∑ j, c j * rowFamily g a b j y = 0) : ∀ j, c j = 0 := by
  have H' : ∀ y : Col r, c none * iterDeriv g {a, b} y.2 + (c (some none) +
      (∑ i, c (some (some (.inl i))) * y.2 i +
        ∑ i, c (some (some (.inr i))) * (y.1 i + g y.2 + g (y.2 + unit i)))) = 0 := by
    intro y
    have := H y
    simpa [Fintype.sum_option, Fintype.sum_sum_type, rowFamily] using this
  -- the coefficients of `b_i + …` vanish
  have hb : ∀ i, c (some (some (.inr i))) = 0 := by
    intro i
    have h1 := H' (unit i, 0)
    have h0 := H' (0, 0)
    have hs : ∑ j, c (some (some (.inr j))) * ((unit i : Fin r → ZMod 2) j + g 0 + g (0 + unit j)) =
        ∑ j, c (some (some (.inr j))) * ((0 : Fin r → ZMod 2) j + g 0 + g (0 + unit j)) +
          c (some (some (.inr i))) := by
      rw [← sum_mul_unit (fun j => c (some (some (.inr j)))) i, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.zero_apply]
      ring
    simp only at h1 h0
    rw [hs] at h1
    linear_combination h1 - h0
  have H2 : ∀ l : Fin r → ZMod 2, c none * iterDeriv g {a, b} l + (c (some none) +
      ∑ i, c (some (some (.inl i))) * l i) = 0 := by
    intro l
    have := H' (0, l)
    simpa [hb] using this
  have hn : c none = 0 := by
    rcases zmod2_cases (c none) with h | h
    · exact h
    · exfalso
      apply hq
      refine ⟨c (some none), fun i => c (some (some (.inl i))), fun l => ?_⟩
      have := H2 l
      rw [h, one_mul] at this
      simp only [dotProduct]
      have h2 : (2 : ZMod 2) = 0 := rfl
      linear_combination this - (c (some none) + ∑ i, c (some (some (.inl i))) * l i) * h2
  have H3 : ∀ l : Fin r → ZMod 2, c (some none) + ∑ i, c (some (some (.inl i))) * l i = 0 := by
    intro l
    have := H2 l
    rwa [hn, zero_mul, zero_add] at this
  have h1 : c (some none) = 0 := by simpa using H3 0
  have hl : ∀ i, c (some (some (.inl i))) = 0 := by
    intro i
    have := H3 (unit i)
    rwa [h1, zero_add, sum_mul_unit] at this
  rintro (_ | _ | (i | i))
  · exact hn
  · exact h1
  · exact hl i
  · exact hb i

/-- **The core of the dimension count.** If `g` has a monomial of degree at least four, there is no
relabelling `ρ'` of the columns of `Q_g` by `𝔽₂^κ` under which every sum of two rows is affine. -/
theorem not_rowSums_affine {κ : Type*} [Fintype κ] {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) (ρ' : (κ → ZMod 2) ≃ Col r)
    (hrow : ∀ x x' : Col r, ∃ c α, ∀ v, entryExp g x (ρ' v) + entryExp g x' (ρ' v) = c + α ⬝ᵥ v) :
    False := by
  classical
  -- the number of coordinates
  have hcard : Fintype.card κ = 2 * r := by
    have h := Fintype.card_congr ρ'
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      ← pow_add, ← two_mul] at h
    exact Nat.pow_right_injective le_rfl h
  -- four coordinates with a nonzero derivative
  obtain ⟨T, hT, hc⟩ := hdeg
  obtain ⟨A, hA, y₀, hy⟩ := exists_iterDeriv_ne_zero_of_anfCoeff hT hc
  obtain ⟨d, A₃, hd, rfl, hA₃⟩ := Finset.card_eq_succ.mp hA
  obtain ⟨c, A₂, hc', rfl, hA₂⟩ := Finset.card_eq_succ.mp hA₃
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA₂
  have hq := not_affine_second hc' hd hy
  -- the family lies in the affine functions after the relabelling
  let W := LinearMap.range (affineMap κ)
  have hrowW : ∀ x x' : Col r, (fun v => entryExp g x (ρ' v) + entryExp g x' (ρ' v)) ∈ W :=
    fun x x' => mem_range_affineMap.mpr (hrow x x')
  have hmem : ∀ j : Option (Option (Fin r ⊕ Fin r)), (fun v => rowFamily g a b j (ρ' v)) ∈ W := by
    rintro (_ | _ | (i | i))
    · have h := W.add_mem (hrowW (0, unit a) (0, unit b + unit a)) (hrowW 0 (0, unit b))
      convert h using 1
      funext v
      simp only [rowFamily, Pi.add_apply]
      rw [entryExp_rowSum_second, iterDeriv_pair g hab]
    · exact mem_range_affineMap.mpr ⟨1, 0, fun v => by simp [rowFamily]⟩
    · convert hrowW 0 (unit i, 0) using 1
      funext v
      simp only [rowFamily]
      rw [entryExp_rowSum_coord]
    · convert hrowW 0 (0, unit i) using 1
      funext v
      simp only [rowFamily]
      rw [entryExp_rowSum_shift]
  let fam : Option (Option (Fin r ⊕ Fin r)) → W := fun j => ⟨_, hmem j⟩
  have hli : LinearIndependent (ZMod 2) fam := by
    apply LinearIndependent.of_comp W.subtype
    rw [Fintype.linearIndependent_iff]
    intro coef hsum j
    refine rowFamily_independent hq coef (fun y => ?_) j
    have h := congrFun hsum (ρ'.symm y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Submodule.subtype_apply,
      fam, Equiv.apply_symm_apply, Pi.zero_apply] at h
    exact h
  have hle := hli.fintype_card_le_finrank
  have hW : Module.finrank (ZMod 2) W ≤ Fintype.card κ + 1 := finrank_range_affineMap_le κ
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hle
  omega

end TwistedQuad

open TwistedQuad

/-- **No quadratic representation at degree four or more.** If some monomial of `g` has degree at
least four, there are no bijections `ρ, ρ' : 𝔽₂^(2r) ≃ 𝔽₂^r × 𝔽₂^r` and polynomial `p` of degree
at most two in the `4r` coordinates of `(u, v)` with `Q_g(ρ u, ρ' v) = (-1)^p(u, v)`. -/
theorem twistedQuad_no_quadraticRepresentation_core {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    ¬ ∃ (ρ ρ' : (Fin (2 * r) → ZMod 2) ≃ Col r) (p : (Fin (2 * r) ⊕ Fin (2 * r) → ZMod 2) → ZMod 2),
      IsQuadraticPoly p ∧ ∀ u v, twistedQuad r g (ρ u) (ρ' v) = (-1) ^ (p (Sum.elim u v)).val := by
  rintro ⟨ρ, ρ', p, hp, h⟩
  have hE : ∀ u v, entryExp g (ρ u) (ρ' v) = p (Sum.elim u v) := fun u v =>
    bitSign_injective (h u v)
  refine not_rowSums_affine hdeg ρ' fun x x' => ?_
  obtain ⟨c, α, hc⟩ := TwistedQuad.IsQuadraticPoly.rowSum_affine hp (ρ.symm x) (ρ.symm x')
  refine ⟨c, α, fun v => ?_⟩
  rw [← hc, ← hE, ← hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **`Q_g` is not `Q_0` after a relabelling of the colours**, when some monomial of `g` has degree
at least four. -/
theorem twistedQuad_not_relabel_zero {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    ¬ ∃ π : Col r ≃ Col r, ∀ x y, twistedQuad r g (π x) (π y) = twistedQuad r 0 x y := by
  rintro ⟨π, h⟩
  let e := Equiv.sumArrowEquivProdArrow (Fin r) (Fin r) (ZMod 2)
  have hE : ∀ x y, entryExp g (π x) (π y) = entryExp 0 x y := fun x y => bitSign_injective (h x y)
  refine not_rowSums_affine hdeg (e.trans π) fun x x' => ?_
  refine ⟨(π.symm x).1 ⬝ᵥ (π.symm x).2 + (π.symm x').1 ⬝ᵥ (π.symm x').2,
    Sum.elim ((π.symm x).2 + (π.symm x').2) ((π.symm x).1 + (π.symm x').1), fun v => ?_⟩
  have hx : x = π (π.symm x) := (π.apply_symm_apply x).symm
  have hx' : x' = π (π.symm x') := (π.apply_symm_apply x').symm
  rw [Equiv.trans_apply, hx, hx', hE, hE, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hv1 : (e v).1 = fun s => v (Sum.inl s) := rfl
  have hv2 : (e v).2 = fun t => v (Sum.inr t) := rfl
  simp only [entryExp, Pi.zero_apply, add_zero, hv1, hv2,
    add_dotProduct, dotProduct_add]
  rw [sumElim_dotProduct, add_dotProduct, add_dotProduct,
    dotProduct_comm (fun s => v (Sum.inl s)) (π.symm x).2,
    dotProduct_comm (fun s => v (Sum.inl s)) (π.symm x').2]
  ring_nf
  reduce_mod_char

end SymPlGH.Paper
