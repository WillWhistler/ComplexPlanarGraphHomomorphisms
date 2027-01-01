module

public import SymPlGH.Paper.Comparison.Groups
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The six groups

Every finite abelian group `Ξ` of order at most eight in which `4a = 0` for all `a` is
isomorphic to one of the six models `ℤ/1`, `ℤ/2`, `ℤ/4`, `(ℤ/2)²`, `ℤ/2 × ℤ/4`, `(ℤ/2)³`. The
proof goes through the structure theorem: `Ξ ≅ ∏ᵢ ℤ/qᵢ` with prime powers `qᵢ`; each `qᵢ`
divides `4`, the product is at most `8`, and the factors with `qᵢ = 1` are trivial.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

/-- The additive group of `ℤ/2` of its ring structure. -/
local instance (priority := high) zmodTwoAddCommGroup' : AddCommGroup (ZMod 2) :=
  (ZMod.commRing 2).toAddCommGroup

/-! ### Isomorphisms of products of cyclic groups -/

/-- Dropping the trivial factors of a product of cyclic groups. -/
def dropTrivial {ι : Type} (q : ι → ℕ) : (∀ i, ZMod (q i)) ≃+ ∀ i : {i // q i ≠ 1}, ZMod (q i) where
  toFun f i := f i.1
  invFun g i := if h : q i ≠ 1 then g ⟨i, h⟩ else 0
  left_inv f := by
    funext i
    by_cases h : q i ≠ 1
    · simp [h]
    · push Not at h
      have : Subsingleton (ZMod (q i)) := by rw [h]; infer_instance
      exact Subsingleton.elim _ _
  right_inv g := by
    funext i
    simp [i.2]
  map_add' f g := rfl

/-- Renumbering the factors of a product. -/
def piCongrLeftAdd {ι κ : Type} (e : ι ≃ κ) (A : κ → Type) [∀ k, AddCommGroup (A k)] :
    (∀ i, A (e i)) ≃+ ∀ k, A k where
  toEquiv := Equiv.piCongrLeft A e
  map_add' f g := by
    funext k
    obtain ⟨i, rfl⟩ := e.surjective k
    simp [Equiv.piCongrLeft_apply_apply]

/-- A product over `Fin 0` is trivial. -/
def piFinZero (A : Fin 0 → Type) [∀ j, AddCommGroup (A j)] : (∀ j, A j) ≃+ Unit where
  toFun _ := ()
  invFun _ := fun j => j.elim0
  left_inv _ := funext fun j => j.elim0
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A product over `Fin 1`. -/
def piFinOne (A : Fin 1 → Type) [∀ j, AddCommGroup (A j)] : (∀ j, A j) ≃+ A 0 where
  toFun f := f 0
  invFun a := fun j => Fin.cases a (fun k => k.elim0) j
  left_inv f := funext fun j => by fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- A product over `Fin 2`. -/
def piFinTwoAdd (A : Fin 2 → Type) [∀ j, AddCommGroup (A j)] : (∀ j, A j) ≃+ A 0 × A 1 where
  toEquiv := piFinTwoEquiv A
  map_add' _ _ := rfl

/-- A product over `Fin 3`. -/
def piFinThreeAdd (A : Fin 3 → Type) [∀ j, AddCommGroup (A j)] :
    (∀ j, A j) ≃+ A 0 × A 1 × A 2 where
  toFun f := (f 0, f 1, f 2)
  invFun a := fun j => Fin.cases a.1 (fun k => Fin.cases a.2.1 (fun l => Fin.cases a.2.2
    (fun m => m.elim0) l) k) j
  left_inv f := funext fun j => by fin_cases j <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `ℤ/q ≅ ℤ/q'` for `q = q'`. -/
def zmodCongr {q q' : ℕ} (h : q = q') : ZMod q ≃+ ZMod q' := (ZMod.ringEquivCongr h).toAddEquiv

/-! ### The classification -/

/-- The products of at most three factors `ℤ/2` and `ℤ/4` of order at most eight. -/
theorem nonempty_addEquiv_model_of_pi {Ξ : Type} [AddCommGroup Ξ] :
    ∀ (m : ℕ) (q' : Fin m → ℕ), (Ξ ≃+ ∀ j, ZMod (q' j)) → (∀ j, q' j = 2 ∨ q' j = 4) →
      ∏ j, q' j ≤ 8 → m ≤ 3 →
      Nonempty (Ξ ≃+ model₁.G) ∨ Nonempty (Ξ ≃+ model₂.G) ∨ Nonempty (Ξ ≃+ model₄.G) ∨
        Nonempty (Ξ ≃+ model₂₂.G) ∨ Nonempty (Ξ ≃+ model₂₄.G) ∨ Nonempty (Ξ ≃+ model₂₂₂.G)
  | 0, q', χ, _, _, _ => Or.inl ⟨χ.trans (piFinZero _)⟩
  | 1, q', χ, hq', _, _ => by
    rcases hq' 0 with h | h
    · exact Or.inr (Or.inl ⟨(χ.trans (piFinOne _)).trans (zmodCongr h)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨(χ.trans (piFinOne _)).trans (zmodCongr h)⟩))
  | 2, q', χ, hq', hprod, _ => by
    rw [Fin.prod_univ_two] at hprod
    rcases hq' 0 with h0 | h0 <;> rcases hq' 1 with h1 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(χ.trans (piFinTwoAdd _)).trans ((zmodCongr h0).prodCongr (zmodCongr h1))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨(χ.trans (piFinTwoAdd _)).trans ((zmodCongr h0).prodCongr (zmodCongr h1))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨((χ.trans (piFinTwoAdd _)).trans AddEquiv.prodComm).trans
          ((zmodCongr h1).prodCongr (zmodCongr h0))⟩))))
    · rw [h0, h1] at hprod; omega
  | 3, q', χ, hq', hprod, _ => by
    rw [Fin.prod_univ_three] at hprod
    rcases hq' 0 with h0 | h0 <;> rcases hq' 1 with h1 | h1 <;> rcases hq' 2 with h2 | h2 <;>
      rw [h0, h1, h2] at hprod <;> try omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨(χ.trans (piFinThreeAdd _)).trans
        ((zmodCongr h0).prodCongr ((zmodCongr h1).prodCongr (zmodCongr h2)))⟩))))
  | m + 4, _, _, _, _, hm => by omega


/-- **The six groups**: a finite abelian group of order at most eight in which `4a = 0` for all
`a` is isomorphic to one of the six models. -/
theorem nonempty_addEquiv_model (Ξ : Type) [AddCommGroup Ξ] [Finite Ξ]
    (hcard : Nat.card Ξ ≤ 8) (h4 : ∀ a : Ξ, 4 • a = 0) :
    Nonempty (Ξ ≃+ model₁.G) ∨ Nonempty (Ξ ≃+ model₂.G) ∨ Nonempty (Ξ ≃+ model₄.G) ∨
      Nonempty (Ξ ≃+ model₂₂.G) ∨ Nonempty (Ξ ≃+ model₂₄.G) ∨ Nonempty (Ξ ≃+ model₂₂₂.G) := by
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite Ξ
  classical
  set q : ι → ℕ := fun i => p i ^ e i with hq
  let ψ : Ξ ≃+ ∀ i, ZMod (q i) :=
    φ.trans (DirectSum.linearEquivFunOnFintype ℤ ι fun i => ZMod (p i ^ e i)).toAddEquiv
  -- every factor divides four
  have hdvd : ∀ i, q i ∣ 4 := by
    intro i
    have h := congrArg (fun f => f i) (map_nsmul ψ.symm.symm 4 (ψ.symm (Pi.single i 1)))
    simp only [AddEquiv.symm_symm, AddEquiv.apply_symm_apply, h4, map_zero] at h
    have h' : (4 : ℕ) • (1 : ZMod (q i)) = 0 := by
      have := h.symm
      simpa [Pi.single_apply] using this
    rw [nsmul_eq_mul, mul_one] at h'
    exact (ZMod.natCast_eq_zero_iff 4 (q i)).mp h'
  -- the order
  have hprod : ∏ i, q i ≤ 8 := by
    have hc := Nat.card_congr ψ.toEquiv
    rw [Nat.card_pi] at hc
    simp only [Nat.card_zmod] at hc
    omega
  have hpos : ∀ i, 0 < q i := fun i => Nat.pos_of_dvd_of_pos (hdvd i) (by norm_num)
  -- the nontrivial factors
  let ι' := {i // q i ≠ 1}
  have h24 : ∀ i : ι', q i.1 = 2 ∨ q i.1 = 4 := by
    intro i
    have h := hdvd i.1
    have hle : q i.1 ≤ 4 := Nat.le_of_dvd (by norm_num) h
    have h0 := hpos i.1
    have hne := i.2
    generalize q i.1 = v at h hle h0 hne
    interval_cases v <;> omega
  have hprod' : ∏ i : ι', q i.1 ≤ 8 := by
    calc ∏ i : ι', q i.1 = ∏ i ∈ Finset.univ.filter (fun i => q i ≠ 1), q i :=
          (Finset.prod_subtype _ (fun _ => by simp) q).symm
      _ ≤ ∏ i, q i := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
          (fun i _ _ => hpos i)
      _ ≤ 8 := hprod
  set n := Fintype.card ι' with hn
  let ε : ι' ≃ Fin n := Fintype.equivFin ι'
  let q' : Fin n → ℕ := fun j => q (ε.symm j).1
  have hq' : ∀ j, q' j = 2 ∨ q' j = 4 := fun j => h24 _
  have hprodq' : ∏ j, q' j ≤ 8 :=
    calc ∏ j, q' j = ∏ i : ι', q i.1 := Fintype.prod_equiv ε.symm _ _ (fun _ => rfl)
      _ ≤ 8 := hprod'
  let χ : Ξ ≃+ ∀ j : Fin n, ZMod (q' j) :=
    (ψ.trans (dropTrivial q)).trans (piCongrLeftAdd ε.symm (fun i : ι' => ZMod (q i.1))).symm
  clear_value χ
  have hge2 : ∀ j, 2 ≤ q' j := fun j => by rcases hq' j with h | h <;> omega
  have hn3 : n ≤ 3 := by
    by_contra hcon
    have : 2 ^ n ≤ ∏ j, q' j := by
      calc 2 ^ n = ∏ _j : Fin n, 2 := by simp
        _ ≤ ∏ j, q' j := Finset.prod_le_prod fun j _ => hge2 j
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact nonempty_addEquiv_model_of_pi n q' χ hq' hprodq' hn3

/-! ### The six groups are pairwise non-isomorphic -/

/-- The number of elements `a` with `2a = 0`. -/
def twoTorsion (X : Model) : ℕ := (Finset.univ.filter fun g : X.G => 2 • g = 0).card

theorem invariants_eq_of_addEquiv {X Y : Model} (e : X.G ≃+ Y.G) :
    Fintype.card X.G = Fintype.card Y.G ∧ twoTorsion X = twoTorsion Y := by
  refine ⟨Fintype.card_congr e.toEquiv, ?_⟩
  unfold twoTorsion
  refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [← map_nsmul, hg, map_zero]
  · intro g _ g' _ h; exact e.injective h
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨e.symm h, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_nsmul, hh, map_zero]

/-- **The six models are pairwise non-isomorphic**: their orders and their numbers of elements
`a` with `2a = 0` are `(1, 1)`, `(2, 2)`, `(4, 2)`, `(4, 4)`, `(8, 4)` and `(8, 8)`. -/
theorem eq_of_nonempty_addEquiv {X Y : Model}
    (hX : X = model₁ ∨ X = model₂ ∨ X = model₄ ∨ X = model₂₂ ∨ X = model₂₄ ∨ X = model₂₂₂)
    (hY : Y = model₁ ∨ Y = model₂ ∨ Y = model₄ ∨ Y = model₂₂ ∨ Y = model₂₄ ∨ Y = model₂₂₂)
    (e : Nonempty (X.G ≃+ Y.G)) : X = Y := by
  obtain ⟨e⟩ := e
  have h := invariants_eq_of_addEquiv e
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hY with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; revert h; unfold twoTorsion; decide)

end SymPlGH.Paper.Comparison
