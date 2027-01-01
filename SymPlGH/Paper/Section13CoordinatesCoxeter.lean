module

public import Mathlib

/-!
# The Coxeter presentation of the symmetric group (Lemma 13.14)

The symmetric group `S_{n+1}` is presented by the adjacent transpositions `s_i = (i, i+1)`,
`i < n`, subject to `s_i ^ 2 = 1`, the braid relations `s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}`
and the commutations `s_i s_j = s_j s_i` for `i + 1 < j`.  We prove the universal property:
any family `t : Fin n → M` in a monoid satisfying these relations extends to a unique monoid
homomorphism `Equiv.Perm (Fin (n + 1)) →* M` sending `s_i` to `t i`.

The proof is by induction on `n`.  Every `σ ∈ S_{n+2}` is written uniquely as
`σ = s_{k-1} ⋯ s_0 · σ'` with `k = σ 0` and `σ'` fixing `0`, and the map is defined on this
normal form; one checks that it intertwines left multiplication by each `s_i`, and the
generation of `S_{n+2}` by the `s_i` turns this into multiplicativity.
-/

@[expose] public section

namespace SymPlGH.Paper.Coordinates

open Equiv

section Words

variable {N : Type} [Monoid N]

/-- The word `u (k - 1) * ⋯ * u 0`. -/
def coxWord (u : ℕ → N) : ℕ → N
  | 0 => 1
  | k + 1 => u k * coxWord u k

theorem coxWord_comm (u : ℕ → N) (m : ℕ)
    (far : ∀ i j, i + 1 < j → j < m → u i * u j = u j * u i) :
    ∀ k i, k < i → i < m → u i * coxWord u k = coxWord u k * u i
  | 0, i, _, _ => by simp [coxWord]
  | k + 1, i, hk, hi => by
    simp only [coxWord]
    rw [← mul_assoc, ← far k i hk hi, mul_assoc, coxWord_comm u m far k i (by omega) hi,
      mul_assoc]

theorem coxWord_shift (u : ℕ → N) (m : ℕ)
    (braid : ∀ i, i + 1 < m → u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1))
    (far : ∀ i j, i + 1 < j → j < m → u i * u j = u j * u i) (i : ℕ) :
    ∀ k, i + 1 < k → k ≤ m → u i * coxWord u k = coxWord u k * u (i + 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hm
    show u i * (u (i + 1) * (u i * coxWord u i)) = u (i + 1) * (u i * coxWord u i) * u (i + 1)
    calc u i * (u (i + 1) * (u i * coxWord u i))
        = (u i * u (i + 1) * u i) * coxWord u i := by simp only [mul_assoc]
      _ = (u (i + 1) * u i * u (i + 1)) * coxWord u i := by rw [braid i (by omega)]
      _ = u (i + 1) * u i * (u (i + 1) * coxWord u i) := by simp only [mul_assoc]
      _ = u (i + 1) * u i * (coxWord u i * u (i + 1)) := by
        rw [coxWord_comm u m far i (i + 1) (by omega) (by omega)]
      _ = u (i + 1) * (u i * coxWord u i) * u (i + 1) := by simp only [mul_assoc]
  | succ k hk ih =>
    intro hm
    show u i * (u k * coxWord u k) = u k * coxWord u k * u (i + 1)
    calc u i * (u k * coxWord u k) = (u i * u k) * coxWord u k := by rw [mul_assoc]
      _ = (u k * u i) * coxWord u k := by rw [far i k (by omega) (by omega)]
      _ = u k * (u i * coxWord u k) := by rw [mul_assoc]
      _ = u k * coxWord u k * u (i + 1) := by rw [ih (by omega), mul_assoc]

end Words

/-- The adjacent transposition `(k, k+1)` of `Fin (n + 1)`, and `1` out of range. -/
def adjSwap (n k : ℕ) : Perm (Fin (n + 1)) :=
  if h : k + 1 < n + 1 then swap ⟨k, by omega⟩ ⟨k + 1, h⟩ else 1

theorem adjSwap_val {n : ℕ} (j : Fin n) : adjSwap n j.val = swap j.castSucc j.succ := by
  rw [adjSwap, dite_eq_left (by omega)]
  rfl

theorem adjSwap_braid (n i : ℕ) (h : i + 1 < n) :
    adjSwap n i * adjSwap n (i + 1) * adjSwap n i =
      adjSwap n (i + 1) * adjSwap n i * adjSwap n (i + 1) := by
  rw [adjSwap, adjSwap, dite_eq_left (by omega), dite_eq_left (by omega)]
  refine Equiv.ext fun x => Fin.ext ?_
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, not_true_eq_false] at * <;> omega

theorem adjSwap_far (n i j : ℕ) (hij : i + 1 < j) (hj : j < n) :
    adjSwap n i * adjSwap n j = adjSwap n j * adjSwap n i := by
  rw [adjSwap, adjSwap, dite_eq_left (by omega), dite_eq_left (by omega)]
  refine Equiv.ext fun x => Fin.ext ?_
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

theorem coxWord_adjSwap_zero (n : ℕ) :
    ∀ k (h : k < n + 1), coxWord (adjSwap n) k 0 = ⟨k, h⟩
  | 0, _ => rfl
  | k + 1, h => by
    simp only [coxWord, Perm.mul_apply, coxWord_adjSwap_zero n k (by omega)]
    rw [adjSwap, dite_eq_left h, swap_apply_left]

/-- The permutation of `Fin (n + 2)` fixing `0` and acting as `e` on the successors. -/
def liftPerm {n : ℕ} (e : Perm (Fin (n + 1))) : Perm (Fin (n + 2)) :=
  Perm.decomposeFin.symm (0, e)

/-- The permutation of `Fin (n + 1)` induced by a permutation of `Fin (n + 2)`. -/
def restrictPerm {n : ℕ} (τ : Perm (Fin (n + 2))) : Perm (Fin (n + 1)) :=
  (Perm.decomposeFin τ).2

theorem liftPerm_zero {n : ℕ} (e : Perm (Fin (n + 1))) : liftPerm e 0 = 0 :=
  Perm.decomposeFin_symm_apply_zero 0 e

theorem liftPerm_succ {n : ℕ} (e : Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    liftPerm e x.succ = (e x).succ := by
  rw [liftPerm, Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply]

theorem liftPerm_mul {n : ℕ} (a b : Perm (Fin (n + 1))) :
    liftPerm (a * b) = liftPerm a * liftPerm b := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp only [Perm.mul_apply, liftPerm_zero]
  · simp only [Perm.mul_apply, liftPerm_succ]

theorem restrictPerm_liftPerm {n : ℕ} (e : Perm (Fin (n + 1))) : restrictPerm (liftPerm e) = e := by
  simp [restrictPerm, liftPerm]

theorem liftPerm_restrictPerm {n : ℕ} (τ : Perm (Fin (n + 2))) (h : τ 0 = 0) :
    liftPerm (restrictPerm τ) = τ := by
  have h1 : (Perm.decomposeFin τ).1 = 0 := by
    have := Perm.decomposeFin_symm_apply_zero (Perm.decomposeFin τ).1 (Perm.decomposeFin τ).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
    rw [← this, h]
  unfold liftPerm restrictPerm
  rw [← h1, Prod.mk.eta, Equiv.symm_apply_apply]

theorem restrictPerm_one {n : ℕ} : restrictPerm (1 : Perm (Fin (n + 2))) = 1 := by
  have : liftPerm (1 : Perm (Fin (n + 1))) = 1 := by
    ext x
    refine Fin.cases ?_ (fun y => ?_) x
    · simp [liftPerm_zero]
    · simp [liftPerm_succ]
  rw [← this, restrictPerm_liftPerm]

theorem restrictPerm_liftPerm_mul {n : ℕ} (a : Perm (Fin (n + 1))) (τ : Perm (Fin (n + 2)))
    (h : τ 0 = 0) : restrictPerm (liftPerm a * τ) = a * restrictPerm τ := by
  calc restrictPerm (liftPerm a * τ) = restrictPerm (liftPerm a * liftPerm (restrictPerm τ)) := by
        rw [liftPerm_restrictPerm τ h]
    _ = a * restrictPerm τ := by rw [← liftPerm_mul, restrictPerm_liftPerm]

theorem adjSwap_succ {n : ℕ} (j : ℕ) (hj : j < n) :
    adjSwap (n + 1) (j + 1) = liftPerm (adjSwap n j) := by
  rw [adjSwap, adjSwap, dite_eq_left (by omega), dite_eq_left (by omega)]
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · rw [liftPerm_zero, swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
  · rw [liftPerm_succ]
    simp only [swap_apply_def, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> simp_all

theorem inv_mul_of_mul_eq {G : Type} [Group G] {a b c : G} (σ : G) (h : a * c = c * b) :
    c⁻¹ * (a * σ) = b * (c⁻¹ * σ) := by
  have ha : a = c * b * c⁻¹ := by rw [← h, mul_inv_cancel_right]
  simp [ha, mul_assoc]

/-- The left form of the universal property: a function on `S_{n+1}` taking `1` to `1` and
intertwining left multiplication by `s_i` with left multiplication by `t i`. -/
theorem exists_left_of_coxeter {M : Type} [Monoid M] (n : ℕ) :
    ∀ (t : Fin n → M), (∀ i, t i * t i = 1) →
      (∀ i j : Fin n, j.val = i.val + 1 → t i * t j * t i = t j * t i * t j) →
      (∀ i j : Fin n, i.val + 1 < j.val → t i * t j = t j * t i) →
      ∃ ρ : Perm (Fin (n + 1)) → M, ρ 1 = 1 ∧
        ∀ (i : Fin n) (σ : Perm (Fin (n + 1))), ρ (swap i.castSucc i.succ * σ) = t i * ρ σ := by
  induction n with
  | zero => exact fun _ _ _ _ => ⟨fun _ => 1, rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro t square braid far
    obtain ⟨ρ', h1, hl⟩ := ih (fun j => t j.succ) (fun i => square _)
      (fun i j h => braid _ _ (by simp [h]))
      (fun i j h => far _ _ (by simp only [Fin.val_succ]; omega))
    let u : ℕ → M := fun k => if h : k < n + 1 then t ⟨k, h⟩ else 1
    have hu : ∀ i : Fin (n + 1), u i.val = t i := fun i => by
      show (if h : i.val < n + 1 then t ⟨i.val, h⟩ else 1) = t i
      rw [dite_eq_left i.isLt]
    have braidU : ∀ i, i + 1 < n + 1 → u i * u (i + 1) * u i = u (i + 1) * u i * u (i + 1) :=
      fun i h => by
        simp only [u, dite_eq_left h, dite_eq_left (show i < n + 1 by omega)]
        exact braid _ _ rfl
    have farU : ∀ i j, i + 1 < j → j < n + 1 → u i * u j = u j * u i := fun i j h hj => by
      simp only [u, dite_eq_left hj, dite_eq_left (show i < n + 1 by omega)]
      exact far _ _ h
    let C : ℕ → Perm (Fin (n + 2)) := coxWord (adjSwap (n + 1))
    have hC0 : ∀ σ : Perm (Fin (n + 2)), C (σ 0).val 0 = σ 0 := fun σ =>
      coxWord_adjSwap_zero (n + 1) _ (σ 0).isLt
    have hfix : ∀ σ : Perm (Fin (n + 2)), ((C (σ 0).val)⁻¹ * σ) 0 = 0 := fun σ => by
      rw [Perm.mul_apply, Perm.inv_eq_iff_eq, hC0]
    refine ⟨fun σ => coxWord u (σ 0).val * ρ' (restrictPerm ((C (σ 0).val)⁻¹ * σ)), ?_, ?_⟩
    · simp [coxWord, C, restrictPerm_one, h1]
    · intro i σ
      dsimp only
      rw [← adjSwap_val i]
      have hk := (σ 0).isLt
      rcases (by omega : i.val = (σ 0).val ∨ i.val + 1 = (σ 0).val ∨ (σ 0).val < i.val ∨
          i.val + 1 < (σ 0).val) with h | h | h | h
      · -- `σ 0 = i`
        have e0 : (adjSwap (n + 1) i.val * σ) 0 = ⟨(σ 0).val + 1, by omega⟩ := by
          refine Fin.ext ?_
          show (adjSwap (n + 1) i.val (σ 0)).val = (σ 0).val + 1
          rw [show σ 0 = i.castSucc from Fin.ext h.symm, adjSwap_val,
            swap_apply_left]
          simp
        rw [e0]
        show u (σ 0).val * coxWord u (σ 0).val *
            ρ' (restrictPerm ((adjSwap (n + 1) (σ 0).val * C (σ 0).val)⁻¹ *
              (adjSwap (n + 1) i.val * σ))) = _
        rw [mul_inv_rev, ← h, mul_assoc _ _ (adjSwap (n + 1) i.val * σ), inv_mul_cancel_left, hu,
          mul_assoc]
      · -- `σ 0 = i + 1`
        have e0 : (adjSwap (n + 1) i.val * σ) 0 = ⟨i.val, by omega⟩ := by
          refine Fin.ext ?_
          show (adjSwap (n + 1) i.val (σ 0)).val = i.val
          rw [show σ 0 = i.succ from Fin.ext (by simp [h]), adjSwap_val,
            swap_apply_right]
          simp
        rw [e0]
        have hC : C (σ 0).val = adjSwap (n + 1) i.val * C i.val := by
          rw [← h]; rfl
        have hW : coxWord u (σ 0).val = t i * coxWord u i.val := by
          rw [← h, ← hu]; rfl
        have hinv : (adjSwap (n + 1) i.val)⁻¹ = adjSwap (n + 1) i.val := by
          rw [adjSwap, dite_eq_left (by omega), swap_inv]
        dsimp only
        rw [hC, hW, mul_inv_rev, hinv]
        simp only [mul_assoc]
        rw [← mul_assoc (t i) (t i), square, one_mul]
      · -- `σ 0 < i`
        have e0 : (adjSwap (n + 1) i.val * σ) 0 = σ 0 := by
          rw [Perm.mul_apply, adjSwap_val]
          apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
        rw [e0]
        have hcomm := coxWord_comm (adjSwap (n + 1)) (n + 1)
          (fun a b hab hb => adjSwap_far (n + 1) a b hab hb) (σ 0).val i.val h i.isLt
        rw [inv_mul_of_mul_eq σ hcomm]
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j.val + 1 = i.val := ⟨⟨i.val - 1, by omega⟩, by simp; omega⟩
        rw [← hj, adjSwap_succ j.val j.isLt, restrictPerm_liftPerm_mul _ _ (hfix σ), adjSwap_val,
          hl]
        have htj : t j.succ = t i := congrArg t (Fin.ext (by simp [hj]))
        rw [htj, ← mul_assoc, ← hu i, ← coxWord_comm u (n + 1) farU (σ 0).val i.val h i.isLt,
          mul_assoc]
      · -- `i + 1 < σ 0`
        have e0 : (adjSwap (n + 1) i.val * σ) 0 = σ 0 := by
          rw [Perm.mul_apply, adjSwap_val]
          apply swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff] <;> omega
        rw [e0]
        have hshift := coxWord_shift (adjSwap (n + 1)) (n + 1)
          (fun a ha => adjSwap_braid (n + 1) a ha)
          (fun a b hab hb => adjSwap_far (n + 1) a b hab hb) i.val (σ 0).val h (by omega)
        rw [inv_mul_of_mul_eq σ hshift]
        have hi : i.val < n := by omega
        rw [adjSwap_succ i.val hi, restrictPerm_liftPerm_mul _ _ (hfix σ),
          adjSwap_val (⟨i.val, hi⟩ : Fin n), hl]
        have hu1 : u (i.val + 1) = t (⟨i.val, hi⟩ : Fin n).succ := by
          simp only [u, dite_eq_left (show i.val + 1 < n + 1 by omega)]
          rfl
        rw [← hu1, ← mul_assoc, ← coxWord_shift u (n + 1) braidU farU i.val (σ 0).val h (by omega),
          hu, mul_assoc]

/-- **Lemma 13.14** (Coxeter presentation of the symmetric group).  A family `t` of elements
of a monoid satisfying the Coxeter relations of type `A_n` extends to a monoid homomorphism
from `S_{n+1}` sending each adjacent transposition `(i, i+1)` to `t i`. -/
theorem exists_permHom_of_coxeter {M : Type} [Monoid M] (n : ℕ) (t : Fin n → M)
    (square : ∀ i, t i * t i = 1)
    (braid : ∀ i j : Fin n, j.val = i.val + 1 → t i * t j * t i = t j * t i * t j)
    (far : ∀ i j : Fin n, i.val + 1 < j.val → t i * t j = t j * t i) :
    ∃ ρ : Equiv.Perm (Fin (n + 1)) →* M, ∀ i, ρ (Equiv.swap i.castSucc i.succ) = t i := by
  obtain ⟨ρ, h1, hl⟩ := exists_left_of_coxeter n t square braid far
  have hmul : ∀ g σ : Perm (Fin (n + 1)), ρ (g * σ) = ρ g * ρ σ := by
    intro g
    have hg : g ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]; trivial
    induction hg using Submonoid.closure_induction_left with
    | one => intro σ; simp [h1]
    | mul_left x hx y hy ih =>
      obtain ⟨i, rfl⟩ := hx
      intro σ
      rw [mul_assoc, hl, ih, hl, mul_assoc]
  refine ⟨⟨⟨ρ, h1⟩, hmul⟩, fun i => ?_⟩
  show ρ (swap i.castSucc i.succ) = t i
  rw [← mul_one (swap i.castSucc i.succ), hl, h1, mul_one]

/-- Uniqueness in Lemma 13.14: the adjacent transpositions generate `S_{n+1}`. -/
theorem permHom_of_coxeter_unique {M : Type} [Monoid M] (n : ℕ) (t : Fin n → M)
    (ρ₁ ρ₂ : Equiv.Perm (Fin (n + 1)) →* M)
    (h₁ : ∀ i, ρ₁ (Equiv.swap i.castSucc i.succ) = t i)
    (h₂ : ∀ i, ρ₂ (Equiv.swap i.castSucc i.succ) = t i) : ρ₁ = ρ₂ :=
  MonoidHom.eq_of_eqOn_denseM (Perm.mclosure_swap_castSucc_succ n) (by
    rintro _ ⟨i, rfl⟩
    exact (h₁ i).trans (h₂ i).symm)

/-- Lemma 13.14 with uniqueness. -/
theorem existsUnique_permHom_of_coxeter {M : Type} [Monoid M] (n : ℕ) (t : Fin n → M)
    (square : ∀ i, t i * t i = 1)
    (braid : ∀ i j : Fin n, j.val = i.val + 1 → t i * t j * t i = t j * t i * t j)
    (far : ∀ i j : Fin n, i.val + 1 < j.val → t i * t j = t j * t i) :
    ∃! ρ : Equiv.Perm (Fin (n + 1)) →* M, ∀ i, ρ (Equiv.swap i.castSucc i.succ) = t i := by
  obtain ⟨ρ, hρ⟩ := exists_permHom_of_coxeter n t square braid far
  exact ⟨ρ, hρ, fun ρ' hρ' => permHom_of_coxeter_unique n t ρ' ρ hρ' hρ⟩

end SymPlGH.Paper.Coordinates
