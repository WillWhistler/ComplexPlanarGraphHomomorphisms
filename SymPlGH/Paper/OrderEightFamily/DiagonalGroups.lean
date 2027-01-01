module

public import SymPlGH.Paper.OrderEightFamily.DiagonalEnum

/-!
# The groups of the cores of group shape

For the cores `J`, `H₂`, `Hyp`, `I₂`, `Z₄`, `Z̄₄`, `R` and `Z` of Section 46.4, the group `Γ` of
the twin classes, the map `a` of the colours to `Γ` (the colour `x` in the class `x mod m`), and
the exponent form `E` with `K (x, y) = i ^ E (a x, a y)`. `gt_sound` turns the test of the form
(Q) on the moments into group type.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Paper.OrderEight

/-- The core exponents of the core `b` with `m` twin classes at order `n`. -/
def coreKx (b : List (ZMod 4)) (m n : ℕ) (x y : Fin n) : ZMod 4 := coreBilinear b (x.val % m) (y.val % m)

theorem canonicalCore_eq (b : List (ZMod 4)) (m n : ℕ) :
    canonicalCore b m n = ofExponents (coreKx b m n) := rfl

/-- The moment of degree `kk` of the class with code `i`. -/
def momC {n k : ℕ} (aC : Fin n → Fin k) (δ : Fin n → ZMod 4) (kk : ℕ) (i : Fin k) : GaussianInt :=
  usumO (List.ofFn fun x => if aC x = i then some ((kk : ZMod 4) * δ x) else none)

/-- A function on codes read from the list of its values, computed once. -/
def memoF {k : ℕ} (f : Fin k → GaussianInt) (i : Fin k) : GaussianInt := (List.ofFn f).getD i.val 0

theorem memoF_eq {k : ℕ} (f : Fin k → GaussianInt) : memoF f = f := by
  funext i; simp [memoF, List.getD_eq_getElem?_getD]

/-- The test of the form (Q) on the moments of degree `0` to `3`, on codes. -/
def gtC {n k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k) (aC : Fin n → Fin k)
    (δ : Fin n → ZMod 4) : Bool :=
  decide (∀ kk : Fin 4, QMarkTestEF add neg (memoF (momC aC δ kk.val)))

theorem gaussMoment_comp {n k : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (e : Fin k ≃ Γ) (aC : Fin n → Fin k) (δ : Fin n → ZMod 4) (kk : ℕ) :
    gaussMoment (fun x => e (aC x)) δ kk ∘ e = momC aC δ kk := by
  funext i
  simp only [Function.comp_apply, gaussMoment, momC, e.apply_eq_iff_eq, usumO_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

theorem gt_sound {n k : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {Kx : Fin n → Fin n → ZMod 4} {add : Fin k → Fin k → Fin k} {neg : Fin k → Fin k}
    (e : Fin k ≃ Γ) (headd : ∀ i j, e (add i j) = e i + e j) (heneg : ∀ i, e (neg i) = -e i)
    (aC : Fin n → Fin k) (ha : ∀ i, ∃ x, aC x = i)
    (E : Γ → Γ → ZMod 4) (hadd : ∀ u u' v, E (u + u') v = E u v + E u' v)
    (hsymm : ∀ u v, E u v = E v u)
    (hhad : ∀ u v, ∑ w, gpow (E u w - E v w) = if u = v then (Fintype.card Γ : GaussianInt) else 0)
    (hK : ∀ x y, Kx x y = E (e (aC x)) (e (aC y))) :
    ∀ δ, gtC add neg aC δ = true → IsOfGroupType (ofExponents (dkdExponent Kx δ)) := by
  intro δ h
  have hq : ∀ kk < 4, QMarkTest (gaussMoment (fun x => e (aC x)) δ kk) := fun kk hk => by
    simp only [gtC, decide_eq_true_eq] at h
    have := h ⟨kk, hk⟩
    rw [memoF_eq, ← gaussMoment_comp e] at this
    exact qMarkTest_of_codesE add neg e headd heneg this
  have hs : Function.Surjective fun x => e (aC x) := fun γ => by
    obtain ⟨x, hx⟩ := ha (e.symm γ); exact ⟨x, by simp [hx]⟩
  have := isOfGroupType_of_test _ hs E hadd hsymm hhad δ hq
  have he : dkdExponent Kx δ = fun x y => δ x + δ y + E (e (aC x)) (e (aC y)) := by
    funext x y; simp [dkdExponent, hK]
  rwa [he]

/-- The test on the moment of degree two, which depends on `s` only. -/
def gtSigC {n k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k) (aC : Fin n → Fin k)
    (s : Fin n → ZMod 2) : Bool :=
  decide (QMarkTestEF add neg (memoF (momC aC (fun x => lift (s x)) 2)))

/-- The test on the moment of degree one. -/
def gtOneC {n k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k) (aC : Fin n → Fin k)
    (δ : Fin n → ZMod 4) : Bool :=
  decide (QMarkTestEF add neg (memoF (momC aC δ 1)))

/-- The group-type test for `δ = s + 2 t`. -/
def gtST {n k : ℕ} (add : Fin k → Fin k → Fin k) (neg : Fin k → Fin k) (aC : Fin n → Fin k)
    (s t : Fin n → ZMod 2) : Bool :=
  gtSigC add neg aC s && gtOneC add neg aC (deltaOf s t)

theorem gaussMoment_two_deltaOf {n : ℕ} {Γ : Type} [DecidableEq Γ] (a : Fin n → Γ)
    (s t : Fin n → ZMod 2) :
    gaussMoment a (deltaOf s t) 2 = gaussMoment a (fun x => lift (s x)) 2 := by
  funext γ
  simp only [gaussMoment, deltaOf]
  congr 1; congr 1; funext x; split_ifs
  · congr 1
    have := two_mul_eq_of_bits (s x) (t x)
    have h2 : ((2 : ℕ) : ZMod 4) = 2 := rfl
    rw [h2, this]
  · rfl

theorem gtST_sound {n k : ℕ} {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    {Kx : Fin n → Fin n → ZMod 4} {add : Fin k → Fin k → Fin k} {neg : Fin k → Fin k}
    (e : Fin k ≃ Γ) (headd : ∀ i j, e (add i j) = e i + e j) (heneg : ∀ i, e (neg i) = -e i)
    (aC : Fin n → Fin k) (ha : ∀ i, ∃ x, aC x = i)
    (E : Γ → Γ → ZMod 4) (hadd : ∀ u u' v, E (u + u') v = E u v + E u' v)
    (hsymm : ∀ u v, E u v = E v u)
    (hhad : ∀ u v, ∑ w, gpow (E u w - E v w) = if u = v then (Fintype.card Γ : GaussianInt) else 0)
    (hK : ∀ x y, Kx x y = E (e (aC x)) (e (aC y)))
    {c : GaussianInt} (hc : c ≠ 0) (hsize : ∀ i, momC aC (fun _ => 0) 0 i = c) :
    ∀ s t, gtST add neg aC s t = true →
      IsOfGroupType (ofExponents (dkdExponent Kx (deltaOf s t))) := by
  intro s t h
  simp only [gtST, gtSigC, gtOneC, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h1⟩ := h
  rw [memoF_eq, ← gaussMoment_comp e] at h1 h2
  have q1 := qMarkTest_of_codesE add neg e headd heneg h1
  have q2 := qMarkTest_of_codesE add neg e headd heneg h2
  rw [← gaussMoment_two_deltaOf] at q2
  have hs : Function.Surjective fun x => e (aC x) := fun γ => by
    obtain ⟨x, hx⟩ := ha (e.symm γ); exact ⟨x, by simp [hx]⟩
  have hsz : ∀ γ, gaussMoment (fun x => e (aC x)) (fun _ => 0) 0 γ = c := fun γ => by
    have := congrFun (gaussMoment_comp e aC (fun _ => 0) 0) (e.symm γ)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this, hsize]
  have := isOfGroupType_of_tests _ hs E hadd hsymm hhad hc hsz _ q1 q2
  have he : dkdExponent Kx (deltaOf s t) =
      fun x y => deltaOf s t x + deltaOf s t y + E (e (aC x)) (e (aC y)) := by
    funext x y; simp [dkdExponent, hK]
  rwa [he]

/-! ### The groups, classes and forms -/

def classJ (n : ℕ) (_ : Fin n) : ZMod 1 := 0
def formJ (_ _ : ZMod 1) : ZMod 4 := 0

def classH2 (n : ℕ) (x : Fin n) : ZMod 2 := (x.val % 2 : ℕ)
def formH2 (u v : ZMod 2) : ZMod 4 := 2 * lift u * lift v

def classV4 (n : ℕ) (x : Fin n) : ZMod 2 × ZMod 2 := ((x.val % 2 : ℕ), (x.val / 2 % 2 : ℕ))
def formHyp (u v : ZMod 2 × ZMod 2) : ZMod 4 := 2 * (lift u.1 * lift v.2 + lift u.2 * lift v.1)
def formI2 (u v : ZMod 2 × ZMod 2) : ZMod 4 :=
  2 * (lift u.1 * lift v.1 + lift u.1 * lift v.2 + lift u.2 * lift v.1)

def classZ4 (n : ℕ) (x : Fin n) : ZMod 4 := (x.val % 4 : ℕ)
def formZ4 (u v : ZMod 4) : ZMod 4 := u * v
def formZ4bar (u v : ZMod 4) : ZMod 4 := -(u * v)

def classV8 (n : ℕ) (x : Fin n) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((x.val % 2 : ℕ), (x.val / 2 % 2 : ℕ), (x.val / 4 % 2 : ℕ))
def formR (u v : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 4 :=
  2 * (lift u.1 * lift v.2.2 + lift u.2.2 * lift v.1 + lift u.2.1 * lift v.2.1)

def classZ4Z2 (n : ℕ) (x : Fin n) : ZMod 4 × ZMod 2 :=
  ((x.val % 2 + 2 * (x.val / 4 % 2) : ℕ), (x.val / 2 % 2 : ℕ))
def formZ (u v : ZMod 4 × ZMod 2) : ZMod 4 := u.1 * v.1 + 2 * lift u.2 * lift v.2

/-! ### Codes -/

/-- The class code `x mod m` of a colour. -/
def classCode (m n : ℕ) [NeZero m] (x : Fin n) : Fin m := ⟨x.val % m, Nat.mod_lt _ (NeZero.pos m)⟩

/-- Addition of codes of `(ℤ/2)ʳ` as exclusive or. -/
def xorAdd (k : ℕ) [NeZero k] (i j : Fin k) : Fin k := ⟨(i.val ^^^ j.val) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Addition of codes `a + 4 b` of `ℤ/4 × ℤ/2`. -/
def z4z2Add (i j : Fin 8) : Fin 8 :=
  ⟨((i.val % 4 + j.val % 4) % 4 + 4 * ((i.val / 4 + j.val / 4) % 2)) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- Negation of codes `a + 4 b` of `ℤ/4 × ℤ/2`. -/
def z4z2Neg (i : Fin 8) : Fin 8 := ⟨((4 - i.val % 4) % 4 + 4 * (i.val / 4)) % 8, Nat.mod_lt _ (by norm_num)⟩

def eJ : Fin 1 ≃ ZMod 1 := Equiv.refl _
def eH2 : Fin 2 ≃ ZMod 2 := Equiv.refl _
def eZ4 : Fin 4 ≃ ZMod 4 := Equiv.refl _
noncomputable def eV4 : Fin 4 ≃ ZMod 2 × ZMod 2 :=
  Equiv.ofBijective (fun i => ((i.val % 2 : ℕ), (i.val / 2 : ℕ))) (by decide)
noncomputable def eV8 : Fin 8 ≃ ZMod 2 × ZMod 2 × ZMod 2 :=
  Equiv.ofBijective (fun i => ((i.val % 2 : ℕ), (i.val / 2 % 2 : ℕ), (i.val / 4 : ℕ))) (by decide)
noncomputable def eZ4Z2 : Fin 8 ≃ ZMod 4 × ZMod 2 :=
  Equiv.ofBijective (fun i => ((i.val % 4 : ℕ), (i.val / 4 : ℕ))) (by decide)

end SymPlGH.Paper.OrderEightFamily
