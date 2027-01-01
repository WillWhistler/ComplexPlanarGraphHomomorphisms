module

public import SymPlGH.Decision.Run.SheetShape
public import SymPlGH.Decision.Run.M1Code

/-!
# Presentations from solutions of the shape equations

Lemma 25.1: a solution of the equations `Sem` of a shape is a
reduced presentation (`gridOf`) with core labels `Fin m` and axes `Fin e`.
Its words are the words of the shape (`gridOf_leftWord_eq_zero`), and in
ordinary mode it is ordinary (`gridOf_isOrdinary`). The moment laws need
only the first `N` moments, since every phase has `N`-th power one
(`momentLaw_of`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Structure
open scoped ComplexConjugate Matrix

/-- When `z^N = 1`, `z^d = z^(d mod N)`. -/
theorem pow_mod_of_pow {z : ℂ} {N : ℕ} (h : z ^ N = 1) (d : ℕ) : z ^ d = z ^ (d % N) := by
  conv_lhs => rw [← Nat.div_add_mod d N, pow_add, pow_mul, h, one_pow, one_mul]

/-- An idempotent complex number is zero or one. -/
theorem bin_of {t : ℂ} (h : t * t = t) : t = 0 ∨ t = 1 := by
  have : t * (t - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

/-- The sign character of the shape is a sign character of words. -/
theorem wordSign_eq {e : ℕ} (t : ℕ → ℂ) (ht : ∀ j < e, t j * t j = t j) (w : ℕ) :
    wordSign (fun j : Fin e => decide (t j = 1)) (wordOf e w) = sgnC e t w := by
  unfold wordSign sgnC
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases bin_of (ht j j.2) with h | h
  · have h1 : t j ≠ 1 := by rw [h]; exact zero_ne_one
    simp only [wordOf, h]
    cases bit w j <;> simp
  · simp only [wordOf, h, decide_true, true_and]
    cases bit w j <;> norm_num

/-- **Moment laws from the first `N` moments.** -/
theorem momentLaw_of {n m e N : ℕ} (core : Fin n → Fin m) (word : Fin n → Fin e → Bool)
    (θ : ℕ → ℂ) (cl wl : ℕ → ℕ) (t : ℕ → ℕ → ℂ) (hN : 0 < N)
    (hcore : ∀ x, (core x : ℕ) = cl x) (hword : ∀ x, word x = wordOf e (wl x))
    (hwl : ∀ x, wl x < 2 ^ e) (hθ : ∀ x < n, θ x ^ N = 1)
    (ht : ∀ d < N, ∀ j < e, t d j * t d j = t d j)
    (hmom : ∀ d < N, ∀ a < m, ∀ w < 2 ^ e, momC n cl wl θ a w d = momC n cl wl θ a 0 d * sgnC e (t d) w) :
    MomentLaw core word (fun x => θ x) := by
  intro d
  have hd : d % N < N := Nat.mod_lt _ hN
  refine ⟨fun j => decide (t (d % N) j = 1), fun a s => ?_⟩
  have key : ∀ w' < 2 ^ e, labelMoment core word (fun x => θ x) a (wordOf e w') d =
      momC n cl wl θ a w' (d % N) := by
    intro w' hw'
    unfold labelMoment momC
    rw [← Fin.sum_univ_eq_sum_range (fun i => if cl i = a ∧ wl i = w' then θ i ^ (d % N) else 0)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : core x = a ↔ cl x = a := by rw [Fin.ext_iff, hcore]
    have h2 : word x = wordOf e w' ↔ wl x = w' := by
      rw [hword]
      exact ⟨wordOf_inj (hwl x) hw', fun h => by rw [h]⟩
    split_ifs with hp hq hq
    · rw [pow_mod_of_pow (hθ x x.2)]
    · exact absurd ⟨h1.1 hp.1, h2.1 hp.2⟩ hq
    · exact absurd ⟨h1.2 hq.1, h2.2 hq.2⟩ hp
    · rfl
  obtain ⟨w, hw, rfl⟩ := wordOf_surj s
  rw [key w hw, ← wordOf_zero e, key 0 (Nat.two_pow_pos _), hmom _ hd a a.2 w hw,
    wordSign_eq _ (ht _ hd)]

variable {l r N : ℕ} {A : Fin l → Fin r → ℂ} {A' : ℕ → ℕ → ℂ} {ord : Bool} {g : Shape}
  {u : ℕ → ℂ}

/-- **The presentation of a solution.** -/
noncomputable def gridOf (hN : 0 < N) (hA : ∀ (x : Fin l) (y : Fin r), A x y = A' x y)
    (hd : Disc l r ord g) (hs : Sem A' l r N ord g u) : GridPresentation A where
  Core := Fin g.m
  Axis := Fin g.e
  leftCore x := ⟨g.lc x, dig_lt hd.1 _ _⟩
  leftWord x := wordOf g.e (g.lw x)
  rightCore y := ⟨g.rc y, dig_lt hd.1 _ _⟩
  rightWord y := wordOf g.e (g.rw y)
  left_onto a s := by
    obtain ⟨w, hw, rfl⟩ := wordOf_surj s
    obtain ⟨x, hx, h1, h2⟩ := hd.2.1 a a.2 w hw
    exact ⟨⟨x, hx⟩, Fin.ext h1, by rw [h2]⟩
  right_onto b s := by
    obtain ⟨w, hw, rfl⟩ := wordOf_surj s
    obtain ⟨y, hy, h1, h2⟩ := hd.2.2.1 b b.2 w hw
    exact ⟨⟨y, hy⟩, Fin.ext h1, by rw [h2]⟩
  scale := u 0
  scale_ne_zero := hs.scale
  leftPhase x := u (iT x)
  rightPhase y := u (iT' y)
  leftPhase_torsion x := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hs.left x x.2⟩
  rightPhase_torsion y := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hs.right y y.2⟩
  core := Matrix.of fun a b => u (iH a b)
  core_torsion a b := isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, hs.core a a.2 b b.2⟩
  hadamard := by
    ext a a'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.card_fin, Complex.star_def]
    rw [Fin.sum_univ_eq_sum_range (fun b => u (iH a b) * conj (u (iH a' b))),
      hs.had a a.2 a' a'.2]
    by_cases h : a = a'
    · subst h; simp
    · have h' : (a : ℕ) ≠ a' := fun e => h (Fin.ext e)
      simp [h, h']
  axis j := u (iK j)
  axis_ne_zero j := (hs.axis j j.2).1
  axis_ne_one j := (hs.axis j j.2).2.1
  axis_ne_neg_one j := (hs.axis j j.2).2.2.1
  entry x y := by
    rw [hA, hs.entry x x.2 y y.2]
    simp only [Matrix.of_apply]
    congr 1
    unfold wordFactor wfC
    exact (Fin.prod_univ_eq_prod_range
      (fun j => if bit (g.lw x) j = bit (g.rw y) j then 1 else u (iK j)) g.e).symm
  leftMoment := momentLaw_of _ _ (fun x => u (iT x)) g.lc g.lw (fun d j => u (iB d j)) hN
    (fun _ => rfl) (fun _ => rfl) g.lw_lt hs.left hs.bitL hs.momL
  rightMoment := momentLaw_of _ _ (fun y => u (iT' y)) g.rc g.rw (fun d j => u (iB' d j)) hN
    (fun _ => rfl) (fun _ => rfl) g.rw_lt hs.right hs.bitR hs.momR

variable (hN : 0 < N) (hA : ∀ (x : Fin l) (y : Fin r), A x y = A' x y)
  (hd : Disc l r ord g) (hs : Sem A' l r N ord g u)

/-- The grid built from the data is reduced. -/
theorem gridOf_reduced : (gridOf hN hA hd hs).Reduced :=
  fun (j : Fin g.e) => ⟨(hs.axis j j.2).2.2.2.1, (hs.axis j j.2).2.2.2.2⟩

/-- The left word of row `x` is the zero word exactly when its listed word is `0`. -/
theorem gridOf_leftWord_eq_zero (x : Fin l) :
    (gridOf hN hA hd hs).leftWord x = (fun _ => false) ↔ g.lw x = 0 := by
  change wordOf g.e (g.lw x) = (fun _ : Fin g.e => false) ↔ _
  rw [← wordOf_zero g.e]
  exact ⟨wordOf_inj (g.lw_lt x) (Nat.two_pow_pos _), fun h => by rw [h]⟩

/-- The right word of column `y` is the zero word exactly when its listed word is `0`. -/
theorem gridOf_rightWord_eq_zero (y : Fin r) :
    (gridOf hN hA hd hs).rightWord y = (fun _ => false) ↔ g.rw y = 0 := by
  change wordOf g.e (g.rw y) = (fun _ : Fin g.e => false) ↔ _
  rw [← wordOf_zero g.e]
  exact ⟨wordOf_inj (g.rw_lt y) (Nat.two_pow_pos _), fun h => by rw [h]⟩

end SymPlGH.Decision.Run.Sheet

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Structure

/-- In ordinary mode the presentation of a solution is ordinary. -/
theorem gridOf_isOrdinary {q N : ℕ} {A : Fin q → Fin q → ℂ} {A' : ℕ → ℕ → ℂ} {g : Shape}
    {u : ℕ → ℂ} (hN : 0 < N) (hA : ∀ x y : Fin q, A x y = A' x y) (hd : Disc q q true g)
    (hs : Sem A' q q N true g u) : (gridOf hN hA hd hs).IsOrdinary := by
  obtain ⟨h3, h4, -⟩ := hd.2.2.2 rfl
  obtain ⟨hp, hc⟩ := hs.ord rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x
    apply Fin.ext
    change dig g.m g.n3 x = dig g.m g.n1 x
    rw [h3]
  · funext x
    change wordOf g.e (dig (2 ^ g.e) g.n4 x) = wordOf g.e (dig (2 ^ g.e) g.n2 x)
    rw [h4]
  · funext y
    exact hp y y.2
  · ext (a : Fin g.m) (b : Fin g.m)
    exact hc b b.2 a a.2

end SymPlGH.Decision.Run.Sheet
