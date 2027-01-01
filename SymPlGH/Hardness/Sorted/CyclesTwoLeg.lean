module

public import SymPlGH.Hardness.Sorted.CyclesEven

/-!
# (Section 27): two-leg slices

Lemma 27.5, the two-leg slices. For a member `Q` whose
diagonal is nonzero exactly on the even tuples of constant labels (the
output of `PlaneClass.normalize`), pin every leg except two at constant
labels with sum `d`. The remaining array `A(a, b)` vanishes unless
`b = a + d`, and along that relation it is a nonzero constant times a
product of identical one-bit functions within each group, all of whose
values are nonzero (`PlaneClass.twoLeg`). The two free legs need not be
consecutive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open scoped ComplexConjugate
open PlaneClass

variable {e : ℕ} {G : Type}
variable {group : Fin e → G} (C : PlaneClass group)

/-- The Walsh transform of a binary at `[x, y]` is `2 ^ e` times its binary Fourier transform. -/
theorem walshL_pair_eq_binaryFourier (g : Tensor e) (x y : Cube e) :
    walshL [x, y] g = (2 : ℂ) ^ e * binaryFourier (binaryOf g) x y := by
  rw [walshL_pair, binaryFourier_apply, Fintype.sum_prod_type]
  change _ = (2 : ℂ) ^ e * (((2 : ℂ) ^ e)⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rfl

namespace PlaneClass

/-- **(Lemma 27.5), two-leg slices.** -/
theorem twoLeg_core {N : ℕ} {Q : Tensor e} (hQ : Q ∈ C.mem N)
    (hev : ∀ as : List (Cube e), as.length = N → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    (pre mid post : List (Cube e)) (hlen : pre.length + 1 + mid.length + 1 + post.length = N)
    (hc : ∀ x ∈ pre ++ mid ++ post, IsConst group x) :
    ∃ (κ : ℂ) (w : G → Bool → ℂ), κ ≠ 0 ∧ (∀ i β, w (group i) β ≠ 0) ∧
      ∀ a b : Cube e, walshL (pre ++ a :: mid ++ b :: post) Q =
        if b = cadd a (listSum (pre ++ mid ++ post)) then κ * ∏ i, w (group i) (a i) else 0 := by
  have hpre : ∀ x ∈ pre, IsConst group x := fun x hx => hc x (by simp [hx])
  have hmid : ∀ x ∈ mid, IsConst group x := fun x hx => hc x (by simp [hx])
  have hpost : ∀ x ∈ post, IsConst group x := fun x hx => hc x (by simp [hx])
  -- clear the outer interval
  have hQ1 := C.rotateN hQ post.length
  obtain ⟨g1, hg1, hfg1⟩ := C.pinPrefix (post ++ pre) (k := mid.length + 1)
    (C.mem_of_eq hQ1 (by simp; omega)) (fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hpost x h
      · exact hpre x h)
  -- clear the inner interval
  have hg2 := C.rotateN hg1 (mid.length + 1)
  obtain ⟨g3, hg3, hfg3⟩ := C.pinPrefix mid (k := 1) (C.mem_of_eq hg2 (by omega)) hmid
  set s1 := listSum (post ++ pre)
  set s2 := listSum mid
  set d := listSum (pre ++ mid ++ post)
  have hslice : ∀ a b : Cube e, walshL (pre ++ a :: mid ++ b :: post) Q =
      walshL [cadd s2 b, cadd s1 a] g3 := fun a b => by
    have e1 : pre ++ a :: mid ++ b :: post = (pre ++ a :: (mid ++ [b])) ++ post := by simp
    rw [e1, walshL_rotate]
    have e2 : post ++ (pre ++ a :: (mid ++ [b])) = (post ++ pre) ++ a :: (mid ++ [b]) := by simp
    rw [e2, hfg1]
    have e3 : cadd s1 a :: (mid ++ [b]) = [cadd s1 a] ++ (mid ++ [b]) := rfl
    rw [e3, walshL_rotate]
    have e4 : mid ++ [b] ++ [cadd s1 a] = mid ++ b :: [cadd s1 a] := by simp
    rw [e4]
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact hfg3 b [cadd s1 a]
  have hfull : ∀ a b : Cube e, IsConst group a → IsConst group b →
      cadd (cadd s1 s2) (cadd a b) = cube0 → walshL [cadd s2 b, cadd s1 a] g3 ≠ 0 :=
    fun a b ha hb hs => by
      rw [← hslice]
      refine (hev _ (by simp; omega) (fun x hx => ?_)).mpr ?_
      · simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with ((hx | rfl | hx) | rfl | hx)
        · exact hpre x hx
        · exact ha
        · exact hmid x hx
        · exact hb
        · exact hpost x hx
      · rw [← hs]
        simp only [s1, s2, listSum_append, listSum_cons]
        funext i
        simp only [cadd_apply]
        cases (listSum pre) i <;> cases (listSum mid) i <;> cases (listSum post) i <;>
          cases a i <;> cases b i <;> simp
  have hs12 : IsConst group s1 := isConst_listSum fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hpost x h
    · exact hpre x h
  have hs2 : IsConst group s2 := isConst_listSum hmid
  -- the binary is a tied diagonal
  have hg3' : g3 ∈ C.mem 2 := C.mem_of_eq hg3 rfl
  have hlive : binaryFourier (binaryOf g3) ((fun _ => false) ∘ group) ((fun _ => false) ∘ group) ≠
      0 := by
    have := hfull s1 s2 hs12 hs2 (by
      funext i; simp only [cadd_apply, cube0]; cases s1 i <;> cases s2 i <;> rfl)
    rw [cadd_self, cadd_self, walshL_pair_eq_binaryFourier] at this
    exact right_ne_zero_of_mul this
  obtain ⟨scale, weight, hdiag⟩ := C.absorbLive hg3' (fun _ => false) hlive
  obtain ⟨bits1, hbits1⟩ := exists_constLabel_of_isConst hs12
  have hval : ∀ x y : Cube e, walshL [x, y] g3 =
      if x = y then (2 : ℂ) ^ e * (scale * ∏ i, weight (group i) (x i)) else 0 := fun x y => by
    rw [walshL_pair_eq_binaryFourier, hdiag]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  refine ⟨(2 : ℂ) ^ e * scale, fun h β => weight h (xor (bits1 h) β), ?_, ?_, fun a b => ?_⟩
  · intro h0
    have := hfull s1 s2 hs12 hs2 (by
      funext i; simp only [cadd_apply, cube0]; cases s1 i <;> cases s2 i <;> rfl)
    rw [cadd_self, cadd_self, hval, ite_eq_left_of_eq_true _ _ (eq_self _), ← mul_assoc, h0,
      zero_mul] at this
    exact this rfl
  · intro i β
    let x : Cube e := fun j => xor (bits1 (group j)) β
    have hx : IsConst group x := fun j j' h => by simp [x, h]
    have := hfull (cadd s1 x) (cadd s2 x) (isConst_cadd hs12 hx) (isConst_cadd hs2 hx) (by
      funext j; simp only [cadd_apply, cube0]
      cases s1 j <;> cases s2 j <;> cases x j <;> rfl)
    rw [cadd_cancel_left, cadd_cancel_left, hval, ite_eq_left_of_eq_true _ _ (eq_self _)] at this
    have hp := right_ne_zero_of_mul (right_ne_zero_of_mul this)
    have := (Finset.prod_ne_zero_iff.mp hp) i (Finset.mem_univ i)
    simpa [x] using this
  · rw [hslice, hval]
    have hd : d = cadd s1 s2 := by
      simp only [d, s1, s2, listSum_append]
      funext i
      simp only [cadd_apply]
      cases (listSum pre) i <;> cases (listSum mid) i <;> cases (listSum post) i <;> simp
    have hiff : cadd s2 b = cadd s1 a ↔ b = cadd a d := by
      rw [hd]
      constructor
      · intro h
        rw [← cadd_cancel_left s2 b, h]
        funext i
        simp only [cadd_apply]
        cases a i <;> cases s1 i <;> cases s2 i <;> rfl
      · rintro rfl
        funext i
        simp only [cadd_apply]
        cases a i <;> cases s1 i <;> cases s2 i <;> rfl
    by_cases hb : b = cadd a d
    · have hc := hiff.mpr hb
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hb), mul_assoc, hc]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hbits1]
      simp [constLabel]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (hiff.mp h)),
        ite_eq_right_of_eq_false _ _ (eq_false hb)]

end PlaneClass

end SymPlGH.Hardness.Sorted.Cycles
