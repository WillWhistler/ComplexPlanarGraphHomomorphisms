module

public import SymPlGH.Hardness.Ordinary.Coupon.Passage

/-!
# Closing an edge across a block of tags

Lemma 38.3.

A graded tensor on the word `pre ++ [y] ++ T ++ [y_b] ++ post`, where `y` is
the free end of the edge at its source (the factor `S(U, y)`), `y_b` the free
end at its target (the factor `[y_b = W]`) and `T` a block of tags read
through their outer labels, is closed into the edge `S(U, W)` by moving every
tag of `T` across `y` (`passageAt`, one tag at a time) and identifying the two
free ends (`contract0`). Every tag is translated in the group `(O, *_{O(W)})`:
`O(t') = O(U) *_{O(W)} O(t)` (`capRight`). With two outer readers attached at
the target end, one inside and one outside the closed face, the inner one
leaves as `O(U)` and the outer one as `O(W)` (`capLoop`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Coupon

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- Tag indicators along a list: the `i`-th tag has outer label `f i`. -/
def tagInd : List (Fin L.order) → (ℕ → Fin C.h) → ℂ
  | [], _ => 1
  | t :: ts, f => (if outer C t = f 0 then 1 else 0) * tagInd ts (fun i => f (i + 1))

/-- The tag indicator of `ts ++ [t]` is that of `ts` times the indicator for `t`. -/
theorem tagInd_append (ts : List (Fin L.order)) (t : Fin L.order) (f : ℕ → Fin C.h) :
    tagInd C (ts ++ [t]) f = tagInd C ts f * (if outer C t = f ts.length then 1 else 0) := by
  induction ts generalizing f with
  | nil => simp [tagInd]
  | cons s ts ih =>
    simp only [List.cons_append, tagInd, ih, List.length_cons]
    ring

/-- The tag indicator depends only on the tag function below the list length. -/
theorem tagInd_congr (ts : List (Fin L.order)) {f g : ℕ → Fin C.h}
    (h : ∀ i < ts.length, f i = g i) : tagInd C ts f = tagInd C ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons s ts ih =>
    simp only [tagInd]
    rw [h 0 (by simp), ih (fun i hi => h (i + 1) (by simp; omega))]

/-- The tag indicator of `t :: ts` is the indicator that `t` has the first tag times the indicator
    of the rest. -/
theorem tagInd_cons (t : Fin L.order) (ts : List (Fin L.order)) (f : ℕ → Fin C.h) :
    tagInd C (t :: ts) f = (if outer C t = f 0 then 1 else 0) * tagInd C ts (fun i => f (i + 1)) := rfl

/-- **Moving the tags across the source end one by one.** -/
theorem cap_moves (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {K : Type} [Fintype K] {n1 k n2 : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (hg : g ∈ GList P L (n1 + 1 + k + 1 + n2) ex)
    (hy : ex n1 % L.period = 1 % L.period) (ht : ∀ i < k, ex (n1 + 1 + i) % L.period = 0)
    (A : K → List (Fin L.order) → List (Fin L.order) → ℂ) (Uc Wc : K → Fin L.order)
    (φ : K → ℕ → Fin C.h)
    (hval : ∀ pre T yb post y, pre.length = n1 → T.length = k → post.length = n2 →
      g (pre ++ [y] ++ T ++ [yb] ++ post) = ∑ κ, A κ pre post * L.core (Uc κ) y *
        (if yb = Wc κ then 1 else 0) * tagInd C T (φ κ)) :
    ∀ j ≤ k, ∃ gj ∈ GList P L (n1 + 1 + k + 1 + n2)
        (fun i => if i < n1 then ex i else if i < n1 + j then 0 else if i = n1 + j then 1 else ex i),
      ∀ pre M R yb post y, pre.length = n1 → M.length = j → R.length = k - j → post.length = n2 →
        gj (pre ++ M ++ [y] ++ R ++ [yb] ++ post) = passageConst C ^ j * ∑ κ, A κ pre post *
          L.core (Uc κ) y * (if yb = Wc κ then 1 else 0) *
          tagInd C M (fun i => C.mul (outer C y) (outer C (Uc κ)) (φ κ i)) *
          tagInd C R (fun i => φ κ (j + i)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨g, GList.congr_exp hg fun i hi => ?_, fun pre M R yb post y h1 hM hR h2 => ?_⟩
    · by_cases c1 : i < n1
      · simp [c1]
      · by_cases c2 : i = n1
        · subst c2; simp [hy]
        · simp [c1, c2]
    · rw [List.length_eq_zero_iff.mp hM, List.append_nil, hval pre R yb post y h1 (by omega) h2]
      simp only [pow_zero, one_mul, tagInd, mul_one, Nat.zero_add]
  | succ j ih =>
    intro hj
    obtain ⟨gj, hgj, hvj⟩ := ih (by omega)
    have hlen : n1 + 1 + k + 1 + n2 = (n1 + j) + 2 + ((k - j - 1) + 1 + n2) := by omega
    obtain ⟨g', hg', hv'⟩ := passageAt C hdiag hO (n1 := n1 + j) (n2 := (k - j - 1) + 1 + n2)
      (GList.cast hgj hlen) (by simp) (by
        have := ht j (by omega)
        simp [show ¬ (n1 + j + 1 < n1) by omega, show ¬ (n1 + j + 1 < n1 + j) by omega]
        rw [show n1 + j + 1 = n1 + 1 + j by omega]; exact this)
      (fun κ _ _ _ => outer C (Uc κ))
      (fun κ w1 w2 b τ => passageConst C ^ j * A κ (w1.take n1) (w2.drop (k - j)) *
        coreRest C (Uc κ) b * (if w2.getD (k - j - 1) (c0 L) = Wc κ then 1 else 0) *
        tagInd C (w1.drop n1) (fun i => C.mul b.1 (outer C (Uc κ)) (φ κ i)) *
        (if τ = φ κ j then 1 else 0) * tagInd C (w2.take (k - j - 1)) (fun i => φ κ (j + 1 + i)))
      (fun w1 w2 y t h1 h2 => by
        set pre := w1.take n1
        set M := w1.drop n1
        set R' := w2.take (k - j - 1)
        set yb := w2.getD (k - j - 1) (c0 L)
        set post := w2.drop (k - j)
        have ew1 : w1 = pre ++ M := (List.take_append_drop n1 w1).symm
        have ew2 : w2 = R' ++ [yb] ++ post := by
          have hl2 : k - j - 1 < w2.length := by omega
          have e3 : w2.drop (k - j - 1) = yb :: post := by
            rw [List.drop_eq_getElem_cons hl2]
            simp only [yb, post, List.getD_eq_getElem _ _ hl2]
            congr 2
            omega
          rw [List.append_assoc, List.singleton_append, ← e3, List.take_append_drop]
        have e : w1 ++ [y, t] ++ w2 = pre ++ M ++ [y] ++ (t :: R') ++ [yb] ++ post := by
          rw [ew1, ew2]; simp
        rw [e, hvj pre M (t :: R') yb post y (by simp [pre]; omega) (by simp [M]; omega)
          (by simp [R']; omega) (by simp [post]; omega)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun (κ : K) _ => ?_
        rw [core_eigen C (Uc κ) y, tagInd_cons]
        simp only [Nat.add_zero]
        rw [tagInd_congr C R' (f := fun i => φ κ (j + (i + 1))) (g := fun i => φ κ (j + 1 + i))
          (fun i _ => by rw [show j + (i + 1) = j + 1 + i by omega])]
        have hb : (base C y).1 = outer C y := rfl
        simp only [hb]
        ring)
    refine ⟨g', GList.congr_exp (GList.cast hg' hlen.symm) fun i hi => ?_,
      fun pre M R yb post y h1 hM hR h2 => ?_⟩
    · by_cases c1 : i < n1
      · simp [c1, show i < n1 + j by omega]
      · by_cases c2 : i < n1 + j
        · simp [c1, c2, show i < n1 + (j + 1) by omega]
        · by_cases c3 : i = n1 + j
          · subst c3; simp
          · by_cases c4 : i = n1 + j + 1
            · subst c4
              simp [show n1 + j + 1 = n1 + (j + 1) by omega]
            · simp [c1, c2, c3, c4, show ¬ i < n1 + (j + 1) by omega,
                show i ≠ n1 + (j + 1) by omega]
    · set M0 := M.take j
      set t' := M.getD j (c0 L)
      have eM : M = M0 ++ [t'] := by
        have hl : j < M.length := by omega
        have ht' : t' = M[j]'hl := List.getD_eq_getElem _ _ hl
        rw [ht']
        conv_lhs => rw [← List.take_append_drop j M]
        rw [List.drop_eq_getElem_cons hl, List.drop_eq_nil_of_le (by omega)]
      have hM0 : M0.length = j := by simp [M0]; omega
      have e : pre ++ M ++ [y] ++ R ++ [yb] ++ post = (pre ++ M0) ++ [t', y] ++ (R ++ [yb] ++ post) := by
        rw [eM]; simp
      rw [e, hv' (pre ++ M0) (R ++ [yb] ++ post) t' y (by simp [h1, hM0]) (by simp [hR, h2]; omega)]
      have d1 : (pre ++ M0).take n1 = pre := by rw [← h1, List.take_left]
      have d2 : (pre ++ M0).drop n1 = M0 := by rw [← h1, List.drop_left]
      have d3 : (R ++ [yb] ++ post).drop (k - j) = post := by
        rw [show k - j = R.length + 1 by omega, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
          List.nil_append, show R.length + 1 - R.length = 1 by omega]
        rfl
      have d4 : (R ++ [yb] ++ post).getD (k - j - 1) (c0 L) = yb := by
        rw [show k - j - 1 = R.length by omega, List.append_assoc, List.getD_append_right _ _ _ _ (le_refl _)]
        simp
      have d5 : (R ++ [yb] ++ post).take (k - j - 1) = R := by
        rw [show k - j - 1 = R.length by omega, List.append_assoc, List.take_left]
      simp only [d1, d2, d3, d4, d5]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun (κ : K) _ => ?_
      rw [Finset.sum_eq_single (φ κ j) (fun τ _ hτ => by simp [hτ]) (by simp)]
      rw [eM, tagInd_append, hM0, core_eigen C (Uc κ) y]
      have hb : (base C y).1 = outer C y := rfl
      simp only [hb, pow_succ]
      split_ifs <;> ring

/-- **Closing an edge across a block of tags** (source end first). -/
theorem capRight (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {K : Type} [Fintype K] {n1 k n2 : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (hg : g ∈ GList P L (n1 + 1 + k + 1 + n2) ex)
    (hy : ex n1 % L.period = 1 % L.period) (ht : ∀ i < k, ex (n1 + 1 + i) % L.period = 0)
    (hb : ex (n1 + 1 + k) % L.period = (L.period - 1) % L.period)
    (A : K → List (Fin L.order) → List (Fin L.order) → ℂ) (Uc Wc : K → Fin L.order)
    (φ : K → ℕ → Fin C.h)
    (hval : ∀ pre T yb post y, pre.length = n1 → T.length = k → post.length = n2 →
      g (pre ++ [y] ++ T ++ [yb] ++ post) = ∑ κ, A κ pre post * L.core (Uc κ) y *
        (if yb = Wc κ then 1 else 0) * tagInd C T (φ κ)) :
    ∃ g' ∈ GList P L (n1 + k + n2)
        (fun i => if i < n1 then ex i else if i < n1 + k then 0 else ex (i + 2)),
      ∀ pre T post, pre.length = n1 → T.length = k → post.length = n2 →
        g' (pre ++ T ++ post) = passageConst C ^ k * L.rowSize * ∑ κ, A κ pre post *
          L.core (Uc κ) (Wc κ) *
          tagInd C T (fun i => C.mul (outer C (Wc κ)) (outer C (Uc κ)) (φ κ i)) := by
  obtain ⟨gk, hgk, hvk⟩ := cap_moves C hdiag hO hg hy ht A Uc Wc φ hval k le_rfl
  have hp := L.toPeriodicLift.two_le_period
  have hc := GList.contract0 (m := n1 + k) (k := n2)
    (GList.cast hgk (show n1 + 1 + k + 1 + n2 = n1 + k + 2 + n2 by omega)) (by
      simp [show ¬ (n1 + k < n1) by omega, show ¬ (n1 + k + 1 < n1) by omega,
        show ¬ (n1 + k + 1 < n1 + k) by omega]
      rw [show n1 + k + 1 = n1 + 1 + k by omega, Nat.add_mod, hb,
        Nat.mod_eq_of_lt (show 1 < L.period by omega),
        Nat.mod_eq_of_lt (show L.period - 1 < L.period by omega),
        show 1 + (L.period - 1) = L.period by omega, Nat.mod_self])
  refine ⟨_, GList.congr_exp hc fun i hi => ?_, fun pre T post h1 hT h2 => ?_⟩
  · by_cases c1 : i < n1
    · simp [c1, show i < n1 + k by omega]
    · by_cases c2 : i < n1 + k
      · simp [c1, c2]
      · simp [c1, c2, show ¬ (i + 2 < n1) by omega, show ¬ (i + 2 < n1 + k) by omega,
          show i + 2 ≠ n1 + k by omega]
  · have e : ∀ z, (pre ++ T ++ post).take (n1 + k) ++ z :: z :: (pre ++ T ++ post).drop (n1 + k) =
        pre ++ T ++ [z] ++ [] ++ [z] ++ post := by
      intro z
      have hl : (pre ++ T).length = n1 + k := by simp [h1, hT]
      rw [← hl, List.take_left, List.drop_left]
      simp
    simp only [e]
    simp only [hvk pre T [] _ post _ h1 hT (by simp) h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (κ : K) _ => ?_
    rw [Finset.sum_eq_single (Wc κ) (fun z _ hz => by simp [hz]) (by simp)]
    simp [tagInd]
    ring

/-- In the outer group based at `i`, `i m i = m`. -/
theorem mul_self_right (i m : Fin C.h) : C.mul i m i = m := C.mul_one i m

/-- **Closing an edge across a block of tags, with the two readers at its
target** (source end first). The reader inside the closed face leaves as the
outer label of the source, the reader outside as that of the target, and
every tag of the block is translated. -/
theorem capLoop (hdiag : ∀ a, L.core a a = 1)
    (hO : (fun x : Fin 2 → Fin L.order => GList.oIndF C (x 0) (x 1)) ∈ ApproxEven P L 2)
    {K : Type} [Fintype K] {n1 k n2 : ℕ} {ex : ℕ → ℕ} {g : List (Fin L.order) → ℂ}
    (hg : g ∈ GList P L (n1 + 1 + k + 1 + n2) ex)
    (hy : ex n1 % L.period = 1 % L.period) (ht : ∀ i < k, ex (n1 + 1 + i) % L.period = 0)
    (hb : ex (n1 + 1 + k) % L.period = (L.period - 1) % L.period)
    (A : K → List (Fin L.order) → List (Fin L.order) → ℂ) (Uc Wc : K → Fin L.order)
    (φ : K → ℕ → Fin C.h)
    (hval : ∀ pre T yb post y, pre.length = n1 → T.length = k → post.length = n2 →
      g (pre ++ [y] ++ T ++ [yb] ++ post) = ∑ κ, A κ pre post * L.core (Uc κ) y *
        (if yb = Wc κ then 1 else 0) * tagInd C T (φ κ)) :
    ∃ g' ∈ GList P L (n1 + (k + 1) + (n2 + 1))
        (fun i => if i < n1 then ex i else if i < n1 + (k + 1) + 1 then 0 else ex i),
      ∀ pre T post, pre.length = n1 → T.length = k + 1 → post.length = n2 + 1 →
        g' (pre ++ T ++ post) = passageConst C ^ (k + 1) * L.rowSize * ∑ κ, A κ pre (post.drop 1) *
          (if outer C (post.getD 0 (c0 L)) = outer C (Wc κ) then 1 else 0) *
          L.core (Uc κ) (Wc κ) *
          tagInd C T (fun i => if i < k then C.mul (outer C (Wc κ)) (outer C (Uc κ)) (φ κ i)
            else outer C (Uc κ)) := by
  have hJ := GList.even_bin hO
  obtain ⟨g1, hg1, hv1⟩ := GList.insertBefore (m := n1 + 1 + k) (k := n2)
    (GList.cast hg (by omega)) hJ
  obtain ⟨g2, hg2, hv2⟩ := GList.insertAfter (m := n1 + 1 + k + 1) (k := n2)
    (GList.cast hg1 (by omega)) hJ
  have hp := L.toPeriodicLift.two_le_period
  obtain ⟨g3, hg3, hv3⟩ := capRight C hdiag hO (n1 := n1) (k := k + 1) (n2 := n2 + 1)
    (GList.cast hg2 (by omega)) (by
      simp only []
      split_ifs <;> omega) (fun i hi => by
      simp only []
      split_ifs <;> first | omega | simp | exact ht i (by omega))
    (by
      simp only []
      split_ifs <;> omega)
    (fun κ pre post' => A κ pre (post'.drop 1) *
      (if outer C (post'.getD 0 (c0 L)) = outer C (Wc κ) then 1 else 0)) Uc Wc
    (fun κ i => if i < k then φ κ i else outer C (Wc κ))
    (fun pre T' yb post' y h1 hT h2 => by
      set T := T'.take k
      set r_in := T'.getD k (c0 L)
      set r_out := post'.getD 0 (c0 L)
      set post := post'.drop 1
      have eT : T' = T ++ [r_in] := by
        have hl : k < T'.length := by omega
        have : r_in = T'[k]'hl := List.getD_eq_getElem _ _ hl
        rw [this]
        conv_lhs => rw [← List.take_append_drop k T']
        rw [List.drop_eq_getElem_cons hl, List.drop_eq_nil_of_le (by omega)]
      have ep : post' = [r_out] ++ post := by
        have hl : 0 < post'.length := by omega
        have : r_out = post'[0]'hl := List.getD_eq_getElem _ _ hl
        rw [this, List.singleton_append, ← List.drop_eq_getElem_cons hl, List.drop_zero]
      have hTl : T.length = k := by simp [T]; omega
      have hpl : post.length = n2 := by simp [post]; omega
      have e1 : pre ++ [y] ++ T' ++ [yb] ++ post' =
          (pre ++ [y] ++ T ++ [r_in]) ++ [yb] ++ [r_out] ++ post := by
        rw [eT, ep]; simp
      rw [e1, hv2 _ _ _ _ (by simp [h1, hTl]; omega) hpl]
      have e2 : (pre ++ [y] ++ T ++ [r_in]) ++ [yb] ++ post = (pre ++ [y] ++ T) ++ [r_in] ++ [yb] ++ post := by
        simp
      rw [e2, hv1 _ _ _ _ (by simp [h1, hTl]; omega) hpl, hval pre T yb post y h1 hTl hpl]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [eT, tagInd_append, hTl]
      rw [tagInd_congr C T (f := fun i => if i < k then φ κ i else outer C (Wc κ)) (g := φ κ)
        (fun i hi => by simp [show i < k by omega])]
      simp only [lt_irrefl, ↓reduceIte, GList.bin, GList.oIndF, List.getD_cons_zero,
        List.getD_cons_succ]
      by_cases hy' : yb = Wc κ
      · subst hy'
        simp only [↓reduceIte, mul_one, eq_comm (a := outer C r_in), eq_comm (a := outer C r_out)]
        split_ifs <;> ring
      · simp [hy'])
  refine ⟨g3, GList.congr_exp hg3 fun i hi => ?_, fun pre T post h1 hT h2 => ?_⟩
  · clear hv1 hv2 hv3
    simp only []
    split_ifs <;> first | omega | rfl
  · rw [hv3 pre T post h1 hT h2]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun κ _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine tagInd_congr C T fun i hi => ?_
    by_cases c : i < k
    · simp [c]
    · simp [c, mul_self_right]

end SymPlGH.Hardness.Ordinary.Coupon
