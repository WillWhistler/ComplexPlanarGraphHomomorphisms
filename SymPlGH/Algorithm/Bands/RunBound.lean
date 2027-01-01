module

public import SymPlGH.Algorithm.Bands.RunsLaws
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Ring.Semiconj

/-!
# The number of run steps

Section 14, the binary lengths of the interval calculation: the number of changes of winner is
polynomial. With `V` the product of the squared lengths of the bands on the lines and `y` the shorter of the two last
bands, a run of a winner of length `x` ending at length `y'` keeps the other lengths, loses at least `y` (its first
win), and leaves the winner the shorter last band; so `x ≥ y + y'`, `x² ≥ 4 y y'`, and the potential `V · M₀ / y` drops
by a factor `4` (`potQ_run`). An isolation or a tie removes a band. So from a system of `r` bands and size at most `M₀`
the reduction by run steps ends within `log₄ (M₀^(2r+1)) + 2 + r (log₄ (M₀^(2r+1)) + 2)` run steps (`rreduce_complete`),
and its records are those of a run of run steps (`rreduce_sound`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## The potential -/

/-- The product of the squared lengths of the bands on the lines. -/
def sqProd (S : System Bool) : ℕ := (S.src.map fun i => S.lenOf i ^ 2).prod

/-- The length of the shorter of the two last bands (one on the empty system). -/
def lastMin (S : System Bool) : ℕ :=
  match S.src.getLast?, S.img.getLast? with
  | some a, some b => min (S.lenOf a) (S.lenOf b)
  | _, _ => 1

/-- **The potential of a system**, for a bound `M₀` on its size. -/
def potQ (M0 : ℕ) (S : System Bool) : ℕ := sqProd S * M0 / lastMin S

/-- The last-band minimum is the smaller of the lengths of the last source and last image bands. -/
theorem lastMin_eq {S : System Bool} {a b : ℕ} (ha : S.src.getLast? = some a) (hb : S.img.getLast? = some b) :
    lastMin S = min (S.lenOf a) (S.lenOf b) := by
  unfold lastMin
  rw [ha, hb]

/-- The length of a source band is at most the size of the system. -/
theorem lenOf_le_size {S : System Bool} {i : ℕ} (hi : i ∈ S.src) : S.lenOf i ≤ S.size :=
  le_sum_of_mem' (List.mem_map_of_mem hi)

/-- The last-band minimum of a well-formed system is positive. -/
theorem lastMin_pos {S : System Bool} (hS : S.WF) : 0 < lastMin S := by
  unfold lastMin
  split
  · rename_i a b ha hb
    have := hS.pos a (List.mem_of_getLast? ha)
    have := hS.pos b (hS.mem_img.mp (List.mem_of_getLast? hb))
    omega
  · exact Nat.one_pos

/-- The last-band minimum is at most any bound on the size of the system. -/
theorem lastMin_le {S : System Bool} {M0 : ℕ} (hM0 : 1 ≤ M0) (hM : S.size ≤ M0) : lastMin S ≤ M0 := by
  unfold lastMin
  split
  · rename_i a b ha hb
    have := lenOf_le_size (List.mem_of_getLast? ha)
    omega
  · exact hM0

/-- A product of positive natural numbers is positive. -/
theorem prod_pos' : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => Nat.one_pos
  | x :: l, h => by
      rw [List.prod_cons]
      exact Nat.mul_pos (h x List.mem_cons_self) (prod_pos' l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The square product of a well-formed system is positive. -/
theorem sqProd_pos {S : System Bool} (hS : S.WF) : 0 < sqProd S := by
  unfold sqProd
  refine prod_pos' _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact Nat.pow_pos (hS.pos i hi)

/-- The square product is at most `(M0 ^ 2)` to the number of source bands. -/
theorem sqProd_le {S : System Bool} {M0 : ℕ} (hM : S.size ≤ M0) : sqProd S ≤ (M0 ^ 2) ^ S.src.length := by
  unfold sqProd
  have := List.prod_le_pow_length (S.src.map fun i => S.lenOf i ^ 2) (M0 ^ 2) (fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_left (Nat.le_trans (lenOf_le_size hi) hM) 2)
  simpa using this

/-- The potential of a well-formed system is at least one. -/
theorem potQ_pos {S : System Bool} (hS : S.WF) {M0 : ℕ} (hM0 : 1 ≤ M0) (hM : S.size ≤ M0) : 1 ≤ potQ M0 S := by
  unfold potQ
  have h1 := sqProd_pos hS
  have h2 := lastMin_le hM0 hM
  have h3 := lastMin_pos hS
  rw [Nat.le_div_iff_mul_le h3, Nat.one_mul]
  calc lastMin S ≤ M0 := h2
    _ = 1 * M0 := (Nat.one_mul M0).symm
    _ ≤ sqProd S * M0 := Nat.mul_le_mul_right M0 h1

/-- If the size is at most `M0 ≥ 1` and there are at most `r0` source bands, then the potential is
    at most `M0 ^ (2 * r0 + 1)`. -/
theorem potQ_le {S : System Bool} (hS : S.WF) {M0 r0 : ℕ} (hM : S.size ≤ M0) (hr : S.src.length ≤ r0)
    (hM0 : 1 ≤ M0) : potQ M0 S ≤ M0 ^ (2 * r0 + 1) := by
  unfold potQ
  have h1 := sqProd_le hM
  have h3 := lastMin_pos hS
  calc sqProd S * M0 / lastMin S ≤ sqProd S * M0 := Nat.div_le_self _ _
    _ ≤ (M0 ^ 2) ^ S.src.length * M0 := Nat.mul_le_mul_right M0 h1
    _ ≤ (M0 ^ 2) ^ r0 * M0 := Nat.mul_le_mul_right M0 (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hr)
    _ = M0 ^ (2 * r0 + 1) := by rw [← pow_mul, pow_succ]

/-! ## Runs and the potential -/

/-- **The facts of a run of the winner `W`**: the bands on the lines are kept, only `W` shrinks, by at least the
shorter last band, and it ends the shorter of the two last bands. -/
structure RunFacts (S S' : System Bool) (W : ℕ) : Prop where
  perm : S'.src.Perm S.src
  len : ∀ i, i ≠ W → S'.lenOf i = S.lenOf i
  mem : W ∈ S.src
  shrink : S'.lenOf W + lastMin S ≤ S.lenOf W
  pos : 0 < S'.lenOf W
  last : lastMin S' = S'.lenOf W

/-- If the source line is permuted and only band `W` changes length, then the new square product
    times the square of the old length of `W` equals the old square product times the square of the
    new length of `W`. -/
theorem sqProd_update {S S' : System Bool} (hS : S.WF) {W : ℕ} (hperm : S'.src.Perm S.src) (hW : W ∈ S.src)
    (hlen : ∀ i, i ≠ W → S'.lenOf i = S.lenOf i) : sqProd S' * S.lenOf W ^ 2 = sqProd S * S'.lenOf W ^ 2 := by
  obtain ⟨l₁, l₂, e, h1, h2⟩ := exists_split_of_mem hS.nodup hW
  have hp : sqProd S' = (S.src.map fun i => S'.lenOf i ^ 2).prod := by
    unfold sqProd
    exact (hperm.map _).prod_eq
  have q1 : (l₁.map fun i => S'.lenOf i ^ 2).prod = (l₁.map fun i => S.lenOf i ^ 2).prod := by
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hiW : i ≠ W := fun h => h1 (h ▸ hi)
    rw [hlen i hiW]
  have q2 : (l₂.map fun i => S'.lenOf i ^ 2).prod = (l₂.map fun i => S.lenOf i ^ 2).prod := by
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have hiW : i ≠ W := fun h => h2 (h ▸ hi)
    rw [hlen i hiW]
  rw [hp]
  unfold sqProd
  rw [e]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, q1, q2]
  ring

/-- If the source line is permuted and only band `W` changes length, then the new size plus the old
    length of `W` equals the old size plus the new length of `W`. -/
theorem size_update {S S' : System Bool} (hS : S.WF) {W : ℕ} (hperm : S'.src.Perm S.src) (hW : W ∈ S.src)
    (hlen : ∀ i, i ≠ W → S'.lenOf i = S.lenOf i) : S'.size + S.lenOf W = S.size + S'.lenOf W := by
  obtain ⟨l₁, l₂, e, h1, h2⟩ := exists_split_of_mem hS.nodup hW
  have hp : S'.size = (S.src.map S'.lenOf).sum := by
    unfold System.size
    exact (hperm.map _).sum_eq
  have q1 : (l₁.map S'.lenOf).sum = (l₁.map S.lenOf).sum := by
    refine sum_map_congr _ fun i hi => ?_
    have hiW : i ≠ W := fun h => h1 (h ▸ hi)
    rw [hlen i hiW]
  have q2 : (l₂.map S'.lenOf).sum = (l₂.map S.lenOf).sum := by
    refine sum_map_congr _ fun i hi => ?_
    have hiW : i ≠ W := fun h => h2 (h ▸ hi)
    rw [hlen i hiW]
  rw [hp]
  unfold System.size
  rw [e]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, q1, q2]
  omega

/-- `4 * m * y ≤ (m + y) ^ 2`. -/
theorem four_mul_le_sq (m y : ℕ) : 4 * m * y ≤ (m + y) * (m + y) := by
  rcases Nat.le_total m y with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (m + (m + t)) * (m + (m + t)) = 4 * m * (m + t) + t * t := by ring
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (y + t + y) * (y + t + y) = 4 * (y + t) * y + t * t := by ring
    omega

/-- For positive `b, d`, `a * d ≤ c * b` implies `a / b ≤ c / d` for natural division. -/
theorem div_le_div_of_mul_le' {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have h0 := Nat.div_mul_le_self a b
  have h2 : a / b * d * b ≤ c * b := by
    calc a / b * d * b = (a / b * b) * d := by ring
      _ ≤ a * d := Nat.mul_le_mul_right d h0
      _ ≤ c * b := h
  exact Nat.le_of_mul_le_mul_right h2 hb

/-- **A run quarters the potential.** -/
theorem potQ_run {S S' : System Bool} (hS : S.WF) {W : ℕ} (hF : RunFacts S S' W) (M0 : ℕ) :
    potQ M0 S' * 4 ≤ potQ M0 S := by
  have hupd := sqProd_update hS hF.perm hF.mem hF.len
  have hm := lastMin_pos hS
  have hy := hF.pos
  have hx := hF.shrink
  set m := lastMin S
  set y := S'.lenOf W
  set x := S.lenOf W
  have h1 : 4 * m * y ≤ x * x := le_trans (four_mul_le_sq m y) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : 4 * sqProd S' * m * y ≤ sqProd S * y * y := by
    calc 4 * sqProd S' * m * y = sqProd S' * (4 * m * y) := by ring
      _ ≤ sqProd S' * (x * x) := Nat.mul_le_mul_left _ h1
      _ = sqProd S' * x ^ 2 := by ring
      _ = sqProd S * y ^ 2 := hupd
      _ = sqProd S * y * y := by ring
  have h4 : 4 * sqProd S' * m ≤ sqProd S * y := Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using h3) hy
  unfold potQ
  rw [hF.last]
  rw [← Nat.le_div_iff_mul_le (by omega), Nat.div_div_eq_div_mul]
  refine div_le_div_of_mul_le' hy (by omega) ?_
  calc sqProd S' * M0 * (m * 4) = (4 * sqProd S' * m) * M0 := by ring
    _ ≤ (sqProd S * y) * M0 := Nat.mul_le_mul_right M0 h4
    _ = sqProd S * M0 * y := by ring

/-! ## The facts of the four runs -/

/-- If the last element of `P ++ a :: C` is `b ≠ a`, then it is the last element of `C`. -/
theorem getLast_after {P C : List ℕ} {a b : ℕ} (h : (P ++ a :: C).getLast? = some b) (hab : a ≠ b) :
    C.getLast? = some b := by
  obtain rfl | ⟨C', x, rfl⟩ := List.eq_nil_or_concat C
  · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    exact absurd h hab
  · rw [List.concat_eq_append] at h ⊢
    rw [show P ++ a :: (C' ++ [x]) = (P ++ a :: C') ++ [x] by simp, List.getLast?_concat] at h
    rw [List.getLast?_concat, h]

/-- If the last element `x` of `C` has `len x < L`, then `len x` is at most the total length of the
    trail part of the trail split of `C`. -/
theorem trailSplit_last (len : ℕ → ℕ) {L : ℕ} {C : List ℕ} {x : ℕ} (hC : C.getLast? = some x) (hx : len x < L) :
    len x ≤ ((trailSplit len L C).2.map len).sum := by
  obtain ⟨C', rfl⟩ : ∃ C', C = C' ++ [x] := by
    obtain rfl | ⟨C', y, rfl⟩ := List.eq_nil_or_concat C
    · simp at hC
    · rw [List.concat_eq_append, List.getLast?_concat] at hC
      simp only [Option.some.injEq] at hC
      subst hC
      exact ⟨C', by rw [List.concat_eq_append]⟩
  unfold trailSplit
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, trailAux, ite_eq_left hx]
  simp only [List.reverse_cons, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

/-- In a duplicate-free list, an element does not occur after itself. -/
theorem not_mem_afterOf {l : List ℕ} (hnd : l.Nodup) {a : ℕ} (ha : a ∈ l) : a ∉ afterOf l a := by
  have e := eq_take_idxOf ha
  intro h
  rw [e] at hnd
  exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 h

/-- **The facts of a source run of a band keeping its order.** -/
theorem srcRunPos_facts {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf b < S.lenOf a) :
    RunFacts S (srcRunPos S a).1 a := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S hapos
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  have hCl : (afterOf S.img a).getLast? = some b := by
    have h := hb
    rw [himg] at h
    exact getLast_after h hab
  have hbC : b ∈ afterOf S.img a := List.mem_of_getLast? hCl
  have hbsm : S.lenOf b ≤ sufLen S S.img a := le_sum_of_mem' (List.mem_map_of_mem hbC)
  have hsm : 0 < sufLen S S.img a := by have := hS.pos b hbS; omega
  have hk : batchK (sufLen S S.img a) (S.lenOf a) * sufLen S S.img a < S.lenOf a :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLen S S.img a := by unfold posLen; omega
  have hLsm : posLen S S.img a ≤ sufLen S S.img a := batchK_le hsm hapos
  obtain ⟨hsplit, hsum, hmax⟩ := trailSplit_spec S.lenOf hL (afterOf S.img a)
  have hsplit' : afterOf S.img a = (posSplit S S.img a).1 ++ (posSplit S S.img a).2 := hsplit
  have hsum' : ((posSplit S S.img a).2.map S.lenOf).sum < posLen S S.img a := hsum
  have hlm : lastMin S = S.lenOf b := by rw [lastMin_eq ha hb]; omega
  have hshrink : posLen S S.img a - ((posSplit S S.img a).2.map S.lenOf).sum + S.lenOf b ≤ S.lenOf a := by
    by_cases hk0 : 0 < batchK (sufLen S S.img a) (S.lenOf a)
    · have : sufLen S S.img a ≤ batchK (sufLen S S.img a) (S.lenOf a) * sufLen S S.img a :=
        Nat.le_mul_of_pos_left _ hk0
      unfold posLen at hsum' ⊢
      omega
    · have hk00 : batchK (sufLen S S.img a) (S.lenOf a) = 0 := by omega
      have hposL : posLen S S.img a = S.lenOf a := by unfold posLen; rw [hk00]; simp
      have := trailSplit_last S.lenOf hCl (show S.lenOf b < posLen S S.img a by omega)
      have h2 : S.lenOf b ≤ ((posSplit S S.img a).2.map S.lenOf).sum := this
      omega
  refine ⟨List.Perm.refl _, fun i hi => by
    show (turnSys S a _ _ _).lenOf i = _
    rw [lenOf_turnSys hal, ite_eq_right hi], haS, ?_, ?_, ?_⟩
  · show (turnSys S a _ _ _).lenOf a + lastMin S ≤ S.lenOf a
    rw [lenOf_turnSys hal, ite_eq_left rfl, hlm]
    exact hshrink
  · show 0 < (turnSys S a _ _ _).lenOf a
    rw [lenOf_turnSys hal, ite_eq_left rfl]
    omega
  · rcases hmax with hV | ⟨V', x, hV, hx⟩
    · exfalso
      have hpV : (posSplit S S.img a).1 = [] := hV
      have : sufLen S S.img a = ((posSplit S S.img a).2.map S.lenOf).sum := by
        unfold sufLen
        rw [hsplit', hpV, List.nil_append]
      omega
    · have hpV : (posSplit S S.img a).1 = V' ++ [x] := hV
      have hxC : x ∈ afterOf S.img a := by rw [hsplit', hpV]; simp
      have hxa : x ≠ a := fun h => not_mem_afterOf hS.img_nodup (hS.mem_img.mpr haS) (h ▸ hxC)
      have hxl : x < S.bands.length := System.lt_length_of_lenOf_pos S
        (hS.pos x (hS.mem_img.mp (by rw [himg]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hxC))))
      have hlastI : (srcRunPos S a).1.img.getLast? = some x := by
        show (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).2 ++ (posSplit S S.img a).1)).getLast? =
          some x
        rw [hpV, show S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).2 ++ (V' ++ [x])) =
          (S.img.take (S.img.idxOf a) ++ a :: ((posSplit S S.img a).2 ++ V')) ++ [x] by simp, List.getLast?_concat]
      rw [lastMin_eq (show (srcRunPos S a).1.src.getLast? = some a from ha) hlastI]
      show min ((turnSys S a _ _ _).lenOf a) ((turnSys S a _ _ _).lenOf x) = (turnSys S a _ _ _).lenOf a
      rw [lenOf_turnSys hal, lenOf_turnSys hal, ite_eq_left rfl, ite_eq_right hxa]
      have hx' : posLen S S.img a - ((posSplit S S.img a).2.map S.lenOf).sum ≤ S.lenOf x := hx
      omega

/-- **The facts of a source run of a reversing band.** -/
theorem srcRunNeg_facts {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf b < S.lenOf a) :
    RunFacts S (srcRunNeg S a).1 a := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hapos := hS.pos a haS
  have hal : a < S.bands.length := System.lt_length_of_lenOf_pos S hapos
  have himg := eq_take_idxOf (hS.mem_img.mpr haS)
  have hCl : (afterOf S.img a).getLast? = some b := by
    have h := hb
    rw [himg] at h
    exact getLast_after h hab
  obtain ⟨hsplit, hsum, hmax⟩ := trailSplit_spec S.lenOf hapos (afterOf S.img a)
  have hsplit' : afterOf S.img a = (negSplit S S.img a).1 ++ (negSplit S S.img a).2 := hsplit
  have hsum' : ((negSplit S S.img a).2.map S.lenOf).sum < S.lenOf a := hsum
  have hlm : lastMin S = S.lenOf b := by rw [lastMin_eq ha hb]; omega
  have hlast := trailSplit_last S.lenOf hCl hlt
  have hlast' : S.lenOf b ≤ ((negSplit S S.img a).2.map S.lenOf).sum := hlast
  refine ⟨List.Perm.refl _, fun i hi => by
    show (turnSysN S a _ _ _).lenOf i = _
    rw [lenOf_turnSysN hal, ite_eq_right hi], haS, ?_, ?_, ?_⟩
  · show (turnSysN S a _ _ _).lenOf a + lastMin S ≤ S.lenOf a
    rw [lenOf_turnSysN hal, ite_eq_left rfl, hlm]
    omega
  · show 0 < (turnSysN S a _ _ _).lenOf a
    rw [lenOf_turnSysN hal, ite_eq_left rfl]
    omega
  · have hy : (srcRunNeg S a).1.lenOf a = S.lenOf a - ((negSplit S S.img a).2.map S.lenOf).sum := by
      show (turnSysN S a _ _ _).lenOf a = _
      rw [lenOf_turnSysN hal, ite_eq_left rfl]
    rcases hmax with hV | ⟨V', x, hV, hx⟩
    · have hpV : (negSplit S S.img a).1 = [] := hV
      have hlastI : (srcRunNeg S a).1.img.getLast? = some a := by
        show (S.img.take (S.img.idxOf a) ++ (negSplit S S.img a).2.reverse ++ a :: (negSplit S S.img a).1).getLast? =
          some a
        rw [hpV, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [lastMin_eq (show (srcRunNeg S a).1.src.getLast? = some a from ha) hlastI, Nat.min_self]
    · have hpV : (negSplit S S.img a).1 = V' ++ [x] := hV
      have hxC : x ∈ afterOf S.img a := by rw [hsplit', hpV]; simp
      have hxa : x ≠ a := fun h => not_mem_afterOf hS.img_nodup (hS.mem_img.mpr haS) (h ▸ hxC)
      have hlastI : (srcRunNeg S a).1.img.getLast? = some x := by
        show (S.img.take (S.img.idxOf a) ++ (negSplit S S.img a).2.reverse ++ a :: (negSplit S S.img a).1).getLast? =
          some x
        rw [hpV, show S.img.take (S.img.idxOf a) ++ (negSplit S S.img a).2.reverse ++ a :: (V' ++ [x]) =
          (S.img.take (S.img.idxOf a) ++ (negSplit S S.img a).2.reverse ++ a :: V') ++ [x] by simp,
          List.getLast?_concat]
      rw [lastMin_eq (show (srcRunNeg S a).1.src.getLast? = some a from ha) hlastI, hy]
      show min _ ((turnSysN S a _ _ _).lenOf x) = _
      rw [lenOf_turnSysN hal, ite_eq_right hxa]
      have hx' : S.lenOf a - ((negSplit S S.img a).2.map S.lenOf).sum ≤ S.lenOf x := hx
      omega

/-- Moving `U` behind `V` after `b` is a permutation. -/
theorem perm_imgPos (P U V : List ℕ) (b : ℕ) : (P ++ b :: (U ++ V)).Perm (P ++ b :: (V ++ U)) :=
  List.Perm.append_left P (List.Perm.cons b List.perm_append_comm)

/-- Moving the reversed `U` from before `b` to behind `V` is a permutation. -/
theorem perm_imgNeg (P U V : List ℕ) (b : ℕ) : (P ++ U.reverse ++ b :: V).Perm (P ++ b :: (V ++ U)) := by
  rw [List.append_assoc]
  refine List.Perm.append_left P ?_
  refine List.perm_middle.trans (List.Perm.cons b ?_)
  exact List.perm_append_comm.trans (List.Perm.append_left V (List.reverse_perm U))

/-- **The facts of an image run of a band keeping its order.** -/
theorem imgRunPos_facts {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf a < S.lenOf b) :
    RunFacts S (imgRunPos S b).1 b := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S hbpos
  have hsrc := eq_take_idxOf hbS
  have hDl : (afterOf S.src b).getLast? = some a := by
    have h := ha
    rw [hsrc] at h
    exact getLast_after h (Ne.symm hab)
  have haD : a ∈ afterOf S.src b := List.mem_of_getLast? hDl
  have hasm : S.lenOf a ≤ sufLen S S.src b := le_sum_of_mem' (List.mem_map_of_mem haD)
  have hsm : 0 < sufLen S S.src b := by have := hS.pos a haS; omega
  have hk : batchK (sufLen S S.src b) (S.lenOf b) * sufLen S S.src b < S.lenOf b :=
    (batchK_spec hsm).resolve_right (by omega)
  have hL : 0 < posLen S S.src b := by unfold posLen; omega
  have hLsm : posLen S S.src b ≤ sufLen S S.src b := batchK_le hsm hbpos
  obtain ⟨hsplit, hsum, hmax⟩ := trailSplit_spec S.lenOf hL (afterOf S.src b)
  have hsplit' : afterOf S.src b = (posSplit S S.src b).1 ++ (posSplit S S.src b).2 := hsplit
  have hsum' : ((posSplit S S.src b).2.map S.lenOf).sum < posLen S S.src b := hsum
  have hlm : lastMin S = S.lenOf a := by rw [lastMin_eq ha hb]; omega
  have hshrink : posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum + S.lenOf a ≤ S.lenOf b := by
    by_cases hk0 : 0 < batchK (sufLen S S.src b) (S.lenOf b)
    · have : sufLen S S.src b ≤ batchK (sufLen S S.src b) (S.lenOf b) * sufLen S S.src b :=
        Nat.le_mul_of_pos_left _ hk0
      unfold posLen at hsum' ⊢
      omega
    · have hk00 : batchK (sufLen S S.src b) (S.lenOf b) = 0 := by omega
      have hposL : posLen S S.src b = S.lenOf b := by unfold posLen; rw [hk00]; simp
      have := trailSplit_last S.lenOf hDl (show S.lenOf a < posLen S S.src b by omega)
      have h2 : S.lenOf a ≤ ((posSplit S S.src b).2.map S.lenOf).sum := this
      omega
  have hperm : (imgRunPos S b).1.src.Perm S.src := by
    show (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).2 ++ (posSplit S S.src b).1)).Perm S.src
    conv_rhs => rw [hsrc, hsplit']
    exact perm_imgPos _ _ _ b
  refine ⟨hperm, fun i hi => by
    show (turnSysI S b _ _ _).lenOf i = _
    rw [lenOf_turnSysI hbl, ite_eq_right hi], hbS, ?_, ?_, ?_⟩
  · show (turnSysI S b _ _ _).lenOf b + lastMin S ≤ S.lenOf b
    rw [lenOf_turnSysI hbl, ite_eq_left rfl, hlm]
    exact hshrink
  · show 0 < (turnSysI S b _ _ _).lenOf b
    rw [lenOf_turnSysI hbl, ite_eq_left rfl]
    omega
  · rcases hmax with hV | ⟨V', x, hV, hx⟩
    · exfalso
      have hpV : (posSplit S S.src b).1 = [] := hV
      have : sufLen S S.src b = ((posSplit S S.src b).2.map S.lenOf).sum := by
        unfold sufLen
        rw [hsplit', hpV, List.nil_append]
      omega
    · have hpV : (posSplit S S.src b).1 = V' ++ [x] := hV
      have hxD : x ∈ afterOf S.src b := by rw [hsplit', hpV]; simp
      have hxb : x ≠ b := fun h => not_mem_afterOf hS.nodup hbS (h ▸ hxD)
      have hlastS : (imgRunPos S b).1.src.getLast? = some x := by
        show (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).2 ++ (posSplit S S.src b).1)).getLast? =
          some x
        rw [hpV, show S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).2 ++ (V' ++ [x])) =
          (S.src.take (S.src.idxOf b) ++ b :: ((posSplit S S.src b).2 ++ V')) ++ [x] by simp, List.getLast?_concat]
      rw [lastMin_eq hlastS (show (imgRunPos S b).1.img.getLast? = some b from hb)]
      show min ((turnSysI S b _ _ _).lenOf x) ((turnSysI S b _ _ _).lenOf b) = (turnSysI S b _ _ _).lenOf b
      rw [lenOf_turnSysI hbl, lenOf_turnSysI hbl, ite_eq_left rfl, ite_eq_right hxb]
      have hx' : posLen S S.src b - ((posSplit S S.src b).2.map S.lenOf).sum ≤ S.lenOf x := hx
      omega

/-- **The facts of an image run of a reversing band.** -/
theorem imgRunNeg_facts {S : System Bool} (hS : S.WF) {a b : ℕ} (ha : S.src.getLast? = some a)
    (hb : S.img.getLast? = some b) (hab : a ≠ b) (hlt : S.lenOf a < S.lenOf b) :
    RunFacts S (imgRunNeg S b).1 b := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hbpos := hS.pos b hbS
  have hbl : b < S.bands.length := System.lt_length_of_lenOf_pos S hbpos
  have hsrc := eq_take_idxOf hbS
  have hDl : (afterOf S.src b).getLast? = some a := by
    have h := ha
    rw [hsrc] at h
    exact getLast_after h (Ne.symm hab)
  obtain ⟨hsplit, hsum, hmax⟩ := trailSplit_spec S.lenOf hbpos (afterOf S.src b)
  have hsplit' : afterOf S.src b = (negSplit S S.src b).1 ++ (negSplit S S.src b).2 := hsplit
  have hsum' : ((negSplit S S.src b).2.map S.lenOf).sum < S.lenOf b := hsum
  have hlm : lastMin S = S.lenOf a := by rw [lastMin_eq ha hb]; omega
  have hlast := trailSplit_last S.lenOf hDl hlt
  have hlast' : S.lenOf a ≤ ((negSplit S S.src b).2.map S.lenOf).sum := hlast
  have hperm : (imgRunNeg S b).1.src.Perm S.src := by
    show (S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: (negSplit S S.src b).1).Perm S.src
    conv_rhs => rw [hsrc, hsplit']
    exact perm_imgNeg _ _ _ b
  have hy : (imgRunNeg S b).1.lenOf b = S.lenOf b - ((negSplit S S.src b).2.map S.lenOf).sum := by
    show (turnSysNI S b _ _ _).lenOf b = _
    rw [lenOf_turnSysNI hbl, ite_eq_left rfl]
  refine ⟨hperm, fun i hi => by
    show (turnSysNI S b _ _ _).lenOf i = _
    rw [lenOf_turnSysNI hbl, ite_eq_right hi], hbS, ?_, ?_, ?_⟩
  · rw [hy, hlm]
    omega
  · rw [hy]
    omega
  · rcases hmax with hV | ⟨V', x, hV, hx⟩
    · have hpV : (negSplit S S.src b).1 = [] := hV
      have hlastS : (imgRunNeg S b).1.src.getLast? = some b := by
        show (S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: (negSplit S S.src b).1).getLast? =
          some b
        rw [hpV, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [lastMin_eq hlastS (show (imgRunNeg S b).1.img.getLast? = some b from hb), Nat.min_self]
    · have hpV : (negSplit S S.src b).1 = V' ++ [x] := hV
      have hxD : x ∈ afterOf S.src b := by rw [hsplit', hpV]; simp
      have hxb : x ≠ b := fun h => not_mem_afterOf hS.nodup hbS (h ▸ hxD)
      have hlastS : (imgRunNeg S b).1.src.getLast? = some x := by
        show (S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: (negSplit S S.src b).1).getLast? =
          some x
        rw [hpV, show S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: (V' ++ [x]) =
          (S.src.take (S.src.idxOf b) ++ (negSplit S S.src b).2.reverse ++ b :: V') ++ [x] by simp,
          List.getLast?_concat]
      rw [lastMin_eq hlastS (show (imgRunNeg S b).1.img.getLast? = some b from hb), hy]
      show min ((turnSysNI S b _ _ _).lenOf x) _ = _
      rw [lenOf_turnSysNI hbl, ite_eq_right hxb]
      have hx' : S.lenOf b - ((negSplit S S.src b).2.map S.lenOf).sum ≤ S.lenOf x := hx
      omega

/-! ## The reduction by run steps -/

/-- Each step of the Boolean band algorithm strictly decreases the size. -/
theorem mstep_size_lt {S S' : System Bool} {r : MRecord} (hS : S.WF) (h : mstep S = some (S', r)) :
    S'.size < S.size := by
  have e := step_markView hS.initSys (fnAll_init S)
  rw [markView_init] at e
  rw [e] at h
  cases hst : step (initSys S) (initFp S) with
  | none => rw [hst] at h; exact absurd h (by simp)
  | some x =>
      obtain ⟨S'', fp'', r''⟩ := x
      rw [hst] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hne : (initSys S).src ≠ [] := fun he => by rw [System.step_nil he] at hst; exact absurd hst (by simp)
      obtain ⟨S3, fp3, r3, h3, hcase⟩ := System.step_cases hS.initSys (System.fnOK_initSys hS) hne
      rw [hst] at h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl, rfl⟩ := h3
      have hsz : (markView S'' fp'').size = S''.size := by
        unfold System.size
        rw [show (markView S'' fp'').lenOf = S''.lenOf from funext System.lenOf_markView]
        rfl
      rw [hsz, ← System.size_initSys S]
      rcases hcase with ⟨w, ρ, f, -, -, -, hiso⟩ | ⟨l, s, ρ, f, -, hsp⟩
      · have := hiso.size
        have := hiso.pos
        omega
      · have := hsp.size
        have := hsp.pos
        omega

/-- **A run step is an isolation or a tie, removing a band, or a run of one winner.** -/
theorem lasts_of_ne {S : System Bool} (hS : S.WF) (hne : S.src ≠ []) :
    ∃ a b, S.src.getLast? = some a ∧ S.img.getLast? = some b := by
  obtain ⟨a, ha⟩ : ∃ a, S.src.getLast? = some a := by
    cases h' : S.src.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h') hne
    | some a => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, S.img.getLast? = some b := by
    cases h' : S.img.getLast? with
    | none =>
        have := hS.perm.length_eq
        rw [List.getLast?_eq_none_iff.mp h'] at this
        exact absurd (List.eq_nil_of_length_eq_zero this.symm) hne
    | some b => exact ⟨b, rfl⟩
  exact ⟨a, b, ha, hb⟩

/-- The run step does nothing on a system with empty source line. -/
theorem rstep_of_nil {S : System Bool} (he : S.src = []) : rstep S = none := by
  unfold rstep
  rw [show S.src.getLast? = none by rw [he]; rfl]
  simp only
  rw [mstep_nil he]
  rfl

/-- A run step of a well-formed system either removes one source band and strictly decreases the
    size, or satisfies the run facts for some band `W`. -/
theorem rstep_cases' {S S' : System Bool} {R : List MRecord} (hS : S.WF) (h : rstep S = some (S', R)) :
    (S'.src.length + 1 = S.src.length ∧ S'.size < S.size) ∨ ∃ W, RunFacts S S' W := by
  have hne : S.src ≠ [] := fun he => by rw [rstep_of_nil he] at h; exact absurd h (by simp)
  obtain ⟨a, b, ha, hb⟩ := lasts_of_ne hS hne
  unfold rstep at h
  rw [ha, hb] at h
  simp only at h
  · by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      right
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have := srcRunNeg_facts hS ha hb h1.1 h1.2
        rw [h] at this
        exact ⟨a, this⟩
      · rw [ite_eq_right hra] at h
        have := srcRunPos_facts hS ha hb h1.1 h1.2
        rw [h] at this
        exact ⟨a, this⟩
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        right
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have := imgRunNeg_facts hS ha hb h2.1 h2.2
          rw [h] at this
          exact ⟨b, this⟩
        · rw [ite_eq_right hrb] at h
          have := imgRunPos_facts hS ha hb h2.1 h2.2
          rw [h] at this
          exact ⟨b, this⟩
      · rw [ite_eq_right h2] at h
        left
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        refine ⟨?_, mstep_size_lt hS hx⟩
        have hlen : S.src.dropLast.length + 1 = S.src.length := by
          rw [List.length_dropLast]
          have := List.length_pos_of_ne_nil hne
          omega
        unfold mstep at hx
        rw [ha, hb] at hx
        simp only at hx
        by_cases hab : a = b
        · rw [ite_eq_left hab, Option.some.injEq] at hx
          rw [← hx]
          exact hlen
        · rw [ite_eq_right hab, ite_eq_right (fun h => h1 ⟨hab, h⟩), ite_eq_right (fun h => h2 ⟨hab, h⟩),
            Option.some.injEq] at hx
          rw [← hx]
          exact hlen

/-- A run step strictly decreases the size of the system. -/
theorem RunFacts.size_lt {S S' : System Bool} (hS : S.WF) {W : ℕ} (hF : RunFacts S S' W) : S'.size < S.size := by
  have h1 := size_update hS hF.perm hF.mem hF.len
  have h2 := hF.shrink
  have h3 := lastMin_pos hS
  omega

/-- A run step that does nothing occurs only on a system with empty source line. -/
theorem rstep_none {S : System Bool} (hS : S.WF) (h : rstep S = none) : S.src = [] := by
  by_contra hne
  obtain ⟨a, b, ha, hb⟩ := lasts_of_ne hS hne
  unfold rstep at h
  rw [ha, hb] at h
  simp only at h
  by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
  · rw [ite_eq_left h1] at h
    exact absurd h (by simp)
  · rw [ite_eq_right h1] at h
    by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
    · rw [ite_eq_left h2] at h
      exact absurd h (by simp)
    · rw [ite_eq_right h2] at h
      have hm : mstep S = none := by
        cases hm : mstep S with
        | none => rfl
        | some x => rw [hm] at h; exact absurd h (by simp)
      unfold mstep at hm
      rw [ha, hb] at hm
      simp only at hm
      split_ifs at hm

/-- **The reduction by run steps**, with fuel: the records, newest first. -/
def rreduce : ℕ → System Bool → Option (List MRecord)
  | 0, _ => none
  | fuel + 1, S =>
      match rstep S with
      | none => some []
      | some (S', R) => (rreduce fuel S').map fun rs => rs ++ R

/-- A run step of the marked reduction sends a well-formed system to a well-formed system. -/
theorem rstep_wf {S S' : System Bool} {R : List MRecord} (hS : S.WF) (h : rstep S = some (S', R)) : S'.WF := by
  obtain ⟨R', hsteps, -⟩ := rstep_rel hS h
  exact hsteps.wf hS

/-- **The records of the reduction by run steps are those of a run of run steps.** -/
theorem rreduce_sound : ∀ (fuel : ℕ) (S : System Bool) (rs : List MRecord), S.WF → rreduce fuel S = some rs →
    RRuns S rs
  | 0, _, _, _, h => absurd h (by simp [rreduce])
  | fuel + 1, S, rs, hS, h => by
      unfold rreduce at h
      cases hst : rstep S with
      | none =>
          rw [hst] at h
          simp only [Option.some.injEq] at h
          subst h
          exact RRuns.done S (rstep_none hS hst)
      | some x =>
          obtain ⟨S', R⟩ := x
          rw [hst] at h
          obtain ⟨rs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          exact RRuns.step S S' R rs' hst (rreduce_sound fuel S' rs' (rstep_wf hS hst) h')

/-- **The reduction by run steps ends within the bound of the potential**, for systems of size at most `M₀` with at
most `r₀` bands. -/
theorem rreduce_complete (M0 r0 : ℕ) (hM0 : 1 ≤ M0) : ∀ (n : ℕ) (S : System Bool), S.size < n → S.WF →
    S.size ≤ M0 → S.src.length ≤ r0 → ∀ fuel,
      Nat.log 4 (potQ M0 S) + 2 + S.src.length * (Nat.log 4 (M0 ^ (2 * r0 + 1)) + 2) ≤ fuel →
        ∃ rs, rreduce fuel S = some rs
  | 0, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, S, hn, hS, hM, hr, fuel, hfuel => by
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold rreduce
      cases hst : rstep S with
      | none => exact ⟨[], rfl⟩
      | some x =>
          obtain ⟨S', R⟩ := x
          simp only
          have hS' := rstep_wf hS hst
          rcases rstep_cases' hS hst with ⟨hlen, hsz⟩ | ⟨W, hF⟩
          · have hq := potQ_le hS' (Nat.le_trans hsz.le hM) (show S'.src.length ≤ r0 by omega) hM0
            have hlog : Nat.log 4 (potQ M0 S') ≤ Nat.log 4 (M0 ^ (2 * r0 + 1)) := Nat.log_mono_right hq
            have hmul : S.src.length * (Nat.log 4 (M0 ^ (2 * r0 + 1)) + 2) =
                S'.src.length * (Nat.log 4 (M0 ^ (2 * r0 + 1)) + 2) + (Nat.log 4 (M0 ^ (2 * r0 + 1)) + 2) := by
              rw [← hlen]
              ring
            obtain ⟨rs, hrs⟩ := rreduce_complete M0 r0 hM0 n S' (by omega) hS' (by omega) (by omega) f (by omega)
            exact ⟨rs ++ R, by rw [hrs]; rfl⟩
          · have hsz := hF.size_lt hS
            have hq := potQ_run hS hF M0
            have hq1 := potQ_pos hS' hM0 (Nat.le_trans hsz.le hM)
            have hlog : Nat.log 4 (potQ M0 S') + 1 ≤ Nat.log 4 (potQ M0 S) := by
              rw [← Nat.log_mul_base (by norm_num) (by omega)]
              exact Nat.log_mono_right hq
            have hlen : S'.src.length = S.src.length := hF.perm.length_eq
            obtain ⟨rs, hrs⟩ := rreduce_complete M0 r0 hM0 n S' (by omega) hS' (by omega) (by omega) f (by
              rw [hlen]
              omega)
            exact ⟨rs ++ R, by rw [hrs]; rfl⟩

/-- **The fuel of the reduction by run steps**: for a system of size below `M` with `r` bands. -/
def rFuel (M r : ℕ) : ℕ := (r + 1) * (Nat.log 4 (M ^ (2 * r + 1)) + 2)

/-- **The reduction by run steps computes the identifier word and the number of unmarked orbits** within its fuel. -/
theorem rreduce_spec {S : System Bool} (hS : S.WF) :
    ∃ rs, rreduce (rFuel (S.size + 1) S.src.length) S = some rs ∧ RRuns S rs ∧
      rs.foldl mexpand ([], 0) = (WProg.ids (idWord S).1 (idWord S).2, unmarkedCount S) := by
  have hq := potQ_le hS (show S.size ≤ S.size + 1 by omega) (le_refl S.src.length) (by omega)
  have hlog := Nat.log_mono_right (b := 4) hq
  obtain ⟨rs, hrs⟩ := rreduce_complete (S.size + 1) S.src.length (by omega) (S.size + 1) S (by omega) hS
    (by omega) le_rfl (rFuel (S.size + 1) S.src.length) (by
      unfold rFuel
      have hm : (S.src.length + 1) * (Nat.log 4 ((S.size + 1) ^ (2 * S.src.length + 1)) + 2) =
          S.src.length * (Nat.log 4 ((S.size + 1) ^ (2 * S.src.length + 1)) + 2) +
            (Nat.log 4 ((S.size + 1) ^ (2 * S.src.length + 1)) + 2) := by ring
      omega)
  have hrun := rreduce_sound _ S rs hS hrs
  exact ⟨rs, hrs, hrun, rruns_expand hrun hS⟩

end SymPlGH.Algorithm.Bands
