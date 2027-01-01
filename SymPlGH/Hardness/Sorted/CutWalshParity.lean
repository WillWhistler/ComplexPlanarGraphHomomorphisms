module

public import SymPlGH.Hardness.Sorted.CutWalshClass
public import SymPlGH.Hardness.Sorted.CyclesExtractIsing

/-!
# Weighted parity tensors in the Walsh term class

In Walsh coordinates a variable of the network is the parity tensor
`[a₁ + ⋯ + a_n = 0]`, and a link with Walsh eigenvalues `(1, t_g)` on the bits of the
group `g` is the diagonal `[a = b] ∏_i t_{g_i}^{a_i}`. The weighted parity tensor
`parityW ts` carries the weight `t_j` on its `j`-th leg (legs beyond the list carry none).

* `WalshMem.parity3`, `WalshMem.diag`: the Walsh transforms of the variable of degree three
  and of a tied edge, rescaled.
* `walshMem_parityW`: every weighted parity tensor with weights in the coefficient field is
  the Walsh transform of a member, on `ts.length` legs and on `ts.length + 1` legs.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core
open PlaneClass
open scoped Classical

variable {e : ℕ} {G : Type} (group : Fin e → G)

/-- The tied weight `∏_i t_{g_i}^{a_i}` of a label. -/
def tw (t : G → ℂ) (a : Cube e) : ℂ := ∏ i, if a i then t (group i) else 1

/-- The product of the weights `ts` on the first legs. -/
def wprod : List (G → ℂ) → List (Cube e) → ℂ
  | t :: ts, a :: as => tw group t a * wprod ts as
  | _, _ => 1

/-- **The weighted parity tensor.** -/
def parityW (ts : List (G → ℂ)) (l : List (Cube e)) : ℂ :=
  if listSum l = cube0 then wprod group ts l else 0

/-- The weighted product of appended rows is the product with one more tied weight. -/
theorem wprod_append_single (ts : List (G → ℂ)) (t : G → ℂ) :
    ∀ (l : List (Cube e)) (x : Cube e), l.length = ts.length →
      wprod group (ts ++ [t]) (l ++ [x]) = wprod group ts l * tw group t x := by
  induction ts with
  | nil =>
      intro l x hl
      rw [List.length_eq_zero_iff.mp hl]
      simp [wprod]
  | cons s ts ih =>
      intro l x hl
      rcases l with _ | ⟨a, l⟩
      · simp at hl
      · simp only [List.cons_append, wprod]
        rw [ih l x (by simpa using hl), mul_assoc]

/-- Extra labels beyond the weights do not change the weighted product. -/
theorem wprod_append_extra (ts : List (G → ℂ)) :
    ∀ (l r : List (Cube e)), l.length = ts.length → wprod group ts (l ++ r) = wprod group ts l := by
  induction ts with
  | nil =>
      intro l r _
      rcases l with _ | ⟨a, l⟩ <;> rcases r with _ | ⟨b, r⟩ <;> simp [wprod]
  | cons s ts ih =>
      intro l r hl
      rcases l with _ | ⟨a, l⟩
      · simp at hl
      · simp only [List.cons_append, wprod]
        rw [ih l r (by simpa using hl)]

/-- Two labels sum to zero exactly when they are equal. -/
theorem cadd_eq_zero_iff (x y : Cube e) : cadd x y = cube0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [cadd_apply, cube0] at this
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl; exact cadd_self x

variable {group} (C : PlaneClass group)

/-- The Walsh transform of the ternary equality is `2 ^ e` on parity-zero triples and zero
    otherwise. -/
theorem walshL_eq3 (a b c : Cube e) :
    walshL [a, b, c] (eq3 : Tensor e) =
      if cadd a (cadd b c) = cube0 then (2 : ℂ) ^ e else 0 := by
  simp only [walshL_cons, walshL_nil]
  have h : ∀ x : Cube e, (∑ y, chr b y * ∑ z, chr c z * (eq3 : Tensor e) [x, y, z]) =
      chr b x * chr c x := by
    intro x
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single x]
      · simp [eq3]
      · intro z _ hz; simp [eq3, Ne.symm hz]
      · simp
    · intro y _ hy
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z _ => ?_)
      simp [eq3, Ne.symm hy]
    · simp
  simp only [h]
  have h2 : ∀ x : Cube e, chr a x * (chr b x * chr c x) = chr (cadd a b) x * chr c x := by
    intro x; rw [← mul_assoc, chr_mul_chr]
  simp only [h2, sum_chr_mul_chr]
  rw [← cadd_assoc]
  simp only [cadd_eq_zero_iff]

/-- Summing against the parity indicator evaluates at the parity point. -/
theorem sum_parity (s : Cube e) (A : ℂ) (F : Cube e → ℂ) :
    (∑ γ, (if cadd s γ = cube0 then A else 0) * F γ) = A * F s := by
  rw [Finset.sum_eq_single s]
  · simp
  · intro γ _ hγ
    have h : cadd s γ ≠ cube0 := fun h => hγ ((cadd_eq_zero_iff s γ).mp h).symm
    simp [h]
  · simp

/-- A list of length `n + 1` is a list of length `n` with one entry appended. -/
theorem exists_append_single {L : List (Cube e)} {n : ℕ} (h : L.length = n + 1) :
    ∃ l x, L = l ++ [x] ∧ l.length = n := by
  rcases List.eq_nil_or_concat L with hL | ⟨l, x, hL⟩
  · subst hL; simp at h
  · refine ⟨l, x, by rw [hL, List.concat_eq_append], ?_⟩
    rw [hL] at h
    simpa using h

/-- The diagonal with tied weights `t` on its labels. -/
def diagW (t : G → ℂ) (l : List (Cube e)) : ℂ :=
  if l.getD 0 cube0 = l.getD 1 cube0 then tw group t (l.getD 0 cube0) else 0

/-- The ternary parity tensor has its Walsh transform in the class. -/
theorem walshMem_parity3 : WalshMem C 3 (parityW group []) := by
  refine ⟨_, C.smul _ (two_pow_inv_mem C e) C.equality, fun l hl => ?_⟩
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
  rw [walshL_mul_left, walshL_eq3]
  simp only [parityW, wprod, listSum_cons, listSum_nil, cadd_cube0]
  split_ifs <;> simp

/-- The Walsh transform of a tied edge is diagonal with entries `4 ^ e` times its tied weight. -/
alias walshL_tiedEdge := SymPlGH.Hardness.Sorted.Cycles.walshL_ofBinary_tiedEdge

/-- The tied weight of a one-sided weight family is its tied weight function. -/
theorem tiedWeight_eq_tw (t : G → ℂ) (a : Cube e) :
    tiedWeight group (fun g x => if x then t g else 1) a = tw group t a := rfl

/-- A diagonal binary with Walsh eigenvalues in the coefficient field has its Walsh transform in
    the class. -/
theorem walshMem_diag (t : G → ℂ) (ht : ∀ g, t g ∈ C.coeff) : WalshMem C 2 (diagW (group := group) t) := by
  have hw : ∀ g (x : Bool), (fun g (x : Bool) => if x then t g else (1 : ℂ)) g x ∈ C.coeff := by
    intro g x; cases x
    · exact C.coeff.one_mem
    · exact ht g
  refine ⟨_, C.smul _ (C.coeff.inv_mem (C.coeff.mul_mem (two_pow_mem C e) (two_pow_mem C e)))
    (C.tied _ hw), fun l hl => ?_⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  rw [walshL_mul_left, walshL_tiedEdge, tiedWeight_eq_tw]
  simp only [diagW, List.getD_cons_zero, List.getD_cons_succ]
  split_ifs
  · field_simp
  · simp

/-- The cube has `2 ^ e` points. -/
theorem card_cube : (Fintype.card (Cube e) : ℂ) = (2 : ℂ) ^ e := by
  simp

/-- The parity on three legs with the weight `t` on the middle leg. -/
def parityMid (t : G → ℂ) (l : List (Cube e)) : ℂ :=
  if cadd (l.getD 0 cube0) (cadd (l.getD 1 cube0) (l.getD 2 cube0)) = cube0 then
    tw group t (l.getD 1 cube0) else 0

/-- A ternary parity tensor with middle weights in the coefficient field has its Walsh transform in
    the class. -/
theorem walshMem_parityMid (t : G → ℂ) (ht : ∀ g, t g ∈ C.coeff) :
    WalshMem C 3 (parityMid (group := group) t) := by
  have cls := walsh_term_class C
  have J := cls.juxt (walshMem_diag C t ht) (walshMem_parity3 C)
  have K := cls.contract (m := 1) (k := 2) J
  have R := cls.rotateN K 1
  refine cls.congr R fun l hl => ?_
  obtain ⟨γ, x, u, rfl⟩ := List.length_eq_three.mp hl
  simp only [List.rotate, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.one_mod,
    List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append,
    List.nil_append, List.singleton_append, List.take_nil, List.drop_nil]
  simp only [diagW, parityW, parityMid, wprod, listSum_cons, listSum_nil, cadd_cube0,
    List.getD_cons_zero, List.getD_cons_succ, List.take, List.drop]
  rw [Finset.sum_eq_single x]
  · by_cases h : cadd x (cadd u γ) = cube0
    · have h' : cadd γ (cadd x u) = cube0 := by
        rw [cadd_comm γ, cadd_assoc]; exact h
      simp [h, h']
    · have h' : ¬ cadd γ (cadd x u) = cube0 := by
        rw [cadd_comm γ, cadd_assoc]; exact h
      simp [h, h']
  · intro z _ hz; simp [Ne.symm hz]
  · simp

/-- **Weighted parity with one free leg.** -/
theorem walshMem_parityW_succ :
    ∀ (ts : List (G → ℂ)), (∀ t ∈ ts, ∀ g, t g ∈ C.coeff) →
      WalshMem C (ts.length + 1) (parityW group ts) := by
  have cls := walsh_term_class C
  intro ts
  induction ts using List.reverseRecOn with
  | nil =>
      intro _
      have K := cls.contract (m := 1) (k := 0) (walshMem_parity3 C)
      have K' := WalshMem.smul C K (two_pow_inv_mem C e)
      refine cls.congr K' fun l hl => ?_
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
      simp only [parityW, wprod, listSum_cons, listSum_nil, cadd_cube0, cadd_self, List.take,
        List.drop, List.nil_append, List.cons_append]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube]
      split_ifs <;> simp
  | append_singleton ts t ih =>
      intro hts
      have hQ := ih fun s hs => hts s (List.mem_append_left _ hs)
      have hY := walshMem_parityMid C t (hts t (by simp))
      have J := cls.juxt hQ hY
      have J' : WalshMem C (ts.length + 2 + 2) (fun l => parityW group ts (l.take (ts.length + 1)) *
          parityMid (group := group) t (l.drop (ts.length + 1))) := by
        rw [show ts.length + 2 + 2 = ts.length + 1 + 3 by omega]; exact J
      have K := cls.contract (m := ts.length) (k := 2) J'
      have hlen : (ts ++ [t]).length + 1 = ts.length + 2 := by simp
      rw [hlen]
      refine cls.congr K fun L hL => ?_
      obtain ⟨l₁, u, rfl, hl₁⟩ := exists_append_single hL
      obtain ⟨l, x, rfl, hl⟩ := exists_append_single hl₁
      have e1 : (l ++ [x] ++ [u]).take ts.length = l := by
        rw [List.append_assoc, List.take_left' hl]
      have e2 : (l ++ [x] ++ [u]).drop ts.length = [x, u] := by
        rw [List.append_assoc, List.drop_left' hl]; rfl
      simp only [e1, e2]
      have e3 : ∀ z, (l ++ z :: z :: [x, u]).take (ts.length + 1) = l ++ [z] := fun z => by
        rw [show l ++ z :: z :: [x, u] = (l ++ [z]) ++ [z, x, u] by simp]
        exact List.take_left' (by simp [hl])
      have e4 : ∀ z, (l ++ z :: z :: [x, u]).drop (ts.length + 1) = [z, x, u] := fun z => by
        rw [show l ++ z :: z :: [x, u] = (l ++ [z]) ++ [z, x, u] by simp]
        exact List.drop_left' (by simp [hl])
      simp only [e3, e4]
      have pw : ∀ z, parityW group ts (l ++ [z]) =
          (if cadd (listSum l) z = cube0 then wprod group ts l else 0) := fun z => by
        simp only [parityW, listSum_append, listSum_cons, listSum_nil, cadd_cube0]
        rw [wprod_append_extra group ts l [z] hl]
      simp only [pw, sum_parity]
      simp only [parityW, parityMid, List.getD_cons_zero, List.getD_cons_succ, listSum_append,
        listSum_cons, listSum_nil, cadd_cube0]
      have hw : wprod group (ts ++ [t]) (l ++ [x] ++ [u]) = wprod group ts l * tw group t x := by
        rw [wprod_append_extra group (ts ++ [t]) (l ++ [x]) [u] (by simp [hl]),
          wprod_append_single group ts t l x hl]
      rw [hw]
      rw [cadd_assoc]
      split_ifs <;> simp

/-- **Weighted parity.** -/
theorem walshMem_parityW (ts : List (G → ℂ)) (hts : ∀ t ∈ ts, ∀ g, t g ∈ C.coeff) :
    WalshMem C ts.length (parityW group ts) := by
  have cls := walsh_term_class C
  rcases List.eq_nil_or_concat ts with rfl | ⟨ts', t, rfl⟩
  · refine cls.congr cls.unit fun l hl => ?_
    rw [List.length_eq_zero_iff.mp hl]
    simp [parityW, wprod]
  · rw [List.concat_eq_append] at hts ⊢
    have hQ := walshMem_parityW_succ C ts' fun s hs => hts s (List.mem_append_left _ hs)
    have hD := walshMem_diag C t (hts t (by simp))
    have J := cls.juxt hQ hD
    have J' : WalshMem C (ts'.length + 2 + 1) (fun l => parityW group ts' (l.take (ts'.length + 1)) *
        diagW (group := group) t (l.drop (ts'.length + 1))) := by
      rw [show ts'.length + 2 + 1 = ts'.length + 1 + 2 by omega]; exact J
    have K := cls.contract (m := ts'.length) (k := 1) J'
    have hlen : (ts' ++ [t]).length = ts'.length + 1 := by simp
    rw [hlen]
    refine cls.congr K fun L hL => ?_
    obtain ⟨l, x, rfl, hl⟩ := exists_append_single hL
    have e1 : (l ++ [x]).take ts'.length = l := List.take_left' hl
    have e2 : (l ++ [x]).drop ts'.length = [x] := List.drop_left' hl
    simp only [e1, e2]
    have e3 : ∀ z, (l ++ z :: z :: [x]).take (ts'.length + 1) = l ++ [z] := fun z => by
      rw [show l ++ z :: z :: [x] = (l ++ [z]) ++ [z, x] by simp]
      exact List.take_left' (by simp [hl])
    have e4 : ∀ z, (l ++ z :: z :: [x]).drop (ts'.length + 1) = [z, x] := fun z => by
      rw [show l ++ z :: z :: [x] = (l ++ [z]) ++ [z, x] by simp]
      exact List.drop_left' (by simp [hl])
    simp only [e3, e4]
    have pw : ∀ z, parityW group ts' (l ++ [z]) =
        (if cadd (listSum l) z = cube0 then wprod group ts' l else 0) := fun z => by
      simp only [parityW, listSum_append, listSum_cons, listSum_nil, cadd_cube0]
      rw [wprod_append_extra group ts' l [z] hl]
    simp only [pw, sum_parity]
    simp only [parityW, diagW, List.getD_cons_zero, List.getD_cons_succ, listSum_append,
      listSum_cons, listSum_nil, cadd_cube0, wprod_append_single group ts' t l x hl]
    by_cases h : listSum l = x
    · subst h; simp
    · have h' : ¬ cadd (listSum l) x = cube0 := fun h'' => h ((cadd_eq_zero_iff _ _).mp h'')
      simp [h, h']

end SymPlGH.Hardness.Sorted.Cycles
