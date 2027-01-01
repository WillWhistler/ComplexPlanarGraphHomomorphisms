module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompareExprs

/-!
# Reflections and inserted expressions in labelled list kernels

A reflected coupon uses the conjugate coefficients with its inputs and outputs interchanged, as in the comparison
of the support tests (Lemmas 17.26 and 17.27).

* The labelled list kernel of an expression vanishes unless the first and the last labels of its output and input
  label lists agree (`lkval_ends`).
* The atoms and their reflected copies are read by a kernel and its conjugate with exchanged label and strand lists
  (`kerRL`); the reflection of an expression over them (`PExpr.flipR`) has the conjugate labelled list kernel at the
  exchanged lists (`lkval_flipR`).
* An expression beside identities on both sides of a word sums over the label paths and strand lists of its input
  word whose end labels are those of its output (`lkval_comp_mid`); likewise an expression at the front of a word
  (`lkval_comp_front`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix
open scoped Matrix BigOperators

section Lists

variable {α : Type}

/-- Taking a nonempty prefix keeps the head. -/
theorem head?_take_succ (l : List α) (k : ℕ) : (l.take (k + 1)).head? = l.head? := by
  cases l <;> rfl

/-- Lists with the same head have the same first entry. -/
theorem take_one_eq_of_head? {l l' : List α} (h : l.head? = l'.head?) : l.take 1 = l'.take 1 := by
  cases l <;> cases l' <;> simp_all

/-- Lists with the same first entry have the same head. -/
theorem head?_eq_of_take_one {l l' : List α} (h : l.take 1 = l'.take 1) : l.head? = l'.head? := by
  cases l <;> cases l' <;> simp_all

/-- Dropping fewer entries than the length keeps the last entry. -/
theorem getLast?_drop_of_lt (l : List α) {k : ℕ} (h : k < l.length) : (l.drop k).getLast? = l.getLast? := by
  rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
  congr 1
  omega

end Lists

section Ends

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **The labelled list kernel keeps the end labels**: it vanishes unless the first and the last labels of the
output and input label lists agree. -/
theorem lkval_ends (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (ql : List Λ) (ys : List (Fin d)) (pl : List Λ)
      (xs : List (Fin d)), ql.length = v.length + 1 → pl.length = u.length + 1 →
      PExpr.lkval s f e ql ys pl xs ≠ 0 → ql.head? = pl.head? ∧ ql.getLast? = pl.getLast?
  | _, _, .atom _, ql, ys, pl, xs, _, _, h => by
    simp only [PExpr.lkval] at h
    split_ifs at h with hc
    · exact hc
    · exact absurd rfl h
  | _, _, .id _, ql, ys, pl, xs, _, _, h => by
    simp only [PExpr.lkval] at h
    split_ifs at h with hc
    · rw [hc.1]; exact ⟨rfl, rfl⟩
    · exact absurd rfl h
  | _, _, .comp (v := w) e₁ e₂, ql, ys, pl, xs, hql, hpl, h => by
    simp only [PExpr.lkval] at h
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    have h2 := left_ne_zero_of_mul hz
    have h1 := right_ne_zero_of_mul hz
    obtain ⟨a2, b2⟩ := lkval_ends f e₂ ql ys _ _ hql List.length_ofFn h2
    obtain ⟨a1, b1⟩ := lkval_ends f e₁ _ _ pl xs List.length_ofFn hpl h1
    exact ⟨a2.trans a1, b2.trans b1⟩
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') e₁ e₂, ql, ys, pl, xs, hql, hpl, h => by
    simp only [PExpr.lkval] at h
    have h1 := left_ne_zero_of_mul h
    have h2 := right_ne_zero_of_mul h
    rw [List.length_append] at hql hpl
    obtain ⟨a1, -⟩ := lkval_ends f e₁ _ _ _ _ (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) h1
    obtain ⟨-, b2⟩ := lkval_ends f e₂ _ _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega) h2
    rw [head?_take_succ, head?_take_succ] at a1
    rw [getLast?_drop_of_lt _ (by omega), getLast?_drop_of_lt _ (by omega)] at b2
    exact ⟨a1, b2⟩

end Ends

section Flip

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (σ : K →+* K)

/-- **The labelled kernels of the atoms and of their reflected copies**: the reflected copy is read by the conjugate
of the kernel with the label lists and the strand lists exchanged. -/
def kerRL (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    A ⊕ A → List Λ → List Λ → List (Fin d) → List (Fin d) → K
  | .inl a => f a
  | .inr a => fun pl ql ys xs => σ (f a ql pl xs ys)

variable {s}

/-- **The reflection of a tensor product** is the composite of the reflected factors beside identities: it reads
the two factors at the split lists, when the label at the split agrees. -/
theorem lkval_comp_tensor_split (f : A ⊕ A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
    {u v u' v' : List (Fin n)} (F : PExpr (A ⊕ A) (inpR inp out) (outR inp out) v u)
    (G : PExpr (A ⊕ A) (inpR inp out) (outR inp out) v' u') (ql : List Λ) (ys : List (Fin d)) (pl : List Λ)
    (xs : List (Fin d)) (hql : ql.length = u.length + u'.length + 1) (hpl : pl.length = v.length + v'.length + 1)
    (hys : ys.length = strandLen s u + strandLen s u') (hxs : xs.length = strandLen s v + strandLen s v') :
    PExpr.lkval s f (.comp (.tensor (.id v) G) (.tensor F (.id u'))) ql ys pl xs =
      if (ql.drop u.length).head? = (pl.drop v.length).head? then
        PExpr.lkval s f F (ql.take (u.length + 1)) (ys.take (strandLen s u)) (pl.take (v.length + 1))
            (xs.take (strandLen s v)) *
          PExpr.lkval s f G (ql.drop u.length) (ys.drop (strandLen s u)) (pl.drop v.length)
            (xs.drop (strandLen s v))
      else 0 := by
  simp only [PExpr.lkval]
  set Rv : List Λ := pl.take v.length ++ ql.drop u.length with hRv
  set Zv : List (Fin d) := xs.take (strandLen s v) ++ ys.drop (strandLen s u) with hZv
  set H : K := if (ql.drop u.length).head? = (pl.drop v.length).head? then
    PExpr.lkval s f F (ql.take (u.length + 1)) (ys.take (strandLen s u)) (pl.take (v.length + 1))
        (xs.take (strandLen s v)) *
      PExpr.lkval s f G (ql.drop u.length) (ys.drop (strandLen s u)) (pl.drop v.length) (xs.drop (strandLen s v))
    else 0 with hH
  have hlZ : (xs.take (strandLen s v)).length = strandLen s v := by rw [List.length_take]; omega
  have hlR : (pl.take v.length).length = v.length := by rw [List.length_take]; omega
  have key : ∀ (r : Fin ((v ++ u').length + 1) → Λ) (z : Fin (strandLen s (v ++ u')) → Fin d),
      PExpr.lkval s f F (ql.take (u.length + 1)) (ys.take (strandLen s u)) ((List.ofFn r).take (v.length + 1))
          ((List.ofFn z).take (strandLen s v)) *
        (if ql.drop u.length = (List.ofFn r).drop v.length ∧
            ys.drop (strandLen s u) = (List.ofFn z).drop (strandLen s v) then (1 : K) else 0) *
        ((if (List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) ∧
            (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v) then (1 : K) else 0) *
          PExpr.lkval s f G ((List.ofFn r).drop v.length) ((List.ofFn z).drop (strandLen s v)) (pl.drop v.length)
            (xs.drop (strandLen s v))) =
      if List.ofFn z = Zv then (if List.ofFn r = Rv then H else 0) else 0 := by
    intro r z
    by_cases hz : List.ofFn z = Zv
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)]
      have hz1 : (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v) := by rw [hz, hZv, List.take_left' hlZ]
      have hz2 : (List.ofFn z).drop (strandLen s v) = ys.drop (strandLen s u) := by
        rw [hz, hZv, List.drop_left' hlZ]
      by_cases hr : List.ofFn r = Rv
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
        have hr2 : (List.ofFn r).drop v.length = ql.drop u.length := by rw [hr, hRv, List.drop_left' hlR]
        have hc2 : ql.drop u.length = (List.ofFn r).drop v.length ∧
            ys.drop (strandLen s u) = (List.ofFn z).drop (strandLen s v) := ⟨hr2.symm, hz2.symm⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc2), hr2, hz2]
        by_cases hh : (ql.drop u.length).head? = (pl.drop v.length).head?
        · have ht : (List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) := by
            rw [hr, hRv, List.take_append, hlR, List.take_take, Nat.min_eq_right (Nat.le_succ _),
              show v.length + 1 - v.length = 1 by omega, List.take_add, take_one_eq_of_head? hh]
          have hc1 : (List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) ∧
              (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v) := ⟨ht, hz1⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hc1), ht, hz1, hH, ite_eq_left_of_eq_true _ _ (eq_true hh)]
          ring
        · have hc1 : ¬ ((List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) ∧
              (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v)) := by
            rintro ⟨h1, -⟩
            apply hh
            have e4 := congrArg (List.drop v.length) h1
            rw [List.drop_take, List.drop_take, show v.length + 1 - v.length = 1 by omega, hr2] at e4
            exact head?_eq_of_take_one e4
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc1), hH, ite_eq_right_of_eq_false _ _ (eq_false hh)]
          ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
        by_cases hc1 : (List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) ∧
            (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v)
        · have hc2 : ¬ (ql.drop u.length = (List.ofFn r).drop v.length ∧
              ys.drop (strandLen s u) = (List.ofFn z).drop (strandLen s v)) := by
            rintro ⟨h2, -⟩
            apply hr
            have h3 : (List.ofFn r).take v.length = pl.take v.length := by
              have e1 := congrArg (List.take v.length) hc1.1
              rwa [List.take_take, List.take_take, Nat.min_eq_left (Nat.le_succ _)] at e1
            rw [← List.take_append_drop v.length (List.ofFn r), h3, ← h2]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]
          ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      by_cases hc1 : (List.ofFn r).take (v.length + 1) = pl.take (v.length + 1) ∧
          (List.ofFn z).take (strandLen s v) = xs.take (strandLen s v)
      · have hc2 : ¬ (ql.drop u.length = (List.ofFn r).drop v.length ∧
            ys.drop (strandLen s u) = (List.ofFn z).drop (strandLen s v)) := by
          rintro ⟨-, h2⟩
          apply hz
          rw [← List.take_append_drop (strandLen s v) (List.ofFn z), hc1.2, ← h2]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc1)]
        ring
  simp only [key]
  have hlz : Zv.length = strandLen s (v ++ u') := by
    rw [hZv, List.length_append, hlZ, List.length_drop, hys, strandLen_append]; omega
  have hlr : Rv.length = (v ++ u').length + 1 := by
    rw [hRv, List.length_append, hlR, List.length_drop, hql, List.length_append]; omega
  rw [Finset.sum_congr rfl fun r _ => sum_ofFn_ite Zv _ (fun _ => if List.ofFn r = Rv then H else 0)]
  simp only [hlz, ↓reduceIte]
  rw [sum_ofFnL_ite Rv _ (fun _ => H), ite_eq_left_of_eq_true _ _ (eq_true hlr)]

/-- **The reflection of an expression has the conjugate labelled list kernel at the exchanged lists**, at lists of
the lengths of its words, when the conjugation is an involution. -/
theorem lkval_flipR (hσ : ∀ z, σ (σ z) = z) (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) :
    ∀ {u v : List (Fin n)} (e : PExpr (A ⊕ A) (inpR inp out) (outR inp out) u v) (ql : List Λ) (ys : List (Fin d))
      (pl : List Λ) (xs : List (Fin d)), ql.length = u.length + 1 → pl.length = v.length + 1 →
      ys.length = strandLen s u → xs.length = strandLen s v →
      PExpr.lkval s (kerRL σ f) (PExpr.flipR e) ql ys pl xs = σ (PExpr.lkval s (kerRL σ f) e pl xs ql ys)
  | _, _, .atom (Sum.inl a), ql, ys, pl, xs, _, _, _, _ => by
    simp only [PExpr.flipR, PExpr.lkval, kerRL]
    by_cases h : ql.head? = pl.head? ∧ ql.getLast? = pl.getLast?
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .atom (Sum.inr a), ql, ys, pl, xs, _, _, _, _ => by
    simp only [PExpr.flipR, PExpr.lkval, kerRL]
    by_cases h : ql.head? = pl.head? ∧ ql.getLast? = pl.getLast?
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩), hσ]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .id _, ql, ys, pl, xs, _, _, _, _ => by
    simp only [PExpr.flipR, PExpr.lkval]
    by_cases h : ql = pl ∧ ys = xs
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ⟨h.1.symm, h.2.symm⟩),
        map_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' => h ⟨h'.1.symm, h'.2.symm⟩), map_zero]
  | _, _, .comp (v := w) e₁ e₂, ql, ys, pl, xs, hql, hpl, hys, hxs => by
    simp only [PExpr.flipR, PExpr.lkval, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
    rw [lkval_flipR hσ f e₁ ql ys _ _ hql List.length_ofFn hys List.length_ofFn,
      lkval_flipR hσ f e₂ _ _ pl xs List.length_ofFn hpl List.length_ofFn hxs, mul_comm]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') e₁ e₂, ql, ys, pl, xs, hql, hpl, hys, hxs => by
    rw [List.length_append] at hql hpl
    rw [strandLen_append] at hys hxs
    show PExpr.lkval s (kerRL σ f) (.comp (.tensor (.id v) (PExpr.flipR e₂)) (.tensor (PExpr.flipR e₁) (.id u'))) ql
      ys pl xs = _
    rw [lkval_comp_tensor_split (kerRL σ f) (PExpr.flipR e₁) (PExpr.flipR e₂) ql ys pl xs hql hpl hys hxs]
    simp only [PExpr.lkval, map_mul]
    by_cases hh : (ql.drop u.length).head? = (pl.drop v.length).head?
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh),
        lkval_flipR hσ f e₁ _ _ _ _ (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
          (by rw [List.length_take]; omega) (by rw [List.length_take]; omega),
        lkval_flipR hσ f e₂ _ _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
          (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh)]
      have h0 : PExpr.lkval s (kerRL σ f) e₂ (pl.drop v.length) (xs.drop (strandLen s v)) (ql.drop u.length)
          (ys.drop (strandLen s u)) = 0 := by
        by_contra hne
        exact hh (lkval_ends s (kerRL σ f) e₂ _ _ _ _ (by rw [List.length_drop]; omega)
          (by rw [List.length_drop]; omega) hne).1.symm
      rw [h0, map_zero, mul_zero]

end Flip

section MidSums

variable {K : Type} [CommRing K] {α : Type} [Fintype α] [DecidableEq α]

/-- A sum over the functions on `Fin (a + (b + c))` whose first and last blocks are given lists is a sum over the
middle block. -/
theorem sum_ofFnL_mid_ite (a b c : ℕ) (L₁ L₃ : List α) (h₁ : L₁.length = a) (h₃ : L₃.length = c)
    (H : List α → K) :
    ∑ z : Fin (a + (b + c)) → α, (if (List.ofFn z).take a = L₁ ∧ ((List.ofFn z).drop a).drop b = L₃ then
      H (((List.ofFn z).drop a).take b) else 0) = ∑ y : Fin b → α, H (List.ofFn y) := by
  rw [sum_ofFnL_append a (b + c) (fun l => if l.take a = L₁ ∧ (l.drop a).drop b = L₃ then H ((l.drop a).take b)
    else 0)]
  rw [Finset.sum_congr rfl fun x _ => sum_ofFnL_append b c (fun l =>
    if (List.ofFn x ++ l).take a = L₁ ∧ ((List.ofFn x ++ l).drop a).drop b = L₃ then
      H (((List.ofFn x ++ l).drop a).take b) else 0)]
  have e : ∀ (x : Fin a → α) (y : Fin b → α) (w : Fin c → α),
      (if (List.ofFn x ++ (List.ofFn y ++ List.ofFn w)).take a = L₁ ∧
          ((List.ofFn x ++ (List.ofFn y ++ List.ofFn w)).drop a).drop b = L₃ then
        H (((List.ofFn x ++ (List.ofFn y ++ List.ofFn w)).drop a).take b) else 0) =
      if List.ofFn x = L₁ then (if List.ofFn w = L₃ then H (List.ofFn y) else 0) else 0 := fun x y w => by
    rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      List.take_left' List.length_ofFn]
    by_cases hx : List.ofFn x = L₁ <;> by_cases hw : List.ofFn w = L₃ <;> simp [hx, hw]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [sum_ofFnL_ite L₁ a (fun _ => ∑ w : Fin c → α, if List.ofFn w = L₃ then H (List.ofFn y) else 0),
    ite_eq_left_of_eq_true _ _ (eq_true h₁), sum_ofFnL_ite L₃ c (fun _ => H (List.ofFn y)),
    ite_eq_left_of_eq_true _ _ (eq_true h₃)]

/-- A sum over the functions on `Fin (b + c)` whose last block is a given list is a sum over the first block. -/
theorem sum_ofFnL_drop_ite (b c : ℕ) (L₃ : List α) (h₃ : L₃.length = c) (H : List α → K) :
    ∑ z : Fin (b + c) → α, (if (List.ofFn z).drop b = L₃ then H ((List.ofFn z).take b) else 0) =
      ∑ y : Fin b → α, H (List.ofFn y) := by
  rw [sum_ofFnL_append b c (fun l => if l.drop b = L₃ then H (l.take b) else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∀ w : Fin c → α, (if (List.ofFn y ++ List.ofFn w).drop b = L₃ then
      H ((List.ofFn y ++ List.ofFn w).take b) else 0) = if List.ofFn w = L₃ then H (List.ofFn y) else 0 := fun w => by
    rw [List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
  rw [Finset.sum_congr rfl fun w _ => e w, sum_ofFnL_ite L₃ c (fun _ => H (List.ofFn y)),
    ite_eq_left_of_eq_true _ _ (eq_true h₃)]

end MidSums

section Mid

variable {α : Type}

/-- Splitting a list around a middle entry. -/
theorem split_mid_eq {R LL RL : List α} {w b : ℕ} (h1 : R.take w = LL)
    (h3 : (R.drop w).drop (b + 1) = RL) : R = LL ++ ((R.drop w).take (b + 1) ++ RL) := by
  rw [← h1, ← h3, List.take_append_drop, List.take_append_drop]

/-- A list splits around a middle entry iff its parts are the given lists. -/
theorem split_mid_iff {R LL RL : List α} {w b c : ℕ} (hR : R.length = w + ((b + 1) + c)) (hLL : LL.length = w)
    {lh ll : α} :
    (LL ++ [lh] = R.take (w + 1) ∧ ll :: RL = (R.drop w).drop b) ↔
      (R.take w = LL ∧ (R.drop w).drop (b + 1) = RL ∧ ((R.drop w).take (b + 1)).head? = some lh ∧
        ((R.drop w).take (b + 1)).getLast? = some ll) := by
  have hG : ((R.drop w).take (b + 1)).length = b + 1 := by rw [List.length_take, List.length_drop]; omega
  have e1 : R.take (w + 1) = R.take w ++ ((R.drop w).take (b + 1)).take 1 := by
    rw [List.take_add, List.take_take, Nat.min_eq_left (by omega)]
  have e3 : (R.drop w).drop b = ((R.drop w).take (b + 1)).drop b ++ (R.drop w).drop (b + 1) := by
    conv_lhs => rw [← List.take_append_drop (b + 1) (R.drop w)]
    rw [List.drop_append_of_le_length (by omega)]
  have hdl : ∀ m : α, (((R.drop w).take (b + 1)).drop b = [m] ↔ ((R.drop w).take (b + 1)).getLast? = some m) := by
    intro m
    constructor
    · intro h
      rw [← getLast?_drop_of_lt _ (show b < ((R.drop w).take (b + 1)).length by omega), h]
      rfl
    · intro h
      obtain ⟨Q', hQ'⟩ := List.getLast?_eq_some_iff.mp h
      have hQl : Q'.length = b := by
        have := congrArg List.length hQ'
        rw [hG, List.length_append, List.length_singleton] at this
        omega
      rw [hQ', List.drop_left' hQl]
  rw [e1, e3]
  constructor
  · rintro ⟨h1, h3⟩
    have ht : R.take w = LL := (List.append_inj h1.symm (by rw [List.length_take, hLL]; omega)).1
    have hh : [lh] = ((R.drop w).take (b + 1)).take 1 :=
      (List.append_inj h1 (by rw [List.length_take, hLL]; omega)).2
    have hd : ((R.drop w).take (b + 1)).drop b = [ll] ∧ (R.drop w).drop (b + 1) = RL := by
      have hl1 : (((R.drop w).take (b + 1)).drop b).length = 1 := by rw [List.length_drop, hG]; omega
      obtain ⟨d1, d2⟩ := List.append_inj (show [ll] ++ RL = _ from h3) (by rw [hl1]; rfl)
      exact ⟨d1.symm, d2.symm⟩
    exact ⟨ht, hd.2, (singleton_eq_take_one_iff _ _).mp hh, (hdl ll).mp hd.1⟩
  · rintro ⟨h1, h3, hh, hl⟩
    refine ⟨by rw [h1, ← (singleton_eq_take_one_iff _ _).mpr hh], ?_⟩
    rw [(hdl ll).mpr hl, h3]
    rfl

/-- A list splits off its front entry iff its parts are the given lists. -/
theorem split_front_iff {R RL : List α} {b c : ℕ} (hR : R.length = (b + 1) + c) {ll : α} :
    ll :: RL = R.drop b ↔ (R.drop (b + 1) = RL ∧ (R.take (b + 1)).getLast? = some ll) := by
  have hG : (R.take (b + 1)).length = b + 1 := by rw [List.length_take]; omega
  have e3 : R.drop b = (R.take (b + 1)).drop b ++ R.drop (b + 1) := by
    conv_lhs => rw [← List.take_append_drop (b + 1) R]
    rw [List.drop_append_of_le_length (by omega)]
  have hdl : ∀ m : α, ((R.take (b + 1)).drop b = [m] ↔ (R.take (b + 1)).getLast? = some m) := by
    intro m
    constructor
    · intro h
      rw [← getLast?_drop_of_lt _ (show b < (R.take (b + 1)).length by omega), h]
      rfl
    · intro h
      obtain ⟨Q', hQ'⟩ := List.getLast?_eq_some_iff.mp h
      have hQl : Q'.length = b := by
        have := congrArg List.length hQ'
        rw [hG, List.length_append, List.length_singleton] at this
        omega
      rw [hQ', List.drop_left' hQl]
  rw [e3]
  constructor
  · intro h
    have hl1 : ((R.take (b + 1)).drop b).length = 1 := by rw [List.length_drop, hG]; omega
    obtain ⟨d1, d2⟩ := List.append_inj (show [ll] ++ RL = _ from h) (by rw [hl1]; rfl)
    exact ⟨d2.symm, (hdl ll).mp d1.symm⟩
  · rintro ⟨h3, hl⟩
    rw [(hdl ll).mpr hl, h3]
    rfl

end Mid

section MidExpr

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- A product of indicators of incompatible conditions vanishes. -/
theorem ind_mul_zero {c1 c3 : Prop} [Decidable c1] [Decidable c3] (h : ¬ (c1 ∧ c3)) (g e : K) :
    (if c1 then (1 : K) else 0) * (g * if c3 then 1 else 0) * e = 0 := by
  by_cases h1 : c1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h3 => h ⟨h1, h3⟩)]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    ring

/-- **An expression inserted in the middle of a word**, beside identities on both sides (labelled list kernels): the
composite sums over the label paths and strand lists of the input word of the expression whose end labels are those
of its output. -/
theorem lkval_comp_mid (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K)
    {u M M' W V V' W' : List (Fin n)} (hu : W ++ (V ++ W') = M) (hv : W ++ (V' ++ W') = M')
    (e : PExpr A inp out u M) (g : PExpr A inp out V V') (LL GQ RL : List Λ) {lh ll : Λ}
    (hLL : LL.length = W.length) (hGQ : GQ.length = V'.length + 1) (hRL : RL.length = W'.length)
    (hh : GQ.head? = some lh) (hl : GQ.getLast? = some ll) (left mid right : List (Fin d))
    (hleft : left.length = strandLen s W) (hmid : mid.length = strandLen s V')
    (hright : right.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e (castP hu hv (.tensor (.id W) (.tensor g (.id W'))))) (LL ++ (GQ ++ RL))
        (left ++ (mid ++ right)) pl xs =
      ∑ p : Fin (V.length + 1) → Λ, ∑ z : Fin (strandLen s V) → Fin d,
        if (List.ofFn p).head? = some lh ∧ (List.ofFn p).getLast? = some ll then
          PExpr.lkval s f g GQ mid (List.ofFn p) (List.ofFn z) *
            PExpr.lkval s f e (LL ++ (List.ofFn p ++ RL)) (left ++ (List.ofFn z ++ right)) pl xs
        else 0 := by
  subst hu hv
  simp only [PExpr.lkval, lkval_castP]
  rw [take_succ_append_of_head? LL (GQ ++ RL) hLL (by rw [List.head?_append, hh]; rfl), List.drop_left' hLL,
    List.take_left' hGQ, drop_of_getLast? GQ RL hGQ hl, List.take_left' hleft, List.drop_left' hleft,
    List.take_left' hmid, List.drop_left' hmid]
  set T : List Λ → List (Fin d) → K := fun GP zl => if GP.head? = some lh ∧ GP.getLast? = some ll then
    PExpr.lkval s f g GQ mid GP zl * PExpr.lkval s f e (LL ++ (GP ++ RL)) (left ++ (zl ++ right)) pl xs
    else 0 with hT
  have key : ∀ (r : Fin ((W ++ (V ++ W')).length + 1) → Λ) (z : Fin (strandLen s (W ++ (V ++ W'))) → Fin d),
      (if LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧ left = (List.ofFn z).take (strandLen s W) then (1 : K)
          else 0) *
        (PExpr.lkval s f g GQ mid (((List.ofFn r).drop W.length).take (V.length + 1))
            (((List.ofFn z).drop (strandLen s W)).take (strandLen s V)) *
          if ll :: RL = ((List.ofFn r).drop W.length).drop V.length ∧
              right = ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V) then 1 else 0) *
        PExpr.lkval s f e (List.ofFn r) (List.ofFn z) pl xs =
      if (List.ofFn r).take W.length = LL ∧ ((List.ofFn r).drop W.length).drop (V.length + 1) = RL then
        (if (List.ofFn z).take (strandLen s W) = left ∧
            ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V) = right then
          T (((List.ofFn r).drop W.length).take (V.length + 1))
            (((List.ofFn z).drop (strandLen s W)).take (strandLen s V)) else 0) else 0 := by
    intro r z
    have hR : (List.ofFn r).length = W.length + ((V.length + 1) + W'.length) := by
      rw [List.length_ofFn, List.length_append, List.length_append]; omega
    have hsplit := split_mid_iff (lh := lh) (ll := ll) (RL := RL) hR hLL
    by_cases hL : (List.ofFn r).take W.length = LL ∧ ((List.ofFn r).drop W.length).drop (V.length + 1) = RL
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
      by_cases hS : (List.ofFn z).take (strandLen s W) = left ∧
          ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V) = right
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)]
        have er := split_mid_eq hL.1 hL.2
        have ez : List.ofFn z = left ++ (((List.ofFn z).drop (strandLen s W)).take (strandLen s V) ++ right) := by
          rw [← hS.1, ← hS.2, List.take_append_drop, List.take_append_drop]
        by_cases hG : (((List.ofFn r).drop W.length).take (V.length + 1)).head? = some lh ∧
            (((List.ofFn r).drop W.length).take (V.length + 1)).getLast? = some ll
        · have hc := hsplit.mpr ⟨hL.1, hL.2, hG.1, hG.2⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.1, hS.1.symm⟩),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hc.2, hS.2.symm⟩)]
          have he := congrArg₂ (fun a b => PExpr.lkval s f e a b pl xs) er ez
          rw [he]
          simp only [hT, hG, and_self, ↓reduceIte]
          ring
        · have hc : ¬ ((LL ++ [lh] = (List.ofFn r).take (W.length + 1) ∧
              left = (List.ofFn z).take (strandLen s W)) ∧ (ll :: RL = ((List.ofFn r).drop W.length).drop V.length ∧
              right = ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V))) := by
            rintro ⟨⟨a1, -⟩, ⟨a3, -⟩⟩
            exact hG ⟨(hsplit.mp ⟨a1, a3⟩).2.2.1, (hsplit.mp ⟨a1, a3⟩).2.2.2⟩
          rw [ind_mul_zero hc]
          simp only [hT]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hG)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)]
        refine ind_mul_zero ?_ _ _
        rintro ⟨⟨-, a2⟩, ⟨-, a4⟩⟩
        exact hS ⟨a2.symm, a4.symm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hL)]
      refine ind_mul_zero ?_ _ _
      rintro ⟨⟨a1, -⟩, ⟨a3, -⟩⟩
      exact hL ⟨(hsplit.mp ⟨a1, a3⟩).1, (hsplit.mp ⟨a1, a3⟩).2.1⟩
  simp only [key]
  have hr : (W ++ (V ++ W')).length + 1 = W.length + ((V.length + 1) + W'.length) := by
    rw [List.length_append, List.length_append]; omega
  have hz : strandLen s (W ++ (V ++ W')) = strandLen s W + (strandLen s V + strandLen s W') := by
    rw [strandLen_append, strandLen_append]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun z _ => (sum_ofFnL_cast hr (fun lr =>
      if lr.take W.length = LL ∧ (lr.drop W.length).drop (V.length + 1) = RL then
        (if (List.ofFn z).take (strandLen s W) = left ∧
            ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V) = right then
          T ((lr.drop W.length).take (V.length + 1)) (((List.ofFn z).drop (strandLen s W)).take (strandLen s V))
          else 0) else 0)).trans
      (sum_ofFnL_mid_ite W.length (V.length + 1) W'.length LL RL hLL hRL (fun GP =>
        if (List.ofFn z).take (strandLen s W) = left ∧
            ((List.ofFn z).drop (strandLen s W)).drop (strandLen s V) = right then
          T GP (((List.ofFn z).drop (strandLen s W)).take (strandLen s V)) else 0))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_ofFnL_cast hz (fun lz => if lz.take (strandLen s W) = left ∧
      (lz.drop (strandLen s W)).drop (strandLen s V) = right then
        T (List.ofFn p) ((lz.drop (strandLen s W)).take (strandLen s V)) else 0),
    sum_ofFnL_mid_ite (strandLen s W) (strandLen s V) (strandLen s W') left right hleft hright
      (fun zl => T (List.ofFn p) zl)]

end MidExpr

section FrontExpr

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {K : Type} [CommRing K] {d : ℕ} [NeZero d]
  (s : Fin n → ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- **An expression applied to the front of a word**, beside an identity (labelled list kernels): the composite sums
over the label paths and strand lists of the input word of the expression whose last label is that of its output. -/
theorem lkval_comp_front (f : A → List Λ → List Λ → List (Fin d) → List (Fin d) → K) {u M M' V V' W' : List (Fin n)}
    (hu : V ++ W' = M) (hv : V' ++ W' = M') (e : PExpr A inp out u M) (g : PExpr A inp out V V')
    (GQ RL : List Λ) {ll : Λ} (hGQ : GQ.length = V'.length + 1) (hRL : RL.length = W'.length)
    (hl : GQ.getLast? = some ll) (mid right : List (Fin d)) (hmid : mid.length = strandLen s V')
    (hright : right.length = strandLen s W') (pl : List Λ) (xs : List (Fin d)) :
    PExpr.lkval s f (.comp e (castP hu hv (.tensor g (.id W')))) (GQ ++ RL) (mid ++ right) pl xs =
      ∑ p : Fin (V.length + 1) → Λ, ∑ z : Fin (strandLen s V) → Fin d,
        if (List.ofFn p).getLast? = some ll then
          PExpr.lkval s f g GQ mid (List.ofFn p) (List.ofFn z) *
            PExpr.lkval s f e (List.ofFn p ++ RL) (List.ofFn z ++ right) pl xs
        else 0 := by
  subst hu hv
  simp only [PExpr.lkval, lkval_castP]
  rw [List.take_left' hGQ, drop_of_getLast? GQ RL hGQ hl, List.take_left' hmid, List.drop_left' hmid]
  set T : List Λ → List (Fin d) → K := fun GP zl => if GP.getLast? = some ll then
    PExpr.lkval s f g GQ mid GP zl * PExpr.lkval s f e (GP ++ RL) (zl ++ right) pl xs else 0 with hT
  have key : ∀ (r : Fin ((V ++ W').length + 1) → Λ) (z : Fin (strandLen s (V ++ W')) → Fin d),
      PExpr.lkval s f g GQ mid ((List.ofFn r).take (V.length + 1)) ((List.ofFn z).take (strandLen s V)) *
          (if ll :: RL = (List.ofFn r).drop V.length ∧ right = (List.ofFn z).drop (strandLen s V) then (1 : K)
            else 0) *
        PExpr.lkval s f e (List.ofFn r) (List.ofFn z) pl xs =
      if (List.ofFn r).drop (V.length + 1) = RL then
        (if (List.ofFn z).drop (strandLen s V) = right then
          T ((List.ofFn r).take (V.length + 1)) ((List.ofFn z).take (strandLen s V)) else 0) else 0 := by
    intro r z
    have hR : (List.ofFn r).length = (V.length + 1) + W'.length := by
      rw [List.length_ofFn, List.length_append]; omega
    have hsplit := split_front_iff (ll := ll) (RL := RL) hR
    by_cases hL : (List.ofFn r).drop (V.length + 1) = RL
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hL)]
      by_cases hS : (List.ofFn z).drop (strandLen s V) = right
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)]
        have er : List.ofFn r = (List.ofFn r).take (V.length + 1) ++ RL := by rw [← hL, List.take_append_drop]
        have ez : List.ofFn z = (List.ofFn z).take (strandLen s V) ++ right := by rw [← hS, List.take_append_drop]
        by_cases hG : ((List.ofFn r).take (V.length + 1)).getLast? = some ll
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hsplit.mpr ⟨hL, hG⟩, hS.symm⟩)]
          have he := congrArg₂ (fun a b => PExpr.lkval s f e a b pl xs) er ez
          rw [he]
          simp only [hT, hG, ↓reduceIte]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hG (hsplit.mp h.1).2)]
          simp only [hT, hG, ↓reduceIte]
          ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hS),
          ite_eq_right_of_eq_false _ _ (eq_false fun h => hS h.2.symm)]
        ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hL),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hL (hsplit.mp h.1).1)]
      ring
  simp only [key]
  have hr : (V ++ W').length + 1 = (V.length + 1) + W'.length := by rw [List.length_append]; omega
  have hz : strandLen s (V ++ W') = strandLen s V + strandLen s W' := strandLen_append s V W'
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun z _ => (sum_ofFnL_cast hr (fun lr =>
      if lr.drop (V.length + 1) = RL then
        (if (List.ofFn z).drop (strandLen s V) = right then
          T (lr.take (V.length + 1)) ((List.ofFn z).take (strandLen s V)) else 0) else 0)).trans
      (sum_ofFnL_drop_ite (V.length + 1) W'.length RL hRL (fun GP =>
        if (List.ofFn z).drop (strandLen s V) = right then T GP ((List.ofFn z).take (strandLen s V)) else 0))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_ofFnL_cast hz (fun lz => if lz.drop (strandLen s V) = right then
      T (List.ofFn p) (lz.take (strandLen s V)) else 0),
    sum_ofFnL_drop_ite (strandLen s V) (strandLen s W') right hright (fun zl => T (List.ofFn p) zl)]

end FrontExpr

end SymPlGH.Evaluation.Ordinary.TypedRecord
