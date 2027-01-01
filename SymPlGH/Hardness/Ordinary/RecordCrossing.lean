module

public import SymPlGH.Hardness.Ordinary.RecordCycle

/-!
# Two `F`-wires across a bundle of `O`-wires (Lemmas 37.1 and 38.2)

Lemmas 37.1, 38.2 and 38.5 (the two tag tuples of each copy
identified by `O`-equalities through the crossings). In a plane calculus on
labels `B × S` with the mixed crossing `κ [a = c] [b.1 = d.1]` (slots `0, 2`
on an `F`-wire, slots `1, 3` on an `O`-wire) and the outer projection, an
`O`-slot passes to the left of an `F`-slot (`swapEndOL_mem`), and two `F`-wires
cross a bundle of `j` `O`-wires (`bundle_mem`): the member on the slots
`W, a₂, a₁, Z, b₁, b₂` (`|W| = |Z| = j`) of value
`c^j [a₁ = b₁] [a₂ = b₂] [W reversed = Z on outer labels]`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH
open scoped BigOperators ComplexConjugate Classical

variable {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
  (Q : PlaneCalculus (B × S))

/-- The word with its last two entries exchanged, the entry moved to the end
read through its outer label with residual label `s`. -/
def swapOL (s : S) (m : ℕ) (l : List (B × S)) : List (B × S) :=
  l.take m ++ match l.drop m with
    | [c, d] => [d, (c.1, s)]
    | _ => []

omit [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] in
/-- Crossing the last two entries replaces the pair `(c, d)` by `(d, (c.1, s))`. -/
theorem swapOL_eq (s : S) {m : ℕ} (r : List (B × S)) (c d : B × S) (hr : r.length = m) :
    swapOL s m (r ++ [c, d]) = r ++ [d, (c.1, s)] := by
  simp [swapOL, List.take_left' hr, List.drop_left' hr]

/-- **An `O`-slot passes to the left of the last slot** through the mixed
crossing: the last slot keeps its label, the moved slot is read through its
outer label. -/
theorem swapEndOL_mem {κ : ℂ} {χ : List (B × S) → ℂ} (hχ : χ ∈ Q.mem 4)
    (cross : ∀ a b c d : B × S, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0) {m : ℕ}
    {f : List (B × S) → ℂ} (hf : f ∈ Q.mem (m + 2)) :
    (fun l => κ * ∑ s : S, f (swapOL s m l)) ∈ Q.mem (m + 2) := by
  have hχ' := Q.rotate hχ
  have j := Q.juxt hf hχ'
  have c1 := Q.contract (m := m + 1) (k := 3) (Q.mem_cast j (by omega : m + 2 + 4 = m + 1 + 2 + 3))
  have c2 := Q.contract (m := m) (k := 2) (Q.mem_cast c1 (by omega : m + 1 + 3 = m + 2 + 2))
  refine Q.congr c2 fun l hl => ?_
  obtain ⟨r, c, d, rfl, hr⟩ := exists_split_two hl
  simp only [List.take_left' hr, List.drop_left' hr]
  have e : ∀ z z1 : B × S,
      (r ++ z :: z :: [c, d]).take (m + 1) ++ z1 :: z1 :: (r ++ z :: z :: [c, d]).drop (m + 1) =
        (r ++ [z]) ++ z1 :: (z1 :: z :: [c, d]) := fun z z1 => by
    rw [(take_drop_split r z (z :: [c, d]) hr).1, (take_drop_split r z (z :: [c, d]) hr).2]
  simp only [e]
  have e2 : ∀ z z1 : B × S, ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).take (m + 2) = (r ++ [z]) ++ [z1] ∧
      ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).drop (m + 2) = z1 :: z :: [c, d] := fun z z1 =>
    take_drop_split (r ++ [z]) z1 _ (by simp [hr])
  simp only [fun z z1 => (e2 z z1).1, fun z z1 => (e2 z z1).2, swapOL_eq _ r c d hr]
  have hrot : ∀ z z1 : B × S, (z1 :: z :: [c, d]).rotate 1 = [z, c, d, z1] := fun _ _ => rfl
  simp only [hrot, cross]
  have inner : ∀ z1 : B × S, ∑ z : B × S, f (r ++ [z] ++ [z1]) * (κ * if z = d ∧ c.1 = z1.1 then 1 else 0) =
      if c.1 = z1.1 then κ * f (r ++ [d, z1]) else 0 := by
    intro z1
    rw [Finset.sum_eq_single d (fun z _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hz : c.1 = z1.1 <;> simp [hz, mul_comm]
  rw [Finset.sum_comm]
  simp only [inner]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c.1 (fun b _ hb => Finset.sum_eq_zero fun s _ => by
      simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [Finset.mul_sum]

/-! ### The bundle -/

/-- The value of the bundle on the slots `W, a₂, a₁, Z, b₁, b₂`. -/
def bundleV (j : ℕ) (l : List (B × S)) : ℂ :=
  if l[j + 1]? = l[2 * j + 2]? ∧ l[j]? = l[2 * j + 3]? ∧
      (l.take j).reverse.map Prod.fst = ((l.drop (j + 2)).take j).map Prod.fst then 1 else 0

omit [Fintype B] [Fintype S] in
/-- The bundle value is the indicator that the two tag tuples agree in reverse order. -/
theorem bundleV_eq (j : ℕ) (W Z : List (B × S)) (a₂ a₁ b₁ b₂ : B × S) (hW : W.length = j)
    (hZ : Z.length = j) :
    bundleV j (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂])) =
      if a₁ = b₁ ∧ a₂ = b₂ ∧ W.reverse.map Prod.fst = Z.map Prod.fst then 1 else 0 := by
  unfold bundleV
  have g1 : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]))[j + 1]? = some a₁ := by
    rw [List.getElem?_append_right (by omega), hW]; simp
  have g2 : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]))[2 * j + 2]? = some b₁ := by
    rw [List.getElem?_append_right (by omega), hW, show 2 * j + 2 - j = (j + 0) + 1 + 1 by omega]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hZ]; simp
  have g3 : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]))[j]? = some a₂ := by
    rw [List.getElem?_append_right (by omega), hW]; simp
  have g4 : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]))[2 * j + 3]? = some b₂ := by
    rw [List.getElem?_append_right (by omega), hW, show 2 * j + 3 - j = (j + 1) + 1 + 1 by omega]
    simp only [List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega), hZ]; simp
  have t1 : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂])).take j = W := List.take_left' hW
  have t2 : ((W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂])).drop (j + 2)).take j = Z := by
    rw [show W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]) = (W ++ [a₂, a₁]) ++ (Z ++ [b₁, b₂]) by simp,
      List.drop_left' (by simp [hW]), List.take_left' hZ]
  rw [g1, g2, g3, g4, t1, t2]
  simp only [Option.some.injEq]

omit [DecidableEq B] [DecidableEq S] in
/-- A list of length `2 j + 4` splits as a bundle with blocks of length `j`. -/
theorem exists_bundle_split {j : ℕ} {l : List (B × S)} (hl : l.length = 2 * j + 4) :
    ∃ W a₂ a₁ Z b₁ b₂, l = W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂]) ∧ W.length = j ∧ Z.length = j := by
  obtain ⟨a₂, a₁, R, hR, hRl⟩ : ∃ a₂ a₁ R, l.drop j = a₂ :: a₁ :: R ∧ R.length = j + 2 := by
    match h : l.drop j with
    | a :: b :: R => exact ⟨a, b, R, rfl, by have := congrArg List.length h; simp at this; omega⟩
    | [] => have := congrArg List.length h; simp at this; omega
    | [_] => have := congrArg List.length h; simp at this; omega
  obtain ⟨Z, b₁, b₂, hZ, hZl⟩ := exists_split_two (m := j) hRl
  refine ⟨l.take j, a₂, a₁, Z, b₁, b₂, ?_, by simp; omega, hZl⟩
  rw [← hZ, ← hR, List.take_append_drop]

omit [DecidableEq S] in
/-- The number of words with given outer labels. -/
theorem lsum_outer : ∀ (t : ℕ) (Z : List (B × S)), Z.length = t →
    lsum t (fun w : List (B × S) => if w.map Prod.fst = Z.map Prod.fst then (1 : ℂ) else 0) =
      (Fintype.card S : ℂ) ^ t
  | 0, Z, hZ => by
    rw [List.length_eq_zero_iff.mp hZ, lsum_zero]
    simp
  | t + 1, Z, hZ => by
    obtain ⟨z, Z', rfl⟩ : ∃ z Z', Z = z :: Z' := by
      cases Z with
      | nil => simp at hZ
      | cons z Z' => exact ⟨z, Z', rfl⟩
    have hZ' : Z'.length = t := by simpa using hZ
    rw [lsum_succ]
    have e : ∀ a : B × S, lsum t (fun w : List (B × S) =>
        if (a :: w).map Prod.fst = (z :: Z').map Prod.fst then (1 : ℂ) else 0) =
        (if a.1 = z.1 then 1 else 0) * (Fintype.card S : ℂ) ^ t := by
      intro a
      by_cases ha : a.1 = z.1
      · simp only [List.map_cons, ha, List.cons.injEq, true_and, ↓reduceIte, one_mul]
        exact lsum_outer t Z' hZ'
      · simp only [List.map_cons, ha, List.cons.injEq, false_and, ↓reduceIte, zero_mul]
        unfold lsum; simp
    simp only [e]
    rw [← Finset.sum_mul, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z.1 (fun b _ hb => Finset.sum_eq_zero fun s _ => by simp [hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [pow_succ]
    ring

variable {κ : ℂ} {χ : List (B × S) → ℂ} (hχ : χ ∈ Q.mem 4)
  (cross : ∀ a b c d : B × S, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
  {κP : ℂ} {proj : List (B × S) → ℂ} (hproj : proj ∈ Q.mem 2)
  (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0)
include hχ cross hproj eproj

/-- **Two `F`-wires across `j` `O`-wires.** -/
theorem bundle_mem : ∀ j : ℕ, (fun l => (κP * κ ^ 2 * (Fintype.card S : ℂ) ^ 2) ^ j * bundleV j l) ∈
    Q.mem (2 * j + 4)
  | 0 => by
    have J := Q.rotate (Q.juxt (idBin_mem Q) (idBin_mem Q))
    refine Q.congr J fun l hl => ?_
    match l, hl with
    | [a, b, c, d], _ =>
      simp only [bundleV, List.rotate, idBin, pow_zero, one_mul]
      simp
      by_cases h1 : b = c <;> by_cases h2 : a = d <;> simp [h1, h2, eq_comm]
  | j + 1 => by
    have T0 := Q.juxt (bundle_mem j) hproj
    have T1 := Q.rotate T0
    have T2 := swapEndOL_mem Q hχ cross (m := 2 * j + 4) (Q.mem_cast T1 (by omega))
    have T3 := Q.rotate T2
    have T4 := swapEndOL_mem Q hχ cross (m := 2 * j + 4) T3
    have T5 := Q.rotateN T4 (2 * j + 5)
    refine Q.congr (Q.mem_cast T5 (by omega)) fun l hl => ?_
    obtain ⟨W', a₂, a₁, Z', b₁, b₂, rfl, hW', hZ'⟩ := exists_bundle_split (j := j + 1) (by rw [hl])
    obtain ⟨o', W, rfl⟩ : ∃ o' W, W' = o' :: W := by
      cases W' with
      | nil => simp at hW'
      | cons a W => exact ⟨a, W, rfl⟩
    obtain ⟨Z, o, rfl⟩ : ∃ Z o, Z' = Z ++ [o] :=
      ⟨Z'.dropLast, Z'.getLast (by intro h; rw [h] at hZ'; simp at hZ'), (List.dropLast_append_getLast _).symm⟩
    have hW : W.length = j := by simpa using hW'
    have hZ : Z.length = j := by simpa using hZ'
    have r1 : (o' :: W ++ a₂ :: a₁ :: (Z ++ [o] ++ [b₁, b₂])).rotate (2 * j + 5) =
        (b₂ :: o' :: W ++ a₂ :: a₁ :: Z) ++ [o, b₁] := by
      rw [show o' :: W ++ a₂ :: a₁ :: (Z ++ [o] ++ [b₁, b₂]) =
        (o' :: W ++ a₂ :: a₁ :: Z ++ [o, b₁]) ++ [b₂] by simp]
      rw [show 2 * j + 5 = (o' :: W ++ a₂ :: a₁ :: Z ++ [o, b₁]).length by simp [hW, hZ]; omega,
        List.rotate_append_length_eq]
      simp
    simp only [r1]
    have hr1 : (b₂ :: o' :: W ++ a₂ :: a₁ :: Z).length = 2 * j + 4 := by simp [hW, hZ]; omega
    simp only [fun s => swapOL_eq s _ o b₁ hr1]
    have r2 : ∀ s : S, ((b₂ :: o' :: W ++ a₂ :: a₁ :: Z) ++ [b₁, (o.1, s)]).rotate 1 =
        (o' :: W ++ a₂ :: a₁ :: Z ++ [b₁]) ++ [(o.1, s), b₂] := fun s => by simp [List.rotate_cons_succ]
    simp only [r2]
    have r3 : ∀ s s' : S, swapOL s' (2 * j + 4) ((o' :: W ++ a₂ :: a₁ :: Z ++ [b₁]) ++ [(o.1, s), b₂]) =
        (o' :: W ++ a₂ :: a₁ :: Z ++ [b₁]) ++ [b₂, (o.1, s')] := fun s s' =>
      swapOL_eq _ _ _ _ (by simp [hW, hZ]; omega)
    simp only [r3]
    have r4 : ∀ s' : S, ((o' :: W ++ a₂ :: a₁ :: Z ++ [b₁]) ++ [b₂, (o.1, s')]).rotate 1 =
        (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂])) ++ [(o.1, s'), o'] := fun s' => by simp [List.rotate_cons_succ]
    simp only [r4]
    have hlen : (W ++ a₂ :: a₁ :: (Z ++ [b₁, b₂])).length = 2 * j + 4 := by simp [hW, hZ]; omega
    simp only [List.take_left' hlen, List.drop_left' hlen, eproj, bundleV_eq j W Z a₂ a₁ b₁ b₂ hW hZ]
    rw [show o' :: W ++ a₂ :: a₁ :: (Z ++ [o] ++ [b₁, b₂]) =
      (o' :: W) ++ a₂ :: a₁ :: ((Z ++ [o]) ++ [b₁, b₂]) by simp,
      bundleV_eq (j + 1) (o' :: W) (Z ++ [o]) a₂ a₁ b₁ b₂ (by simp [hW]) (by simp [hZ])]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, List.reverse_cons, List.map_append,
      List.map_cons, List.map_nil]
    by_cases h1 : a₁ = b₁ ∧ a₂ = b₂ ∧ W.reverse.map Prod.fst = Z.map Prod.fst
    · by_cases h2 : o.1 = o'.1
      · have h3 : a₁ = b₁ ∧ a₂ = b₂ ∧ W.reverse.map Prod.fst ++ [o'.1] = Z.map Prod.fst ++ [o.1] :=
          ⟨h1.1, h1.2.1, by rw [h1.2.2, h2]⟩
        rw [ite_eq_left h3]
        simp only [h1, h2, and_self, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
      · have h3 : ¬ (a₁ = b₁ ∧ a₂ = b₂ ∧ W.reverse.map Prod.fst ++ [o'.1] = Z.map Prod.fst ++ [o.1]) :=
          fun h => h2 (List.singleton_inj.mp (List.append_inj' h.2.2 rfl).2).symm
        rw [ite_eq_right h3]
        simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · have h3 : ¬ (a₁ = b₁ ∧ a₂ = b₂ ∧ W.reverse.map Prod.fst ++ [o'.1] = Z.map Prod.fst ++ [o.1]) :=
        fun h => h1 ⟨h.1, h.2.1, (List.append_inj' h.2.2 rfl).1⟩
      rw [ite_eq_right h3]
      simp only [h1, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero]

/-- **The tags of the last block pass to the left of two `F`-slots**: a member
on the slots `P, y₁, y₂, Z` reading `Z` through outer labels gives a member on
`P, Z, y₁, y₂` of the same value up to a fixed factor. -/
theorem exists_passTags {p t : ℕ} {K : List (B × S) → ℂ} (hK : K ∈ Q.mem (p + 2 + t))
    (hO : ∀ (P : List (B × S)) (y₁ y₂ : B × S) (z z' : List (B × S)), P.length = p → z.length = t →
      z.map Prod.fst = z'.map Prod.fst → K (P ++ y₁ :: y₂ :: z) = K (P ++ y₁ :: y₂ :: z')) :
    ∃ K' ∈ Q.mem (p + t + 2), ∀ (P Z : List (B × S)) (b₁ b₂ : B × S), P.length = p → Z.length = t →
      K' (P ++ Z ++ [b₁, b₂]) =
        ((κP * κ ^ 2 * (Fintype.card S : ℂ) ^ 2) ^ t * (Fintype.card S : ℂ) ^ t) *
          K (P ++ b₁ :: b₂ :: Z) := by
  have J := Q.juxt hK (bundle_mem Q hχ cross hproj eproj t)
  have G := Q.capsMiddle (p := p) (k := t + 2) (t + 2)
    (Q.mem_cast J (by omega : p + 2 + t + (2 * t + 4) = p + (t + 2) + (t + 2) + (t + 2)))
  refine ⟨_, Q.mem_cast G (by omega), fun P Z b₁ b₂ hP hZ => ?_⟩
  have hlP : (P ++ Z ++ [b₁, b₂]).take p = P := by rw [List.append_assoc, List.take_left' hP]
  have hdP : (P ++ Z ++ [b₁, b₂]).drop p = Z ++ [b₁, b₂] := by rw [List.append_assoc, List.drop_left' hP]
  simp only [hlP, hdP]
  change lsum (t + 2) (fun w => K ((P ++ w ++ w.reverse ++ (Z ++ [b₁, b₂])).take (p + 2 + t)) *
      ((κP * κ ^ 2 * (Fintype.card S : ℂ) ^ 2) ^ t *
        bundleV t ((P ++ w ++ w.reverse ++ (Z ++ [b₁, b₂])).drop (p + 2 + t)))) = _
  have key : ∀ (y₁ y₂ : B × S) (z : List (B × S)), z.length = t →
      K ((P ++ (y₁ :: y₂ :: z) ++ (y₁ :: y₂ :: z).reverse ++ (Z ++ [b₁, b₂])).take (p + 2 + t)) *
        ((κP * κ ^ 2 * (Fintype.card S : ℂ) ^ 2) ^ t *
          bundleV t ((P ++ (y₁ :: y₂ :: z) ++ (y₁ :: y₂ :: z).reverse ++ (Z ++ [b₁, b₂])).drop (p + 2 + t))) =
      (if y₁ = b₁ then 1 else 0) * ((if y₂ = b₂ then 1 else 0) *
        ((if z.map Prod.fst = Z.map Prod.fst then (1 : ℂ) else 0) *
          ((κP * κ ^ 2 * (Fintype.card S : ℂ) ^ 2) ^ t * K (P ++ b₁ :: b₂ :: Z)))) := by
    intro y₁ y₂ z hz
    have hl1 : (P ++ (y₁ :: y₂ :: z)).length = p + 2 + t := by simp [hP, hz]; omega
    have e1 : P ++ (y₁ :: y₂ :: z) ++ (y₁ :: y₂ :: z).reverse ++ (Z ++ [b₁, b₂]) =
        (P ++ (y₁ :: y₂ :: z)) ++ (z.reverse ++ y₂ :: y₁ :: (Z ++ [b₁, b₂])) := by simp
    rw [e1, List.take_left' hl1, List.drop_left' hl1,
      bundleV_eq t z.reverse Z y₂ y₁ b₁ b₂ (by simp [hz]) hZ, List.reverse_reverse]
    by_cases h1 : y₁ = b₁ <;> by_cases h2 : y₂ = b₂ <;>
      by_cases h3 : z.map Prod.fst = Z.map Prod.fst <;> simp only [h1, h2, h3, and_self, and_true,
        and_false, ↓reduceIte, mul_one, mul_zero, zero_mul, one_mul]
    rw [hO P b₁ b₂ z Z hP hz h3]
    ring
  rw [lsum_succ]
  simp only [lsum_succ]
  rw [Finset.sum_eq_single b₁ (fun y₁ _ h => Finset.sum_eq_zero fun y₂ _ => by
      unfold lsum
      refine Finset.sum_eq_zero fun z _ => ?_
      exact (key y₁ y₂ _ List.length_ofFn).trans (by simp [h])) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single b₂ (fun y₂ _ h => by
      unfold lsum
      refine Finset.sum_eq_zero fun z _ => ?_
      exact (key b₁ y₂ _ List.length_ofFn).trans (by simp [h])) (fun h => absurd (Finset.mem_univ _) h)]
  rw [lsum_congr (fun w hw => key b₁ b₂ w hw)]
  simp only [↓reduceIte, one_mul]
  unfold lsum
  rw [← Finset.sum_mul]
  have hc := lsum_outer t Z hZ
  unfold lsum at hc
  rw [hc]
  ring

end SymPlGH.Hardness.Ordinary.Residual
