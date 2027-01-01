module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Code
public import SymPlGH.Decision.Diagram.FlatList

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal palette as replicated class tensors

Section 43 (balanced products are incidence tensors and the edge is the grouped
product, so the parity palette of this lift is exactly the synchronized replica) and Lemma 41.2 (the mixed replica:
each generator `G` by the grouped product `⊗_i σ_{λ_i}(G)`).

The colours of a replicated letter are the functions `Fin d → Fin k` (one class per replica position),
numbered by their digits, the position `0` most significant (`replicaNum`); with this numbering the
literal coordinates are those of the palette slots and of the replica positions of the linear tests
(`tupleIdx`, `mixedPairs`).

* `repData P`: the replica of digit-indexed palette data (`PalData`) on classes, a product over the positions of the
  data of each position.
* `valData c y a`: the palette data on classes read from the code at the values `y`, at the exponent `a` of a digit
  (the phases read through the `a`-th power); `ordRep c y` the replica at the digit exponents `ordExp c t` of the
  mixed replica of `ordDeg c` digits.
* `entryN_val`: an entry of the replicated primitive state of a generator (`entryN`) is the primitive
  state (`sigma`) of the generator for the replicated data at the colour list with that number. Hence
  each palette slot of `ordPal` is the flat matrix of the primitive state (`palState_lit`).
-/

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Diagram

/-! ### The numbering of replicated colours -/

/-- There are `k^d` functions `Fin d → Fin k`. -/
theorem card_rep (d k : ℕ) : Fintype.card (Fin d → Fin k) = k ^ d := by simp

/-- **The numbering of replicated colours**: the digits in base `k`, position `0` most significant. -/
def replicaNum (d k : ℕ) : (Fin d → Fin k) ≃ Fin (Fintype.card (Fin d → Fin k)) :=
  ((Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin k))).trans finFunctionFinEquiv).trans
    (finCongr (card_rep d k).symm)

/-- The column numbering of the functions `Fin d → Fin k`. -/
instance instColNumRep (d k : ℕ) : ColNum (Fin d → Fin k) := ⟨replicaNum d k⟩

/-- Decoding a number `n` to a replica tuple gives at position `t` the base-`k` digit `n /
    k^(d-1-t) mod k`. -/
theorem replicaNum_symm_apply (d k : ℕ) (n : Fin (Fintype.card (Fin d → Fin k))) (t : Fin d) :
    ((replicaNum d k).symm n t : ℕ) = n / k ^ (d - 1 - t) % k := by
  simp only [replicaNum, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Equiv.arrowCongr_symm,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq]
  rw [finFunctionFinEquiv_symm_apply_val]
  simp [Fin.revPerm, Fin.val_rev]
  rw [show d - (↑t + 1) = d - 1 - ↑t by omega]

/-- Decoding a column number to a replica tuple gives at position `t` the corresponding base-`k`
    digit. -/
theorem replicaNum_symm_apply' (d k : ℕ) (n : ℕ) (hn : n < Fintype.card (Fin d → Fin k)) (t : Fin d) :
    (((ColNum.num (C := Fin d → Fin k)).symm ⟨n, hn⟩ t : Fin k) : ℕ) = n / k ^ (d - 1 - t) % k :=
  replicaNum_symm_apply d k ⟨n, hn⟩ t

/-- Digit `s` of `x mod k^D` in base `k` is digit `s` of `x` when `s < D`. -/
theorem mod_pow_div_mod (x k s D : ℕ) (h : s < D) : x % k ^ D / k ^ s % k = x / k ^ s % k := by
  have e : k ^ D = k ^ s * k ^ (D - s) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self k (by omega))

/-- **The classes of a numbered colour list at one replica position** are its digits. -/
theorem classAt_eq {d k : ℕ} [NeZero k] (t : Fin d) :
    ∀ (len idx : ℕ), classAt k d len idx t =
      (dec (C := Fin d → Fin k) len idx).map fun col => ((col t : Fin k) : ℕ)
  | 0, _ => by simp [classAt, dec]
  | len + 1, idx => by
    have ht := t.isLt
    simp only [classAt, dec, List.map_cons]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · rw [replicaNum_symm_apply' d k]
      simp only [card_rep, digitN]
      rw [← pow_mul, mod_pow_div_mod _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add]
      rw [show (len + 1) * d - 1 - (0 * d + ↑t) = d * len + (d - 1 - ↑t) by
        rw [Nat.add_mul, Nat.mul_comm len d]; omega]
    · rw [card_rep, ← classAt_eq t len (idx % (k ^ d) ^ len)]
      simp only [classAt, Function.comp_def, digitN]
      refine List.map_congr_left fun j hj => ?_
      have hj' := List.mem_range.mp hj
      have hjd : j * d + ↑t < len * d := by nlinarith
      rw [← pow_mul, Nat.mul_comm d len, mod_pow_div_mod _ _ _ _ (by omega)]
      congr 3
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-! ### The replica of palette data -/

/-- **The replica of digit-indexed palette data** on classes: products over the `d` positions of the data of each
position. -/
def repData {k d : ℕ} (P : Fin d → PalData (Fin k)) : PalData (Fin d → Fin k) where
  H a b := ∏ t, (P t).H (a t) (b t)
  m a := ∏ t, (P t).m (a t)
  w n a := ∏ t, (P t).w n (a t)

/-- A product over `t` of `f t` where `a t = c t` and `b t = c t`, and `0` elsewhere, is `∏ f t`
    when `a = c` and `b = c`, and `0` otherwise. -/
theorem prod_ite_and {d k : ℕ} (a b c : Fin d → Fin k) (f : Fin d → ℂ) :
    (∏ t, if a t = c t ∧ b t = c t then f t else 0) = if a = c ∧ b = c then ∏ t, f t else 0 := by
  by_cases h : a = c ∧ b = c
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [h, ite_false]
    have : ∃ t, ¬ (a t = c t ∧ b t = c t) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun t => (hc t).1, funext fun t => (hc t).2⟩
    obtain ⟨t, ht⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp only [ht, ite_false])

/-- The product over `t` of the delta of `a t` and `c t` is the delta of `a` and `c`. -/
theorem prod_ite_eq {d k : ℕ} (a c : Fin d → Fin k) :
    (∏ t, if a t = c t then (1 : ℂ) else 0) = if a = c then 1 else 0 := by
  have := prod_ite_and a a c (fun _ => 1)
  simp only [and_self, Finset.prod_const_one] at this
  exact this

/-- **The class tensors of the replica** are the products of the class tensors over the positions. -/
theorem tens_rep {k d : ℕ} (P : Fin d → PalData (Fin k)) (g : Gen) (y x : List (Fin d → Fin k))
    (hy : y.length = g.tgt.length) (hx : x.length = g.src.length) :
    g.tens (repData P) y x = ∏ t, g.tens (P t) (y.map (· t)) (x.map (· t)) := by
  cases g with
  | mu r s =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = [a, b] := by
      match x, hx with | [a, b], _ => exact ⟨a, b, rfl⟩
    simp only [Gen.tens, List.map_cons, List.map_nil, repData]
    by_cases hrs : (r && s) = true
    · simp only [hrs, ite_true]
      rw [prod_ite_and]
    · simp only [hrs, Bool.false_eq_true, ite_false]
      rw [prod_ite_and, Finset.prod_const_one]
  | eta =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens]
  | edge =>
    obtain ⟨c, e, rfl⟩ : ∃ c e, y = [c, e] := by
      match y, hy with | [c, e], _ => exact ⟨c, e, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens, repData]
  | wt n =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain rfl : x = [] := by
      match x, hx with | [], _ => rfl
    simp [Gen.tens, repData]
  | id z =>
    obtain ⟨c, rfl⟩ : ∃ c, y = [c] := by
      match y, hy with | [c], _ => exact ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, x = [a] := by
      match x, hx with | [a], _ => exact ⟨a, rfl⟩
    simp only [Gen.tens, List.map_cons, List.map_nil]
    rw [prod_ite_eq]

/-- The colour weight of the replicated palette is the product of the colour weights of the copies. -/
theorem cwL_rep {k d : ℕ} (P : Fin d → PalData (Fin k)) :
    ∀ (ss : List Bool) (cs : List (Fin d → Fin k)),
      cwL (repData P) ss cs = ∏ t, cwL (P t) ss (cs.map (· t))
  | [], _ => by simp [cwL]
  | _ :: _, [] => by simp [cwL]
  | s :: ss, c :: cs => by
    simp only [cwL, List.map_cons, cwL_rep P ss cs, Finset.prod_mul_distrib]
    congr 1
    cases s <;> simp [cw, repData]

/-- **The primitive states of the replica** are the products of the primitive states over the
positions. -/
theorem tensA_rep {k d : ℕ} (P : Fin d → PalData (Fin k)) (g : Gen) (adj : Bool) (y x : List (Fin d → Fin k))
    (hy : y.length = (g.tgtA adj).length) (hx : x.length = (g.srcA adj).length) :
    g.tensA (repData P) adj y x = ∏ t, g.tensA (P t) adj (y.map (· t)) (x.map (· t)) := by
  cases adj
  · exact tens_rep P g y x hy hx
  · simp only [Gen.tensA, ↓reduceIte]
    rw [tens_rep P g x y hx hy]
    exact map_prod (starRingEnd ℂ) _ _

/-- The generator weight of the replicated palette is the product of the generator weights of the
    copies. -/
theorem sigmaA_rep {k d : ℕ} (P : Fin d → PalData (Fin k)) (g : Gen) (adj : Bool) (ys : List (Fin d → Fin k))
    (hys : ys.length = (g.srcA adj).length + (g.tgtA adj).length) (z : List (Fin d → Fin k)) :
    sigmaA (repData P) g adj ys z = ∏ t, sigmaA (P t) g adj (ys.map (· t)) [] := by
  simp only [sigmaA]
  rw [tensA_rep P g adj _ _ (by simp [hys]) (by simp [hys]), cwL_rep, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [List.map_drop, List.map_take, List.map_reverse]

/-! ### The palette data read from the code -/

/-- **The palette data on classes read from a code** at the values `y` of its variables and the exponent `a` of a
digit: the edge `H'^a`, the factor `conj H'(C, C)^a` and the weights at the exponent `a`. -/
def valData (c : SheetCode) (y : ℕ → ℝ) (a : ℕ) : PalData (Fin (nCls c)) where
  H C D := NumC.val y (NumC.npow (hN c C D) a)
  m C := NumC.val y (mN c a C)
  w n C := NumC.val y (wN c a n C)

/-- **The palette data of the mixed replica** read from a code: the replica of the data at the digit exponents
`ordExp c t` of the `ordDeg c` digits. -/
abbrev ordRepAt (c : SheetCode) (y : ℕ → ℝ) : PalData (Fin (ordDegAt pf c) → Fin (nCls c)) :=
  repData fun t : Fin (ordDegAt pf c) => valData c y (ordExpAt pf c t)

/-- `ordRepAt` at the period of the procedure. -/
abbrev ordRep := @ordRepAt codePeriod

/-- Three numbers are all equal exactly when the first two equal the third. -/
theorem allEqB_three (a b e : ℕ) : allEqB [a, b, e] = decide (a = e ∧ b = e) := by
  by_cases h1 : a = e <;> by_cases h2 : b = e <;> simp [allEqB, h1, h2, eq_comm]

/-- Two numbers are all equal exactly when they are equal. -/
theorem allEqB_two (a e : ℕ) : allEqB [a, e] = decide (a = e) := by
  by_cases h1 : a = e <;> simp [allEqB, h1, eq_comm]

/-- **The class tensors computed from the code** are those of the palette data read from it. -/
theorem tensN_val (c : SheetCode) (y : ℕ → ℝ) (a i : ℕ) (ys xs : List (Fin (nCls c)))
    (hy : ys.length = (genOf i).tgt.length) (hx : xs.length = (genOf i).src.length) :
    NumC.val y (tensN c a i (ys.map Fin.val) (xs.map Fin.val)) = (genOf i).tens (valData c y a) ys xs := by
  unfold genOf at hy hx ⊢
  unfold tensN
  by_cases h4 : i < 4
  · simp only [h4, ↓reduceIte] at hy hx ⊢
    match ys, hy, xs, hx with
    | [e], _, [a, b], _ =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, allEqB_three, Gen.tens,
        Fin.val_inj, decide_eq_true_eq, List.getD_cons_zero]
      have h3 : (i = 3) ↔ (decide (i / 2 = 1) && decide (i % 2 = 1)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      by_cases hab : a = e ∧ b = e
      · simp only [hab, and_self, ↓reduceIte]
        by_cases hi : i = 3
        · subst hi
          rfl
        · have : ¬ (decide (i / 2 = 1) && decide (i % 2 = 1)) = true := fun h => hi (h3.2 h)
          simp only [hi, this, ↓reduceIte, oneN, NumC.val_ofInt, Int.cast_one]
          simp
      · simp only [hab, ↓reduceIte, zeroN, NumC.val_ofInt, Int.cast_zero]
  · simp only [h4, ↓reduceIte] at hy hx ⊢
    by_cases h5 : i = 4
    · simp only [h5, ↓reduceIte] at hy hx ⊢
      match ys, hy, xs, hx with
      | [e], _, [], _ => simp [Gen.tens, oneN]
    · simp only [h5, ↓reduceIte] at hy hx ⊢
      by_cases h6 : i = 5
      · simp only [h6, ↓reduceIte] at hy hx ⊢
        match ys, hy, xs, hx with
        | [e, f], _, [], _ => rfl
      · simp only [h6, ↓reduceIte] at hy hx ⊢
        by_cases h8 : i < 8
        · have h67 : i = 6 ∨ i = 7 := by omega
          simp only [h8, ↓reduceIte]
          rcases h67 with h7 | h7 <;>
          · simp only [h7, ↓reduceIte, show ¬ (7 = 6) by decide] at hy hx ⊢
            match ys, hy, xs, hx with
            | [e], _, [a], _ =>
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, allEqB_two, Gen.tens,
                Fin.val_inj, decide_eq_true_eq]
              by_cases hae : a = e <;> simp [hae, oneN, zeroN]
        · have h6' : ¬ i = 6 := by omega
          have h7' : ¬ i = 7 := by omega
          simp only [h8, h6', h7', ↓reduceIte] at hy hx ⊢
          match ys, hy, xs, hx with
          | [e], _, [], _ => rfl

/-- The value of the colour weight code is the colour weight of the palette of values. -/
theorem cwLN_val (c : SheetCode) (y : ℕ → ℝ) (a : ℕ) :
    ∀ (ss : List Bool) (cs : List (Fin (nCls c))),
      NumC.val y (cwLN c a ss (cs.map Fin.val)) = cwL (valData c y a) ss cs
  | [], _ => by simp [cwLN, cwL, oneN]
  | _ :: _, [] => by simp [cwLN, cwL, oneN]
  | s :: ss, e :: cs => by
    have ih := cwLN_val c y a ss cs
    simp only [cwLN, List.map_cons, List.zipWith_cons_cons, List.foldr_cons, NumC.val_mul] at ih ⊢
    rw [ih, show cwL (valData c y a) (s :: ss) (e :: cs) = cw (valData c y a) s e * cwL (valData c y a) ss cs
      from rfl]
    cases s <;> simp [cwN, cw, valData, oneN]

/-- **The primitive states computed from the code** are those of the palette data read from it. -/
theorem tensAN_val (c : SheetCode) (y : ℕ → ℝ) (a j : ℕ) (ys xs : List (Fin (nCls c)))
    (hy : ys.length = ((genOf (j / 2)).tgtA (decide (j % 2 = 1))).length)
    (hx : xs.length = ((genOf (j / 2)).srcA (decide (j % 2 = 1))).length) :
    NumC.val y (tensAN c a j (ys.map Fin.val) (xs.map Fin.val)) =
      (genOf (j / 2)).tensA (valData c y a) (decide (j % 2 = 1)) ys xs := by
  unfold tensAN Gen.tensA
  by_cases h : j % 2 = 1
  · simp only [h, decide_true, ↓reduceIte, Gen.srcA, Gen.tgtA] at hy hx ⊢
    rw [NumC.val_conj, tensN_val c y a _ _ _ hx hy]
    rfl
  · simp only [h, decide_false, ↓reduceIte, Gen.srcA, Gen.tgtA, Bool.false_eq_true] at hy hx ⊢
    exact tensN_val c y a _ _ _ hy hx

/-- The value of the generator weight code is the generator weight of the palette of values. -/
theorem sigmaN_val (c : SheetCode) (y : ℕ → ℝ) (a j : ℕ) (ys : List (Fin (nCls c)))
    (hys : ys.length = lenI j) :
    NumC.val y (sigmaN c a j (ys.map Fin.val)) =
      sigmaA (valData c y a) (genOf (j / 2)) (decide (j % 2 = 1)) ys [] := by
  have hs := srcSA_eq j
  rw [lenI_eq] at hys
  simp only [sigmaN, sigmaA, NumC.val_mul, hs, ← List.map_drop, ← List.map_take, ← List.map_reverse]
  rw [tensAN_val c y a j _ _ (by simp [hys]) (by simp; omega), cwLN_val]

/-- The value of a product of number codes is the product of their values. -/
theorem val_foldr_mul (y : ℕ → ℝ) (f : ℕ → NumC) :
    ∀ l : List ℕ, NumC.val y (l.foldr (fun t acc => NumC.mul (f t) acc) oneN) =
      (l.map fun t => NumC.val y (f t)).prod
  | [] => by simp [oneN]
  | t :: l => by simp [val_foldr_mul y f l]

/-- The product of `g` over `List.range d` is the product over `Fin d`. -/
theorem prod_range_fin (d : ℕ) (g : ℕ → ℂ) : ((List.range d).map g).prod = ∏ t : Fin d, g t := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]; simp

/-- **An entry of a replicated primitive state** is the primitive state of the replicated palette data
at the colour list with that number. -/
theorem entryN_valAt (c : SheetCode) (y : ℕ → ℝ) [NeZero (nCls c)] (d i idx : ℕ) :
    NumC.val y (entryNAt pf c d (nCls c) i idx) =
      sigmaA (repData fun t : Fin d => valData c y (ordExpAt pf c t)) (genOf (i / 2)) (decide (i % 2 = 1))
        (dec (C := Fin d → Fin (nCls c)) (lenI i) idx) [] := by
  rw [sigmaA_rep _ _ _ _ (by simp [lenI_eq])]
  simp only [entryNAt, val_foldr_mul, prod_range_fin]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [classAt_eq t, show (dec (C := Fin d → Fin (nCls c)) (lenI i) idx).map (fun col => ((col t : Fin _) : ℕ)) =
      ((dec (C := Fin d → Fin (nCls c)) (lenI i) idx).map (· t)).map Fin.val by simp [Function.comp_def]]
  exact sigmaN_val c y (ordExpAt pf c t) i _ (by simp)

/-- **The literal slots of the palette are the flat matrices of the replicated primitive states**
(colours of a letter numbered by `replicaNum`). -/
theorem palState_litAt (c : SheetCode) (y : ℕ → ℝ) [NeZero (nCls c)] (i idx j : ℕ)
    (hidx : idx < (palStateAt pf c i).1) (hj : j < (palStateAt pf c i).2.1) :
    NumC.val y (Shape.lnum (palStateAt pf c i).2.2 idx j) =
      flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) 0
        (fun ys _ => sigmaA (ordRepAt pf c y) (genOf (i / 2)) (decide (i % 2 = 1)) ys [])
        idx j := by
  simp only [palStateAt] at hidx hj
  obtain rfl : j = 0 := by omega
  have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI i = nCls c ^ (ordDegAt pf c * lenI i) := by
    rw [card_rep, ← pow_mul]
  have hget : ((List.range (nCls c ^ (ordDegAt pf c * lenI i))).map
      fun idx => [entryNAt pf c (ordDegAt pf c) (nCls c) i idx]).getD idx [] = [entryNAt pf c (ordDegAt pf c) (nCls c) i idx] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
    simp
  simp only [flat, hq, hidx, pow_zero, Nat.lt_one_iff, and_self, ↓reduceIte, palStateAt, Shape.lnum, hget,
    List.getD_cons_zero]
  rw [entryN_valAt]

/-- The palette lists the replicated primitive states of the generators numbered below `l + 8`. -/
theorem ordPal_getDAt (c : SheetCode) (i : ℕ) (hi : i < 2 * (ordLAt pf c + 8)) :
    (ordPalAt pf c).getD i (0, 0, []) = palStateAt pf c i := by
  rw [ordPalAt, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- The ordinary palette has `2 (ordL c + 8)` slots. -/
theorem length_ordPalAt (c : SheetCode) : (ordPalAt pf c).length = 2 * (ordLAt pf c + 8) := by simp [ordPalAt]

end SymPlGH.Decision.Compile.Bal.OrdPal
