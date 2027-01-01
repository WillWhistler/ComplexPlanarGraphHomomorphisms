module

public import SymPlGH.Decision.Compile.Bal.OddCol.OddFit
public import SymPlGH.Decision.Compile.Bal.OddCol.LeafLitFlat
public import SymPlGH.Decision.Compile.Bal.OddCol.SortIota
public import SymPlGH.Decision.Branch.PrimWitness
public import SymPlGH.Decision.Run.SpecProg

/-!
# The integers of the sorted odd branch at a code

See Section 44. The supply of the sorted odd branch at a code lists its data within integers computed from the
code alone: the number of rows of the code bounds the colours of the cyclic datum of the certificate, the tag period
`h = 2^(t+1)` is that of the certificate (`t = ν₂(N)`, `nuN`), the carrier words of the leaf rows have at most `3h`
letters, and the counts of the odd column supply are taken at these.

* `twoCount`, `twoCount_eq`, `nuN_computable`: **the dyadic index of the torsion exponent of a code is computable**
  (the number of the powers `2^(k+1)`, `k < N`, dividing `N`);
* `sortK_le`, `leafWordD_length_le`: a sort is encoded by at most `h` copies of `V`, and the carrier word of a leaf row
  has at most `3h` letters (the generators of the cyclic palette have at most three strands);
* `oddInts`, `oddInts_computable`, `oddGB_oddInts_computable`: **the integers of the sorted odd branch at a code**
  `(rows, h, 3h, cnt, litN, extraN)` with the counts `oddCntN`, `oddLitN`, `oddExtraN` at these, computable with the
  bound `oddGB` of the grading part (the components: `rows_computable`, `oddPeriod_computable`,
  `oddLeafBound_computable`, `oddCntOf_computable`, `oddLitOf_computable`, `oddExtraOf_computable`);
* `oddInts_period`, `oddInts_leaf_len`, `oddInts_two_le`, `oddInts_cnt_le`, `oddInts_litN_le`, `oddInts_extraN_le`,
  `oddFits_oddInts`, `le_oddTableQ_oddInts`: the conditions of the odd column inputs on the integers hold at
  `oddInts c`, and its integers fit the odd column supply.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Algorithm
  SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Bounded

/-! ### The dyadic index -/

/-- The number of the powers `2^(i+1)`, `i < k`, dividing `n`. -/
def twoCountAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => twoCountAux n k + if 2 ^ (k + 1) ∣ n then 1 else 0

/-- **The number of the powers `2^(k+1)`, `k < n`, dividing `n`**: the dyadic index `ν₂(n)`. -/
def twoCount (n : ℕ) : ℕ := twoCountAux n n

/-- The auxiliary two-adic count is the number of `i < k` with `2^(i+1)` dividing `n`. -/
theorem twoCountAux_eq_card (n : ℕ) :
    ∀ k, twoCountAux n k = ((Finset.range k).filter fun i => 2 ^ (i + 1) ∣ n).card
  | 0 => rfl
  | k + 1 => by
    rw [twoCountAux, twoCountAux_eq_card n k, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun hk => by simp at hk)]
    · rfl

/-- **The count is the dyadic index**: `twoCount n = ν₂(n)`. -/
theorem twoCount_eq (n : ℕ) : twoCount n = n.factorization 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · show twoCountAux 0 0 = _
    rw [Nat.factorization_zero, Finsupp.coe_zero, Pi.zero_apply]
    rfl
  have hv : n.factorization 2 < n :=
    (Nat.lt_two_pow_self).trans_le (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2))
  rw [twoCount, twoCountAux_eq_card]
  have e : ((Finset.range n).filter fun i => 2 ^ (i + 1) ∣ n) = Finset.range (n.factorization 2) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range,
      Nat.prime_two.pow_dvd_iff_le_factorization hn.ne']
    omega
  rw [e, Finset.card_range]

/-- The exponent `nuN c` is the two-adic valuation of the period bound. -/
theorem nuN_eq_twoCount (c : SheetCode) : nuN c = twoCount (Spec.tExp c) := (twoCount_eq _).symm

/-- The function `twoCount` is computable. -/
theorem twoCount_computable : Computable twoCount := by
  have hp : PrimrecPred fun p : ℕ × ℕ × ℕ => p.1 % 2 ^ (p.2.1 + 1) = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst
      (primrec₂_natPow.comp (Primrec.const 2) (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.const 0)
  have hstep : Primrec fun p : ℕ × ℕ × ℕ => p.2.2 + if p.1 % 2 ^ (p.2.1 + 1) = 0 then 1 else 0 :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.ite hp (Primrec.const 1) (Primrec.const 0))
  have h := Computable.nat_rec (σ := ℕ) Computable.id (Computable.const 0) hstep.to_comp.to₂
  refine h.of_eq fun n => ?_
  have key : ∀ k, (Nat.rec 0 (fun k IH => IH + if n % 2 ^ (k + 1) = 0 then 1 else 0) k : ℕ) = twoCountAux n k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (Nat.rec 0 (fun k IH => IH + if n % 2 ^ (k + 1) = 0 then 1 else 0) k : ℕ) +
          (if n % 2 ^ (k + 1) = 0 then 1 else 0) = twoCountAux n k + if 2 ^ (k + 1) ∣ n then 1 else 0
      rw [ih]
      simp only [Nat.dvd_iff_mod_eq_zero]
  exact key n

/-- **The dyadic index of the torsion exponent of a code is computable.** -/
theorem nuN_computable : Computable nuN :=
  (twoCount_computable.comp Spec.Prog.tExp_computable).of_eq fun c => (nuN_eq_twoCount c).symm

/-! ### The lengths of the carrier words of the leaf rows -/

section Leaves

variable (cc : CycCode) [NeZero cc.2.2.1]

/-- **A sort is encoded by at most `h` copies of `V`.** -/
theorem sortK_le (y : OddSort (2 ^ (cc.1 + 1))) : sortK cc y ≤ 2 ^ (cc.1 + 1) := by
  unfold sortK sortKi
  split_ifs <;> omega

/-- A list of sorts has at most its length times `2^(t+1)` reference letters. -/
theorem sortsK_le (ss : List (OddSort (2 ^ (cc.1 + 1)))) : sortsK cc ss ≤ ss.length * 2 ^ (cc.1 + 1) := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons y ss ih =>
    rw [sortsK, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ (2 ^ (cc.1 + 1))]
    exact Nat.add_le_add (sortK_le cc y) ih

/-- The generators of the cyclic palette have at most three strands. -/
theorem OGen.len_le_three (g : OGen) : g.len ≤ 3 := by
  cases g <;> simp [OGen.len]

/-- The palette word of a generator has at most `3 · 2^(t+1)` reference letters. -/
theorem nK_palWord_le (k : Fin (oddGens cc).length) : nK cc (palWord cc k) ≤ 3 * 2 ^ (cc.1 + 1) := by
  rw [nK_palWord_sortsK]
  refine (sortsK_le cc _).trans (Nat.mul_le_mul_right _ ?_)
  rw [OGen.length_zsorts]
  exact OGen.len_le_three _

/-- **The carrier word of a leaf row has at most `3h` letters.** -/
theorem leafWordD_length_le : ∀ ρ, (leafWordD cc ρ).length ≤ 3 * 2 ^ (cc.1 + 1)
  | none => Nat.zero_le _
  | some (.inl k) => (List.length_replicate ..).trans_le (nK_palWord_le cc k)
  | some (.inr (.inl k)) => (List.length_replicate ..).trans_le (nK_palWord_le cc k)
  | some (.inr (.inr y)) => by
    rw [leafWordD, List.length_append, List.length_replicate, List.length_replicate]
    have := sortK_le cc y
    omega

end Leaves

/-! ### The integers -/

/-- **The integers of the sorted odd branch at a code**: the number of rows, the tag period `h = 2^(t+1)` of the
certificate, the leaf bound `3h`, and the counts of the declared slots, of the literal entries and of the appended
slots of the odd column supply at these. -/
def oddInts (c : SheetCode) : OddInts :=
  (c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1), oddCntN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddLitN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)),
    oddExtraN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))))

/-- Reading the field `rows` of a code is computable. -/
theorem rows_computable : Computable fun c : SheetCode => c.rows :=
  Computable.fst.comp (Computable.fst.comp Computable.snd)

/-- The number `2 ^ (nuN c + 1)` is computable from the sheet code `c`. -/
theorem oddPeriod_computable : Computable fun c : SheetCode => 2 ^ (nuN c + 1) :=
  primrec₂_natPow.to_comp.comp (Computable.const 2) (Primrec.succ.to_comp.comp nuN_computable)

/-- The number `3 * 2 ^ (nuN c + 1)` is computable from the sheet code `c`. -/
theorem oddLeafBound_computable : Computable fun c : SheetCode => 3 * 2 ^ (nuN c + 1) :=
  Primrec.nat_mul.to_comp.comp (Computable.const 3) oddPeriod_computable

/-- The triple of the row count, `2 ^ (nuN c + 1)` and `3 * 2 ^ (nuN c + 1)` is computable from the
    sheet code `c`. -/
theorem oddArgs_computable :
    Computable fun c : SheetCode => ((c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1)) : ℕ × ℕ × ℕ) :=
  rows_computable.pair (oddPeriod_computable.pair oddLeafBound_computable)

/-- `oddCntN` is computable as a function of the tuple of its arguments. -/
theorem oddCntOf_computable :
    Computable fun c : SheetCode => oddCntN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)) :=
  (oddCntN_computable.comp oddArgs_computable).of_eq fun _ => rfl

/-- `oddLitN` is computable as a function of the tuple of its arguments. -/
theorem oddLitOf_computable :
    Computable fun c : SheetCode => oddLitN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1)) :=
  (oddLitN_computable.comp oddArgs_computable).of_eq fun _ => rfl

/-- The quadruple of the row count, `2 ^ (nuN c + 1)`, `3 * 2 ^ (nuN c + 1)` and the odd count
    `oddCntN` of these is computable from the sheet code `c`. -/
theorem oddExtraArgs_computable :
    Computable fun c : SheetCode => ((c.rows, 2 ^ (nuN c + 1), 3 * 2 ^ (nuN c + 1),
      oddCntN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) : ℕ × ℕ × ℕ × ℕ) :=
  rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair oddCntOf_computable))

/-- `oddExtraN` is computable as a function of the tuple of its arguments. -/
theorem oddExtraOf_computable :
    Computable fun c : SheetCode => oddExtraN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))
      (oddCntN c.rows (2 ^ (nuN c + 1)) (3 * 2 ^ (nuN c + 1))) :=
  (oddExtraN_computable.comp oddExtraArgs_computable).of_eq fun _ => rfl

/-- The function `oddInts` is computable. -/
theorem oddInts_computable : Computable oddInts :=
  (rows_computable.pair (oddPeriod_computable.pair (oddLeafBound_computable.pair (oddCntOf_computable.pair
    (oddLitOf_computable.pair oddExtraOf_computable))))).of_eq fun _ => rfl

/-- **The size bound of the grading part at the integers of a code is computable.** -/
theorem oddGB_oddInts_computable : Computable fun c => oddGB (oddInts c) :=
  oddGB_computable.comp oddInts_computable

/-! ### The conditions of the column inputs on the integers -/

section Fit

variable {c : SheetCode} {w : PrimCert} {cc : CycCode}

/-- The period of the integers is the tag period of the cyclic datum of a certificate of index `ν₂(N)`. -/
theorem oddInts_period (hcc : cycOf c w = some cc) (ht : w.t = nuN c) : (oddInts c).2.1 = 2 ^ (cc.1 + 1) := by
  change 2 ^ (nuN c + 1) = _
  rw [(cycOf_eq hcc).1, ht]

/-- Every leaf word of the cyclic code of a matching certificate has length at most the leaf bound
    of `oddInts c`. -/
theorem oddInts_leaf_len [NeZero cc.2.2.1] (hcc : cycOf c w = some cc) (ht : w.t = nuN c) (ρ) :
    (leafWordD cc ρ).length ≤ (oddInts c).2.2.1 := by
  change _ ≤ 3 * 2 ^ (nuN c + 1)
  rw [← ht, ← (cycOf_eq hcc).1]
  exact leafWordD_length_le cc ρ

/-- The leaf bound of `oddInts c` is at least two. -/
theorem oddInts_two_le (c : SheetCode) : 2 ≤ (oddInts c).2.2.1 := by
  change 2 ≤ 3 * 2 ^ (nuN c + 1)
  have := Nat.one_le_two_pow (n := nuN c + 1)
  omega

/-- The generator count at the integers of a code is within its listed bound. -/
theorem oddInts_cnt_le (c : SheetCode) :
    oddCntN (oddInts c).1 (oddInts c).2.1 (oddInts c).2.2.1 ≤ (oddInts c).2.2.2.1 := le_rfl

/-- The literal count at the integers of a code is within its listed bound. -/
theorem oddInts_litN_le (c : SheetCode) :
    oddLitN (oddInts c).1 (oddInts c).2.1 (oddInts c).2.2.1 ≤ (oddInts c).2.2.2.2.1 := le_rfl

/-- The extra identity count at the integers of a code is within its listed bound. -/
theorem oddInts_extraN_le (c : SheetCode) :
    oddExtraN (oddInts c).1 (oddInts c).2.1 (oddInts c).2.2.1 (oddInts c).2.2.2.1 ≤ (oddInts c).2.2.2.2.2 := le_rfl

/-- **The integers of a code fit the odd column supply.** -/
theorem oddFits_oddInts (c : SheetCode) : OddFits (oddInts c) :=
  ⟨oddInts_cnt_le c, oddInts_litN_le c, oddInts_extraN_le c⟩

/-- **An order at most the fourth power of the rows is within the integers.** -/
theorem le_oddTableQ_oddInts {n : ℕ} (hn : n ≤ c.rows) : n ^ 4 ≤ oddTableQ (oddInts c).1 (oddInts c).2.1 :=
  Nat.pow_le_pow_left hn 4

end Fit

end SymPlGH.Decision.Compile.Bal.OddCol
