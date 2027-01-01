module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLits
public import SymPlGH.Decision.Compile.Bal.OddPal.Code
public import SymPlGH.Decision.Compile.Bal.OddBranchB
public import SymPlGH.Decision.Loops.Retained

/-!
# The literal sizes of the palette of the odd branch

See Section 44. An entry of a replicated primitive state (`oentry`) is a product of `d` values, each `0` or a power
`ζ^e` with `e < 2^t` of the generator `ζ` of the chain of square roots (`zetaN`, `zetaPow`). The size of a literal
number is submultiplicative (`numNorm_mul`), so:

* `numNorm_npow`: a power `a^k` has size at most `4 |a|^k`;
* `numNorm_zetaN`: `ζ` has size at most `4t + 4`;
* `numNorm_optNum_le`, `numNorm_oentry_le`: a value has size at most `oFacB t = 4 (4t + 4)^(2^t)`, and an entry of a
  replicated state of degree `d` at most `4 oFacB t ^ d`;
* `tyNorm_oddPalState_le`: the literal column of the state of a generator of `len` strands has size at most
  `n^(d len) (4 oFacB t ^ d + 2)`;
* `oLitX`, `oddLitX`, `tyNorm_oddPalState_le_oddLitX`: at a cyclic datum with `n ≤ x.1` and period `2^(t + 1) = x.2.1`
  the literal columns of the palette have size at most `oddLitX x = q^3 (oLitX x + 2)` with
  `oLitX x = 4^5 (4h + 4)^(2h)`, `h = x.2.1` (`oddLitX_primrec`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Decision.Run
  SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Decision.RealTest SymPlGH.Decision.RealTest.Prog
  SymPlGH.Decision.Run.Prog
open SymPlGH.Decision.Arithmetic (sortedWeight)

/-! ### The sizes of the numbers -/

/-- The size of the number code of an integer `z` is `|z| + 3`. -/
theorem numNorm_ofInt (z : ℤ) : numNorm (NumC.ofInt z) = z.natAbs + 3 := by
  show tyNorm cpT (CP.int z) + tyNorm cpT (CP.int 1) = z.natAbs + 3
  simp [tyNorm, CP.int, MPoly.const]

/-- **The size of a power**: `|a^k| ≤ 4 |a|^k`. -/
theorem numNorm_npow (a : NumC) (k : ℕ) : numNorm (NumC.npow a k) ≤ 4 * numNorm a ^ k := by
  induction k with
  | zero => exact le_of_eq rfl
  | succ k ih =>
    rw [NumC.npow_succ, pow_succ, ← Nat.mul_assoc]
    exact (numNorm_mul _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The size of the variable polynomial `x_i` is `i + 4`. -/
theorem tyNorm_mpoly_var (i : ℕ) : tyNorm mpolyT (MPoly.var i) = i + 4 := by
  show tyNorm (.list monoT) [((1 : ℤ), List.replicate i 0 ++ [1])] = i + 4
  simp only [tyNorm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_append,
    List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul, Int.natAbs_one]
  omega

/-- **The size of the generator of the chain of square roots**: `|ζ| ≤ 4t + 4`. -/
theorem numNorm_zetaN (t : ℕ) : numNorm (zetaN t) ≤ 4 * t + 4 := by
  unfold zetaN
  split_ifs with h0 h1
  · rw [numNorm_ofInt]; simp
  · rw [numNorm_ofInt]; simp
  · show tyNorm cpT (CP.var (t - 2)) + tyNorm cpT (CP.int 1) ≤ 4 * t + 4
    show tyNorm mpolyT (MPoly.var (2 * (t - 2))) + tyNorm mpolyT (MPoly.var (2 * (t - 2) + 1)) +
      tyNorm cpT (CP.int 1) ≤ 4 * t + 4
    rw [tyNorm_mpoly_var, tyNorm_mpoly_var]
    have e : tyNorm cpT (CP.int 1) = 2 := rfl
    rw [e]
    omega

/-! ### The entries of the replicated states -/

/-- **The size bound of a value of a replicated primitive state**: `4 (4t + 4)^(2^t)`, for `0` and for the powers
`ζ^e`, `e < 2^t`, of the generator of the chain of square roots. -/
def oFacB (t : ℕ) : ℕ := 4 * (4 * t + 4) ^ (2 ^ t)

/-- **A value of a replicated primitive state** at the digit exponent of a position has size at most `oFacB t`. -/
theorem numNorm_optNum_le (t p : ℕ) (o : Option ℕ) : numNorm (optNum t (digitVal (2 ^ t) p o)) ≤ oFacB t := by
  have h1 : 1 ≤ (4 * t + 4) ^ (2 ^ t) := Nat.one_le_pow _ _ (by omega)
  cases o with
  | none =>
    show numNorm (NumC.ofInt 0) ≤ oFacB t
    rw [numNorm_ofInt]
    unfold oFacB
    simp only [Int.natAbs_zero]
    omega
  | some e =>
    show numNorm (NumC.npow (zetaN t) (sortedWeight p * e % 2 ^ t)) ≤ oFacB t
    have he : sortedWeight p * e % 2 ^ t ≤ 2 ^ t := (Nat.mod_lt _ (Nat.two_pow_pos t)).le
    refine (numNorm_npow _ _).trans (Nat.mul_le_mul_left 4 ?_)
    exact (Nat.pow_le_pow_left (numNorm_zetaN t) _).trans (Nat.pow_le_pow_right (by omega) he)

/-- A product of factors of size at most `B`, folded onto `init`. -/
theorem numNorm_foldr_mul_le {ι : Type} (F : ι → NumC) {B : ℕ} (hF : ∀ i, numNorm (F i) ≤ B) (init : NumC) :
    ∀ l : List ι, numNorm (l.foldr (fun i acc => NumC.mul (F i) acc) init) ≤ B ^ l.length * numNorm init
  | [] => by simp
  | i :: l => by
    rw [List.foldr_cons, List.length_cons, pow_succ]
    calc numNorm (NumC.mul (F i) (l.foldr (fun i acc => NumC.mul (F i) acc) init))
        ≤ numNorm (F i) * numNorm (l.foldr (fun i acc => NumC.mul (F i) acc) init) := numNorm_mul _ _
      _ ≤ B * (B ^ l.length * numNorm init) := Nat.mul_le_mul (hF i) (numNorm_foldr_mul_le F hF init l)
      _ = B ^ l.length * B * numNorm init := by ring

/-- **An entry of a replicated primitive state of degree `d`** has size at most `4 oFacB t ^ d`. -/
theorem numNorm_oentry_le (cc : CycCode) (d : ℕ) (g : OGen) (idx : ℕ) :
    numNorm (oentry cc d g idx) ≤ oFacB cc.1 ^ d * 4 := by
  have h := numNorm_foldr_mul_le (fun p => optNum cc.1 (digitVal (2 ^ cc.1) p
    (ogVal (2 ^ cc.1) cc.2.2.2.1 g (classAt cc.2.2.1 d g.len idx p)))) (fun p => numNorm_optNum_le cc.1 p _)
    (NumC.ofInt 1) (List.range d)
  rw [List.length_range, numNorm_ofInt] at h
  exact h

/-- **The literal column of a replicated primitive state** has size at most `n^(d len) (4 oFacB t ^ d + 2)`. -/
theorem tyNorm_oddPalState_le (cc : CycCode) (g : OGen) :
    tyNorm (.list (.list Prog.numT)) (oddPalState cc g).2.2 ≤
      cc.2.2.1 ^ (repDeg cc * g.len) * (oFacB cc.1 ^ repDeg cc * 4 + 2) := by
  have h := Loops.tyNorm_list_le (a := .list Prog.numT) (oddPalState cc g).2.2 (oFacB cc.1 ^ repDeg cc * 4 + 1)
    (fun y hy => by
      obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hy
      show numNorm (oentry cc (repDeg cc) g idx) + 1 + 0 ≤ oFacB cc.1 ^ repDeg cc * 4 + 1
      have := numNorm_oentry_le cc (repDeg cc) g idx
      omega)
  have hl : (oddPalState cc g).2.2.length = cc.2.2.1 ^ (repDeg cc * g.len) := by
    simp [oddPalState]
  rw [hl] at h
  exact h

/-! ### The literal bound at the integers -/

/-- **The size bound of the entries of the palette** at the period `h = x.2.1`: `4^5 (4h + 4)^(2h)`. -/
def oLitX (x : OddInts) : ℕ := 1024 * (4 * x.2.1 + 4) ^ (2 * x.2.1)

/-- **The literal bound of the declared slots of the odd branch**: `q^3 (oLitX x + 2)`, at most `q^3` rows of entries
of size at most `oLitX x`. -/
def oddLitX (x : OddInts) : ℕ := oddTableQ x.1 x.2.1 ^ 3 * (oLitX x + 2)

/-- The size of a palette entry is within the literal bound. -/
theorem oentry_le_oLitX {x : OddInts} {t : ℕ} (hh : 2 ^ (t + 1) = x.2.1) : oFacB t ^ 4 * 4 ≤ oLitX x := by
  have ht : 4 * t + 4 ≤ 4 * x.2.1 + 4 := by
    have h1 : t < 2 ^ t := Nat.lt_two_pow_self
    have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t)
    omega
  unfold oFacB oLitX
  rw [← hh]
  calc (4 * (4 * t + 4) ^ 2 ^ t) ^ 4 * 4 = 1024 * (4 * t + 4) ^ (2 * 2 ^ (t + 1)) := by ring
    _ ≤ 1024 * (4 * 2 ^ (t + 1) + 4) ^ (2 * 2 ^ (t + 1)) := by
      rw [hh]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)

/-- **The literal columns of the palette are within `oddLitX x`** at a cyclic datum with `n ≤ x.1` and period
`2^(t + 1) = x.2.1`. -/
theorem tyNorm_oddPalState_le_oddLitX {x : OddInts} (cc : CycCode) [NeZero cc.2.2.1] (hn : cc.2.2.1 ≤ x.1)
    (hh : 2 ^ (cc.1 + 1) = x.2.1) :
    ∀ g ∈ oddGens cc, tyNorm (.list (.list Prog.numT)) (oddPalState cc g).2.2 ≤ oddLitX x := by
  intro g _
  refine (tyNorm_oddPalState_le cc g).trans (Nat.mul_le_mul ?_ (Nat.add_le_add_right (oentry_le_oLitX hh) 2))
  have hlen : g.len ≤ 3 := by cases g <;> simp [OGen.len]
  have hn1 : 1 ≤ cc.2.2.1 := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  calc cc.2.2.1 ^ (repDeg cc * g.len) ≤ cc.2.2.1 ^ 12 := Nat.pow_le_pow_right hn1 (by unfold repDeg; omega)
    _ ≤ x.1 ^ 12 := Nat.pow_le_pow_left hn 12
    _ = oddTableQ x.1 x.2.1 ^ 3 := by unfold oddTableQ; ring

/-- The function `oddLitX` is primitive recursive. -/
theorem oddLitX_primrec : Primrec oddLitX := by
  have hpow := SymPlGH.Algorithm.primrec₂_natPow
  have hh : Primrec fun x : OddInts => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl := Primrec.nat_mul.comp (Primrec.const 1024) (hpow.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) hh) (Primrec.const 4)) (Primrec.nat_mul.comp (Primrec.const 2) hh))
  exact (Primrec.nat_mul.comp (hpow.comp (oddTableQ_primrec' (f := fun x : OddInts => x) Primrec.id)
    (Primrec.const 3)) (Primrec.nat_add.comp hl (Primrec.const 2))).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.OddCol
