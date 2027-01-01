module

public import SymPlGH.Decision.Compile.Bal.OddPal.Spider
public import SymPlGH.Decision.Compile.Bal.OrdPal.Literal
public import SymPlGH.Decision.Branch.CycCode
public import SymPlGH.Decision.Branch.PrimZetaF
public import SymPlGH.Decision.Branch.CycDenote
public import SymPlGH.Decision.Arithmetic.SortedDigits

/-!
# The literal palette of the odd cyclic branch, computed from the cyclic datum of a certificate

Section 44: with the replica and the neutral pair criterion of Section 41, each nonzero phase is read in powers
of the fixed primitive `h_2`th root, using the weighted sum of digit exponents modulo `h_2`. Retain
zeros, legal tags and both orientations. A conjugate exponent may be negated before or after this sum;
with the cyclic palette and the synchronized replica (Lemma 41.2), each generator `G` over `K` becomes the grouped
product `⊗_i σ_{λ_i}(G)`, the reduced dyadic data use four copies even on the odd-tag branch, and on the stored
phases, powers of `ζ_m`, the action of `σ_{λ_i}` multiplies exponents modulo `m`.

All entries of the palette are `0` or powers of `ζ = exp(2πi/2^t)`. They are written as fractions in the
fraction `zetaN t` of the chain of square roots that pins `ζ` (`PrimZetaF`), so the literal slots carry no
number of the code. From the code's cyclic datum `cc = (t, g, n, cExp, rows, cols, unit)`, with `M = 2^t`,
`h = 2^{t+1}` and the `d = 4` digits of the replica, numbered with position `0` most significant and read with the
digit exponents `λ = (1, 1, 1, 3)` (`sortedWeight`), the distinguished position `3` last:

* `OGen`: the generators of the primitive states Theorem 43.4: the coordinate cups on `[V_{s,u}, V_{s,-u}]`,
  the unit of `A_L`, the coordinate products (as states on `[V_{s,-u'}, V_{s,-u}, V_{s,u+u'}]`), the field
  coupons (as states on `V_{s,-u}`, at every charge `u` legal for the field's tag modulo `g`: D.6.3), the
  edge state on `V_{L,1} V_{R,1}` in both orders of the shores, and the conjugate edge on the dual charges
  `V_{R,-1} V_{L,-1}` and `V_{L,-1} V_{R,-1}` (the other orientation of the edge, whose state closed by the
  caps is the adjoint of the edge state: Section 44, with the input and output orientations in cyclic order,
  the moved legs dualized);
* `ogVal`: the value of a generator at a list of colours, as an exponent of `ζ` or `none` for `0`, in the
  table convention of Section 44 (a closed internal placement reads `f`, and a completed edge reads `H/√q`):
  a coupon reads its field, the edge on `V_{L,1} V_{R,1}` reads `ζ^{cExp}`, and the edge on the dual
  charges reads the conjugate (conjugation reverses every charge); the fields enter unscaled and the edge
  as the unnormalized core `ζ^{cExp}`;
* `digitVal`: the value at the position `p` of the replica, the exponent multiplied by the digit exponent `λ_p`
  modulo `M`, with `none` kept (`optC_digitVal`: the `λ_p`-th power of the value);
* `oddGens`, `oddPal`: the generators and the literal columns of their replicated primitive states;
* `oentry_val`: an entry of a column is the product over the replica positions of the values at the digits
  of its index, each raised to its digit exponent, read at any point where `zetaN t` is `ζ`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OddPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Diagram
open SymPlGH.Decision.Arithmetic (sortedWeight)
open SymPlGH.Decision.Compile.Bal.OrdPal (classAt digitN)

/-- **The generators of the primitive states of the cyclic palette.** -/
inductive OGen
  | cup (s : Bool) (u : ℕ)
  | unit
  | prod (s : Bool) (u u' : ℕ)
  | coupon (s : Bool) (u : ℕ) (f : Pat)
  | edgeLR
  | edgeRL
  | edgeLRd
  | edgeRLd

/-- The sorts of the primitive state of a generator (shore, charge modulo `h`). -/
def OGen.sorts (h : ℕ) : OGen → List (Bool × ℕ)
  | .cup s u => [(s, u % h), (s, (h - u % h) % h)]
  | .unit => [(false, 0)]
  | .prod s u u' => [(s, (h - u' % h) % h), (s, (h - u % h) % h), (s, (u + u') % h)]
  | .coupon s u _ => [(s, (h - u % h) % h)]
  | .edgeLR => [(false, 1 % h), (true, 1 % h)]
  | .edgeRL => [(true, 1 % h), (false, 1 % h)]
  | .edgeLRd => [(true, (h - 1 % h) % h), (false, (h - 1 % h) % h)]
  | .edgeRLd => [(false, (h - 1 % h) % h), (true, (h - 1 % h) % h)]

/-- The number of strands of the primitive state. -/
def OGen.len : OGen → ℕ
  | .cup _ _ => 2
  | .unit => 1
  | .prod _ _ _ => 3
  | .coupon _ _ _ => 1
  | .edgeLR => 2
  | .edgeRL => 2
  | .edgeLRd => 2
  | .edgeRLd => 2

/-- The sort list of an odd generator has its length. -/
theorem OGen.length_sorts (h : ℕ) (g : OGen) : (g.sorts h).length = g.len := by
  cases g <;> rfl

/-- **The value of a generator** at a list of colours: an exponent of `ζ_M`, or `none` for `0` (Section 44, the table
convention): a coupon reads its field `f`, the edge on `V_{L,1} V_{R,1}` (in either order) reads `ζ^{cExp}`, and the
edge on the dual charges reads `ζ^{-cExp}`, the conjugate. -/
def ogVal (M : ℕ) (cExp : List (List ℕ)) : OGen → List ℕ → Option ℕ
  | .cup _ _, [a, b] => if a = b then some 0 else none
  | .unit, [_] => some 0
  | .prod _ _ _, [a, b, c] => if b = c ∧ a = c then some 0 else none
  | .coupon _ _ f, [a] => f.getD a none
  | .edgeLR, [a, b] => some ((cExp.getD a []).getD b 0)
  | .edgeRL, [a, b] => some ((cExp.getD b []).getD a 0)
  | .edgeLRd, [b, a] => some ((M - (cExp.getD a []).getD b 0 % M) % M)
  | .edgeRLd, [a, b] => some ((M - (cExp.getD a []).getD b 0 % M) % M)
  | _, _ => none

/-- The coupons of one shore: every listed pair `(j, f)` at every charge `u < h` with `u ≡ j` modulo `g`. -/
def shoreCoupons (s : Bool) (g h : ℕ) (L : List (ℕ × Pat)) : List OGen :=
  L.flatMap fun p => ((List.range h).filter fun u => u % g = p.1 % g).map fun u => .coupon s u p.2

/-- **The generators of the cyclic palette** of a cyclic datum. -/
def oddGens (cc : CycCode) : List OGen :=
  let h := 2 ^ (cc.1 + 1)
  ([false, true].flatMap fun s => (List.range h).map fun u => OGen.cup s u) ++ [OGen.unit] ++
    ([false, true].flatMap fun s => (List.range h).flatMap fun u => (List.range h).map fun u' => OGen.prod s u u') ++
    shoreCoupons false cc.2.1 h cc.2.2.2.2.1 ++ shoreCoupons true cc.2.1 h cc.2.2.2.2.2.1 ++
    [OGen.edgeLR, OGen.edgeRL, OGen.edgeLRd, OGen.edgeRLd]

/-- `ζ^e` as a fraction in the chain of square roots. -/
def zetaPow (t e : ℕ) : NumC := NumC.npow (zetaN t) e

/-- An exponent or zero as a fraction. -/
def optNum (t : ℕ) : Option ℕ → NumC
  | none => NumC.ofInt 0
  | some e => zetaPow t e

/-- **The value at the position `p` of the replica** (Lemma 41.2 and Section 44: on such entries the action of
`σ_{λ_i}` multiplies exponents modulo `m`): an exponent of `ζ_M` multiplied by the digit exponent `λ_p` of the
position, modulo `M`; `none` (the value `0`) stays `none`. -/
def digitVal (M p : ℕ) (o : Option ℕ) : Option ℕ := o.map fun e => sortedWeight p * e % M

/-- **An entry of a replicated primitive state**: the product over the `d` replica positions of the
values at the digits of the index, each weighted by the digit exponent of its position. -/
def oentry (cc : CycCode) (d : ℕ) (g : OGen) (idx : ℕ) : NumC :=
  (List.range d).foldr (fun p acc =>
    NumC.mul (optNum cc.1 (digitVal (2 ^ cc.1) p (ogVal (2 ^ cc.1) cc.2.2.2.1 g (classAt cc.2.2.1 d g.len idx p))))
      acc) (NumC.ofInt 1)

/-- **The replica degree** `d = 4` of the sorted data (Lemma 41.2; the reduced dyadic data use four copies
even on the odd-tag branch). -/
def repDeg (_cc : CycCode) : ℕ := 4

/-- **The replicated primitive state of a generator** as a literal column. -/
def oddPalState (cc : CycCode) (g : OGen) : ℕ × ℕ × List (List NumC) :=
  (cc.2.2.1 ^ (repDeg cc * g.len), 1,
    (List.range (cc.2.2.1 ^ (repDeg cc * g.len))).map fun idx => [oentry cc (repDeg cc) g idx])

/-- **The literal palette of the odd cyclic branch.** -/
def oddPal (cc : CycCode) : Pal := (oddGens cc).map (oddPalState cc)

/-! ### Values -/

/-- An exponent or zero as a complex number. -/
def optC (z : ℂ) : Option ℕ → ℂ
  | none => 0
  | some e => z ^ e

/-- When the root of unity is pinned, the number code of an optional power has the value of that
    power or zero. -/
theorem optNum_val {y : ℕ → ℝ} {t : ℕ} (hz : NumC.val y (zetaN t) = zetaTwo t) (o : Option ℕ) :
    NumC.val y (optNum t o) = optC (zetaTwo t) o := by
  cases o with
  | none => simp [optNum, optC]
  | some e => simp [optNum, optC, zetaPow, hz]

/-- The value of a product of number codes is the product of their values. -/
theorem foldr_mul_val (y : ℕ → ℝ) (f : ℕ → NumC) :
    ∀ l : List ℕ, NumC.val y (l.foldr (fun p acc => NumC.mul (f p) acc) (NumC.ofInt 1)) =
      (l.map fun p => NumC.val y (f p)).prod
  | [] => by simp
  | p :: l => by simp [foldr_mul_val y f l]

/-- **An entry of a replicated primitive state** at a point where `zetaN t` is `ζ` is the product over the
replica positions of the generator's weighted value at the colour list with that number. -/
theorem oentry_val {y : ℕ → ℝ} (cc : CycCode) (hz : NumC.val y (zetaN cc.1) = zetaTwo cc.1)
    [NeZero cc.2.2.1] (d : ℕ) (g : OGen) (idx : ℕ) :
    NumC.val y (oentry cc d g idx) =
      ∏ p : Fin d, optC (zetaTwo cc.1) (digitVal (2 ^ cc.1) p (ogVal (2 ^ cc.1) cc.2.2.2.1 g
        (((dec (C := Fin d → Fin cc.2.2.1) g.len idx).map (· p)).map Fin.val))) := by
  rw [oentry, foldr_mul_val, OrdPal.prod_range_fin]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [optNum_val hz, OrdPal.classAt_eq p]
  simp [Function.comp_def]

/-- **The replicated primitive state of a generator** on replicated colours: the product over the replica
positions of the weighted values at the colours of each position. -/
def ogState (cc : CycCode) (d : ℕ) (g : OGen) (ys : List (Fin d → Fin cc.2.2.1)) : ℂ :=
  ∏ p : Fin d, optC (zetaTwo cc.1) (digitVal (2 ^ cc.1) p (ogVal (2 ^ cc.1) cc.2.2.2.1 g ((ys.map (· p)).map Fin.val)))

/-- The digit weight of the sorted data is positive. -/
theorem sortedWeight_pos (p : ℕ) : 0 < sortedWeight p := by
  unfold sortedWeight
  split_ifs <;> norm_num

/-- **A weighted value is the power of the value** (Lemma 41.2: on roots of unity and zero the twist `σ_a` is the
`a`-th power): at the position `p`, the value of the weighted exponent is the `λ_p`-th power of the value. -/
theorem optC_digitVal (t p : ℕ) (o : Option ℕ) :
    optC (zetaTwo t) (digitVal (2 ^ t) p o) = optC (zetaTwo t) o ^ sortedWeight p := by
  cases o with
  | none => simp [digitVal, optC, zero_pow (sortedWeight_pos p).ne']
  | some e =>
    simp only [digitVal, Option.map_some, optC]
    rw [pow_mod_of_pow_eq_one (zetaTwo_pow t), ← pow_mul, Nat.mul_comm]

/-- **The literal slots of the palette are the flat matrices of the replicated primitive states**
(colours of a letter numbered by `replicaNum`), at any point where `zetaN t` is `ζ`. -/
theorem oddPalState_lit {y : ℕ → ℝ} (cc : CycCode) (hz : NumC.val y (zetaN cc.1) = zetaTwo cc.1)
    [NeZero cc.2.2.1] (g : OGen) (idx j : ℕ)
    (hidx : idx < (oddPalState cc g).1) (hj : j < (oddPalState cc g).2.1) :
    NumC.val y (Shape.lnum (oddPalState cc g).2.2 idx j) =
      flat (C := Fin (repDeg cc) → Fin cc.2.2.1) g.len 0 (fun ys _ => ogState cc (repDeg cc) g ys) idx j := by
  simp only [oddPalState] at hidx hj
  obtain rfl : j = 0 := by omega
  have hq : Fintype.card (Fin (repDeg cc) → Fin cc.2.2.1) ^ g.len = cc.2.2.1 ^ (repDeg cc * g.len) := by
    rw [OrdPal.card_rep, ← pow_mul]
  have hget : ((List.range (cc.2.2.1 ^ (repDeg cc * g.len))).map
      fun idx => [oentry cc (repDeg cc) g idx]).getD idx [] = [oentry cc (repDeg cc) g idx] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx)]
    simp
  simp only [flat, hq, hidx, pow_zero, Nat.lt_one_iff, and_self, ↓reduceIte, oddPalState, Shape.lnum, hget,
    List.getD_cons_zero]
  rw [oentry_val cc hz]
  rfl

/-! ### The replicated primitive states of the generators -/

section States

variable (cc : CycCode) (d : ℕ)

/-- The state of a cup generator on a pair of colours is the pair delta with unit weights. -/
theorem ogState_cup (s : Bool) (u : ℕ) (a b : Fin d → Fin cc.2.2.1) :
    ogState cc d (.cup s u) [a, b] = pairD (fun _ : Fin d → Fin cc.2.2.1 => (1 : ℂ)) [a, b] := by
  have h := OrdPal.prod_ite_eq a b
  simp only [ogState, optC_digitVal, List.map_cons, List.map_nil, ogVal, Fin.val_inj]
  rw [pairD]
  rw [← h]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp [optC, zero_pow (sortedWeight_pos (p : ℕ)).ne']

/-- The state of the unit generator on a colour is the single delta with unit weight. -/
theorem ogState_unit (a : Fin d → Fin cc.2.2.1) :
    ogState cc d .unit [a] = single (fun _ : Fin d → Fin cc.2.2.1 => (1 : ℂ)) [a] := by
  simp only [ogState, optC_digitVal]
  simp [ogVal, optC, single]

/-- The state of a product generator on three colours is the product tensor with unit weights. -/
theorem ogState_prod (s : Bool) (u u' : ℕ) (a b c : Fin d → Fin cc.2.2.1) :
    ogState cc d (.prod s u u') [a, b, c] =
      prodT (fun _ : Fin d → Fin cc.2.2.1 => (1 : ℂ)) [c] [b, a] := by
  have h := OrdPal.prod_ite_and b a c (fun _ => (1 : ℂ))
  simp only [Finset.prod_const_one] at h
  simp only [ogState, optC_digitVal, List.map_cons, List.map_nil, ogVal, Fin.val_inj, prodT]
  rw [← h]
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp_all [optC, zero_pow (sortedWeight_pos (p : ℕ)).ne']

/-- **The replicated value of a pattern**: digit `p` reads the `λ_p`-th power of the value. -/
def repPat (f : Pat) (a : Fin d → Fin cc.2.2.1) : ℂ := ∏ p : Fin d, patVal (zetaTwo cc.1) f (a p) ^ sortedWeight p

/-- **The replicated edge** `C`: `∏_p (ζ^{cExp(a_p, b_p)})^{λ_p}`. -/
def repEdge (a b : Fin d → Fin cc.2.2.1) : ℂ :=
  ∏ p : Fin d, (zetaTwo cc.1 ^ ((cc.2.2.2.1.getD (a p) []).getD (b p) 0)) ^ sortedWeight p

/-- The power `ζ^((2^t - e mod 2^t) mod 2^t)` of `ζ = exp(2πi/2^t)` is the conjugate of `ζ^e`. -/
theorem zetaTwo_conj_pow (t e : ℕ) :
    zetaTwo t ^ ((2 ^ t - e % 2 ^ t) % 2 ^ t) = star (zetaTwo t ^ e) := by
  have hpos : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hM : zetaTwo t ^ (2 ^ t) = 1 := zetaTwo_pow t
  have hns : Complex.normSq (zetaTwo t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, zetaTwo_eq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hst : star (zetaTwo t ^ e) = (zetaTwo t ^ e)⁻¹ := by
    rw [Complex.inv_def, map_pow Complex.normSq, hns, one_pow, inv_one, Complex.ofReal_one, mul_one]
    rfl
  rw [hst]
  refine eq_inv_of_mul_eq_one_left ?_
  have hr : e % 2 ^ t < 2 ^ t := Nat.mod_lt _ hpos
  have hmod : ((2 ^ t - e % 2 ^ t) % 2 ^ t + e) % 2 ^ t = 0 := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod, Nat.sub_add_cancel hr.le, Nat.mod_self]
  rw [← pow_add, ← pow_mod_of_pow_eq_one hM, hmod, pow_zero]

/-- The conjugate replicated value of a pattern. -/
def repPatC (f : Pat) (a : Fin d → Fin cc.2.2.1) : ℂ := star (repPat cc d f a)

/-- **A coupon reads its replicated field** (Section 44: a closed internal placement reads `f`). -/
theorem ogState_coupon (s : Bool) (u : ℕ) (f : Pat) (a : Fin d → Fin cc.2.2.1) :
    ogState cc d (.coupon s u f) [a] = single (repPat cc d f) [a] := by
  simp only [ogState, optC_digitVal, List.map_cons, List.map_nil, ogVal, single, repPat]
  refine Finset.prod_congr rfl fun p _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  unfold patVal
  cases (f.getD (a p) none) <;> rfl

/-- **The edge on `V_{L,1} V_{R,1}`**: the replicated `C` at `(a, b)` (Section 44: a completed edge reads
`H/√q`, here the unnormalized core). -/
theorem ogState_edgeLR (a b : Fin d → Fin cc.2.2.1) :
    ogState cc d .edgeLR [a, b] = repEdge cc d a b := by
  simp only [ogState, optC_digitVal, repEdge]
  simp only [List.map_cons, List.map_nil, ogVal, optC]

/-- The edge on `V_{R,1} V_{L,1}`, read at `[a, b]` as the replicated `C` at `(b, a)`. -/
theorem ogState_edgeRL (a b : Fin d → Fin cc.2.2.1) :
    ogState cc d .edgeRL [a, b] = repEdge cc d b a := by
  simp only [ogState, optC_digitVal, repEdge]
  simp only [List.map_cons, List.map_nil, ogVal, optC]

/-- **The conjugate edge on the dual charges `V_{R,-1} V_{L,-1}`**: the conjugate of the replicated `C` at
`(a, b)`, read at `[b, a]` (Section 44: conjugation reverses every charge). -/
theorem ogState_edgeLRd (a b : Fin d → Fin cc.2.2.1) :
    ogState cc d .edgeLRd [b, a] = star (repEdge cc d a b) := by
  simp only [ogState, optC_digitVal, repEdge, star_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [List.map_cons, List.map_nil, ogVal, optC]
  rw [zetaTwo_conj_pow, ← star_pow]

/-- The conjugate edge on the dual charges `V_{L,-1} V_{R,-1}`: the conjugate of the replicated `C` at
`(a, b)`. -/
theorem ogState_edgeRLd (a b : Fin d → Fin cc.2.2.1) :
    ogState cc d .edgeRLd [a, b] = star (repEdge cc d a b) := by
  simp only [ogState, optC_digitVal, repEdge, star_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [List.map_cons, List.map_nil, ogVal, optC]
  rw [zetaTwo_conj_pow, ← star_pow]

end States

end SymPlGH.Decision.Compile.Bal.OddPal
