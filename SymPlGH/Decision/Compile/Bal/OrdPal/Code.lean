module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Gen
public import SymPlGH.Decision.Compile.Bal.OrdPal.Period
public import SymPlGH.Decision.Branch.Tests
public import SymPlGH.Decision.Arithmetic.Torsion
public import SymPlGH.Decision.Arithmetic.Degree
public import SymPlGH.Decision.Compile.Bal.RowsSpec
public import SymPlGH.Decision.Arithmetic.MixedUnit

/-!
# The ordinary palette computed from a code

Section 43 (the parity palette of Section 17 on `A, X`, with `n` read modulo `l`; all entries of this palette and
of the normalized lift belong to `ℚ(ζ_l)`), Section 6 (the twin lift and its
moments) and Lemma 41.2 (the mixed replica: each colour is replaced by a `d`-tuple and each generator by the
grouped product `⊗_i σ_{λ_i}(G)`, with the exponents `λ` of the period `N = l`).

From a sheet code `c` (rows `x`, entries `M x y`):

* the classes are the twin classes of the rows (`twinB`, the test `sameB` of `Branch/Tests`), the
  representative `rep C` of a class is its least row, and `k = nCls c` is the number of classes;
* the twin lift is read in the field of the code: `c₀ = M(r₀, r₀)`, `α_x = M(x, r₀) / M(r_{C(x)}, r₀)`,
  `H'(C, D) = M(r_C, r_D) / c₀` (`alphaN`, `hN`);
* the period is `l = 2 · torsionExp (degBound ds)` (`ordL`): every root of unity of the field of the
  code has `l / 2`-th power one (`Arithmetic/Torsion`), so no search for an order is needed;
* the replica has `d = ordDeg c` digits, the prefix of the mixed list of `l` and the distinguished digit; digit `t`
  reads the phases at the exponent `λ_t = ordExp c t` (`mixedList`): `α_x ↦ α_x^a`, `H' ↦ H'^a` on the roots of unity
  of the field, which is the twist `σ_a` there;
* the palette at exponent `a` is read in the gauge of the odd sort in which it has entries in that field (`PalData` of
  `OrdPal/Gen`): the edge `H'^a`, the factor `m_C = conj H'(C, C)^a` of the product `X X → A`, the weights
  `w n C = (H'(C, C)^a)^((n+1)/2) Σ_{x ∈ C} (α_x^a)^n` for `n < l` (`mN`, `wN`); the scale `c₀`, the completed
  moments and general entries are never powered;
* the generators are numbered (`genOf`): the four products, `η`, the edge, the two identities and the
  weights; the palette (`ordPal`) lists, for each generator and for its adjoint (entries `2 i` and
  `2 i + 1`), its primitive state `σ_g` of Theorem 43.4 in the mixed replica of `ordDeg c` digits, as a column on the
  replicated letters, the replicated colours of a letter numbered by their class digits, most significant first,
  digit `t` read at the exponent `ordExp c t` (`entryN`).

The coordinate pairs of the linear tests are those of the mixed tests, `mixedPairs (nCls c) (mixedPrefix (ordL c))`.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.Arithmetic

/-! ### The twin lift in the field of the code -/

/-- Twin rows. -/
def twinB (c : SheetCode) (x y : ℕ) : Bool := sameB c.vars c.entry c.cols x y

/-- The representatives of the classes: the rows with no earlier twin. -/
def reps (c : SheetCode) : List ℕ :=
  (List.range c.rows).filter fun x => (List.range x).all fun y => !twinB c y x

/-- The number of classes. -/
def nCls (c : SheetCode) : ℕ := (reps c).length

/-- The representative of a class. -/
def rep (c : SheetCode) (C : ℕ) : ℕ := (reps c).getD C 0

/-- The class of a row: the first class whose representative is its twin. -/
def clsN (c : SheetCode) (x : ℕ) : ℕ :=
  (List.range (nCls c)).foldr (fun C acc => if twinB c x (rep c C) then C else acc) (nCls c)

/-- **The period of the palette** at a period function `pf`. -/
def ordLAt (c : SheetCode) : ℕ := pf.per c

/-- **The period of the procedure**, `l = 2 · torsionExp (degBound ds)` (`codePeriod`). -/
abbrev ordL := @ordLAt codePeriod

/-- The period of the procedure, unfolded. -/
theorem ordL_def (c : SheetCode) : ordL c = 2 * torsionExp (degBound c.vars) := rfl

/-- The period of a period function is even and at least `2`. -/
theorem ordLAt_even_one_lt (c : SheetCode) : ordLAt pf c % 2 = 0 ∧ 1 < ordLAt pf c := ⟨pf.even c, pf.one_lt c⟩

/-- The period passes the test of a period on the code, or it is the period of the procedure. -/
theorem ordLAt_cases (c : SheetCode) : periodB c (ordLAt pf c) = true ∨ ordLAt pf c = ordL c := pf.valid c

/-- **The number of digits of the mixed replica** (Lemma 41.2): the prefix of the mixed list of the period and
the distinguished digit. -/
def ordDegAt (c : SheetCode) : ℕ := mixedPrefix (ordLAt pf c) + 1

/-- `ordDegAt` at the period of the procedure. -/
abbrev ordDeg := @ordDegAt codePeriod

/-- **The exponent of the digit `t` of the mixed replica** (Lemma 41.2): the `t`-th entry of the mixed list of the
period. -/
def ordExpAt (c : SheetCode) (t : ℕ) : ℕ := (mixedList (ordLAt pf c)).getD t 1

/-- `ordExpAt` at the period of the procedure. -/
abbrev ordExp := @ordExpAt codePeriod

/-- The scale `c₀ = M(r₀, r₀)`. -/
def c0N (c : SheetCode) : NumC := c.entry (rep c 0) (rep c 0)

/-- The phase `α_x = M(x, r₀) / M(r_{C(x)}, r₀)`. -/
def alphaN (c : SheetCode) (x : ℕ) : NumC :=
  NumC.mul (c.entry x (rep c 0)) (NumC.inv (c.entry (rep c (clsN c x)) (rep c 0)))

/-- The core `H'(C, D) = M(r_C, r_D) / c₀`. -/
def hN (c : SheetCode) (C D : ℕ) : NumC := NumC.mul (c.entry (rep c C) (rep c D)) (NumC.inv (c0N c))

/-- The factor `m_C = conj H'(C, C)^a` of the product `X X → A` at the exponent `a`. -/
def mN (c : SheetCode) (a C : ℕ) : NumC := NumC.conj (NumC.npow (hN c C C) a)

/-- The class moment `W_C(n) = Σ_{x ∈ C} (α_x^a)^n` at the exponent `a`. -/
def momN (c : SheetCode) (a n C : ℕ) : NumC :=
  sumC (((List.range c.rows).filter fun x => twinB c x (rep c C)).map fun x =>
    NumC.npow (NumC.npow (alphaN c x) a) n)

/-- The gauged weight `w n C = (H'(C, C)^a)^((n+1)/2) W_C(n)` at the exponent `a`. -/
def wN (c : SheetCode) (a n C : ℕ) : NumC :=
  NumC.mul (NumC.npow (NumC.npow (hN c C C) a) ((n + 1) / 2)) (momN c a n C)

/-! ### The generators by number -/

/-- **The generator with a given number**: `0, …, 3` the products `μ_(r,s)` with `r = i / 2`,
`s = i % 2`, then `η`, the edge, the identities of `A` and `X`, and the weights `W'(n)` at `8 + n`. -/
def genOf (i : ℕ) : Gen :=
  if i < 4 then .mu (decide (i / 2 = 1)) (decide (i % 2 = 1))
  else if i = 4 then .eta
  else if i = 5 then .edge
  else if i = 6 then .id false
  else if i = 7 then .id true
  else .wt (i - 8)

/-- The class value one. -/
def oneN : NumC := NumC.ofInt 1

/-- The class value zero. -/
def zeroN : NumC := NumC.ofInt 0

/-- All entries of a list equal to its first. -/
def allEqB (L : List ℕ) : Bool := L.all fun a => decide (a = L.getD 0 0)

/-- **The class tensor of the generator numbered `i`** at a code and an exponent (targets `y`, sources `x`). -/
def tensN (c : SheetCode) (a i : ℕ) (y x : List ℕ) : NumC :=
  if i < 4 then (if allEqB (x ++ y) then (if i = 3 then mN c a (y.getD 0 0) else oneN) else zeroN)
  else if i = 4 then oneN
  else if i = 5 then NumC.npow (hN c (y.getD 0 0) (y.getD 1 0)) a
  else if i < 8 then (if allEqB (x ++ y) then oneN else zeroN)
  else wN c a (i - 8) (y.getD 0 0)

/-- The sorts of the source of the generator numbered `i`. -/
def srcB (i : ℕ) : List Bool :=
  if i < 4 then [decide (i / 2 = 1), decide (i % 2 = 1)]
  else if i = 6 then [false] else if i = 7 then [true] else []

/-- The number of target letters of the generator numbered `i`. -/
def tgtLen (i : ℕ) : ℕ := if i = 5 then 2 else 1

/-- The sorts of the target of the generator numbered `i`. -/
def tgtB (i : ℕ) : List Bool :=
  if i < 4 then [xor (decide (i / 2 = 1)) (decide (i % 2 = 1))]
  else if i = 4 then [false] else if i = 5 then [true, true] else if i = 6 then [false]
  else if i = 7 then [true] else [decide ((i - 8) % 2 = 1)]

/-- The sorts of the source of the palette entry numbered `j`: the generator `j / 2`, adjoint when
`j` is odd. -/
def srcSA (j : ℕ) : List Bool := if j % 2 = 1 then tgtB (j / 2) else srcB (j / 2)

/-- The class tensor of the palette entry numbered `j` at an exponent. -/
def tensAN (c : SheetCode) (a j : ℕ) (y x : List ℕ) : NumC :=
  if j % 2 = 1 then NumC.conj (tensN c a (j / 2) x y) else tensN c a (j / 2) y x

/-- The cup coefficient of a sort at an exponent. -/
def cwN (c : SheetCode) (a : ℕ) (s : Bool) (C : ℕ) : NumC := if s then NumC.npow (hN c C C) a else oneN

/-- The product of the cup coefficients at an exponent. -/
def cwLN (c : SheetCode) (a : ℕ) (ss : List Bool) (cs : List ℕ) : NumC :=
  (List.zipWith (cwN c a) ss cs).foldr NumC.mul oneN

/-- **The primitive state of the palette entry numbered `j`** at an exponent, on class lists (reversed source,
target). -/
def sigmaN (c : SheetCode) (a j : ℕ) (ys : List ℕ) : NumC :=
  NumC.mul (tensAN c a j (ys.drop (srcSA j).length) (ys.take (srcSA j).length).reverse)
    (cwLN c a (srcSA j) (ys.take (srcSA j).length).reverse)

/-- The source of generator `i` is read by `srcB`. -/
theorem srcB_eq (i : ℕ) : srcB i = (genOf i).src := by
  unfold srcB genOf
  split_ifs <;> first | rfl | omega

/-- The listed target length of generator `i` is the length of its target. -/
theorem tgtLen_eq (i : ℕ) : tgtLen i = (genOf i).tgt.length := by
  unfold tgtLen genOf
  split_ifs <;> first | rfl | omega

/-- The target of generator `i` is read by `tgtB`. -/
theorem tgtB_eq (i : ℕ) : tgtB i = (genOf i).tgt := by
  unfold tgtB genOf
  split_ifs <;> rfl

/-- The source sort list of slot `j` is that of generator `j / 2`, adjoint when `j` is odd. -/
theorem srcSA_eq (j : ℕ) : srcSA j = (genOf (j / 2)).srcA (decide (j % 2 = 1)) := by
  unfold srcSA Gen.srcA
  by_cases h : j % 2 = 1 <;> simp [h, srcB_eq, tgtB_eq]

/-! ### The replicated palette -/

/-- The number of letters of the primitive state of the palette entry numbered `j`. -/
def lenI (j : ℕ) : ℕ := (srcB (j / 2)).length + tgtLen (j / 2)

/-- The length `lenI j` is the total length of the source and target sort lists of slot `j`. -/
theorem lenI_eq (j : ℕ) : lenI j = ((genOf (j / 2)).srcA (decide (j % 2 = 1))).length +
    ((genOf (j / 2)).tgtA (decide (j % 2 = 1))).length := by
  unfold lenI Gen.srcA Gen.tgtA
  by_cases h : j % 2 = 1 <;> simp [h, srcB_eq, tgtLen_eq, Nat.add_comm]

/-- The digit at position `p` (most significant first) of `i` written with `L` digits in base `k`. -/
def digitN (k L i p : ℕ) : ℕ := i / k ^ (L - 1 - p) % k

/-- The classes at replica position `t` of the `len` letters of the index `i`. -/
def classAt (k d len i t : ℕ) : List ℕ := (List.range len).map fun j => digitN k (len * d) i (j * d + t)

/-- **An entry of a replicated primitive state**: the product over the `d` replica positions, position `t` read at the
exponent `ordExp c t`. -/
def entryNAt (c : SheetCode) (d k i idx : ℕ) : NumC :=
  (List.range d).foldr (fun t acc => NumC.mul (sigmaN c (ordExpAt pf c t) i (classAt k d (lenI i) idx t)) acc) oneN

/-- `entryNAt` at the period of the procedure. -/
abbrev entryN := @entryNAt codePeriod

/-- **The replicated primitive state of the generator numbered `i`** as a literal column, in the mixed replica of
`ordDeg c` digits. -/
def palStateAt (c : SheetCode) (i : ℕ) : ℕ × ℕ × List (List NumC) :=
  ((nCls c) ^ (ordDegAt pf c * lenI i), 1,
    (List.range ((nCls c) ^ (ordDegAt pf c * lenI i))).map fun idx => [entryNAt pf c (ordDegAt pf c) (nCls c) i idx])

/-- `palStateAt` at the period of the procedure. -/
abbrev palState := @palStateAt codePeriod

/-- **The ordinary palette** (for Theorem 43.4) of a code. -/
def ordPalAt (c : SheetCode) : Pal := (List.range (2 * (ordLAt pf c + 8))).map (palStateAt pf c)

/-- `ordPalAt` at the period of the procedure. -/
abbrev ordPal := @ordPalAt codePeriod

end SymPlGH.Decision.Compile.Bal.OrdPal
