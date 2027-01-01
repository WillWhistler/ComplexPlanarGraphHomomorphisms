module

public import SymPlGH.Decision.Branch.CycSat
public import SymPlGH.Decision.Branch.PrimCert
public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Decision.Rational
public import SymPlGH.Decision.Wire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cyclic datum of Lemma 45.1 from a certificate

Lemma 45.1 (the cyclic datum `D` with edge `C`, both moduli and both indices equal to `h₂`) and Lemma 15.5
(the decision algorithm lists all nonzero fields of legal residue `1 mod d_s` on either shore, transposing for
a row field, and prefers the first for which the field or its image under the normalized source has full
support, otherwise the first).

All values of the datum lie in `{0} ∪ μ_M`, `M = 2^t`, and are stored by exponents of `ζ_M`. The
grades are read modulo `g = gcd(gradeOrder, M)`, `gradeOrder = gcd(couponExponent, period)` (`gradeMod`),
the order of the grades of the induced palette. From the exponents `cExp` of the edge `C` (an `n × n`
table) and the two-power factors `f_j` of the moments of both shores (`moments`, indexed by shore, rows
first, and degree `j` below the period), the datum (`cycData`) is: the edge, on each shore the saturation
of the pairs `(j mod g, f_j)` (`saturate`), and the unit-charge field of Lemma 15.5 (`unitField`), found
with an exact zero test in `ℤ[ζ_M]` (`cycZero`). A moment that vanishes identically gives the pair
`(j mod g, 0)`: the zero field is a field of the datum at that grade (its tables are zero). Everything is integer arithmetic, written as programs of the embedded language,
so `cycData` is primitive recursive (`cycData_primrec`).
-/

namespace SymPlGH.Decision.Branch

open SymPlGH.Algorithm.Language Expr

/-- **The cyclic datum as exponent data**: `(t, g, n, edge exponents, row pairs, column pairs,
unit-charge field)`, with `g` the modulus of the grades; the unit field is `(transposed, index in the
list of that shore)`, with `transposed = true` for a row field. -/
abbrev CycCode := ℕ × ℕ × ℕ × List (List ℕ) × List (ℕ × Pat) × List (ℕ × Pat) × Option (Bool × ℕ)

/-! ### Specification -/

/-- The number of exponents `≡ k mod M`. -/
def countMod (M k : ℕ) (es : List ℕ) : ℕ :=
  es.foldl (fun c e => bif decide (e % M = k) then c + 1 else c) 0

/-- **Exact vanishing of `∑ ζ_M^{e_i}` for `M` a power of two**: with `ζ^{M/2} = -1` the powers below
`M/2` are a basis, so the sum vanishes iff the counts at `k` and `k + M/2` agree for every `k < M/2`;
for `M = 1` the sum is the count. -/
def cycZero (M : ℕ) (es : List ℕ) : Bool :=
  bif decide (M < 2) then decide (es.length = 0)
  else (List.range (M / 2)).all fun k => decide (countMod M k es = countMod M (k + M / 2) es)

/-- The exponents of the nonzero terms of `(H w)(x) = ∑_y ζ^{H(x,y)} w(y)` (`transposed = false`) or of
`∑_y ζ^{H(y,x)} w(y)` (`transposed = true`). -/
def imageTerms (n : ℕ) (cExp : List (List ℕ)) (transposed : Bool) (w : Pat) (x : ℕ) : List ℕ :=
  (List.range n).foldl (fun acc y => Option.casesOn (motive := fun _ => List ℕ) (w.getD y none) acc
    fun e => acc ++ [e + bif transposed then (cExp.getD y []).getD x 0 else (cExp.getD x []).getD y 0]) []

/-- A function with full support on the `n` labels. -/
def fullSupport (n : ℕ) (w : Pat) : Bool :=
  (List.range n).all fun x => Option.casesOn (motive := fun _ => Bool) (w.getD x none) false fun _ => true

/-- The image under the source has full support. -/
def imageFull (M n : ℕ) (cExp : List (List ℕ)) (transposed : Bool) (w : Pat) : Bool :=
  (List.range n).all fun x => !cycZero M (imageTerms n cExp transposed w x)

/-- A function vanishing everywhere. -/
def patZero (w : Pat) : Bool := w.all fun v => Option.casesOn (motive := fun _ => Bool) v true fun _ => false

/-- The nonzero fields of residue `1 mod g` of one shore, with the flag and their index. -/
def shoreCands (M : ℕ) (tr : Bool) (L : List (ℕ × Pat)) : List (Bool × ℕ × Pat) :=
  (List.range L.length).foldl (fun acc i =>
    bif decide ((L.getD i (0, [])).1 % M = 1 % M) && !patZero (L.getD i (0, [])).2
    then acc ++ [(tr, i, (L.getD i (0, [])).2)] else acc) []

/-- The candidates of the unit field, columns first. -/
def unitCandidates (M : ℕ) (left right : List (ℕ × Pat)) : List (Bool × ℕ × Pat) :=
  shoreCands M false right ++ shoreCands M true left

/-- The first candidate with full support or full image support. -/
def firstGood (M n : ℕ) (cExp : List (List ℕ)) (cs : List (Bool × ℕ × Pat)) : Option (Bool × ℕ × Pat) :=
  cs.foldl (fun acc c => Option.casesOn (motive := fun _ => Option (Bool × ℕ × Pat)) acc
    (bif fullSupport n c.2.2 || imageFull M n cExp c.1 c.2.2 then some c else none) some) none

/-- **The unit-charge field of Lemma 15.5**: the first candidate with full support or full image
support, otherwise the first candidate. -/
def unitField (g M n : ℕ) (cExp : List (List ℕ)) (left right : List (ℕ × Pat)) : Option (Bool × ℕ) :=
  Option.casesOn (motive := fun _ => Option (Bool × ℕ)) (firstGood M n cExp (unitCandidates g left right))
    (List.casesOn (motive := fun _ => Option (Bool × ℕ)) (unitCandidates g left right) none
      fun c _ => some (c.1, c.2.1))
    fun c => some (c.1, c.2.1)

/-- The generators of one shore: the pairs `(j mod g, f_j)` for the degrees `j` below the period, with the
zero function (the empty pattern) at a moment that vanishes identically. -/
def shoreGens (g per : ℕ) (ms : List (Option Pat)) : List (ℕ × Pat) :=
  (List.range per).map fun j => (j % g, (ms.getD j none).getD [])

/-- The modulus of the grades: `gcd(gcd(couponExponent, period), 2^t)`. -/
def gradeMod (coupon per t : ℕ) : ℕ := Nat.gcd (Nat.gcd coupon per) (2 ^ t)

/-- The saturated pairs of one shore. -/
def satShore (g t n per : ℕ) (ms : List (Option Pat)) : List (ℕ × Pat) :=
  saturate g (2 ^ t) n (shoreGens g per ms)

/-- **The cyclic datum of Lemma 45.1 from exponent data.** -/
def cycData (coupon per t n : ℕ) (cExp : List (List ℕ)) (moments : List (List (Option Pat))) : CycCode :=
  (t, gradeMod coupon per t, n, cExp, satShore (gradeMod coupon per t) t n per (moments.getD 0 []),
    satShore (gradeMod coupon per t) t n per (moments.getD 1 []),
    unitField (gradeMod coupon per t) (2 ^ t) n cExp (satShore (gradeMod coupon per t) t n per (moments.getD 0 []))
      (satShore (gradeMod coupon per t) t n per (moments.getD 1 [])))

/-! ### Programs -/

variable {Γ : List Ty}

/-- The language type of candidates: a flag, a number and a pattern. -/
abbrev candTy : Ty := .prod .bool (.prod .nat patTy)

/-- `a % b`. -/
def modE (a b : Expr Γ .nat) : Expr Γ .nat := prim₂ (α := .nat) (β := .nat) (τ := .nat) (· % ·) Primrec.nat_mod a b

/-- `a / b`. -/
def divE (a b : Expr Γ .nat) : Expr Γ .nat := prim₂ (α := .nat) (β := .nat) (τ := .nat) (· / ·) Primrec.nat_div a b

/-- The program `modE` evaluates to `(a.eval env : ℕ) % b.eval env`. -/
@[simp] theorem eval_modE (a b : Expr Γ .nat) (env : Env Γ) :
    (modE a b).eval env = (a.eval env : ℕ) % b.eval env := rfl

/-- The program `divE` evaluates to `(a.eval env : ℕ) / b.eval env`. -/
@[simp] theorem eval_divE (a b : Expr Γ .nat) (env : Env Γ) :
    (divE a b).eval env = (a.eval env : ℕ) / b.eval env := rfl

/-- `countMod` on `(M, k, es)`. -/
def countModProg : Expr [.prod .nat (.prod .nat (.list .nat))] .nat :=
  Expr.fold (snd (snd v0)) (.const 0)
    (Expr.cond (natEq (modE v0 (fst v2)) (fst (snd v2))) (natAdd v1 (.const 1)) v1)

/-- `countMod` is primitive recursive as a function of the tuple of its arguments. -/
theorem countMod_primrec : Primrec fun x : ℕ × ℕ × List ℕ => countMod x.1 x.2.1 x.2.2 :=
  (primrec_closed countModProg rfl).of_eq fun _ => rfl

/-- `countMod M k es`. -/
def countModE (M k : Expr Γ .nat) (es : Expr Γ (.list .nat)) : Expr Γ .nat :=
  .prim (σ := .prod .nat (.prod .nat (.list .nat))) (τ := .nat) (fun x => countMod x.1 x.2.1 x.2.2)
    countMod_primrec (Expr.pair M (Expr.pair k es))

/-- The program `countModE` evaluates to `countMod (M.eval env) (k.eval env) (es.eval env)`. -/
@[simp] theorem eval_countModE (M k : Expr Γ .nat) (es : Expr Γ (.list .nat)) (env : Env Γ) :
    (countModE M k es).eval env = countMod (M.eval env) (k.eval env) (es.eval env) := rfl

/-- `cycZero` on `(M, es)`. -/
def cycZeroProg : Expr [.prod .nat (.list .nat)] .bool :=
  Expr.cond (natLt (fst v0) (.const 2)) (natEq (length (snd v0)) (.const 0))
    (forallLt (divE (fst v0) (.const 2))
      (natEq (countModE (fst v1) v0 (snd v1)) (countModE (fst v1) (natAdd v0 (divE (fst v1) (.const 2))) (snd v1))))

/-- `cycZero` is primitive recursive as a function of the tuple of its arguments. -/
theorem cycZero_primrec : Primrec fun x : ℕ × List ℕ => cycZero x.1 x.2 :=
  (primrec_closed cycZeroProg rfl).of_eq fun x => by
    simp only [cycZeroProg, cycZero, eval_cond, eval_natLt, eval_fst, eval_snd, eval_v0, eval_v1,
      eval_const, eval_natEq, eval_length, eval_forallLt, eval_divE, eval_countModE, eval_natAdd]
    rfl

/-- `cycZero M es`. -/
def cycZeroE (M : Expr Γ .nat) (es : Expr Γ (.list .nat)) : Expr Γ .bool :=
  .prim (σ := .prod .nat (.list .nat)) (τ := .bool) (fun x => cycZero x.1 x.2) cycZero_primrec (Expr.pair M es)

/-- The language type of the inputs of the image computation. -/
abbrev imgInTy : Ty := .prod .nat (.prod (.list (.list .nat)) (.prod .bool (.prod patTy .nat)))

/-- `imageTerms` on `(n, cExp, tr, w, x)`. -/
def imageTermsProg : Expr [imgInTy] (.list .nat) :=
  Expr.fold (range (fst v0)) (.const [])
    (Expr.optCase (getD (fst (snd (snd (snd v2)))) v0 none) v1
      (concat v2 (natAdd v0 (Expr.cond (fst (snd (snd v3)))
        (getD (getD (fst (snd v3)) v1 []) (snd (snd (snd (snd v3)))) 0)
        (getD (getD (fst (snd v3)) (snd (snd (snd (snd v3)))) []) v1 0)))))

/-- `imageTerms` is primitive recursive as a function of the tuple of its arguments. -/
theorem imageTerms_primrec : Primrec fun x : imgInTy.denote =>
    imageTerms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (primrec_closed imageTermsProg rfl).of_eq fun _ => rfl

/-- `fullSupport` on `(n, w)`. -/
def fullSupportProg : Expr [.prod .nat patTy] .bool :=
  forallLt (fst v0) (Expr.optCase (getD (snd v1) v0 none) (.const false) (.const true))

/-- `fullSupport` is primitive recursive as a function of the tuple of its arguments. -/
theorem fullSupport_primrec : Primrec fun x : ℕ × Pat => fullSupport x.1 x.2 :=
  (primrec_closed fullSupportProg rfl).of_eq fun x => by
    simp only [fullSupportProg, eval_forallLt, eval_optCase, eval_getD, eval_snd, eval_fst, eval_v0, eval_v1,
      eval_const]
    rfl

/-- The language type of the inputs of the image-function computation. -/
abbrev imfInTy : Ty := .prod .nat (.prod .nat (.prod (.list (.list .nat)) (.prod .bool patTy)))

/-- `imageFull` on `(M, n, cExp, tr, w)`. -/
def imageFullProg : Expr [imfInTy] .bool :=
  forallLt (fst (snd v0)) (not (cycZeroE (fst v1)
    (.prim (σ := imgInTy) (τ := .list .nat) (fun x => imageTerms x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      imageTerms_primrec
      (Expr.pair (fst (snd v1)) (Expr.pair (fst (snd (snd v1))) (Expr.pair (fst (snd (snd (snd v1))))
        (Expr.pair (snd (snd (snd (snd v1)))) v0)))))))

/-- `imageFull` is primitive recursive as a function of the tuple of its arguments. -/
theorem imageFull_primrec : Primrec fun x : imfInTy.denote =>
    imageFull x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (primrec_closed imageFullProg rfl).of_eq fun x => by
    simp only [imageFullProg, eval_forallLt, eval_not, eval_fst, eval_snd, eval_v0]
    rfl

/-- `patZero w`. -/
def patZeroProg : Expr [patTy] .bool :=
  all v0 (Expr.optCase v0 (.const true) (.const false))

/-- The function `patZero` is primitive recursive. -/
theorem patZero_primrec : Primrec patZero :=
  (primrec_closed patZeroProg rfl).of_eq fun w => by
    simp only [patZeroProg, eval_all, eval_optCase, eval_v0, eval_const]
    rfl

/-- `shoreCands` on `(M, tr, L)`. -/
def shoreCandsProg : Expr [.prod .nat (.prod .bool (.list pairTy))] (.list candTy) :=
  Expr.fold (range (length (snd (snd v0)))) (.const [])
    (Expr.cond (and (natEq (modE (fst (getD (snd (snd v2)) v0 (0, []))) (fst v2)) (modE (.const 1) (fst v2)))
        (not (.prim (σ := patTy) (τ := .bool) patZero patZero_primrec (snd (getD (snd (snd v2)) v0 (0, []))))))
      (concat v1 (Expr.pair (fst (snd v2)) (Expr.pair v0 (snd (getD (snd (snd v2)) v0 (0, []))))))
      v1)

/-- `shoreCands` is primitive recursive as a function of the tuple of its arguments. -/
theorem shoreCands_primrec : Primrec fun x : ℕ × Bool × List (ℕ × Pat) => shoreCands x.1 x.2.1 x.2.2 :=
  (primrec_closed shoreCandsProg rfl).of_eq fun _ => rfl

/-- `unitCandidates` is primitive recursive as a function of the tuple of its arguments. -/
theorem unitCandidates_primrec : Primrec fun x : ℕ × List (ℕ × Pat) × List (ℕ × Pat) =>
    unitCandidates x.1 x.2.1 x.2.2 :=
  Primrec.list_append.comp
    (shoreCands_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.const false)
      (Primrec.snd.comp Primrec.snd))))
    (shoreCands_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.const true)
      (Primrec.fst.comp Primrec.snd))))

/-- The language type of the inputs of the generated-pair computation. -/
abbrev fgInTy : Ty := .prod .nat (.prod .nat (.prod (.list (.list .nat)) (.list candTy)))

/-- `firstGood` on `(M, n, cExp, cs)`. -/
def firstGoodProg : Expr [fgInTy] (.option candTy) :=
  Expr.fold (snd (snd (snd v0))) (.const none)
    (Expr.optCase v1
      (Expr.cond (or (.prim (σ := .prod .nat patTy) (τ := .bool) (fun x => fullSupport x.1 x.2) fullSupport_primrec
            (Expr.pair (fst (snd v2)) (snd (snd v0))))
          (.prim (σ := imfInTy) (τ := .bool) (fun x => imageFull x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
            imageFull_primrec (Expr.pair (fst v2) (Expr.pair (fst (snd v2)) (Expr.pair (fst (snd (snd v2)))
              (Expr.pair (fst v0) (snd (snd v0))))))))
        (some v0) (.const none))
      (some v0))

/-- `firstGood` is primitive recursive as a function of the tuple of its arguments. -/
theorem firstGood_primrec : Primrec fun x : fgInTy.denote => firstGood x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (primrec_closed firstGoodProg rfl).of_eq fun _ => rfl

/-- The language type of the inputs of the union-find computation. -/
abbrev ufInTy : Ty :=
  .prod .nat (.prod .nat (.prod .nat (.prod (.list (.list .nat)) (.prod (.list pairTy) (.list pairTy)))))

/-- `unitField` on `(g, M, n, cExp, left, right)`. -/
def unitFieldProg : Expr [ufInTy] (.option (.prod .bool .nat)) :=
  Expr.let_ (.prim (σ := .prod .nat (.prod (.list pairTy) (.list pairTy))) (τ := .list candTy)
      (fun x => unitCandidates x.1 x.2.1 x.2.2) unitCandidates_primrec
      (Expr.pair (fst v0) (Expr.pair (fst (snd (snd (snd (snd v0))))) (snd (snd (snd (snd (snd v0))))))))
    (Expr.optCase (.prim (σ := fgInTy) (τ := .option candTy) (fun x => firstGood x.1 x.2.1 x.2.2.1 x.2.2.2)
        firstGood_primrec (Expr.pair (fst (snd v1)) (Expr.pair (fst (snd (snd v1)))
          (Expr.pair (fst (snd (snd (snd v1)))) v0))))
      (Expr.listCase v0 (.const none) (some (Expr.pair (fst v0) (fst (snd v0)))))
      (some (Expr.pair (fst v0) (fst (snd v0)))))

/-- `unitField` is primitive recursive as a function of the tuple of its arguments. -/
theorem unitField_primrec : Primrec fun x : ufInTy.denote =>
    unitField x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  (primrec_closed unitFieldProg rfl).of_eq fun _ => rfl

/-- `shoreGens` is primitive recursive as a function of the tuple of its arguments. -/
theorem shoreGens_primrec : Primrec fun x : ℕ × ℕ × List (Option Pat) => shoreGens x.1 x.2.1 x.2.2 := by
  unfold shoreGens
  refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) ?_
  refine Primrec.pair (Primrec.nat_mod.comp Primrec.snd (Primrec.fst.comp Primrec.fst)) ?_
  exact Primrec.option_getD.comp (Primrec.list_getD none |>.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd) (Primrec.const [])

/-- `gradeMod` is primitive recursive as a function of the tuple of its arguments. -/
theorem gradeMod_primrec : Primrec fun x : ℕ × ℕ × ℕ => gradeMod x.1 x.2.1 x.2.2 := by
  have hpow : Primrec fun k : ℕ => 2 ^ k := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  unfold gradeMod
  exact natGcd_primrec.comp (natGcd_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (hpow.comp (Primrec.snd.comp Primrec.snd))

/-- The input of the saturation: four numbers and a list of optional patterns. -/
abbrev SatIn := ℕ × ℕ × ℕ × ℕ × List (Option Pat)

/-- `satShore` is primitive recursive as a function of the tuple of its arguments. -/
theorem satShore_primrec : Primrec fun x : SatIn => satShore x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hpow : Primrec fun k : ℕ => 2 ^ k := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have hg : Primrec fun x : SatIn => x.1 := Primrec.fst
  have ht : Primrec fun x : SatIn => x.2.1 := Primrec.fst.comp Primrec.snd
  have hn : Primrec fun x : SatIn => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec fun x : SatIn => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hm : Primrec fun x : SatIn => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec fun x : SatIn => shoreGens x.1 x.2.2.2.1 x.2.2.2.2 :=
    shoreGens_primrec.comp (Primrec.pair hg (Primrec.pair hp hm))
  have hin : Primrec fun x : SatIn =>
      ((x.1, 2 ^ x.2.1, x.2.2.1, shoreGens x.1 x.2.2.2.1 x.2.2.2.2) : ℕ × ℕ × ℕ × List (ℕ × Pat)) :=
    Primrec.pair hg (Primrec.pair (hpow.comp ht) (Primrec.pair hn hs))
  exact (saturate_primrec.comp hin).of_eq fun _ => rfl

/-- The input of the cyclic datum computation. -/
abbrev CycIn := ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List (List (Option Pat))

/-- **The cyclic datum is primitive recursive** in `(coupon, period, t, n, cExp, moments)`. -/
theorem cycData_primrec : Primrec fun x : CycIn =>
    cycData x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hpow : Primrec fun k : ℕ => 2 ^ k := Primrec.nat_pow.comp (Primrec.const 2) Primrec.id
  have cp : Primrec fun x : CycIn => x.1 := Primrec.fst
  have pe : Primrec fun x : CycIn => x.2.1 := Primrec.fst.comp Primrec.snd
  have tt : Primrec fun x : CycIn => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have nn : Primrec fun x : CycIn => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have ce : Primrec fun x : CycIn => x.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have mo : Primrec fun x : CycIn => x.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have gg : Primrec fun x : CycIn => gradeMod x.1 x.2.1 x.2.2.1 :=
    gradeMod_primrec.comp (Primrec.pair cp (Primrec.pair pe tt))
  have sh : ∀ k : ℕ, Primrec fun x : CycIn =>
      satShore (gradeMod x.1 x.2.1 x.2.2.1) x.2.2.1 x.2.2.2.1 x.2.1 (x.2.2.2.2.2.getD k []) := by
    intro k
    have hin : Primrec fun x : CycIn => ((gradeMod x.1 x.2.1 x.2.2.1, x.2.2.1, x.2.2.2.1, x.2.1,
        x.2.2.2.2.2.getD k []) : SatIn) :=
      Primrec.pair gg (Primrec.pair tt (Primrec.pair nn (Primrec.pair pe
        ((Primrec.list_getD []).comp mo (Primrec.const k)))))
    exact (satShore_primrec.comp hin).of_eq fun _ => rfl
  have ufin : Primrec fun x : CycIn => ((gradeMod x.1 x.2.1 x.2.2.1, 2 ^ x.2.2.1, x.2.2.2.1, x.2.2.2.2.1,
      satShore (gradeMod x.1 x.2.1 x.2.2.1) x.2.2.1 x.2.2.2.1 x.2.1 (x.2.2.2.2.2.getD 0 []),
      satShore (gradeMod x.1 x.2.1 x.2.2.1) x.2.2.1 x.2.2.2.1 x.2.1 (x.2.2.2.2.2.getD 1 [])) :
        ufInTy.denote) :=
    Primrec.pair gg (Primrec.pair (hpow.comp tt) (Primrec.pair nn (Primrec.pair ce
      (Primrec.pair (sh 0) (sh 1)))))
  have uf := unitField_primrec.comp ufin
  have all := Primrec.pair tt (Primrec.pair gg (Primrec.pair nn (Primrec.pair ce (Primrec.pair (sh 0)
    (Primrec.pair (sh 1) uf)))))
  exact all.of_eq fun _ => rfl

/-! ### The datum of a code and a certificate -/

/-- **The cyclic datum of Lemma 45.1 from a code and a certificate** (the output of Lemma 45.1 with the
unit-charge field of Lemma 15.5). The datum is read from the exponent data of the certificate; the code
enters through the certificate check of Lemma 45.1. -/
def cycOf (_c : SymPlGH.Decision.Run.SheetCode) (w : PrimCert) : Option CycCode :=
  some (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)

/-- The exponent data of a certificate. -/
def certIn (w : PrimCert) : ℕ × ℕ × ℕ × ℕ × List (List ℕ) × List (List (Option Pat)) :=
  (w.couponExponent, w.period, w.t, w.n, w.cExp, w.moments)

/-- Reading the finite choices from a certificate of Lemma 45.1 is primitive recursive. -/
theorem certIn_primrec : Primrec certIn := by
  have s2 : Primrec fun w : PrimCert => w.2.2 := Primrec.snd.comp Primrec.snd
  have s4 : Primrec fun w : PrimCert => w.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp s2)
  have s6 : Primrec fun w : PrimCert => w.2.2.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp s4)
  have ht : Primrec PrimCert.t := Primrec.fst.comp (Primrec.snd.comp s2)
  have hp : Primrec PrimCert.period := Primrec.fst.comp s4
  have hcp : Primrec PrimCert.couponExponent := Primrec.fst.comp (Primrec.snd.comp s4)
  have hn : Primrec PrimCert.n := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hc : Primrec PrimCert.cExp := Primrec.fst.comp s6
  have hm : Primrec PrimCert.moments := Primrec.fst.comp (Primrec.snd.comp s6)
  exact Primrec.pair hcp (Primrec.pair hp (Primrec.pair ht (Primrec.pair hn (Primrec.pair hc hm))))

/-- The function `cycOf` is primitive recursive. -/
theorem cycOf_primrec : Primrec₂ cycOf := by
  have h : Primrec fun p : SymPlGH.Decision.Run.SheetCode × PrimCert =>
      some (cycData (certIn p.2).1 (certIn p.2).2.1 (certIn p.2).2.2.1 (certIn p.2).2.2.2.1
        (certIn p.2).2.2.2.2.1 (certIn p.2).2.2.2.2.2) :=
    Primrec.option_some.comp (cycData_primrec.comp (certIn_primrec.comp Primrec.snd))
  exact h.of_eq fun _ => rfl

/-- **`cycOf` is computable.** -/
theorem cycOf_computable : Computable₂ cycOf := cycOf_primrec.to_comp

/-- **`cycOf` succeeds on every certificate.** -/
theorem cycOf_complete (c : SymPlGH.Decision.Run.SheetCode) (w : PrimCert) : (cycOf c w).isSome = true := rfl

end SymPlGH.Decision.Branch
