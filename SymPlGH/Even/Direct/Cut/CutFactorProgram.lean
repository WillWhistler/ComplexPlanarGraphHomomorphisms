module

public import SymPlGH.Even.Direct.Cut.CutFactorWords
public import SymPlGH.Even.Direct.TrackElimMoves
public import SymPlGH.Even.Direct.RunStepProgram

/-!
# The factors of the joins on words as a program

Lemma 14.23 (the program has polynomial size and is computed in polynomial time; a product or an
inverse refers to earlier group instructions). The factor of a join between two words is computed by
one pass over the postfix tokens
of the recipe with a stack of the data of the completed subrecipes (`fstepClient`, `ffoldProgram`): a leaf pushes its
number of variables and its top label, read off a table at its address (`leafFP`, `leafL`), and a composite or a tensor
combines the two last entries (`combineFP`). The numbers of variables add up along the stack, the group terms of an
entry have at most one token more than those of the two entries it combines, and their numbers stay below the bound of
the table plus the number of variables of the entry (`FInv`, `fstepC_inv`), so the states are polynomial in the input
for all inputs (`ffold_prefixBound`). On the tokens of a recipe the program gives the factor between the two words
(`factorWProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run eqP eqP_run lt_two_pow_of_size
  size_le_of_lt_two_pow)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run dropP dropP_run lookupDP lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run consP consP_run leP
  leP_run)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- The disjunction of two tests. -/
abbrev orFP := @SymPlGH.Record.Direct.CompileProg.orP

/-- Running the program `orFP x y` on `i` returns `(x.run i || y.run i)`. -/
@[simp] theorem orFP_run {I : Type} {eI : BitEncoding I} (x y : Program I Bool eI BB) (i : I) :
    (orFP x y).run i = (x.run i || y.run i) := by
  unfold orFP CompileProg.orP
  rw [ifProgram_run, constant_run]
  cases x.run i <;> rfl

/-! ## Encodings and accessors -/

/-- The encoding of the data of a subrecipe at two words. -/
abbrev fRB : BitEncoding FRec :=
  prodBitEncoding (prodBitEncoding BB BB) (prodBitEncoding NB (prodBitEncoding accTermBits
    (prodBitEncoding (prodBitEncoding accTermBits accTermBits) accTermBits)))

/-- **The context of the pass**: the two words and the table of the leaves. -/
abbrev FCtx := (ℕ × ℕ) × List (ℕ × (ℕ × AccTerm))

/-- The encoding of the context of the pass. -/
abbrev FCtxB : BitEncoding FCtx :=
  prodBitEncoding (prodBitEncoding NB NB) (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB accTermBits)))

section Ops

variable {I : Type} {eI : BitEncoding I} (x : Program I FRec eI fRB)

/-- Whether the subrecipe reads the first word. -/
def frIn : Program I Bool eI BB := fstK (fstK x)
/-- Whether the subrecipe reads the second word. -/
def frIn' : Program I Bool eI BB := sndK (fstK x)
/-- The number of variables of the subrecipe. -/
def frNV : Program I ℕ eI NB := fstK (sndK x)
/-- The top label of the subrecipe. -/
def frRt : Program I AccTerm eI accTermBits := fstK (sndK (sndK x))
/-- The multiplier of the first word. -/
def frSm : Program I AccTerm eI accTermBits := fstK (fstK (sndK (sndK (sndK x))))
/-- The multiplier of the second word. -/
def frSm' : Program I AccTerm eI accTermBits := sndK (fstK (sndK (sndK (sndK x))))
/-- The factor between the two words. -/
def frFac : Program I AccTerm eI accTermBits := sndK (sndK (sndK (sndK x)))

/-- Running the program `frIn x` on `i` returns `(x.run i).1.1`. -/
@[simp] theorem frIn_run (i : I) : (frIn x).run i = (x.run i).1.1 := rfl
/-- Running the program `frIn' x` on `i` returns `(x.run i).1.2`. -/
@[simp] theorem frIn'_run (i : I) : (frIn' x).run i = (x.run i).1.2 := rfl
/-- Running the program `frNV x` on `i` returns `(x.run i).2.1`. -/
@[simp] theorem frNV_run (i : I) : (frNV x).run i = (x.run i).2.1 := rfl
/-- Running the program `frRt x` on `i` returns `(x.run i).2.2.1`. -/
@[simp] theorem frRt_run (i : I) : (frRt x).run i = (x.run i).2.2.1 := rfl
/-- Running the program `frSm x` on `i` returns `(x.run i).2.2.2.1.1`. -/
@[simp] theorem frSm_run (i : I) : (frSm x).run i = (x.run i).2.2.2.1.1 := rfl
/-- Running the program `frSm' x` on `i` returns `(x.run i).2.2.2.1.2`. -/
@[simp] theorem frSm'_run (i : I) : (frSm' x).run i = (x.run i).2.2.2.1.2 := rfl
/-- Running the program `frFac x` on `i` returns `(x.run i).2.2.2.2`. -/
@[simp] theorem frFac_run (i : I) : (frFac x).run i = (x.run i).2.2.2.2 := rfl

/-- The data of a subrecipe from its seven entries. -/
def mkFRP (a a' : Program I Bool eI BB) (n : Program I ℕ eI NB) (rt sm sm' fac : Program I AccTerm eI accTermBits) :
    Program I FRec eI fRB :=
  (a.fanout a').fanout (n.fanout (rt.fanout ((sm.fanout sm').fanout fac)))

/-- Running the program `mkFRP a a' n rt sm sm' fac` on `i` returns `((a.run i, a'.run i), n.run i,
rt.run i, (sm.run i, sm'.run i), fac.run i)`. -/
@[simp] theorem mkFRP_run (a a' : Program I Bool eI BB) (n : Program I ℕ eI NB)
    (rt sm sm' fac : Program I AccTerm eI accTermBits) (i : I) :
    (mkFRP a a' n rt sm sm' fac).run i =
      ((a.run i, a'.run i), n.run i, rt.run i, (sm.run i, sm'.run i), fac.run i) := rfl

end Ops

/-! ## The combination and the leaves -/

/-- **The combination of the data of two subrecipes as a program**, input `(tag, (f, g))` (`combineF`). -/
def combineFP : Program (ℕ × (FRec × FRec)) FRec (prodBitEncoding NB (prodBitEncoding fRB fRB)) fRB :=
  let I := prodBitEncoding NB (prodBitEncoding fRB fRB)
  let tag : Program _ ℕ I NB := projectFirst _ _
  let f : Program _ FRec I fRB := (projectFirst _ _).comp (projectSecond _ _)
  let g : Program _ FRec I fRB := (projectSecond _ _).comp (projectSecond _ _)
  let nf := frNV f
  ifProgram (isNatProgram tag 4)
    (mkFRP (orFP (frIn f) (frIn g)) (orFP (frIn' f) (frIn' g)) (addP nf (frNV g))
      (mulAccProgram (shiftAccProgram nf (frRt g)) (frRt f)) (frSm f) (frSm' f)
      (ifProgram (andP (frIn f) (frIn' f)) (frFac f)
        (ifProgram (andP (frIn g) (frIn' g)) (shiftAccProgram nf (frFac g))
          (ifProgram (frIn f) (shiftAccProgram nf (frSm' g)) (invAccProgram (shiftAccProgram nf (frSm g)))))))
    (mkFRP (orFP (frIn f) (frIn g)) (orFP (frIn' f) (frIn' g)) (addP nf (frNV g))
      (mulAccProgram (frRt f) (shiftAccProgram nf (frRt g)))
      (ifProgram (frIn f) (mulAccProgram (frSm f) (shiftAccProgram nf (frRt g))) (shiftAccProgram nf (frSm g)))
      (ifProgram (frIn' f) (mulAccProgram (frSm' f) (shiftAccProgram nf (frRt g))) (shiftAccProgram nf (frSm' g)))
      (ifProgram (andP (frIn f) (frIn' f)) (frFac f) (shiftAccProgram nf (frFac g))))

/-- Running the program `combineFP` on `(tag, (f, g))` returns `combineF tag f g`. -/
@[simp] theorem combineFP_run (tag : ℕ) (f g : FRec) : combineFP.run (tag, (f, g)) = combineF tag f g := by
  unfold combineF
  by_cases h : tag = 4
  · simp only [combineFP, ifProgram_run, isNatProgram_run, h, decide_true, mkFRP_run, orFP_run, addP_run, mulAccProgram_run,
      shiftAccProgram_run, andP_run, invAccProgram_run, frIn_run, frIn'_run, frNV_run, frRt_run, frSm_run, frSm'_run, frFac_run,
      Program.comp_run, projectFirst_run, projectSecond_run, ↓reduceIte]
    rfl
  · simp only [combineFP, ifProgram_run, isNatProgram_run, h, decide_false, mkFRP_run, orFP_run, addP_run, mulAccProgram_run,
      shiftAccProgram_run, andP_run, frIn_run, frIn'_run, frNV_run, frRt_run, frSm_run, frSm'_run, frFac_run,
      Program.comp_run, projectFirst_run, projectSecond_run, ↓reduceIte, Bool.false_eq_true]
    rfl

/-- **The data of the leaf of a token as a program**, input `(token, context)`: whether it reads each word, and its
number of variables and its top label read off the table (`leafRec`, `leafL`). -/
def leafFP : Program (Token × FCtx) FRec (prodBitEncoding tokenBits FCtxB) fRB :=
  let I := prodBitEncoding tokenBits FCtxB
  let t : Program _ Token I tokenBits := projectFirst _ _
  let c : Program _ FCtx I FCtxB := projectSecond _ _
  let tag : Program _ ℕ I NB := fstK t
  let a : Program _ ℕ I NB := fstK (sndK t)
  let b : Program _ ℕ I NB := fstK (sndK (sndK t))
  let d : Program _ ℕ I NB := sndK (sndK (sndK t))
  let tbl : Program _ (List (ℕ × (ℕ × AccTerm))) I _ := sndK c
  let inA (x : Program _ ℕ I NB) : Program _ Bool I BB := ifProgram (isNatProgram tag 0) (orFP (eqP x b) (eqP x d)) (eqP x a)
  let dflt : Program _ (ℕ × AccTerm) I (prodBitEncoding NB accTermBits) := constant I _ (0, .one)
  let dat : Program _ (ℕ × AccTerm) I (prodBitEncoding NB accTermBits) :=
    ifProgram (isNatProgram tag 0) (lookupDP d tbl dflt) (ifProgram (leP tag (natProgram 2)) dflt (lookupDP a tbl dflt))
  mkFRP (inA (fstK (fstK c))) (inA (sndK (fstK c))) (fstK dat) (sndK dat) oneAccProgram oneAccProgram oneAccProgram

/-- Running the program `leafFP` on `(t, c)` returns `leafRec (leafL c.2) c.1.1 c.1.2 t`. -/
@[simp] theorem leafFP_run (t : Token) (c : FCtx) : leafFP.run (t, c) = leafRec (leafL c.2) c.1.1 c.1.2 t := by
  obtain ⟨k, a, b, d⟩ := t
  obtain ⟨⟨w, w'⟩, tbl⟩ := c
  rcases k with _ | _ | _ | k
  · simp [leafFP, leafRec, recOf, leafExpr, leafL, Expr.addresses, nVL, rtL, srcMultW, joinFactorW, constant_run]
    exact ⟨rfl, rfl⟩
  · simp [leafFP, leafRec, recOf, leafExpr, leafL, Expr.addresses, nVL, rtL, srcMultW, joinFactorW, constant_run]
    exact ⟨rfl, rfl⟩
  · simp [leafFP, leafRec, recOf, leafExpr, leafL, Expr.addresses, nVL, rtL, srcMultW, joinFactorW, constant_run]
    exact ⟨rfl, rfl⟩
  · simp [leafFP, leafRec, recOf, leafExpr, leafL, Expr.addresses, nVL, rtL, srcMultW, joinFactorW, constant_run,
      show ¬ k + 3 ≤ 2 by omega]
    exact ⟨rfl, rfl⟩

/-! ## The step of the pass -/

/-- **One token of the pass with its context**: the leaf data of the context. -/
def fstepC (st : List FRec) (e : Token × FCtx) : List FRec := fstep (leafRec (leafL e.2.2) e.2.1.1 e.2.1.2) st e.1

/-- Folding the factor step with its context is folding the factor step with the leaf records. -/
theorem foldl_fstepC_map (c : FCtx) : ∀ (ts : List Token) (st : List FRec),
    (ts.map fun t => (t, c)).foldl fstepC st = ts.foldl (fstep (leafRec (leafL c.2) c.1.1 c.1.2)) st
  | [], _ => rfl
  | t :: ts, st => by
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_fstepC_map c ts]
      rfl

/-- The default data of a subrecipe. -/
def dFRec : FRec := ((false, false), 0, .one, (.one, .one), .one)

/-- **One token of the pass as a program**, input `(stack, (token, context))`. -/
def fstep0 : Program (List FRec × (Token × FCtx)) (List FRec)
    (prodBitEncoding (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)) (listBitEncoding fRB) :=
  let I := prodBitEncoding (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)
  let st : Program _ (List FRec) I (listBitEncoding fRB) := projectFirst _ _
  let e : Program _ (Token × FCtx) I (prodBitEncoding tokenBits FCtxB) := projectSecond _ _
  let tag : Program _ ℕ I NB := fstK (fstK e)
  ifProgram (leP tag (natProgram 3)) (consP (leafFP.comp e) st)
    (ifProgram (leP (natProgram 2) (lengthProgram st))
      (consP (combineFP.comp (tag.fanout ((getDP (natProgram 1) st dFRec).fanout (getDP (natProgram 0) st dFRec))))
        (dropP (natProgram 2) st)) st)

/-- Running the program `fstep0` on `x` returns `fstepC x.1 x.2`. -/
theorem fstep0_run (x : List FRec × (Token × FCtx)) : fstep0.run x = fstepC x.1 x.2 := by
  obtain ⟨st, ⟨k, a, b, d⟩, c⟩ := x
  unfold fstepC fstep
  by_cases h : k ≤ 3
  · simp [fstep0, h]
  · rcases st with _ | ⟨g, _ | ⟨f, rest⟩⟩ <;> simp [fstep0, h]

/-- **One token of the pass**, its run the step. -/
def fstepClient : Program (List FRec × (Token × FCtx)) (List FRec)
    (prodBitEncoding (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)) (listBitEncoding fRB) :=
  fstep0.transport (fun x => fstepC x.1 x.2) fstep0_run

/-! ## The states of the pass -/

/-- The numbers of a group term are at most `B`. -/
def NumsLE (B : ℕ) (a : AccTerm) : Prop := ∀ t ∈ a.tokens, t.1 ≤ B ∧ t.2 ≤ B

/-- A number bound holds for every larger bound. -/
theorem NumsLE.mono {B B' : ℕ} (h : B ≤ B') {a : AccTerm} (ha : NumsLE B a) : NumsLE B' a :=
  fun t ht => ⟨(ha t ht).1.trans h, (ha t ht).2.trans h⟩

/-- A product of terms with bounded numbers has bounded numbers. -/
theorem numsLE_mul {B : ℕ} (h3 : 3 ≤ B) {a b : AccTerm} (ha : NumsLE B a) (hb : NumsLE B b) :
    NumsLE B (.mul a b) := by
  intro t ht
  simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | ht) | rfl
  · exact ha t ht
  · exact hb t ht
  · exact ⟨h3, Nat.zero_le _⟩

/-- An inverse of a term with bounded numbers has bounded numbers. -/
theorem numsLE_inv {B : ℕ} (h4 : 4 ≤ B) {a : AccTerm} (ha : NumsLE B a) : NumsLE B (.inv a) := by
  intro t ht
  simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact ha t ht
  · exact ⟨h4, Nat.zero_le _⟩

/-- The unit term has bounded numbers. -/
theorem numsLE_one {B : ℕ} (h2 : 2 ≤ B) : NumsLE B .one := by
  intro t ht
  simp only [AccTerm.tokens, List.mem_singleton] at ht
  subst ht
  exact ⟨h2, Nat.zero_le _⟩

/-- Shifting a term by `k` raises its number bound by `k`. -/
theorem numsLE_shift {B : ℕ} {a : AccTerm} (ha : NumsLE B a) (k : ℕ) : NumsLE (B + k) (AccTerm.shift k a) := by
  intro t ht
  rw [AccTerm.tokens_shift] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have := ha u hu
  constructor
  · simp only; omega
  · simp only; split_ifs <;> omega

/-- A product has the tokens of its factors plus one. -/
theorem len_mul (a b : AccTerm) : (AccTerm.mul a b).tokens.length = a.tokens.length + b.tokens.length + 1 := by
  simp only [AccTerm.tokens, List.length_append, List.length_singleton]

/-- An inverse has the tokens of its argument plus one. -/
theorem len_inv (a : AccTerm) : (AccTerm.inv a).tokens.length = a.tokens.length + 1 := by
  simp [AccTerm.tokens]

/-- Shifting keeps the number of tokens. -/
theorem len_shift (k : ℕ) (a : AccTerm) : (AccTerm.shift k a).tokens.length = a.tokens.length := by
  rw [AccTerm.tokens_shift, List.length_map]

/-- The largest number of tokens of the group terms of the data of a subrecipe. -/
def frMu (x : FRec) : ℕ :=
  max (max x.2.2.1.tokens.length x.2.2.2.1.1.tokens.length) (max x.2.2.2.1.2.tokens.length x.2.2.2.2.tokens.length)

/-- The factor measure is bounded by the bounds on the four token lengths. -/
theorem frMu_le {x : FRec} {m : ℕ} (h1 : x.2.2.1.tokens.length ≤ m) (h2 : x.2.2.2.1.1.tokens.length ≤ m)
    (h3 : x.2.2.2.1.2.tokens.length ≤ m) (h4 : x.2.2.2.2.tokens.length ≤ m) : frMu x ≤ m :=
  max_le (max_le h1 h2) (max_le h3 h4)

/-- The four token lengths are bounded by the factor measure. -/
theorem le_frMu (x : FRec) : x.2.2.1.tokens.length ≤ frMu x ∧ x.2.2.2.1.1.tokens.length ≤ frMu x ∧
    x.2.2.2.1.2.tokens.length ≤ frMu x ∧ x.2.2.2.2.tokens.length ≤ frMu x :=
  ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩

/-- **The numbers of the group terms of the data of a subrecipe** are at most the bound plus its number of
variables. -/
def FNums (T : ℕ) (x : FRec) : Prop :=
  NumsLE (T + x.2.1) x.2.2.1 ∧ NumsLE (T + x.2.1) x.2.2.2.1.1 ∧ NumsLE (T + x.2.1) x.2.2.2.1.2 ∧
    NumsLE (T + x.2.1) x.2.2.2.2

/-- **The invariant of the states of the pass**: after `K` tokens the numbers of variables add up to at most `K T`,
the largest numbers of tokens to at most `K A0`, the stack has at most `K` entries, and the numbers are bounded. -/
structure FInv (T A0 K : ℕ) (st : List FRec) : Prop where
  nv : (st.map fun x => x.2.1).sum ≤ K * T
  mu : (st.map frMu).sum ≤ K * A0
  len : st.length ≤ K
  nums : ∀ x ∈ st, FNums T x

/-- A property of all values of a table and of the default holds for every lookup. -/
theorem lookup_getD_prop {V : Type} (P : V → Prop) : ∀ {tbl : List (ℕ × V)}, (∀ y ∈ tbl, P y.2) → ∀ {d : V},
    P d → ∀ k, P ((tbl.lookup k).getD d)
  | [], _, _, hd, _ => hd
  | (a, b) :: ys, h, d, hd, k => by
      unfold List.lookup
      cases k == a
      · exact lookup_getD_prop P (fun z hz => h z (List.mem_cons_of_mem _ hz)) hd k
      · exact h (a, b) List.mem_cons_self

/-- **The data at a leaf are bounded by the table.** -/
theorem leafRec_ok {T A0 : ℕ} (h4 : 4 ≤ T) (hA : 1 ≤ A0) {tbl : List (ℕ × (ℕ × AccTerm))}
    (htb : ∀ y ∈ tbl, y.2.1 ≤ T ∧ y.2.2.tokens.length ≤ A0 ∧ NumsLE T y.2.2) (w w' : ℕ) (t : Token) :
    (leafRec (leafL tbl) w w' t).2.1 ≤ T ∧ frMu (leafRec (leafL tbl) w w' t) ≤ A0 ∧
      FNums T (leafRec (leafL tbl) w w' t) := by
  have hd : (0 : ℕ) ≤ T ∧ (AccTerm.one).tokens.length ≤ A0 ∧ NumsLE T .one :=
    ⟨Nat.zero_le _, by simp [AccTerm.tokens]; omega, numsLE_one (by omega)⟩
  have hL : ∀ e : Recipe, (leafL tbl e).1 ≤ T ∧ (leafL tbl e).2.tokens.length ≤ A0 ∧ NumsLE T (leafL tbl e).2 := by
    intro e
    cases e with
    | coupon l s u =>
        exact lookup_getD_prop (fun v : ℕ × AccTerm => v.1 ≤ T ∧ v.2.tokens.length ≤ A0 ∧ NumsLE T v.2) htb hd u
    | cap u => exact lookup_getD_prop (fun v : ℕ × AccTerm => v.1 ≤ T ∧ v.2.tokens.length ≤ A0 ∧ NumsLE T v.2) htb hd u
    | identity _ => exact hd
    | cup _ => exact hd
    | comp _ _ => exact hd
    | tensor _ _ => exact hd
  have hone : (AccTerm.one).tokens.length ≤ A0 := by simp [AccTerm.tokens]; omega
  have hleaf : ∀ e : Recipe, (∀ f g, e ≠ .comp f g) → (∀ f g, e ≠ .tensor f g) →
      (recOf (leafL tbl) w w' e).2.1 ≤ T ∧ frMu (recOf (leafL tbl) w w' e) ≤ A0 ∧
        FNums T (recOf (leafL tbl) w w' e) := by
    intro e hc ht
    have h1 : nVL (leafL tbl) e = (leafL tbl e).1 := by cases e <;> first | rfl | exact absurd rfl (hc _ _) |
      exact absurd rfl (ht _ _)
    have h2 : rtL (leafL tbl) e = (leafL tbl e).2 := by cases e <;> first | rfl | exact absurd rfl (hc _ _) |
      exact absurd rfl (ht _ _)
    have h3 : ∀ x, srcMultW (nVL (leafL tbl)) (rtL (leafL tbl)) e x = .one := by
      intro x; cases e <;> first | rfl | exact absurd rfl (hc _ _) | exact absurd rfl (ht _ _)
    have h5 : joinFactorW (nVL (leafL tbl)) (rtL (leafL tbl)) e w w' = .one := by
      cases e <;> first | rfl | exact absurd rfl (hc _ _) | exact absurd rfl (ht _ _)
    obtain ⟨b1, b2, b3⟩ := hL e
    simp only [recOf, h1, h2, h3, h5]
    have hone' : NumsLE (T + (leafL tbl e).1) .one := (numsLE_one (by omega)).mono le_rfl
    exact ⟨b1, frMu_le b2 hone hone hone, b3.mono (by omega), hone', hone', hone'⟩
  unfold leafRec
  obtain ⟨k, a, b, d⟩ := t
  rcases k with _ | _ | _ | k <;> exact hleaf _ (by simp [leafExpr]) (by simp [leafExpr])

/-- **The combination keeps the numbers bounded** and adds at most one token. -/
theorem combineF_ok {T : ℕ} (h4 : 4 ≤ T) {f g : FRec} (hf : FNums T f) (hg : FNums T g) (tag : ℕ) :
    (combineF tag f g).2.1 = f.2.1 + g.2.1 ∧ frMu (combineF tag f g) ≤ frMu f + frMu g + 1 ∧
      FNums T (combineF tag f g) := by
  obtain ⟨m1, m2, m3, m4⟩ := le_frMu f
  obtain ⟨n1, n2, n3, n4⟩ := le_frMu g
  generalize frMu f = μf at m1 m2 m3 m4 ⊢
  generalize frMu g = μg at n1 n2 n3 n4 ⊢
  obtain ⟨⟨a1, a2⟩, nf, rf, ⟨sf, sf'⟩, cf⟩ := f
  obtain ⟨⟨b1, b2⟩, ng, rg, ⟨sg, sg'⟩, cg⟩ := g
  obtain ⟨f1, f2, f3, f4⟩ := hf
  obtain ⟨g1, g2, g3, g4⟩ := hg
  dsimp only at m1 m2 m3 m4 n1 n2 n3 n4 f1 f2 f3 f4 g1 g2 g3 g4
  have hB : T + nf ≤ T + (nf + ng) := by omega
  have hB' : T + ng + nf ≤ T + (nf + ng) := by omega
  have lf : ∀ {a}, NumsLE (T + nf) a → NumsLE (T + (nf + ng)) a := fun h => h.mono hB
  have lg : ∀ {a}, NumsLE (T + ng) a → NumsLE (T + (nf + ng)) (AccTerm.shift nf a) :=
    fun h => (numsLE_shift h _).mono hB'
  have h3 : 3 ≤ T + (nf + ng) := by omega
  have h4' : 4 ≤ T + (nf + ng) := by omega
  unfold combineF
  by_cases ht : tag = 4
  · simp only [ht, ↓reduceIte]
    refine ⟨trivial, frMu_le ?_ ?_ ?_ ?_, numsLE_mul h3 (lg g1) (lf f1), lf f2, lf f3, ?_⟩
    · dsimp only; rw [len_mul, len_shift]; omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      split_ifs
      · omega
      · rw [len_shift]; omega
      · rw [len_shift]; omega
      · rw [len_inv, len_shift]; omega
    · dsimp only
      split_ifs
      · exact lf f4
      · exact lg g4
      · exact lg g3
      · exact numsLE_inv h4' (lg g2)
  · simp only [ht, ↓reduceIte]
    refine ⟨trivial, frMu_le ?_ ?_ ?_ ?_, numsLE_mul h3 (lf f1) (lg g1), ?_, ?_, ?_⟩
    · dsimp only; rw [len_mul, len_shift]; omega
    · dsimp only
      split_ifs
      · rw [len_mul, len_shift]; omega
      · rw [len_shift]; omega
    · dsimp only
      split_ifs
      · rw [len_mul, len_shift]; omega
      · rw [len_shift]; omega
    · dsimp only
      split_ifs
      · omega
      · rw [len_shift]; omega
    · dsimp only
      split_ifs
      · exact numsLE_mul h3 (lf f2) (lg g1)
      · exact lg g2
    · dsimp only
      split_ifs
      · exact numsLE_mul h3 (lf f3) (lg g1)
      · exact lg g3
    · dsimp only
      split_ifs
      · exact lf f4
      · exact lg g4

/-- **One token keeps the invariant**, the numbers of the table being bounded. -/
theorem fstepC_inv {T A0 K : ℕ} (h4 : 4 ≤ T) (hA : 1 ≤ A0) {st : List FRec} (hI : FInv T A0 K st)
    (e : Token × FCtx) (he : ∀ y ∈ e.2.2, y.2.1 ≤ T ∧ y.2.2.tokens.length ≤ A0 ∧ NumsLE T y.2.2) :
    FInv T A0 (K + 1) (fstepC st e) := by
  obtain ⟨hnv, hmu, hlen, hnums⟩ := hI
  have hKT : K * T + T = (K + 1) * T := by ring
  have hKA : K * A0 + A0 = (K + 1) * A0 := by ring
  unfold fstepC fstep
  by_cases h : e.1.1 ≤ 3
  · rw [ite_eq_left h]
    obtain ⟨l1, l2, l3⟩ := leafRec_ok h4 hA he e.2.1.1 e.2.1.2 e.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.length_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact l3
      · exact hnums x hx
  · rw [ite_eq_right h]
    rcases st with _ | ⟨g, _ | ⟨f, rest⟩⟩
    · exact ⟨by simp, by simp, by simp, by simp⟩
    · dsimp only
      refine ⟨?_, ?_, ?_, hnums⟩
      · have : K * T ≤ (K + 1) * T := Nat.mul_le_mul_right _ (by omega)
        omega
      · have : K * A0 ≤ (K + 1) * A0 := Nat.mul_le_mul_right _ (by omega)
        omega
      · omega
    · obtain ⟨c1, c2, c3⟩ := combineF_ok h4 (hnums f (by simp)) (hnums g (by simp)) e.1.1
      dsimp only
      simp only [List.map_cons, List.sum_cons, List.length_cons] at hnv hmu hlen
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        have : K * T ≤ (K + 1) * T := Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [List.map_cons, List.sum_cons]
        omega
      · simp only [List.length_cons]
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact c3
        · exact hnums x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

/-- Folding the factor step keeps the factor invariant. -/
theorem foldl_fstepC_inv {T A0 : ℕ} (h4 : 4 ≤ T) (hA : 1 ≤ A0) : ∀ (es : List (Token × FCtx)) (K : ℕ)
    (st : List FRec), FInv T A0 K st →
    (∀ e ∈ es, ∀ y ∈ e.2.2, y.2.1 ≤ T ∧ y.2.2.tokens.length ≤ A0 ∧ NumsLE T y.2.2) →
    FInv T A0 (K + es.length) (es.foldl fstepC st)
  | [], K, st, hI, _ => by simpa using hI
  | e :: es, K, st, hI, he => by
      rw [List.foldl_cons, List.length_cons, show K + (es.length + 1) = (K + 1) + es.length by omega]
      exact foldl_fstepC_inv h4 hA es (K + 1) _ (fstepC_inv h4 hA hI e (he e (List.mem_cons_self ..)))
        fun e' he' => he e' (List.mem_cons_of_mem _ he')

/-! ## The bits of the states -/

/-- A term of bit size at most `n` has at most `n` tokens with numbers below `2 ^ n`. -/
theorem numsLE_of_size {P : AccTerm} {n : ℕ} (h : accTermBits.size P ≤ n) :
    P.tokens.length ≤ n ∧ NumsLE (2 ^ n) P := by
  rw [accTermBits_size] at h
  refine ⟨(length_le_listBitEncodingSize accTokBits P.tokens).trans h, fun t ht => ?_⟩
  have h1 := elementSize_le_listBitEncodingSize accTokBits ht
  rw [prodBitEncoding_size] at h1
  exact ⟨(lt_two_pow_of_size (by omega)).le, (lt_two_pow_of_size (by omega)).le⟩

/-- A term with bounded length and numbers is admissible. -/
theorem accOK_of_nums {M A : ℕ} {P : AccTerm} (hl : P.tokens.length ≤ A) (hn : NumsLE M P) : AccOK M A P :=
  ⟨hl, hn⟩

/-- **The bits of the data of a subrecipe** from the bounds of its numbers and tokens. -/
theorem frb_size_le {T : ℕ} {x : FRec} (hx : FNums T x) :
    fRB.size x ≤ 14 + 2 * natBitEncoding.size x.2.1 + 96 * unitW (T + x.2.1) (frMu x) 0 := by
  obtain ⟨m1, m2, m3, m4⟩ := le_frMu x
  obtain ⟨f1, f2, f3, f4⟩ := hx
  have a1 := size_accTerm_le' (E := 0) (accOK_of_nums m1 f1)
  have a2 := size_accTerm_le' (E := 0) (accOK_of_nums m2 f2)
  have a3 := size_accTerm_le' (E := 0) (accOK_of_nums m3 f3)
  have a4 := size_accTerm_le' (E := 0) (accOK_of_nums m4 f4)
  obtain ⟨⟨b, b'⟩, nv, rt, ⟨sm, sm'⟩, fac⟩ := x
  simp only [prodBitEncoding_size, boolBitEncoding_size, NB] at a1 a2 a3 a4 ⊢
  omega

/-- A polynomial bound used for the factor fold. -/
theorem ffold_poly (n : ℕ) :
    2 * (2 * n * (14 + 2 * (3 * n + 4) + 96 * ((2 * n * (n + 1) + 1) * (3 * n + 5)) + 1) + 1) ≤
      4000 * (n + 1) ^ 4 := by
  nlinarith [sq_nonneg (n : ℕ), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

/-- **The states of the pass are polynomial in its input**, for all inputs. -/
theorem ffold_prefixBound :
    TM2ThreadedListFold.IntermediateStateSizeBound (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)
      (fun x => fstepC x.1 x.2) (monomialMajorant 4000 4) := by
  intro st entries consumed remaining hsplit
  have hin : (TM2ThreadedListFold.inputEncoding (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)).size
      (st, entries) = 2 * (listBitEncoding fRB).size st + 1 +
        (listBitEncoding (prodBitEncoding tokenBits FCtxB)).size entries := prodBitEncoding_size _ _ _
  generalize (TM2ThreadedListFold.inputEncoding (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB)).size
    (st, entries) = n at hin ⊢
  have run : TM2ThreadedListFold.stateAfter (fun x => fstepC x.1 x.2) st consumed = consumed.foldl fstepC st := rfl
  rw [run]
  have hc : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize (prodBitEncoding tokenBits FCtxB) entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (n + 2) := ⟨_, rfl⟩
  have h4 : 4 ≤ T := by
    rw [hT, pow_add]
    exact le_trans (by norm_num) (Nat.mul_le_mul_right _ (Nat.one_le_two_pow))
  have hnT : 2 ^ n ≤ T := by rw [hT]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the initial stack
  have hst0 : ∀ x ∈ st, fRB.size x ≤ n := fun x hx =>
    (elementSize_le_listBitEncodingSize fRB hx).trans (by omega)
  have hlen0 : st.length ≤ n := (length_le_listBitEncodingSize fRB st).trans (by omega)
  have hx0 : ∀ x ∈ st, x.2.1 ≤ T ∧ frMu x ≤ n + 1 ∧ FNums T x := by
    intro x hx
    have hs := hst0 x hx
    obtain ⟨⟨b, b'⟩, nv, rt, ⟨sm, sm'⟩, fac⟩ := x
    simp only [prodBitEncoding_size, boolBitEncoding_size, NB] at hs
    obtain ⟨r1, r2⟩ := numsLE_of_size (P := rt) (n := n) (by omega)
    obtain ⟨s1, s2⟩ := numsLE_of_size (P := sm) (n := n) (by omega)
    obtain ⟨s1', s2'⟩ := numsLE_of_size (P := sm') (n := n) (by omega)
    obtain ⟨c1, c2⟩ := numsLE_of_size (P := fac) (n := n) (by omega)
    have hv : nv < 2 ^ n := lt_two_pow_of_size (by omega)
    dsimp only
    refine ⟨by omega, frMu_le (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega), ?_, ?_, ?_, ?_⟩
    · exact r2.mono (by omega)
    · exact s2.mono (by omega)
    · exact s2'.mono (by omega)
    · exact c2.mono (by omega)
  have hI0 : FInv T (n + 1) n st := by
    refine ⟨?_, ?_, hlen0, fun x hx => (hx0 x hx).2.2⟩
    · have h1 : (st.map fun x => x.2.1).sum ≤ st.length * T := by
        have := List.sum_le_length_nsmul (st.map fun x => x.2.1) T fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact (hx0 x hx).1
        rwa [List.length_map, smul_eq_mul] at this
      exact h1.trans (Nat.mul_le_mul_right _ hlen0)
    · have h1 : (st.map frMu).sum ≤ st.length * (n + 1) := by
        have := List.sum_le_length_nsmul (st.map frMu) (n + 1) fun v hv => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
          exact (hx0 x hx).2.1
        rwa [List.length_map, smul_eq_mul] at this
      exact h1.trans (Nat.mul_le_mul_right _ hlen0)
  -- the tables of the entries
  have hent : ∀ e ∈ consumed, ∀ y ∈ e.2.2, y.2.1 ≤ T ∧ y.2.2.tokens.length ≤ n + 1 ∧ NumsLE T y.2.2 := by
    intro e he y hy
    obtain ⟨t, ⟨ww, tbl⟩⟩ := e
    have he' : (t, (ww, tbl)) ∈ entries := by rw [hsplit]; exact List.mem_append_left _ he
    have h1 := elementSize_le_listBitEncodingSize (prodBitEncoding tokenBits FCtxB) he'
    have h2 := elementSize_le_listBitEncodingSize (prodBitEncoding NB (prodBitEncoding NB accTermBits)) hy
    obtain ⟨k, v, P⟩ := y
    simp only [prodBitEncoding_size, NB] at h1 h2
    obtain ⟨p1, p2⟩ := numsLE_of_size (P := P) (n := n) (by omega)
    have hv : v < 2 ^ n := lt_two_pow_of_size (by omega)
    dsimp only
    exact ⟨by omega, by omega, p2.mono hnT⟩
  have hfin := foldl_fstepC_inv h4 (by omega) consumed n st hI0 hent
  generalize consumed.foldl fstepC st = fin at hfin ⊢
  obtain ⟨hnv, hmu, hlen, hnums⟩ := hfin
  have hK : n + consumed.length ≤ 2 * n := by omega
  -- every entry of the final stack
  have hM : ∀ x ∈ fin, natBitEncoding.size (T + x.2.1) ≤ 3 * n + 4 := by
    intro x hx
    have h1 : x.2.1 ≤ (fin.map fun x => x.2.1).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
    have h2 : (n + consumed.length) * T ≤ 2 * n * T := Nat.mul_le_mul_right _ hK
    have h3 : T + x.2.1 ≤ (2 * n + 1) * T := by nlinarith
    have h5 : 2 * n + 1 < 2 ^ (2 * n + 2) := by
      have := Nat.lt_two_pow_self (n := 2 * n + 1)
      calc 2 * n + 1 < 2 ^ (2 * n + 1) := this
        _ ≤ 2 ^ (2 * n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : (2 * n + 1) * T < 2 ^ (3 * n + 4) := by
      rw [hT]
      calc (2 * n + 1) * 2 ^ (n + 2) < 2 ^ (2 * n + 2) * 2 ^ (n + 2) :=
            Nat.mul_lt_mul_of_pos_right h5 (Nat.two_pow_pos _)
        _ = 2 ^ (3 * n + 4) := by rw [← pow_add]; congr 1; omega
    exact size_le_of_lt_two_pow (by omega)
  have hmu' : ∀ x ∈ fin, frMu x ≤ 2 * n * (n + 1) := by
    intro x hx
    have h1 : frMu x ≤ (fin.map frMu).sum := List.le_sum_of_mem (List.mem_map_of_mem hx)
    have h2 : (n + consumed.length) * (n + 1) ≤ 2 * n * (n + 1) := Nat.mul_le_mul_right _ hK
    omega
  have hx : ∀ x ∈ fin, fRB.size x ≤ 14 + 2 * (3 * n + 4) + 96 * ((2 * n * (n + 1) + 1) * (3 * n + 5)) := by
    intro x hx
    have h1 := frb_size_le (hnums x hx)
    have h2 := hM x hx
    have h3 : natBitEncoding.size x.2.1 ≤ natBitEncoding.size (T + x.2.1) := natBitEncoding_size_mono (by omega)
    have h5 : unitW (T + x.2.1) (frMu x) 0 ≤ (2 * n * (n + 1) + 1) * (3 * n + 5) := by
      unfold unitW
      have := hmu' x hx
      calc (frMu x + 1) * (0 + 1) * (natBitEncoding.size (T + x.2.1) + 1)
          = (frMu x + 1) * (natBitEncoding.size (T + x.2.1) + 1) := by ring
        _ ≤ (2 * n * (n + 1) + 1) * (3 * n + 5) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsz := listBitEncoding_size_le fRB fin _ hx
  have hl2 : fin.length * (14 + 2 * (3 * n + 4) + 96 * ((2 * n * (n + 1) + 1) * (3 * n + 5)) + 1) ≤
      2 * n * (14 + 2 * (3 * n + 4) + 96 * ((2 * n * (n + 1) + 1) * (3 * n + 5)) + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hp := ffold_poly n
  calc (listBitEncoding fRB).size fin ≤ 4000 * (n + 1) ^ 4 := by omega
    _ = (monomialMajorant 4000 4).eval n := by rw [monomialMajorant_eval]

/-- **The pass over the tokens**, input `(stack, entries)`. -/
def ffoldProgram : Program (List FRec × List (Token × FCtx)) (List FRec)
    (prodBitEncoding (listBitEncoding fRB) (listBitEncoding (prodBitEncoding tokenBits FCtxB))) (listBitEncoding fRB) :=
  threadedListFold (listBitEncoding fRB) (prodBitEncoding tokenBits FCtxB) fstepClient 4000 4 ffold_prefixBound

/-- Running the program `ffoldProgram` on `(st, es)` returns `es.foldl fstepC st`. -/
theorem ffoldProgram_run (st : List FRec) (es : List (Token × FCtx)) :
    ffoldProgram.run (st, es) = es.foldl fstepC st := rfl

/-- **The factor between two words of a recipe as a program**, input `(context, tokens)`. -/
def factorWProgram : Program (FCtx × List Token) AccTerm (prodBitEncoding FCtxB (listBitEncoding tokenBits))
    accTermBits :=
  let I := prodBitEncoding FCtxB (listBitEncoding tokenBits)
  let es : Program _ (List (Token × FCtx)) I (listBitEncoding (prodBitEncoding tokenBits FCtxB)) :=
    (attachRetainedToFramedList tokenBits FCtxB).comp ((projectSecond _ _).fanout (projectFirst _ _))
  frFac (getDP (natProgram 0) (ffoldProgram.comp ((constant I (listBitEncoding fRB) []).fanout es)) dFRec)

/-- **The run of the program of the factor**: on the tokens of a recipe, the factor between the two words with the
data of the leaves read off the table. -/
theorem factorWProgram_run (c : FCtx) (r : Recipe) :
    factorWProgram.run (c, r.serialize) = joinFactorW (nVL (leafL c.2)) (rtL (leafL c.2)) r c.1.1 c.1.2 := by
  simp only [factorWProgram, frFac_run, getDP_run, natProgram_run, Program.comp_run, Program.fanout_run, constant_run,
    projectFirst_run, projectSecond_run, attachRetainedToFramedList_run, ffoldProgram_run, foldl_fstepC_map]
  have h := foldl_fstep_serialize (leafL c.2) c.1.1 c.1.2 r [] []
  rw [List.append_nil] at h
  rw [h]
  rfl

end CutGraph

end SymPlGH.Record.Direct
