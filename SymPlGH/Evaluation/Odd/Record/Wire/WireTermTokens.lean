module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermMap
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The token words of the images

Lemma 15.18 (the record is printed as a word of tokens), Lemma 15.17 (the
wire letters adjoined in front of the old letters).

The token word of the image in `R⁺ = R.adjoinWire W` of an expression of `R` is its token word with every letter moved
past the two wire letters and every coupon type renumbered (`wembToken`, `tokens_wembExpr`), and the codes of the
labels of the image are those of the expression (`encode_wembExpr`). On such words the renumbering is undone token by
token (`wembTokenInv_wembToken`), by a program (`wembTokenInvProgram`, `wembTokensInvProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

namespace Expr

variable {n : ℕ} {S : CouponSignature n}

/-- The encoded labels of a cast expression are those of the expression. -/
theorem encode_castExpr_heq {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)
    {a b u v : List (Fin n)} (ha : a = u) (hb : b = v) (e : Expr S a b) (ℓ : Labels G readers (castExpr ha hb e))
    (ℓ' : Labels G readers e) (h : HEq ℓ ℓ') : encode code hr (castExpr ha hb e) ℓ = encode code hr e ℓ' := by
  subst ha hb
  cases h
  rfl

end Expr

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-! ### The tokens and the codes of an image -/

omit W in
/-- **The token of an image**: the coupon types renumbered (`wembCouponNat`), the letters moved by two. -/
def wembToken (tk : ExprToken) : ExprToken :=
  if tk.1 = 0 then (0, tk.2.map (wembCouponNat (R := R)))
  else if tk.1 = 1 ∨ tk.1 = 2 then (tk.1, tk.2.map (· + 2)) else tk

omit W in
/-- The values of embedded letters are the values shifted by two. -/
theorem map_val_wemb (w : List (Fin R.letters)) : (w.map wemb).map Fin.val = (w.map Fin.val).map (· + 2) := by
  simp only [List.map_map]
  rfl

/-- **The token word of an image.** -/
theorem tokens_wembExpr : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v),
    (wembExpr W e).tokens = e.tokens.map (wembToken (R := R))
  | _, _, .coupon k => by
    simp [wembExpr, Bend.tokens_castExpr, Expr.tokens, wembToken, wembCoupon_val]
  | _, _, .id w => by
    simp only [wembExpr, Expr.tokens, List.map_cons, List.map_nil, wembToken, map_val_wemb]
    simp
  | _, _, .read a => by
    simp only [wembExpr, Expr.tokens, List.map_cons, List.map_nil, wembToken]
    simp [wemb]
  | _, _, .comp f g => by
    simp only [wembExpr, Expr.tokens, tokens_wembExpr f, tokens_wembExpr g, List.map_append, List.map_cons,
      List.map_nil]
    simp [wembToken]
  | _, _, .tensor f g => by
    simp only [wembExpr, Bend.tokens_castExpr, Expr.tokens, tokens_wembExpr f, tokens_wembExpr g, List.map_append,
      List.map_cons, List.map_nil]
    simp [wembToken]

/-- **The codes of the labels of an image** are those of the expression. -/
theorem encode_wembExpr {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, (R.adjoinWire W).readerCount a ≤ d) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e),
      Expr.encode code hr (wembExpr W e) (wembLabels W e ℓ) = Expr.encode code (fun b => hr (wemb b)) e ℓ
  | _, _, .coupon k, g => by
    exact Expr.encode_castExpr_heq code hr _ _ (Expr.coupon (wembCoupon W k)) _ g (cast_heq _ _)
  | _, _, .id _, _ => rfl
  | _, _, .read _, _ => rfl
  | _, _, .comp f g, ℓ => by
    change code ℓ.1 :: (Expr.encode code hr (wembExpr W f) (wembLabels W f ℓ.2.1) ++
      Expr.encode code hr (wembExpr W g) (wembLabels W g ℓ.2.2)) = _
    rw [encode_wembExpr code hr f, encode_wembExpr code hr g]
    rfl
  | _, _, .tensor f g, ℓ => by
    refine (Expr.encode_castExpr_heq code hr _ _ (Expr.tensor (wembExpr W f) (wembExpr W g)) _
      (ℓ.1, wembLabels W f ℓ.2.1, wembLabels W g ℓ.2.2) (cast_heq _ _)).trans ?_
    change code ℓ.1 :: (Expr.encode code hr (wembExpr W f) (wembLabels W f ℓ.2.1) ++
      Expr.encode code hr (wembExpr W g) (wembLabels W g ℓ.2.2)) = _
    rw [encode_wembExpr code hr f, encode_wembExpr code hr g]
    rfl

/-! ### Undoing the renumbering -/

omit W in
/-- The coupon type of an image coupon number. -/
def wembCouponNatInv (k : ℕ) : ℕ :=
  if k < R.coupons then k else if k < R.coupons + R.letters + 2 then k - 2 else k - 4

omit W in
/-- Decoding the embedded coupon code recovers it. -/
theorem wembCouponNatInv_wembCouponNat (k : ℕ) : wembCouponNatInv (R := R) (wembCouponNat (R := R) k) = k := by
  unfold wembCouponNat wembCouponNatInv
  split_ifs <;> omega

omit W in
/-- **The token of a preimage**: the renumbering of `wembToken` undone. -/
def wembTokenInv (tk : ExprToken) : ExprToken :=
  if tk.1 = 0 then (0, tk.2.map (wembCouponNatInv (R := R)))
  else if tk.1 = 1 ∨ tk.1 = 2 then (tk.1, tk.2.map (· - 2)) else tk

omit W in
/-- Decoding the embedded token recovers it. -/
theorem wembTokenInv_wembToken (tk : ExprToken) : wembTokenInv (R := R) (wembToken (R := R) tk) = tk := by
  obtain ⟨t, l⟩ := tk
  by_cases h0 : t = 0
  · subst h0
    simp [wembToken, wembTokenInv, List.map_map, Function.comp_def, wembCouponNatInv_wembCouponNat]
  · by_cases h12 : t = 1 ∨ t = 2
    · simp [wembToken, wembTokenInv, h0, h12, List.map_map, Function.comp_def]
    · simp [wembToken, wembTokenInv, h0, h12]

/-- **The token word of the preimage** from the token word of an image. -/
theorem map_wembTokenInv_tokens {u v : List (Fin R.letters)} (e : Expr R.signature u v) :
    (wembExpr W e).tokens.map (wembTokenInv (R := R)) = e.tokens := by
  rw [tokens_wembExpr, List.map_map]
  conv_rhs => rw [← List.map_id e.tokens]
  exact List.map_congr_left fun tk _ => wembTokenInv_wembToken tk

/-! ### The program undoing the renumbering -/

omit W in
/-- The coupon type of an image coupon number, as a program. -/
def wembCouponNatInvProgram : Program ℕ ℕ NB NB :=
  let ltC := lessThan.comp ((Program.identity NB).fanout (constant NB NB R.coupons))
  let ltD := lessThan.comp ((Program.identity NB).fanout (constant NB NB (R.coupons + R.letters + 2)))
  let sub2 := subtract.comp ((Program.identity NB).fanout (constant NB NB 2))
  let sub4 := subtract.comp ((Program.identity NB).fanout (constant NB NB 4))
  (selectByBool NB).comp (ltC.fanout ((Program.identity NB).fanout
    ((selectByBool NB).comp (ltD.fanout (sub2.fanout sub4)))))

omit W in
/-- Running the coupon decoding program decodes. -/
theorem wembCouponNatInvProgram_run (k : ℕ) :
    (wembCouponNatInvProgram (R := R)).run k = wembCouponNatInv (R := R) k := by
  simp only [wembCouponNatInvProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    lessThan_run, subtract_run, selectByBool_run, wembCouponNatInv, decide_eq_true_eq]

omit W in
/-- The token of a preimage, as a program. -/
def wembTokenInvProgram : Program ExprToken ExprToken TKB TKB :=
  let tag : Program ExprToken ℕ TKB NB := projectFirst NB NL
  let dat : Program ExprToken (List ℕ) TKB NL := projectSecond NB NL
  let isN (m : ℕ) : Program ExprToken Bool TKB boolBitEncoding := equal.comp (tag.fanout (constant TKB NB m))
  let sub2 := subtract.comp ((Program.identity NB).fanout (constant NB NB 2))
  let t0 : Program ExprToken ExprToken TKB TKB :=
    (constant TKB NB 0).fanout ((mapFramedList (wembCouponNatInvProgram (R := R))).comp dat)
  let t12 : Program ExprToken ExprToken TKB TKB := tag.fanout ((mapFramedList sub2).comp dat)
  (selectByBool TKB).comp ((isN 0).fanout (t0.fanout ((selectByBool TKB).comp
    ((orBoolProgram.comp ((isN 1).fanout (isN 2))).fanout (t12.fanout (Program.identity TKB))))))

omit W in
/-- Running the token decoding program decodes. -/
theorem wembTokenInvProgram_run (tk : ExprToken) :
    (wembTokenInvProgram (R := R)).run tk = wembTokenInv (R := R) tk := by
  obtain ⟨t, l⟩ := tk
  simp only [wembTokenInvProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    projectFirst_run, projectSecond_run, equal_run, orBoolProgram_run, selectByBool_run, mapFramedList_run,
    wembTokenInv, decide_eq_true_eq, Bool.or_eq_true]
  by_cases h0 : t = 0
  · subst h0
    simp only [↓reduceIte]
    congr 1
    exact List.map_congr_left fun k _ => wembCouponNatInvProgram_run k
  · simp only [h0, ↓reduceIte]
    by_cases h12 : t = 1 ∨ t = 2
    · simp only [h12, ↓reduceIte]
      rfl
    · simp only [h12, ↓reduceIte]

omit W in
/-- The token word of a preimage, as a program. -/
def wembTokensInvProgram : Program (List ExprToken) (List ExprToken) TKL TKL :=
  mapFramedList (wembTokenInvProgram (R := R))

omit W in
/-- Running the tokens decoding program decodes each token. -/
theorem wembTokensInvProgram_run (toks : List ExprToken) :
    (wembTokensInvProgram (R := R)).run toks = toks.map (wembTokenInv (R := R)) := by
  simp only [wembTokensInvProgram, mapFramedList_run]
  exact List.map_congr_left fun tk _ => wembTokenInvProgram_run tk

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
