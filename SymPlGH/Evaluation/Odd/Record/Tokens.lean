module

public import SymPlGH.Evaluation.Odd.Record.Expression
public import SymPlGH.Encoding.List
public import SymPlGH.Encoding.Product

/-!
# Plane expressions as token words

Lemma 15.18: the expression of the record is printed as data. An expression is written in
postfix as a word of tokens (`Expr.tokens`): a coupon `(0, [k])`, an identity `(1, w)`, a reader
`(2, [a])`, a composition `(3, [])`, a tensor product `(4, [])`. Reading a word with a stack
(`decodeTokens`) type-checks every composition and returns the expression
(`decodeTokens_tokens`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- A token: a tag and its payload. -/
abbrev ExprToken := ℕ × List ℕ

/-- The encoding of token words. -/
def tokensBits : BitEncoding (List ExprToken) :=
  listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- An expression with its two boundary words. -/
abbrev AnyExpr (S : CouponSignature n) := Σ (u : List (Fin n)) (v : List (Fin n)), Expr S u v

namespace Expr

/-- **The postfix token word of an expression.** -/
def tokens : ∀ {u v : List (Fin n)}, Expr S u v → List ExprToken
  | _, _, coupon k => [(0, [k.val])]
  | _, _, id w => [(1, w.map Fin.val)]
  | _, _, read a => [(2, [a.val])]
  | _, _, comp f g => tokens f ++ tokens g ++ [(3, [])]
  | _, _, tensor f g => tokens f ++ tokens g ++ [(4, [])]

end Expr

/-- Read a word of letters. -/
def readWord (n : ℕ) (w : List ℕ) : Option (List (Fin n)) :=
  if h : ∀ a ∈ w, a < n then some (w.pmap (fun a ha => ⟨a, ha⟩) h) else none

/-- Attaching membership proofs to the values of a list of `Fin n` recovers it. -/
theorem pmap_map_val : ∀ (w : List (Fin n)) (h : ∀ a ∈ w.map Fin.val, a < n),
    (w.map Fin.val).pmap (fun a ha => (⟨a, ha⟩ : Fin n)) h = w
  | [], _ => rfl
  | b :: w, h => by
    simp only [List.map_cons, List.pmap_cons]
    rw [pmap_map_val w]

/-- Reading the values of a word recovers it. -/
theorem readWord_map (w : List (Fin n)) : readWord n (w.map Fin.val) = some w := by
  have h : ∀ a ∈ w.map Fin.val, a < n := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact b.isLt
  unfold readWord
  split_ifs
  rw [pmap_map_val]

/-- One step of the stack reading. -/
def decodeStep (S : CouponSignature n) (stack : Option (List (AnyExpr S))) (t : ExprToken) :
    Option (List (AnyExpr S)) :=
  stack.bind fun st =>
    match t with
    | (0, [k]) => if h : k < S.coupons then some (⟨_, _, Expr.coupon ⟨k, h⟩⟩ :: st) else none
    | (1, w) => (readWord n w).map fun w' => ⟨w', w', Expr.id w'⟩ :: st
    | (2, [a]) => if h : a < n then some (⟨_, _, Expr.read ⟨a, h⟩⟩ :: st) else none
    | (3, []) =>
        match st with
        | g :: f :: rest =>
            if h : f.2.1 = g.1 then
              some (⟨f.1, g.2.1, Expr.comp f.2.2 (cast (congrArg (fun t => Expr S t g.2.1) h.symm) g.2.2)⟩ :: rest)
            else none
        | _ => none
    | (4, []) =>
        match st with
        | g :: f :: rest => some (⟨_, _, Expr.tensor f.2.2 g.2.2⟩ :: rest)
        | _ => none
    | _ => none

/-- **Reading a token word**: the expression, when the word is the token word of one. -/
def decodeTokens (S : CouponSignature n) (w : List ExprToken) : Option (AnyExpr S) :=
  match w.foldl (decodeStep S) (some []) with
  | some [e] => some e
  | _ => none

/-- Folding the decode step over the tokens of an expression pushes the expression. -/
theorem foldl_tokens {u v : List (Fin n)} (e : Expr S u v) (rest : List ExprToken)
    (st : List (AnyExpr S)) :
    (e.tokens ++ rest).foldl (decodeStep S) (some st) =
      rest.foldl (decodeStep S) (some (⟨u, v, e⟩ :: st)) := by
  induction e generalizing rest st with
  | coupon k =>
    simp [Expr.tokens, decodeStep, k.isLt]
  | id w =>
    simp [Expr.tokens, decodeStep, readWord_map]
  | read a =>
    simp [Expr.tokens, decodeStep, a.isLt]
  | comp f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [decodeStep]
  | tensor f g ihf ihg =>
    simp only [Expr.tokens, List.append_assoc, ihf, ihg, List.singleton_append, List.foldl_cons]
    simp [decodeStep]

/-- **The token word of an expression reads back as the expression.** -/
theorem decodeTokens_tokens {u v : List (Fin n)} (e : Expr S u v) :
    decodeTokens S e.tokens = some ⟨u, v, e⟩ := by
  have h := foldl_tokens e [] []
  rw [List.append_nil] at h
  simp [decodeTokens, h]

end SymPlGH.Evaluation.Odd.Record
