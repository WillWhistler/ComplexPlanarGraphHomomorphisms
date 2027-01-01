module

public import SymPlGH.Core.Native.NativeWordDag
public import SymPlGH.Encoding.Product
public import SymPlGH.Encoding.List
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

/-!
# The compressed program of the direct replay and its value

Lemma 14.23: the output of the reduction is a word
program, a directed acyclic graph of word constructors (letter with orientation, `Cat`,
`Dual`, empty word, Lemma 14.23), together with the filled part, written here as a tree of
constructors whose objects are word
addresses. Following Lemma 14.23 only word nodes are shared:
a filled node has exactly one parent, so the filled part is a tree (`Expr`), and a reused
word is one address of the word program (`WordProgram`), never expanded in the program.

* `Expr`: bounded coupons of a table fixed with the datum (completed coupons, decoders,
  vacua, the tables `C_Σ`, COPY vertices, host products and the handles of Lemma 14.23,
  each between two word addresses), identities, the genuine cup and cap of a word,
  composition and the ordered tensor product. There is no exchange constructor: the
  language is planar.
* `Expr.eval`: the open map a term stands for, as a matrix on index lists, the
  composition summing over the assignments of the middle word (`sumOver`). An ill-typed
  composition denotes zero.
* `Ctx`: a term with one hole; `Ctx.fill_eval_linear` is the linearity of the value in
  the hole, and `Ctx.fill_eval_smul` the substitution step of the proof of Lemma 14.34 (the identities are on open
  legs, so substitution preserves the invariant).
* `Prog`, `progBits`, `denote`: the program with its bit encoding (postfix serialization,
  polynomial size), and the value `Z_prog` of a closed program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A letter occurrence: label and orientation (Section 14). -/
abbrev Letter := ℕ × Bool

/-- An expanded word. Only the proofs use expansions. -/
abbrev Word := List Letter

/-- The word program of Lemma 14.23: node `i` may refer to nodes before `i`. -/
abbrev WordProgram := List (WordNode ℕ ℕ)

namespace WordProgram

/-- Expansions of all nodes, written after an already expanded prefix. -/
def readsFrom : List Word → WordProgram → List Word
  | acc, [] => acc
  | acc, n :: rest => readsFrom (acc ++ [n.read (fun i => acc.getD i [])]) rest

/-- Expansions of all nodes of a word program. -/
def reads (ws : WordProgram) : List Word := readsFrom [] ws

/-- The expansion of the node at an address (the empty word off the program). -/
def word (ws : WordProgram) (i : ℕ) : Word := ws.reads.getD i []

/-- Reading from a concatenated program reads the two parts in order. -/
theorem readsFrom_append (acc : List Word) (a b : WordProgram) :
    readsFrom acc (a ++ b) = readsFrom (readsFrom acc a) b := by
  induction a generalizing acc with
  | nil => rfl
  | cons n rest ih => exact ih _

/-- Reading words extends the accumulator. -/
theorem readsFrom_prefix (acc : List Word) (ws : WordProgram) :
    ∃ more, readsFrom acc ws = acc ++ more := by
  induction ws generalizing acc with
  | nil => exact ⟨[],(List.append_nil acc).symm⟩
  | cons n rest ih =>
      obtain ⟨more,eq⟩ := ih (acc ++ [n.read (fun i => acc.getD i [])])
      exact ⟨_ :: more,by rw [readsFrom,eq,List.append_assoc,List.singleton_append]⟩

/-- Reading words adds one word per node. -/
theorem length_readsFrom (acc : List Word) (ws : WordProgram) :
    (readsFrom acc ws).length = acc.length + ws.length := by
  induction ws generalizing acc with
  | nil => rfl
  | cons n rest ih =>
      rw [readsFrom,ih,List.length_append,List.length_singleton,List.length_cons]
      omega

/-- Appending nodes keeps the expansion of every old address (the program is persistent,
Lemma 14.23). -/
theorem word_append (ws more : WordProgram) {i : ℕ} (old : i < ws.length) :
    (ws ++ more).word i = ws.word i := by
  unfold word reads
  rw [readsFrom_append]
  obtain ⟨tail,eq⟩ := readsFrom_prefix (readsFrom [] ws) more
  have size : i < (readsFrom [] ws).length := by
    rw [length_readsFrom]
    simpa using old
  rw [eq,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left size]

end WordProgram

/-- The filled part of the program (Section 14): a tree of constructors over word
addresses. `coupon label source target` is the bounded coupon `label` of the fixed table
between the expanded words at `source` and `target`; `comp first second` is `second ∘
first`; `cup w : 1 → W W^v` and `cap w : W^v W → 1` are the genuine cup and cap of the word
(Section 14). -/
inductive Expr where
  | coupon (label source target : ℕ)
  | identity (word : ℕ)
  | cup (word : ℕ)
  | cap (word : ℕ)
  | comp (first second : Expr)
  | tensor (left right : Expr)

/-- The compressed program of Lemma 14.23: the word program and the filled tree. -/
abbrev Prog := WordProgram × Expr

/-- The coupon table and the letter dimensions, fixed with the datum (Lemma 14.37).
`coupon label U V o i` is the entry at output indices `o` and input indices `i` of the
coupon `label` from `U` to `V`. -/
structure Alphabet (K : Type) where
  dim : ℕ → ℕ
  coupon : ℕ → Word → Word → List ℕ → List ℕ → K

namespace Expr

variable (ws : WordProgram)

/-- The input word of a term. -/
def src : Expr → Word
  | coupon _ s _ => ws.word s
  | identity w => ws.word w
  | cup _ => []
  | cap w => WordNode.dualWord (ws.word w) ++ ws.word w
  | comp f _ => src f
  | tensor f g => src f ++ src g

/-- The output word of a term. -/
def tgt : Expr → Word
  | coupon _ _ t => ws.word t
  | identity w => ws.word w
  | cup w => ws.word w ++ WordNode.dualWord (ws.word w)
  | cap _ => []
  | comp _ g => tgt g
  | tensor f g => tgt f ++ tgt g

end Expr

/-- An index list is an assignment of the word: one index below the dimension per letter. -/
def Valid (dim : ℕ → ℕ) (w : Word) (l : List ℕ) : Prop :=
  List.Forall₂ (fun (a : Letter) (i : ℕ) => i < dim a.1) w l

/-- The sum over all assignments of a word. -/
def sumOver {K : Type} [AddCommMonoid K] (dim : ℕ → ℕ) : Word → (List ℕ → K) → K
  | [], f => f []
  | a :: w, f => ∑ i : Fin (dim a.1), sumOver dim w (fun l => f (i.val :: l))

section Sum

variable {K : Type} [CommRing K] (dim : ℕ → ℕ)

/-- Summing over assignments respects pointwise equality. -/
theorem sumOver_congr (w : Word) {f g : List ℕ → K} (same : ∀ l, Valid dim w l → f l = g l) :
    sumOver dim w f = sumOver dim w g := by
  induction w generalizing f g with
  | nil => exact same [] List.Forall₂.nil
  | cons a w ih =>
      refine Finset.sum_congr rfl fun i _ => ih fun l valid => same _ (List.Forall₂.cons i.isLt valid)

/-- Summing over assignments is additive. -/
theorem sumOver_add (w : Word) (f g : List ℕ → K) :
    sumOver dim w (fun l => f l + g l) = sumOver dim w f + sumOver dim w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => ih _ _

/-- Summing over assignments commutes with left multiplication by a constant. -/
theorem sumOver_mul_left (w : Word) (c : K) (f : List ℕ → K) :
    sumOver dim w (fun l => c * f l) = c * sumOver dim w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
      simp only [sumOver]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => ih _

end Sum

/-- The prefix of a valid assignment of `u ++ v` is a valid assignment of `u`. -/
theorem Valid.take_append {dim : ℕ → ℕ} {u v : Word} {l : List ℕ} (valid : Valid dim (u ++ v) l) :
    Valid dim u (l.take u.length) := by
  have := List.forall₂_take u.length valid
  rwa [List.take_left] at this

/-- The suffix of a valid assignment of `u ++ v` is a valid assignment of `v`. -/
theorem Valid.drop_append {dim : ℕ → ℕ} {u v : Word} {l : List ℕ} (valid : Valid dim (u ++ v) l) :
    Valid dim v (l.drop u.length) := by
  have := List.forall₂_drop u.length valid
  rwa [List.drop_left] at this

namespace Expr

variable {K : Type} [CommRing K] (A : Alphabet K) (ws : WordProgram)

/-- The open map a term stands for: the entry at output indices and input indices. The
value of a composition sums over the assignments of the middle word; a composition whose
words do not match is zero. -/
def eval : Expr → List ℕ → List ℕ → K
  | coupon l s t, o, i => A.coupon l (ws.word s) (ws.word t) o i
  | identity _, o, i => if o = i then 1 else 0
  | cup w, o, i =>
      if i = [] ∧ o.drop (ws.word w).length = (o.take (ws.word w).length).reverse then 1 else 0
  | cap w, o, i =>
      if o = [] ∧ i.drop (ws.word w).length = (i.take (ws.word w).length).reverse then 1 else 0
  | comp f g, o, i =>
      if f.tgt ws = g.src ws then sumOver A.dim (f.tgt ws) (fun m => eval g o m * eval f m i) else 0
  | tensor f g, o, i =>
      eval f (o.take (f.tgt ws).length) (i.take (f.src ws).length) *
        eval g (o.drop (f.tgt ws).length) (i.drop (f.src ws).length)

end Expr

/-- A term with one hole (Lemma 14.34: a program with an open-leg subexpression removed). -/
inductive Ctx where
  | hole
  | compFirst (c : Ctx) (second : Expr)
  | compSecond (first : Expr) (c : Ctx)
  | tensorLeft (c : Ctx) (right : Expr)
  | tensorRight (left : Expr) (c : Ctx)

namespace Ctx

/-- Put a term in the hole. -/
def fill : Ctx → Expr → Expr
  | hole, e => e
  | compFirst c g, e => .comp (fill c e) g
  | compSecond f c, e => .comp f (fill c e)
  | tensorLeft c g, e => .tensor (fill c e) g
  | tensorRight f c, e => .tensor f (fill c e)

variable (ws : WordProgram)

variable {K : Type} [CommRing K] (A : Alphabet K)

/-- `e` is `λ e'` as an open map: the same words and proportional entries on every
assignment. -/
def ScaledIn (e e' : Expr) (c : K) : Prop :=
  e.src ws = e'.src ws ∧ e.tgt ws = e'.tgt ws ∧
    ∀ o i, Valid A.dim (e.tgt ws) o → Valid A.dim (e.src ws) i → e.eval A ws o i = c * e'.eval A ws o i

end Ctx

/-- The value `Z_prog` of a program (Section 14): the entry of the filled tree at the
empty assignments. For a closed tree this is the scalar of the compiled expression. -/
def denote {K : Type} [CommRing K] (A : Alphabet K) (p : Prog) : K := p.2.eval A p.1 [] []

/-- A closed term: no open legs. -/
def Closed (ws : WordProgram) (e : Expr) : Prop := e.src ws = [] ∧ e.tgt ws = []

/-- Every word address of the term lies below `n`. -/
def Expr.Within (n : ℕ) : Expr → Prop
  | .coupon _ s t => s < n ∧ t < n
  | .identity w => w < n
  | .cup w => w < n
  | .cap w => w < n
  | .comp f g => f.Within n ∧ g.Within n
  | .tensor f g => f.Within n ∧ g.Within n

/-- The addresses of a term below `n` lie below every `n' ≥ n`. -/
theorem Expr.Within.mono {n n' : ℕ} (le : n ≤ n') : ∀ {e : Expr}, e.Within n → e.Within n'
  | .coupon _ _ _, h => ⟨lt_of_lt_of_le h.1 le,lt_of_lt_of_le h.2 le⟩
  | .identity _, h => lt_of_lt_of_le h le
  | .cup _, h => lt_of_lt_of_le h le
  | .cap _, h => lt_of_lt_of_le h le
  | .comp _ _, h => ⟨Expr.Within.mono le h.1,Expr.Within.mono le h.2⟩
  | .tensor _ _, h => ⟨Expr.Within.mono le h.1,Expr.Within.mono le h.2⟩

/-- Appending word nodes leaves the words of a term on old addresses unchanged. -/
theorem Expr.words_append (ws more : WordProgram) (e : Expr) (inside : e.Within ws.length) :
    e.src (ws ++ more) = e.src ws ∧ e.tgt (ws ++ more) = e.tgt ws := by
  induction e with
  | coupon l s t => exact ⟨WordProgram.word_append ws more inside.1,WordProgram.word_append ws more inside.2⟩
  | identity w => exact ⟨WordProgram.word_append ws more inside,WordProgram.word_append ws more inside⟩
  | cup w => exact ⟨rfl,by simp only [Expr.tgt,WordProgram.word_append ws more inside]⟩
  | cap w => exact ⟨by simp only [Expr.src,WordProgram.word_append ws more inside],rfl⟩
  | comp f g ihf ihg => exact ⟨(ihf inside.1).1,(ihg inside.2).2⟩
  | tensor f g ihf ihg =>
      exact ⟨by simp only [Expr.src,(ihf inside.1).1,(ihg inside.2).1],
        by simp only [Expr.tgt,(ihf inside.1).2,(ihg inside.2).2]⟩

/-- Appending word nodes leaves the value of a term on old addresses unchanged
(the word program is persistent, Lemma 14.23). -/
theorem Expr.eval_append {K : Type} [CommRing K] (A : Alphabet K) (ws more : WordProgram) (e : Expr)
    (inside : e.Within ws.length) : e.eval A (ws ++ more) = e.eval A ws := by
  induction e with
  | coupon l s t =>
      funext o i
      simp only [Expr.eval,WordProgram.word_append ws more inside.1,WordProgram.word_append ws more inside.2]
  | identity w => rfl
  | cup w =>
      funext o i
      simp only [Expr.eval,WordProgram.word_append ws more inside]
  | cap w =>
      funext o i
      simp only [Expr.eval,WordProgram.word_append ws more inside]
  | comp f g ihf ihg =>
      funext o i
      simp only [Expr.eval,ihf inside.1,ihg inside.2,(Expr.words_append ws more f inside.1).2,
        (Expr.words_append ws more g inside.2).1]
  | tensor f g ihf ihg =>
      funext o i
      simp only [Expr.eval,ihf inside.1,ihg inside.2,(Expr.words_append ws more f inside.1).1,
        (Expr.words_append ws more f inside.1).2]

/-! ## The bit encoding (postfix serialization) -/

/-- One instruction of the postfix serialization: a tag and three numbers. -/
abbrev Token := ℕ × ℕ × ℕ × ℕ

/-- The bit encoding of a token. -/
abbrev tokenBits : BitEncoding Token :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))

/-- Postfix serialization: children first, constructor last. -/
def Expr.serialize : Expr → List Token
  | .coupon l s t => [(0,l,s,t)]
  | .identity w => [(1,w,0,0)]
  | .cup w => [(2,w,0,0)]
  | .cap w => [(3,w,0,0)]
  | .comp f g => f.serialize ++ g.serialize ++ [(4,0,0,0)]
  | .tensor f g => f.serialize ++ g.serialize ++ [(5,0,0,0)]

/-- One step of the stack parser. -/
def parseStep (stack : List Expr) (t : Token) : Option (List Expr) :=
  match t, stack with
  | (0,l,s,u), st => some (.coupon l s u :: st)
  | (1,w,_,_), st => some (.identity w :: st)
  | (2,w,_,_), st => some (.cup w :: st)
  | (3,w,_,_), st => some (.cap w :: st)
  | (4,_,_,_), g :: f :: st => some (.comp f g :: st)
  | (5,_,_,_), g :: f :: st => some (.tensor f g :: st)
  | _, _ => none

/-- Parsing a serialization pushes the expression on the stack. -/
theorem parse_serialize_append (e : Expr) (rest : List Token) (stack : List Expr) :
    (e.serialize ++ rest).foldlM parseStep stack = rest.foldlM parseStep (e :: stack) := by
  induction e generalizing rest stack with
  | coupon l s t => rfl
  | identity w => rfl
  | cup w => rfl
  | cap w => rfl
  | comp f g ihf ihg =>
      rw [Expr.serialize,List.append_assoc,List.append_assoc,ihf,ihg]
      rfl
  | tensor f g ihf ihg =>
      rw [Expr.serialize,List.append_assoc,List.append_assoc,ihf,ihg]
      rfl

/-- Parse a postfix serialization: exactly one term must remain. -/
def parseExpr (tokens : List Token) : Option Expr :=
  (tokens.foldlM parseStep []).bind fun
    | [e] => some e
    | _ => none

/-- Parsing a serialization gives back the expression. -/
theorem parseExpr_serialize (e : Expr) : parseExpr e.serialize = some e := by
  have run := parse_serialize_append e [] []
  rw [List.append_nil] at run
  rw [parseExpr,run]
  rfl

/-- The bit encoding of the filled tree. Its length is linear in the number of
constructors times the bit length of the largest address. -/
def exprBits : BitEncoding Expr where
  encode e := (listBitEncoding tokenBits).encode e.serialize
  decode bits := ((listBitEncoding tokenBits).decode bits).bind parseExpr
  decode_encode e := by
    rw [(listBitEncoding tokenBits).decode_encode]
    exact parseExpr_serialize e

/-- One word instruction as a tag and two numbers. -/
def wordNodeCode : WordNode ℕ ℕ → ℕ × ℕ × ℕ
  | .empty => (0,0,0)
  | .letter a false => (1,a,0)
  | .letter a true => (2,a,0)
  | .cat x y => (3,x,y)
  | .dual x => (4,x,0)

/-- Decoding a word node from its code. -/
def wordNodeDecode : ℕ × ℕ × ℕ → Option (WordNode ℕ ℕ)
  | (0,_,_) => some .empty
  | (1,a,_) => some (.letter a false)
  | (2,a,_) => some (.letter a true)
  | (3,x,y) => some (.cat x y)
  | (4,x,_) => some (.dual x)
  | _ => none

/-- The bit encoding of a word node by its code. -/
def wordNodeBits : BitEncoding (WordNode ℕ ℕ) where
  encode n := (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).encode
    (wordNodeCode n)
  decode bits := ((prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).decode
    bits).bind wordNodeDecode
  decode_encode n := by
    rw [Computability.Encoding.decode_encode]
    rcases n with _ | ⟨a,_ | _⟩ | ⟨x,y⟩ | x <;> rfl

/-- The bit encoding of a program: the word program, then the filled tree. -/
def progBits : BitEncoding Prog := prodBitEncoding (listBitEncoding wordNodeBits) exprBits

end SymPlGH.Record.Direct
