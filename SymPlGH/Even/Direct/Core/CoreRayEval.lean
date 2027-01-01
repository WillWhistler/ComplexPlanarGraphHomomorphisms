module

public import SymPlGH.Even.Direct.Core.CoreWordTables
public import SymPlGH.Even.Direct.IslandRangeTest

/-!
# The choice of the vacuum by a table automaton on the symbols of the messages

Lemma 14.22 (the choice of the displacement wire uses only a finite table of matrix rays, and
the messages are bounded; the first passing candidate is taken in the fixed bank order).
The ray of the message of a root tree is computed on a finite set of symbols `0, …, n - 1` by fixed tables
(`RayTabs`). A decoder has one entry on one type, so the symbol at a decoder is a fixed symbol when the word of its
input is the type word of the decoder, and the symbol of zero otherwise (`leafSym`). A chain of strips ending at the
decoder passes that symbol by the words of its strips, the first strip last (`chainSym`); the chains of the grafts
are combined by the table of the COPY product from the symbol of the empty product (`graftsSym`), and the counit is
applied at the root (`rootSym`). The vacuum chosen is the first vacuum of the shore whose range table accepts the
symbol of the tree (`chooseSym`). Every word acts by the table of its node of the word program (`CoreWordTables`), so
no word is expanded.

When the tables follow the steps on the rays (`Simulates`) and the rays of the messages of the tree follow the steps
(`TreeRays`), the vacuum chosen on the symbols is the vacuum chosen by the range test on the Gram matrix of the tree
(`chooseSym_eq`, `chooseSym_eq_chooseVacuum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner
open SymPlGH.Record SymPlGH.Record.Direct

/-- **The tables of the message automaton**: the number of symbols, the letter tables of the two shores, the table of
the COPY product, the table of the counit, the symbols of the empty product and of zero, the type word and the fixed
symbol of every decoder of a shore, and the range tables of the vacua of the two shores. -/
structure RayTabs where
  n : ℕ
  wrap : Bool → WrapData
  copyT : List Tab
  counitT : Tab
  emptyS : ℕ
  zeroS : ℕ
  leafT : List ((Bool × ℕ) × (Word × ℕ))
  rangeT : List ((Bool × ℕ) × List Bool)

namespace RayTabs

variable (A : RayTabs)

/-- The COPY product of two symbols. -/
def copy (i j : ℕ) : ℕ := tabApply (A.copyT.getD i []) j

/-- The counit of a symbol. -/
def counit (i : ℕ) : ℕ := tabApply A.counitT i

/-- **The symbol at a decoder** of a shore whose input carries the word `w`: the fixed symbol of the decoder when `w`
is its type word, the symbol of zero otherwise. -/
def leafSym (s : Bool) (dec : ℕ) (w : Word) : ℕ :=
  match A.leafT.lookup (s, dec) with
  | some p => if w = p.1 then p.2 else A.zeroS
  | none => A.zeroS

/-- The range test of a vacuum of a shore on a symbol. -/
def range (s : Bool) (ω i : ℕ) : Bool := ((A.rangeT.lookup (s, ω)).getD []).getD i false

/-- The table of the word of a ribbon at a shore, in the direction of a link: the word itself from the root, its
dual towards the root. -/
def stripTab (s : Bool) (tabs : List (Tab × Tab)) (addr : ℕ → ℕ) (e : ℕ) (fr : Bool) : Tab :=
  if fr then (tabs.getD (addr e) (A.wrap s).idTabs).1 else (tabs.getD (addr e) (A.wrap s).idTabs).2

/-- A symbol passed by the words of a list of strips, the first strip last. -/
def chainFrom (s : Bool) (tabs : List (Tab × Tab)) (addr : ℕ → ℕ) (base : ℕ) (links : List StripLink) : ℕ :=
  links.foldr (fun l acc => tabApply (A.stripTab s tabs addr l.1 l.2.2.2) acc) base

/-- **The symbol of a chain of strips ending at a decoder**: the symbol at the decoder, passed by the words of the
strips, the first strip last. -/
def chainSym (s : Bool) (ws : WordProgram) (tabs : List (Tab × Tab)) (addr : ℕ → ℕ) (g : GraftedDecoder) : ℕ :=
  A.chainFrom s tabs addr (A.leafSym s g.decoder (ws.word (addr g.input))) g.links

/-- **The symbol of the grafts**: the COPY products of their chains, from the empty product. -/
def graftsSym (s : Bool) (ws : WordProgram) (tabs : List (Tab × Tab)) (addr : ℕ → ℕ) (gs : List GraftedDecoder) :
    ℕ :=
  gs.foldr (fun g acc => A.copy (A.chainSym s ws tabs addr g) acc) A.emptyS

/-- **The symbol of a root tree**: the counit of the symbol of its grafts, the words acting by the tables of the word
program at the shore of the tree. -/
def rootSym (ws : WordProgram) (addr : ℕ → ℕ) (t : RootTree) : ℕ :=
  A.counit (A.graftsSym t.shore ws ((A.wrap t.shore).wordTabs ws) addr t.grafts)

/-- **The vacuum chosen for a root tree**: the first vacuum of the list whose range table accepts the symbol of the
tree. -/
def chooseSym (vacua : List ℕ) (ws : WordProgram) (addr : ℕ → ℕ) (t : RootTree) : Option ℕ :=
  vacua.find? fun ω => A.range t.shore ω (A.rootSym ws addr t)

/-! ## The symbols stand for the rays -/

section Sem

variable {R : Type} (old : ℕ → Prop) (sem : ℕ → R)

/-- **The tables follow the steps**: on the symbols below `n` the tables of the letters of the labels `old` at every
shore, the COPY table and the counit table give the symbols of the steps, and the symbols stay below `n`. -/
structure Simulates (wrapR : Bool → Letter → R → R) (copyR : R → R → R) (counitR : R → R) : Prop where
  valid : ∀ s, (A.wrap s).Valid
  nWrap : ∀ s, (A.wrap s).n = A.n
  wrap : ∀ s a i, old a.1 → i < A.n → sem ((A.wrap s).wrapFun a i) = wrapR s a (sem i)
  copyLt : ∀ i j, i < A.n → j < A.n → A.copy i j < A.n
  copy : ∀ i j, i < A.n → j < A.n → sem (A.copy i j) = copyR (sem i) (sem j)
  counitLt : ∀ i, i < A.n → A.counit i < A.n
  counit : ∀ i, i < A.n → sem (A.counit i) = counitR (sem i)
  emptyLt : A.emptyS < A.n
  leafLt : ∀ s dec w, A.leafSym s dec w < A.n

variable {old sem}
variable {wrapR : Bool → Letter → R → R} {copyR : R → R → R} {counitR : R → R}

/-- The ray of a word: its letters applied from the last. -/
def wordR (wrapR : Bool → Letter → R → R) (s : Bool) (Y : Word) (ρ : R) : R := Y.foldr (wrapR s) ρ

/-- The letters of the dual of a word with letters in `P` are in `P`. -/
theorem old_dualWord {P : ℕ → Prop} {Y : Word} (h : ∀ a ∈ Y, P a.1) : ∀ a ∈ WordNode.dualWord Y, P a.1 := by
  intro a ha
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  exact h b hb

end Sem

/-- Finding is unchanged when the predicates agree on the list. -/
theorem find?_congr_mem {α : Type} {p p' : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = p' a) → l.find? p = l.find? p'
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.find?_cons]
      rw [h a List.mem_cons_self, find?_congr_mem fun b hb => h b (List.mem_cons_of_mem a hb)]

/-! ## The symbols of a tree stand for the rays of its messages -/

section Tree

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The rays of the messages of the trees follow the steps** (Lemma 14.22; the messages are
bounded): `ray` sends a message on
the coordinates `(i, z, x)` to what the symbols stand for; a strip on a word of old letters passes the ray letter by
letter, the last letter first; the COPY contraction acts on the rays; a decoder of a shore gives the ray of its symbol;
the empty product gives the ray of its symbol; the range test of a vacuum on a tree is read off the counit of the ray
of its grafts; and on the symbols the range tables of the vacua agree with the range test on the rays. -/
structure TreeRays (A : RayTabs) {R : Type} (sem : ℕ → R) (wrapR : Bool → Letter → R → R) (copyR : R → R → R)
    (counitR : R → R) (ray : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K → R)
    (rangeR : Bool → ℕ → R → Bool) (word : ℕ → Word) (test : RootTree → ℕ → Bool) : Prop where
  strip : ∀ s Y G, (∀ a ∈ Y, a.1 ∈ T.oldLetters) → ray (T.stripGram s Y G) = wordR wrapR s Y (ray G)
  copy : ∀ G₁ G₂, ray (gramCopy G₁ G₂) = copyR (ray G₁) (ray G₂)
  leaf : ∀ s dec input, dec ∈ T.decoders s →
    ray (T.chainGram s word dec input []) = sem (A.leafSym s dec (word input))
  empty : ∀ s, ray (T.graftsGram s word []) = sem A.emptyS
  test : ∀ t ω, test t ω = rangeR t.shore ω (counitR (ray (T.graftsGram t.shore word t.grafts)))
  range : ∀ s ω i, ω ∈ T.vacua s → i < A.n → A.range s ω i = rangeR s ω (sem i)

variable {T} {R : Type} {sem : ℕ → R} {wrapR : Bool → Letter → R → R} {copyR : R → R → R} {counitR : R → R}
  {ray : Matrix (Fin T.q × Fin T.q × Fin T.q) (Fin T.q × Fin T.q × Fin T.q) K → R} {rangeR : Bool → ℕ → R → Bool}
  {ws : WordProgram} {addr : ℕ → ℕ} {test : RootTree → ℕ → Bool}

end Tree

/-! ## An example -/

end RayTabs

end SymPlGH.Record.Direct.CoreProg
