module

public import SymPlGH.Even.Direct.PassageTable
public import SymPlGH.Problem.Marked.MarkedCentralRecordCharts
public import SymPlGH.Problem.TypedRecordClosure

/-!
# The replay table is realised by actual placed gadgets

See Section 14. The table is over a field `K'` receiving the field of
the datum by `ι` (orthonormal letter coordinates need square roots). An old letter `x` is the
range of an isometry `embed x` into the colourings of a word `fine x` of physical ports
(Theorem 14.1: every generator is realised at a boundary fixing shores and charges by retaining the range
projections). The blocks of the passage of a physical strand through `x` are the compression
of the table of an actual placed crossing (Theorem 14.1). Every old coupon between two words
of old letters is a nonzero multiple of the compression of the table of an actual placed
gadget between their physical words (Section 14).

* `orFine`, `orEmbed`: the oriented letter; the dual letter lives on the reversed physical
  word with the conjugate isometry.
* `ActualLetter`: one old letter is actual (isometry, range projection, crossings of both
  strands with both orientations up to a nonzero scalar, dual blocks the mates).
* `orCurrent`, `wordCurrent`, `currentAt`: the fixed current word of a letter (the dual
  letter carries the reversed negated word) and of a word of letters; every letter-level
  gadget uses the currents of its words, so that gadgets on a common word compose in series.
* `ReplayTable.ActualFor`: every old letter actual, old coupons and code passages from actual
  placed gadgets.
* `oneAnchor`: the one-anchor profile of a label sort.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K')

local notation "Colour" => Fin q ⊕ Fin q

/-- The physical word of an oriented letter: the dual letter lives on the reversed word. -/
def orFine (fine : ℕ → List Bool) (x : Letter) : List Bool := if x.2 then (fine x.1).reverse else fine x.1

/-- The isometry of an oriented letter: the dual letter reads the conjugate isometry on the
reversed colouring. -/
def orEmbed (embed : ℕ → ℕ → List Colour → K') (x : Letter) (a : ℕ) (c : List Colour) : K' :=
  if x.2 then star (embed x.1 a c.reverse) else embed x.1 a c

/-- The physical word of a word of old letters. -/
def wordFine (fine : ℕ → List Bool) (w : Word) : List Bool := w.flatMap fun x => orFine fine x

/-- The coordinate isometry of a word of old letters: the product of the isometries of its
oriented letters on the consecutive pieces of the physical colouring. -/
def wordEmbed (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K') : Word → List ℕ → List Colour → K'
  | [], [], [] => 1
  | x :: w, a :: as, c => orEmbed embed x a (c.take (orFine fine x).length) *
      wordEmbed fine embed w as (c.drop (orFine fine x).length)
  | _, _, _ => 0

/-- The compression of a matrix on colourings of two physical words by the isometries of two
words of old letters. -/
def compress (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K') (U V : Word)
    (M : Matrix (Fin (wordFine fine V).length → Colour) (Fin (wordFine fine U).length → Colour) P.field.K)
    (o i : List ℕ) : K' :=
  ∑ y, ∑ x, star (wordEmbed fine embed V o (List.ofFn y)) * ι (M y x) * wordEmbed fine embed U i (List.ofFn x)

/-- The colour of a strand on the shore `s` (`false` left, `true` right). -/
def strandColour (s : Bool) (j : Fin q) : Colour := if s then Sum.inr j else Sum.inl j

/-- The current word of an oriented letter: the dual letter carries the reversed negated
current word of the letter (the marked currents of a packet cut, read from the other
side). -/
def orCurrent (current : ℕ → List R.PortCurrent) (x : Letter) : List R.PortCurrent :=
  if x.2 then ((current x.1).map Neg.neg).reverse else current x.1

/-- The current word of a word of old letters, matching `wordFine`. -/
def wordCurrent (current : ℕ → List R.PortCurrent) (w : Word) : List R.PortCurrent :=
  w.flatMap fun x => orCurrent R current x

/-- A current word read at the ports of a physical word. -/
def currentAt (c : List R.PortCurrent) {n : ℕ} (i : Fin n) : R.PortCurrent := c.getD i.val 0

/-- **One old letter is actual** (Theorem 14.1): its coordinates are orthonormal, its range
projection is a nonzero multiple of the table of an actual placed gadget (the Gram
multiplier of Section 14), the blocks of the passage of either strand
through either orientation of the letter are a nonzero multiple of the compression of an
actual placed crossing, and the blocks of the dual letter are the mates of those of the
letter. The letter has a fixed current word, of the length of its physical word; the
projection carries it on both sides, and a crossing carries the current word of the oriented
letter on both sides and the current `0` on the strand. -/
structure ActualLetter (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (x : ℕ) : Prop where
  currentLength : (current x).length = (fine x).length
  isometry : ∀ a b, a < T.old.dim x → b < T.old.dim x →
    ∑ c : Fin (fine x).length → Colour, star (embed x a (List.ofFn c)) * embed x b (List.ofFn c) =
      if a = b then 1 else 0
  projection : ∃ c : K', c ≠ 0 ∧ ∃ G : MarkedRectangularOperator R (fine x).get (fine x).get
      (currentAt R (current x)) (currentAt R (current x)),
    ∀ y z, ι (G.table y z) = c * ∑ a : Fin (T.old.dim x), embed x a (List.ofFn y) * star (embed x a (List.ofFn z))
  crossing : ∀ (s orientation : Bool), ∃ c : K', c ≠ 0 ∧
    ∃ G : MarkedRectangularOperator R (Fin.cons s (orFine fine (x,orientation)).get)
        (Fin.snoc (orFine fine (x,orientation)).get s)
        (Fin.cons 0 (currentAt R (orCurrent R current (x,orientation))))
        (Fin.snoc (currentAt R (orCurrent R current (x,orientation))) 0),
      ∀ (j i : Fin q) a b, a < T.old.dim x → b < T.old.dim x →
        T.pass s (x,orientation) j i a b = c * ∑ y : Fin (orFine fine (x,orientation)).length → Colour,
          ∑ z : Fin (orFine fine (x,orientation)).length → Colour,
            star (orEmbed embed (x,orientation) a (List.ofFn y)) *
              ι (G.table (Fin.snoc y (strandColour s j)) (Fin.cons (strandColour s i) z)) *
                orEmbed embed (x,orientation) b (List.ofFn z)
  mate : ∀ s j i a b, T.pass s (x,true) j i a b = T.pass s (x,false) i j b a

/-- **The replay table is actual** (for Lemma 14.13): every old letter is
actual (`ActualLetter`), old coupons are nonzero multiples of compressions of actual placed
gadgets, and the code passages are nonzero multiples of compressions of actual placed crossings. -/
structure ReplayTable.ActualFor (T : ReplayTable K') (fine : ℕ → List Bool) (embed : ℕ → ℕ → List Colour → K')
    (current : ℕ → List R.PortCurrent) (couponType : ℕ → Word × Word) (codeWord : ℕ → List Bool)
    (codeCurrent : ℕ → List R.PortCurrent) (codeEmbed : ℕ → ℕ → List Colour → K') :
    Prop where
  /-- Every old letter is actual (Theorem 14.1). -/
  letter : ∀ x ∈ T.oldLetters, ActualLetter R ι T fine embed current x
  /-- Every old coupon is a nonzero multiple of the compression of an actual placed gadget at
  its own type `couponType l` (for Lemma 14.13). -/
  coupons : ∀ l ∈ T.oldLabels, ∃ (G : MarkedRectangularOperator R (wordFine fine (couponType l).1).get (wordFine fine (couponType l).2).get
        (currentAt R (wordCurrent R current (couponType l).1)) (currentAt R (wordCurrent R current (couponType l).2)))
      (s : K'), s ≠ 0 ∧ ∀ o i, Valid T.alphabet.dim (couponType l).2 o → Valid T.alphabet.dim (couponType l).1 i →
        T.old.coupon l (couponType l).1 (couponType l).2 o i =
          s * compress ι fine embed (couponType l).1 (couponType l).2 G.table o i
  /-- The type of an old coupon is made of old letters. -/
  typeLetters : ∀ l ∈ T.oldLabels, (∀ a ∈ (couponType l).1, a.1 ∈ T.oldLetters) ∧ ∀ a ∈ (couponType l).2, a.1 ∈ T.oldLetters
  /-- Off its own type an old coupon has the entry zero. -/
  offType : ∀ l ∈ T.oldLabels, ∀ U V : Word, (U,V) ≠ couponType l → ∀ o i, T.old.coupon l U V o i = 0
  /-- The passage of every code through every oriented old letter is a nonzero multiple of the
  compression, by the coordinates of the letter and of the code, of an actual placed crossing of
  the code word over the letter word (for Lemma 14.13). -/
  codes : ∀ c ≤ T.codes, ∀ x ∈ T.oldLetters, ∀ o : Bool, ∃ κ : K', κ ≠ 0 ∧
    ∃ G : MarkedRectangularOperator R (Fin.append (codeWord c).get (orFine fine (x,o)).get)
      (Fin.append (orFine fine (x,o)).get (codeWord c).get)
      (Fin.append (currentAt R (codeCurrent c)) (currentAt R (orCurrent R current (x,o))))
      (Fin.append (currentAt R (orCurrent R current (x,o))) (currentAt R (codeCurrent c))),
      ∀ j i a b, j < T.codeSize c → i < T.codeSize c → a < T.old.dim x → b < T.old.dim x →
        T.codePass c (x,o) j i a b = κ * ∑ y : Fin (orFine fine (x,o)).length → Colour,
          ∑ y' : Fin (codeWord c).length → Colour, ∑ z' : Fin (codeWord c).length → Colour,
            ∑ z : Fin (orFine fine (x,o)).length → Colour,
              star (orEmbed embed (x,o) a (List.ofFn y)) * star (codeEmbed c j (List.ofFn y')) *
                ι (G.table (Fin.append y y') (Fin.append z' z)) * codeEmbed c i (List.ofFn z') *
                  orEmbed embed (x,o) b (List.ofFn z)
  /-- **The code passages of the dual letter are the mates** (for Lemma 14.13): the passage of
  every code through the dual of an old letter is the passage through the letter with the code
  colours and the letter indices exchanged. -/
  codeMate : ∀ c ≤ T.codes, ∀ x ∈ T.oldLetters, ∀ j i a b,
    T.codePass c (x,true) j i a b = T.codePass c (x,false) i j b a

section Anchored

variable {LabelSort : Type}

/-- The one-anchor profile of the sort `σ`. -/
def oneAnchor (σ : LabelSort) : Fin 1 → Option LabelSort := fun _ => some σ

end Anchored

end SymPlGH.Record.Direct
