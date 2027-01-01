module

public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.DatumReading
public import SymPlGH.Evaluation.Odd.DatumFiniteType
public import SymPlGH.Evaluation.Symmetric.Fibre
public import SymPlGH.Evaluation.Odd.Overlap.Collection
public import SymPlGH.Evaluation.Odd.Record.LeftLinear
public import SymPlGH.Evaluation.Odd.Record.RightAction
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeBlocks
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelection

/-!
# The verification data of the odd record

Lemmas 15.16 and 15.17 ((a) the projection rule: the R-relative neutral objects,
their structure maps, the actual projections thus natural, adjoints, tensor products,
dualities, composites, linear spans and subobjects, with the symmetry by cabling, form a
symmetric verification category; (b) available supports and the simple components of the
unit; (c) transport through a piece and the product of the transported letter algebras;
(e) letter algebras `H_Y = End(S_Y)` with `dim S_Y = d_B`), Theorem 15.20 (the density at a completed leaf;
tree states: pure neutral densities), Theorem 13.32 (the faithful symmetric `*`-functor `ω` into
super Hilbert spaces, positive bends ordinary), Lemma 15.24 (the endomorphism algebra of a word
is the ordered graded product of the letter algebras by the supplied crossings; a neutral
tensor passes a physical letter by the supplied passage; an algebraic realization).

The record datum carries the physical tensors of the record. The entry calculation of
Lemma 15.24 needs in addition the verification category of Lemma 15.17 on one simple component
`e` of its unit, and its super fibre `ω`. They are the fields of `VerificationData`.

All maps are opened maps `E F(u) → F(v)` in the coordinates of the datum (`OMap`), composed
and tensored by the two rules of Lemma 13.25 (`ocomp`, `otensor`), the format of the reference
tree of `Expression.lean`.

* The pieces (Lemma 15.17): neutral letters `a` over a physical letter `base a`, with spin
  dimension `spin a` and the parities of the spin basis (Section 15). The letter algebra
  `H_a = Y Y^v` is the physical word `[base a, (base a)^v]`; a word `U` of pieces gives the
  juxtaposed physical word `jflat U` and the nested word `nflat U = T T^v` of `T = base U`.
* (i) The supplied passages `pass a b : H_a Y_b → Y_b H_a` of a letter algebra past a physical
  letter (Lemmas 15.16 and 15.24). From them: the passage of a word of letter algebras
  (`passWord`), the symmetry of two letter algebras by cabling (`symm`), the crossing of
  Lemma 15.24 identifying the juxtaposed word with the nested one (`nest`), and the action of
  a neutral state of `H_T` on `F(T)` (`act`).
* (ii) Whole finite type of the diagrams: their complex readings lie on finitely many rays
  (`diagrams_finiteType`); `FiniteTypeWith` states it for typed diagrams with the passages.
* The neutral projections `Q_a` of the letter algebras (Lemma 15.17), whose ranges contain the
  units `(Θ_a ⊗ 1) cup` of the pieces (`pieceCup`); the neutral object of a word of pieces is the range of
  `⊗_a Q_a` on the juxtaposed word (`projWord`).
* (iii) The actual neutral maps between words of pieces (a subspace of opened maps) and the
  super fibre `ω`, a linear reading of them in the coordinates of `End(S_a)`; its laws are those
  of a faithful symmetric `*`-functor with ordinary positive bends, with the letter algebras read
  as the matrix superalgebras `End(S_a)`.
* (iv) The simple component `e` of the unit: a central idempotent of `R` (Section 15), with
  `ζ_α(e) = 1`, at which `ω` is faithful.
* The densities of the tree states and of the cup systems of the record, compressed to the
  selected pieces and cut by `e`, are the actions of diagrams (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet WordSiteIdx SiteTensor SiteMatrix siteKron siteAdj
  siteSwap siteMul siteUnit parityOp sgn)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-! ## Opened maps -/

/-- An opened map `E F(u) → F(v)` Lemma 13.25, in the coordinates of the datum. -/
abbrev OMap (u v : List (Fin R.letters)) :=
  Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) L.K

variable {R} (laws : R.Laws)

/-- Composition of opened maps (Lemma 13.25, the composition rule): `ocomp g f` is `f` then
`g`. -/
def ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) : R.OMap u w :=
  compNode (R.regAlgebra laws) g f

/-- Tensor product of opened maps (Lemma 13.25, the tensor rule). -/
def otensor {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (g : R.OMap u' v') :
    R.OMap (u ++ u') (v ++ v') :=
  (tensorNode (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) f g).submatrix
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim v v'))
    (Equiv.prodCongr (Equiv.refl _) (appendEquiv R.letterDim u u'))

/-- The opened identity of a word. -/
def oid (u : List (Fin R.letters)) : R.OMap u u :=
  completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
    (wordPassage (R.refPassage laws) u) 1

/-- The opened completion of a plain map between words (Lemma 13.25, cofree completion). -/
def ocomplete {u v : List (Fin R.letters)}
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) : R.OMap u v :=
  completion (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
    (wordPassage (R.refPassage laws) v) f

/-- The adjoint of an opened map: the adjoint of its bimodule map `F(u) → F(v)`, extended on
the left. -/
def oadj {u v : List (Fin R.letters)} (f : R.OMap u v) : R.OMap v u :=
  leftExtend (R.regAlgebra laws) (R.adj (atUnit (R.regAlgebra laws) f))

variable (R) in
/-- Left multiplication by an element `z` of `R` on the output (the cut by a central
projection). -/
def ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) : R.OMap u v :=
  Matrix.of fun p q => ∑ t, R.leftMul z p.1 t * f (t, p.2) q

variable (R) in
/-- Transport of an opened map along equalities of its words. -/
def ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    R.OMap u' v' :=
  hu ▸ hv ▸ f

/-- The reader `Θ_i` of a letter (Lemma 15.17), opened: the left extension of the reader on
`F(a) = R ⊗ a`, the reader node of `Expr.term`. -/
def oreader (a : Fin R.letters) (i : Fin (R.readerCount a)) : R.OMap [a] [a] :=
  leftExtend (R.regAlgebra laws) (R.wordReader a i)

/-- The cap of a letter with its dual, opened. -/
def ocap (a : Fin R.letters) : R.OMap [R.dual a, a] [] :=
  ocomplete laws (R.cap a)

/-- The cup of a letter with its dual, opened. -/
def ocup (a : Fin R.letters) : R.OMap [] [a, R.dual a] :=
  ocomplete laws (R.cup a)

variable (R) in
/-- The reversed dual word `w^v`. -/
def revDual (w : List (Fin R.letters)) : List (Fin R.letters) := (w.map R.dual).reverse

/-- The reversed dual of `a :: w` is the reversed dual of `w` followed by the dual of `a`. -/
theorem revDual_cons (a : Fin R.letters) (w : List (Fin R.letters)) :
    R.revDual (a :: w) = R.revDual w ++ [R.dual a] := by
  simp [revDual]

/-- **The nested cap of a word** `w^v w → []`: innermost cap first. -/
def capWord : ∀ w : List (Fin R.letters), R.OMap (R.revDual w ++ w) []
  | [] => oid laws []
  | a :: w =>
      ocomp laws (capWord w)
        (ocast R (by simp [revDual_cons]) rfl
          (otensor laws (oid laws (R.revDual w)) (otensor laws (ocap laws a) (oid laws w))))

/-- **The nested cup of a word** `[] → w w^v` (the same recursion as `cupWord`). -/
def cupNested : ∀ w : List (Fin R.letters), R.OMap [] (w ++ R.revDual w)
  | [] => oid laws []
  | a :: w =>
      ocast R rfl (by simp [revDual_cons])
        (ocomp laws (otensor laws (oid laws [a]) (otensor laws (cupNested w) (oid laws [R.dual a])))
          (ocup laws a))

/-! ## Words of pieces -/

variable (R) in
/-- The juxtaposed physical word of a word of pieces: `H_{a_1} … H_{a_k}`, each
`H_a = [base a, (base a)^v]`. -/
def jflat {p : ℕ} (base : Fin p → Fin R.letters) (U : List (Fin p)) : List (Fin R.letters) :=
  U.flatMap fun a => [base a, R.dual (base a)]

variable (R) in
/-- The nested physical word `T T^v` of a word of pieces, `T = base U` (Lemma 15.17: the left
endomorphism object of `T`). -/
def nflat {p : ℕ} (base : Fin p → Fin R.letters) (U : List (Fin p)) : List (Fin R.letters) :=
  U.map base ++ R.revDual (U.map base)

/-- The flat word of the empty word is empty. -/
theorem jflat_nil {p : ℕ} (base : Fin p → Fin R.letters) : R.jflat base [] = [] := rfl

/-- The flat word of `a :: U` is the base of `a`, its dual, and the flat word of `U`. -/
theorem jflat_cons {p : ℕ} (base : Fin p → Fin R.letters) (a : Fin p) (U : List (Fin p)) :
    R.jflat base (a :: U) = [base a, R.dual (base a)] ++ R.jflat base U := by
  simp [jflat]

/-- The flat word of a concatenation is the concatenation of the flat words. -/
theorem jflat_append {p : ℕ} (base : Fin p → Fin R.letters) (U V : List (Fin p)) :
    R.jflat base (U ++ V) = R.jflat base U ++ R.jflat base V := by
  simp [jflat]

/-- The nested word of `a :: U` nests the nested word of `U` between the base of `a` and its dual.
-/
theorem nflat_cons {p : ℕ} (base : Fin p → Fin R.letters) (a : Fin p) (U : List (Fin p)) :
    R.nflat base (a :: U) = [base a] ++ (R.nflat base U ++ [R.dual (base a)]) := by
  simp [nflat, revDual]

/-- The supplied passages of the letter algebras past the physical letters (Section 15):
`pass a b : H_a Y_b → Y_b H_a`. -/
abbrev Passages {p : ℕ} (base : Fin p → Fin R.letters) :=
  ∀ (a : Fin p) (b : Fin R.letters),
    R.OMap ([base a, R.dual (base a)] ++ [b]) ([b] ++ [base a, R.dual (base a)])

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The passage of a word of letter algebras past a physical letter**, by cabling the
passages of its letters (for Theorem 15.20). -/
def passWord (pass : R.Passages base) (b : Fin R.letters) :
    ∀ U : List (Fin p), R.OMap (R.jflat base U ++ [b]) ([b] ++ R.jflat base U)
  | [] => oid laws [b]
  | a :: U =>
      ocast R (by simp [jflat_cons]) (by simp [jflat_cons])
        (ocomp laws
          (otensor laws (pass a b) (oid laws (R.jflat base U)))
          (ocast R (v' := ([base a, R.dual (base a)] ++ [b]) ++ R.jflat base U) rfl (by simp)
            (otensor laws (oid laws [base a, R.dual (base a)]) (passWord pass b U))))

/-- **The symmetry of two letter algebras by cabling** (Section 15): `H_a H_c → H_c H_a`,
the passage of `H_a` past `Y_c` and then past `Y_c^v`. -/
def symm (pass : R.Passages base) (a c : Fin p) :
    R.OMap (R.jflat base [a, c]) (R.jflat base [c, a]) :=
  ocast R (by simp [jflat]) (by simp [jflat])
    (ocomp laws
      (otensor laws (oid laws [base c]) (pass a (R.dual (base c))))
      (ocast R (v' := [base c] ++ ([base a, R.dual (base a)] ++ [R.dual (base c)])) rfl (by simp)
        (otensor laws (pass a (base c)) (oid laws [R.dual (base c)]))))

/-- **The passage of a word of letter algebras past the letter algebra of a piece**: `U H_c → H_c U`, the word
passing `Y_c` and then `Y_c^v` (the half-braiding of Lemma 15.16, the symmetry by cabling; for `U = [a]` it is
`symm a c`). -/
def passLetter (pass : R.Passages base) (c : Fin p) (U : List (Fin p)) :
    R.OMap (R.jflat base U ++ [base c, R.dual (base c)]) ([base c, R.dual (base c)] ++ R.jflat base U) :=
  ocast R (by simp) (by simp)
    (ocomp laws (otensor laws (oid laws [base c]) (passWord laws pass (R.dual (base c)) U))
      (ocast R rfl (List.append_assoc [base c] (R.jflat base U) [R.dual (base c)])
        (otensor laws (passWord laws pass (base c) U) (oid laws [R.dual (base c)]))))

/-- **The passage of a letter algebra past a physical word**: `H_a w → w H_a`, the cable of the supplied
passages of `H_a` past the letters of `w` (Lemma 15.16). -/
def passPhys (pass : R.Passages base) (a : Fin p) :
    ∀ w : List (Fin R.letters), R.OMap ([base a, R.dual (base a)] ++ w) (w ++ [base a, R.dual (base a)])
  | [] => ocast R (by simp) (by simp) (oid laws [base a, R.dual (base a)])
  | b :: w => ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [b]) (passPhys pass a w))
        (ocast R (v' := [b] ++ ([base a, R.dual (base a)] ++ w)) rfl (by simp)
          (otensor laws (pass a b) (oid laws w))))

/-- **The crossing of Lemma 15.24**: the juxtaposed word of letter algebras identified with
the nested word `T T^v`, the dual letter of each piece passing the later letter algebras by the
inverse of their passage. -/
def nest (pass : R.Passages base) : ∀ U : List (Fin p), R.OMap (R.jflat base U) (R.nflat base U)
  | [] => oid laws []
  | a :: U =>
      ocast R (by simp [jflat_cons]) (by simp [nflat_cons])
        (otensor laws (oid laws [base a])
          (ocomp laws (otensor laws (nest pass U) (oid laws [R.dual (base a)]))
            (oadj laws (passWord laws pass (R.dual (base a)) U))))

/-- **The action of a neutral state of `H_T` on `F(T)`**, `T = base U`: the state carried to
the nested word, then the nested cap of `T^v` against `T`. -/
def act (pass : R.Passages base) (U : List (Fin p)) (y : R.OMap [] (R.jflat base U)) :
    R.OMap (U.map base) (U.map base) :=
  ocast R rfl (by simp)
    (ocomp laws (otensor laws (oid laws (U.map base)) (capWord laws (U.map base)))
      (ocast R rfl (by simp [nflat])
        (otensor laws (ocomp laws (nest laws pass U) y) (oid laws (U.map base)))))

/-- The product of a letter algebra `H_a H_a → H_a`: the cap in the middle. -/
def letterMul (a : Fin p) : R.OMap (R.jflat base [a, a]) (R.jflat base [a]) :=
  ocast R (by simp [jflat]) (by simp [jflat])
    (otensor laws (oid laws [base a]) (otensor laws (ocap laws (base a)) (oid laws [R.dual (base a)])))

/-- The unit of a letter algebra: the cup. -/
def letterUnit (a : Fin p) : R.OMap [] (R.jflat base [a]) :=
  ocast R rfl (by simp [jflat]) (ocup laws (base a))

variable (R) in
/-- The neutral projections `Q_a` on the letter algebras `[base a, (base a)^v]` (Lemma 15.17: the
neutral letter algebra of the piece is the range). -/
abbrev LetterProjections (base : Fin p → Fin R.letters) :=
  ∀ a : Fin p, R.OMap [base a, R.dual (base a)] [base a, R.dual (base a)]

/-- **The projection of a word of letter algebras**: `⊗_{a ∈ U} Q_a`, letter by letter. -/
def projWord (Q : R.LetterProjections base) : ∀ U : List (Fin p), R.OMap (R.jflat base U) (R.jflat base U)
  | [] => oid laws []
  | a :: U => ocast R (jflat_cons base a U).symm (jflat_cons base a U).symm
      (otensor laws (Q a) (projWord Q U))

/-- The compression `(⊗Q)_V f (⊗Q)_U` of a map between words of letter algebras. -/
def compress (Q : R.LetterProjections base) {U V : List (Fin p)}
    (f : R.OMap (R.jflat base U) (R.jflat base V)) : R.OMap (R.jflat base U) (R.jflat base V) :=
  ocomp laws (projWord laws Q V) (ocomp laws f (projWord laws Q U))

/-- **The unit state of a word of letter algebras**: the tensor product of the compressed letter
units. -/
def unitState (Q : R.LetterProjections base) : ∀ U : List (Fin p), R.OMap [] (R.jflat base U)
  | [] => oid laws []
  | a :: U => ocast R (by simp [jflat]) (by simp [jflat])
      (otensor laws (compress laws Q (U := []) (V := [a]) (letterUnit laws a)) (unitState Q U))

/-- **The unit of the letter algebras of `Um` put in the gap of a state**: `(1_{Ul} ⊗ u₀(Um) ⊗ 1_{Ur}) y`, with
the uncut unit state `u₀`. -/
def gapUnit (Q : R.LetterProjections base) (Ul Um Ur : List (Fin p))
    (y : R.OMap [] (R.jflat base (Ul ++ Ur))) : R.OMap [] (R.jflat base (Ul ++ Um ++ Ur)) :=
  ocomp laws (ocast R (by simp [jflat_append]) (by simp [jflat_append])
    (otensor laws (otensor laws (oid laws (R.jflat base Ul)) (unitState laws Q Um)) (oid laws (R.jflat base Ur)))) y

/-- **The genuine dual of a map on a letter** (Lemma 15.18: the genuine dual reader on a dual pair): the mate
`(cap_b ⊗ 1)(1 ⊗ Θ ⊗ 1)(1 ⊗ cup_b)` on the dual letter. -/
def mateLetter (b : Fin R.letters) (Θ : R.OMap [b] [b]) : R.OMap [R.dual b] [R.dual b] :=
  ocast R (List.append_nil _) (List.nil_append _)
    (ocomp laws (ocast R (u' := [R.dual b] ++ ([b] ++ [R.dual b])) (by simp) rfl
        (otensor laws (ocap laws b) (oid laws [R.dual b])))
      (ocomp laws (otensor laws (oid laws [R.dual b]) (otensor laws Θ (oid laws [R.dual b])))
        (ocast R (v' := [R.dual b] ++ ([b] ++ [R.dual b])) rfl (by simp)
          (otensor laws (oid laws [R.dual b]) (ocup laws b)))))

/-- **The dual word of a word of pieces** for a duality `pd` of the pieces: the dual pieces in reverse order. -/
def dualWord (pd : Fin p → Fin p) (U : List (Fin p)) : List (Fin p) := (U.map pd).reverse

/-- The readers of the pieces: for each piece the reader of its letter at its reader point. -/
abbrev PieceReaders (base : Fin p → Fin R.letters) := ∀ a : Fin p, R.OMap [base a] [base a]

/-- **The readers of a word of pieces**, letter by letter (Lemma 15.17). -/
def readerWord (rd : PieceReaders base) : ∀ U : List (Fin p), R.OMap (U.map base) (U.map base)
  | [] => oid laws []
  | a :: U => otensor laws (rd a) (readerWord rd U)

/-- **The projection onto the selected pieces** (for Theorem 15.20): the readers of the word,
cut by `z` at its left end. -/
def pieceProj (rd : PieceReaders base) (z : R.Reg → L.K) (U : List (Fin p)) :
    R.OMap (U.map base) (U.map base) :=
  ocut R z (readerWord laws rd U)

/-- **The unit of the letter algebra of a piece**: the reader of the piece bent by the cup of its letter,
`(Θ_a ⊗ 1) cup` (Lemma 15.17: `H_Y = Y Y^v` for the selected piece `Y`, with unit `id_Y`). -/
def pieceCup (rd : PieceReaders base) (a : Fin p) : R.OMap [] [base a, R.dual (base a)] :=
  ocomp laws (otensor laws (rd a) (oid laws [R.dual (base a)])) (ocup laws (base a))

/-- **The right cut**: the output multiplied on the right by `k` (the tensor product with `k` on the
empty word). -/
def rcut {u v : List (Fin R.letters)} (k : R.Reg → L.K) (f : R.OMap u v) : R.OMap u v :=
  ocast R (List.append_nil u) (List.append_nil v) (otensor laws f (ocut R k (oid laws [])))

/-- **The reflection of a state of a letter algebra**: `x ↦ x♯ = (x^* ⊗ 1) μ^* η`. -/
def reflect (a : Fin p) (y : R.OMap [] (R.jflat base [a])) : R.OMap [] (R.jflat base [a]) :=
  let ya : R.OMap (R.jflat base [a]) [] := oadj laws y
  let t : R.OMap (R.jflat base [a] ++ R.jflat base [a]) ([] ++ R.jflat base [a]) :=
    otensor laws ya (oid laws (R.jflat base [a]))
  let cup : R.OMap [] (R.jflat base [a, a]) :=
    ocomp laws (oadj laws (letterMul laws (base := base) a)) (letterUnit laws (base := base) a)
  ocomp laws (ocast R (u' := R.jflat base [a, a]) (v' := R.jflat base [a]) (jflat_append base [a] [a]).symm rfl t) cup

end RecordDatum

/-! ## Finite type with the passages -/

namespace RecordDatum

open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word

variable {L : ExactFieldPresentation} (R : RecordDatum L) {p : ℕ}
  (base : Fin p → Fin R.letters)

/-- The opened passage of a letter algebra past a physical letter, as a typed generator:
from `R R [base a, (base a)^v, b]` to `R [b, base a, (base a)^v]`. -/
inductive PassGen : Word (Option (Fin R.letters)) → Word (Option (Fin R.letters)) → Type
  | mk (a : Fin p) (b : Fin R.letters) :
      PassGen (.tensor (.tensor R.tensors.ref R.tensors.ref)
          (listWord ([base a, R.dual (base a)] ++ [b])))
        (.tensor R.tensors.ref (listWord ([b] ++ [base a, R.dual (base a)])))

/-- **A central element passes a passage on the range of a projection**: `(L ⊗ I) Q c⁻¹ = Q c⁻¹ (I ⊗ L)`
(Lemma 15.17: the left and the right cut agree on the range). -/
def PassesOn {L : ExactFieldPresentation} {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (Lz : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) (Q : Matrix (Λ × Y) (Λ × Y) L.K) : Prop :=
  (Lz ⊗ₖ (1 : Matrix Y Y L.K)) * (Q * P.cinv) = Q * P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz)

end RecordDatum

/-! ## The verification data -/

open RecordDatum

/-- The coordinates of `End(S_U)` for a word `U` of pieces of spin dimensions `spin` and
parities `parity`: the words of sites of Theorem 15.22. -/
abbrev pieceSites {p : ℕ} (spin : Fin p → ℕ) (parity : Fin p → ℕ → ZMod 2) : SiteAlphabet :=
  ⟨p, spin, parity⟩

/-- An opened map read in `ℂ` through the complex embedding of `L`. -/
abbrev RecordDatum.OMapC {L : ExactFieldPresentation} (R : RecordDatum L) (u v : List (Fin R.letters)) :=
  Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × R.Reg) × WordIdx R.letterDim u) ℂ

/-- The complex reading of an opened map. -/
abbrev cplx {L : ExactFieldPresentation} {R : RecordDatum L} {u v : List (Fin R.letters)}
    (f : R.OMap u v) : R.OMapC u v :=
  f.map L.complexEmbedding

/-- A spinor of `S_U`, as a complex function of the basis indices of the word. -/
abbrev Spinor {p : ℕ} (spin : Fin p → ℕ) (U : List (Fin p)) :=
  WordIdx spin U → ℂ

/-- The density `ψ ψ^*` of a spinor, as a vector of `End(S_U)` in the coordinates of the word
of sites, the graded tensor product of the `End(S_a)`: the coordinate at `(E_{s_1 s'_1}, …)` is
`(-1)^{τ(s, s')} ψ(s) conj ψ(s')` with `τ(s, s') = ∑_{i < j} |s'_i| (|s_j| + |s'_j|)`, from
`|s⟩⟨s'| = (-1)^{τ(s, s')} E_{s_1 s'_1} ⊗ E_{s_2 s'_2} ⊗ …` for the action
`(A ⊗ B)(v ⊗ w) = (-1)^{|B| |v|} A v ⊗ B w`. -/
def spinorDensity {p : ℕ} {spin : Fin p → ℕ} {parity : Fin p → ℕ → ZMod 2} :
    ∀ (U : List (Fin p)), Spinor spin U → SiteMatrix ℂ (pieceSites spin parity) [] U
  | [], ψ => Matrix.of fun _ _ => ψ () * star (ψ ())
  | _ :: _, ψ => Matrix.of fun y _ =>
      sgn ℂ (signExp y) * (ψ (y.1.1, rowOf y.2) * star (ψ (y.1.2, colOf y.2)))
where
  /-- The Koszul exponent `τ(s, s') = ∑_{i < j} |s'_i| (|s_j| + |s'_j|)` of a coordinate. -/
  signExp : ∀ {U : List (Fin p)}, WordSiteIdx (pieceSites spin parity) U → ZMod 2
    | [], _ => 0
    | a :: _, y => parity a y.1.2.val * Overlap.wordParity (pieceSites spin parity) y.2 + signExp y.2
  /-- The row indices of a coordinate of a word of sites. -/
  rowOf : ∀ {U : List (Fin p)}, WordSiteIdx (pieceSites spin parity) U → WordIdx spin U
    | [], _ => ()
    | _ :: _, y => (y.1.1, rowOf y.2)
  /-- The column indices of a coordinate of a word of sites. -/
  colOf : ∀ {U : List (Fin p)}, WordSiteIdx (pieceSites spin parity) U → WordIdx spin U
    | [], _ => ()
    | _ :: _, y => (y.1.2, colOf y.2)

/-- A spinor is homogeneous: all its nonzero coordinates have one parity. -/
def Spinor.Homogeneous {p : ℕ} {spin : Fin p → ℕ} (parity : Fin p → ℕ → ZMod 2)
    {U : List (Fin p)} (ψ : Spinor spin U) : Prop :=
  ∃ e : ZMod 2, ∀ s, ψ s ≠ 0 → spinParity s = e
where
  /-- The parity of a basis vector of `S_U`. -/
  spinParity : ∀ {U : List (Fin p)}, WordIdx spin U → ZMod 2
    | [], _ => 0
    | a :: _, s => parity a s.1.val + spinParity s.2

/-- **A spinor put in the gap of another**, with the Koszul sign of carrying it past the sites after the gap:
`(ψ, ξ) ↦ (-1)^{|ξ| |s_r|} ψ(s_l, s_r) ξ(s_m)` at `(s_l, s_m, s_r)` (Theorem 15.20: the density of a tree is the
product of the block densities ordered by the super flip). -/
def gapSpinor {p : ℕ} {spin : Fin p → ℕ} (parity : Fin p → ℕ → ZMod 2) :
    ∀ (Ul Ur Um : List (Fin p)), Spinor spin (Ul ++ Ur) → Spinor spin Um → Spinor spin (Ul ++ Um ++ Ur)
  | [], Ur, Um, ψ, ξ => fun s =>
      Overlap.sgn ℂ (Spinor.Homogeneous.spinParity parity (appendEquiv spin Um Ur s).1 *
          Spinor.Homogeneous.spinParity parity (appendEquiv spin Um Ur s).2) *
        (ψ (appendEquiv spin Um Ur s).2 * ξ (appendEquiv spin Um Ur s).1)
  | _ :: Ul, Ur, Um, ψ, ξ => fun s => gapSpinor parity Ul Ur Um (fun t => ψ (s.1, t)) ξ s.2

/-- **The coordinates of an operator** on the graded tensor product `S_U`: the coordinate at `(E_{s_1 s'_1}, …)` is
`(-1)^{τ(s, s')} X(s, s')`, as for `spinorDensity`, which is the case `X = ψ ψ^*`. -/
def siteOpCoords {p : ℕ} {spin : Fin p → ℕ} (parity : Fin p → ℕ → ZMod 2) (U : List (Fin p))
    (X : Matrix (WordIdx spin U) (WordIdx spin U) ℂ) : SiteMatrix ℂ (pieceSites spin parity) [] U :=
  Matrix.of fun y _ => Overlap.sgn ℂ (spinorDensity.signExp y) * X (spinorDensity.rowOf y) (spinorDensity.colOf y)

section SiteOperators

variable {p : ℕ} {spin : Fin p → ℕ} (parity : Fin p → ℕ → ZMod 2)

end SiteOperators

/-- The term of an expression of the datum at fixed labels (`Expr.term`), an opened map. -/
def termOf {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
    {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.OMap u v :=
  Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat R.resolution
    R.readerCount R.wordReader e ℓ

/-- The basis indices of a basis tuple of a word of pieces, as a list. -/
def wordIdxNats {p : ℕ} {spin : Fin p → ℕ} : ∀ {U : List (Fin p)}, WordIdx spin U → List ℕ
  | [], _ => []
  | _ :: _, s => s.1.val :: wordIdxNats s.2

/-- **The coordinate of a product of block spinors** at a list of basis indices `idx` of the word
(Section 15): the product over the blocks of the block coordinates at their positions, with the
Koszul sign of carrying the concatenated positions of the blocks to the order of the word. A block is
the index of its spinor and the list of its positions. -/
def blockProductC {p : ℕ} (parity : Fin p → ℕ → ZMod 2) {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (word : List (Fin p)) (blocks : List (Fin m × List ℕ)) (idx : List ℕ) : ℂ :=
  let par : ℕ → ZMod 2 := fun q => if h : q < word.length then parity word[q] (idx.getD q 0) else 0
  let order := blocks.flatMap Prod.snd
  sgn ℂ (∑ a : Fin order.length, ∑ b : Fin order.length,
      if a < b ∧ order[b] < order[a] then par order[a] * par order[b] else 0) *
    (blocks.map fun block => coeff block.1 (block.2.map fun q => idx.getD q 0)).prod

/-- The field of the scalars of the tree and cup densities: the subfield of `ℂ` generated by the
complex image of `L`, the coordinates of the block spinors and their conjugates (Theorem 15.20: the
scalar is the positive trace of the density, read in `L`, over the squared norm of the product of
block spinors). -/
def blockScalarField (L : ExactFieldPresentation) {m : ℕ} (coeff : Fin m → List ℕ → ℂ) :
    Subfield ℂ :=
  Subfield.closure (Set.range L.complexEmbedding ∪
    Set.range (fun kl : Fin m × List ℕ => coeff kl.1 kl.2) ∪
    Set.range (fun kl : Fin m × List ℕ => starRingEnd ℂ (coeff kl.1 kl.2)))

/-- The action of the slot permutations on reader slots (Lemma 13.27: `α_g Θ_i = Θ_{g(i)} α_g`),
the transport of the reader slots of a tree state past the coupons attached to their right. -/
def RecordDatum.slotAct {L : ExactFieldPresentation} (R : RecordDatum L) (g : R.Perms)
    (a : Fin R.letters) (i : ℕ) : ℕ :=
  if h : i < R.readerCount a then (R.readerAct g a ⟨i, h⟩).val else i

/-- **The reader that selects the piece of a letter** (for Lemma 15.23): the last of the
recorded reader slots, which is the outermost reader (`TreeVertex.readAt` appends, and the transport
by coupon labels acts slot by slot). The term lies in the range of the outermost reader, a
projection; the earlier readers are orthogonal projections of the same letter, so the term vanishes
unless they agree with it. `none` when no reader was recorded. -/
def RecordDatum.selectingSlot {L : ExactFieldPresentation} (R : RecordDatum L) (a : Fin R.letters)
    (rs : List ℕ) : Option (Fin (R.readerCount a)) :=
  rs.getLast?.bind fun i => if h : i < R.readerCount a then some ⟨i, h⟩ else none

/-- **The piece selected on a letter by its reader slots**, read from the finite table `pieceAt` of
the pieces at each letter and selecting slot (Lemma 15.17). -/
def RecordDatum.pieceOfTable {L : ExactFieldPresentation} (R : RecordDatum L) {p : ℕ}
    (pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin p) (a : Fin R.letters)
    (rs : List ℕ) : Fin p :=
  pieceAt a (R.selectingSlot a rs)

/-- The index read at the place `i` of the sextuple of labels of a list of length `len`: the place
itself for a list of a step, and `0, 0, 0, 6, 6, 0` (past the end at the places `3`, `4`) for the one
label of a state. -/
def labelSixIndex (len i : ℕ) : ℕ := if len < 2 then [0, 0, 0, 6, 6, 0].getD i 0 else i

/-- The labels of a vertex as a sextuple: the labels of the step that introduced it, `1` past the
end. A coupon attached by a step carries six labels, the coupon's own label last; a state vertex
carries its one label `g` and reads as `(g, g, g, 1, 1, g)`, the labels of the step inserting the
state into the empty word, so that the last of the six is the coupon's own label for every vertex
(Lemma 15.24: the block is read at the coupon's label). -/
def vertexLabelSix {G : Type} [One G] (ls : List G) : Fin 6 → G :=
  fun i => ls.getD (labelSixIndex ls.length i) 1

/-- The pieces at the two positions of a cap on a word of pieces `U`. -/
def capInputPieces {n p : ℕ} {S : CouponSignature n} {G : Type} (U : List (Fin p))
    (x : CapVertex S G) (j : ℕ) : Option (Fin p) :=
  x.positions[j]?.bind fun q => U[q]?

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The slot pieces** (Lemma 15.17): a letter with its reader slot, one slot on a letter without readers. -/
abbrev SlotPiece : Type := Σ a : Fin R.letters, Fin (max 1 (R.readerCount a))

variable {R}

/-- The reader of a letter at a slot piece over it: the reader at the slot, the identity on a letter without
readers. -/
def readerOfSlot (laws : R.Laws) (s : R.SlotPiece) : R.OMap [s.1] [s.1] :=
  if h : s.2.val < R.readerCount s.1 then oreader laws s.1 ⟨s.2.val, h⟩ else oid laws [s.1]

end RecordDatum

/-- **The shared data of the verification** (Section 15): the pieces with their spin spaces,
each read at a reader slot of its letter by the reader of that slot, and the table of block spinors. These do not
depend on the verification component, nor on the letters without pieces. -/
structure VerShared {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) where
  /-- The pieces (Lemma 15.17), each over a physical letter. -/
  pieces : ℕ
  base : Fin pieces → Fin R.letters
  /-- The spin dimension `d_B` of the letter algebra `H_a = End(S_a)` (Section 15). -/
  spin : Fin pieces → ℕ
  /-- The spin spaces are nonzero: `d_B` is the dimension of a nonzero block (Section 15). -/
  spin_pos : ∀ a, 0 < spin a
  /-- The parities of the spin basis of `S_a`. -/
  parity : Fin pieces → ℕ → ZMod 2
  /-- The reader of each piece: the reader of its letter at its reader point (Lemma 15.17). -/
  reader : PieceReaders base
  /-- **The reader slot of a piece** (Lemma 15.17): the slot of its letter at which the piece is read, the one slot of
  a letter without readers. -/
  slotOf : (p : Fin pieces) → Fin (max 1 (R.readerCount (base p)))
  /-- Distinct pieces over a letter with readers sit at distinct slots. -/
  slot_injective : ∀ p p', (⟨base p, slotOf p⟩ : R.SlotPiece) = ⟨base p', slotOf p'⟩ → 0 < R.readerCount (base p) →
    p = p'
  /-- The reader of a piece is the reader of its letter at its slot (Lemma 15.17). -/
  reader_slotOf : ∀ p, reader p = R.readerOfSlot laws ⟨base p, slotOf p⟩
  /-- The number of block spinors (Theorem 15.20: finitely many rays independent of the size of the
  tree). -/
  blockCount : ℕ
  /-- The word of pieces of each block spinor. -/
  blockSites : Fin blockCount → List (Fin pieces)
  /-- The coordinates of each block spinor, at the list of its basis indices. -/
  blockCoeff : Fin blockCount → List ℕ → ℂ

/-- **The reader slots of the shared data** (Lemma 15.17): every letter carries pieces, the piece selected on a letter
by each of its reader slots, the slots of a letter with readers being in bijection with the pieces over it. -/
structure VerSlots {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
    extends toShared : VerShared R laws where
  /-- Every physical letter carries a piece (Lemma 15.17: the reader ranges of a letter sum to it). -/
  base_onto : ∀ a : Fin R.letters, ∃ p, base p = a
  /-- The piece selected on a letter by its selecting reader slot (Lemma 15.17); `none` stands for
  a letter without reader. -/
  pieceAt : (a : Fin R.letters) → Option (Fin (R.readerCount a)) → Fin pieces
  base_pieceAt : ∀ a i, base (pieceAt a i) = a
  /-- The pieces over a letter with readers are its reader points (Lemma 15.17): one piece for each
  reader slot, every piece over the letter obtained once. A letter without readers has dimension
  zero (`RecordDatum.Laws.reader_sum`). -/
  pieceAt_bijective : ∀ a : Fin R.letters, 0 < R.readerCount a → Function.Bijective fun i : Fin (R.readerCount a) =>
    (⟨pieceAt a (some i), base_pieceAt a (some i)⟩ : {p : Fin pieces // base p = a})
  reader_pieceAt : ∀ (a : Fin R.letters) (i : Fin (R.readerCount a)),
    reader (pieceAt a (some i)) =
      ocast R (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm
        (congrArg (fun x => [x]) (base_pieceAt a (some i))).symm (oreader laws a i)
  /-- The piece over a letter with readers at the reader slot of a piece is the piece. -/
  pieceAt_slotOf : ∀ (p : Fin pieces) (h : 0 < R.readerCount (base p)),
    pieceAt (base p) (some ⟨(slotOf p).val, lt_of_lt_of_eq (slotOf p).isLt (max_eq_right h)⟩) = p

/-- **The letter algebras of the shared data** (Lemmas 15.16, 15.17 and 15.24): the
neutral projections of the letter algebras of the pieces, the supplied passages, the neutral maps, the available
supports and the block tables at the coupons. -/
structure VerLetters {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
    extends toSlots : VerSlots R laws where
  /-- The neutral projections of the letter algebras (Lemma 15.16: subobjects; Lemma 15.17: `H_Y = Y Y^v`):
  self-adjoint idempotents; the neutral object of a word of pieces is the range of `⊗Q_a`. Its unit is the reader
  of the piece bent by the cup (`proj_unit`); the range lies on the piece when `VerLetters.OnPieces` holds. -/
  proj : R.LetterProjections base
  proj_idem : ∀ a, ocomp laws (proj a) (proj a) = proj a
  proj_adj : ∀ a, oadj laws (proj a) = proj a
  /-- The range of the neutral projection is closed under the product of the letter algebra
  (Lemma 15.17). -/
  proj_mul : ∀ a, ocomp laws (projWord laws proj [a])
      (ocomp laws (letterMul laws a) (projWord laws proj [a, a])) =
    ocomp laws (letterMul laws a) (projWord laws proj [a, a])
  /-- **The neutral projection is symmetric for the Frobenius form of the letter algebra**: it leaves the
  copairing `μ^* η` invariant, `(Q_a ⊗ 1) μ^* η = (1 ⊗ Q_a) μ^* η`, equivalently `ε(Q_a(x) y) = ε(x Q_a(y))`
  (Lemma 15.17: the counit lives in grade zero and grades add under the product). -/
  proj_copair : ∀ a, ocomp laws (otensor laws (proj a) (oid laws [base a, R.dual (base a)]))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a))) =
    ocomp laws (otensor laws (oid laws [base a, R.dual (base a)]) (proj a))
      (ocomp laws (oadj laws (letterMul laws (base := base) a)) (ocup laws (base a)))
  /-- (i) The supplied passages `H_a Y_b → Y_b H_a` of the letter algebras past the physical letters
  (Lemmas 15.16 and 15.24), uncut: a unitary from the range of `Q_a ⊗ 1` onto the range of `1 ⊗ Q_a`. A cut by
  a component is applied outside, at the left end of the word. -/
  pass : R.Passages base
  pass_unitary_left : ∀ a b, ocomp laws (oadj laws (pass a b)) (pass a b) = otensor laws (proj a) (oid laws [b])
  pass_unitary_right : ∀ a b, ocomp laws (pass a b) (oadj laws (pass a b)) = otensor laws (oid laws [b]) (proj a)
  pass_proj : ∀ a b, pass a b = ocomp laws (pass a b) (otensor laws (proj a) (oid laws [b]))
  /-- The supplied passages are bimodule maps (for Theorem 15.20). -/
  pass_bimodule : ∀ a b, R.LeftLinear (pass a b) ∧
    (∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim ([b] ++ [base a, R.dual (base a)]))
          (WordIdx R.letterDim ([b] ++ [base a, R.dual (base a)])) L.K)) *
        atUnit (R.regAlgebra laws) (pass a b) =
      atUnit (R.regAlgebra laws) (pass a b) * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim ([base a, R.dual (base a)] ++ [b]))
          (WordIdx R.letterDim ([base a, R.dual (base a)] ++ [b])) L.K))) ∧
    RightLin (R.regAlgebra laws)
      (wordPassage (R.refPassage laws) ([base a, R.dual (base a)] ++ [b]))
      (wordPassage (R.refPassage laws) ([b] ++ [base a, R.dual (base a)]))
      (atUnit (R.regAlgebra laws) (pass a b))
  /-- **The supplied passages pass the cups of the physical letters** (Lemma 15.24: a structural neutral tensor
  is carried past a physical letter by the supplied passage; Lemma 15.16): the letter algebra `H_a` passes the
  cup of `Y_c Y_c^v`, `passLetter_[a] (Q_a ⊗ cup) = cup ⊗ Q_a`. -/
  pass_cup : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (proj a) (ocup laws (base c))) =
    otensor laws (ocup laws (base c)) (proj a)
  /-- **The supplied passages pass the neutral projection of the passed letter algebra** (Lemma 15.16: the
  symmetry by cabling is natural for the structure maps; Lemma 15.24): `passLetter_[a] (Q_a ⊗ Q_c) =
  (Q_c ⊗ Q_a) passLetter_[a]`. -/
  pass_projSlot : ∀ a c, ocomp laws (passLetter laws pass c [a]) (otensor laws (proj a) (proj c)) =
    ocomp laws (otensor laws (proj c) (proj a)) (passLetter laws pass c [a])
  /-- **The neutral maps** between words of pieces (Lemma 15.16: the R-relative neutral objects, their structure
  maps, the actual projections thus natural, adjoints, tensor products, dualities, composites, linear spans and
  subobjects), uncut: bimodule maps between the ranges of the neutral projections, containing the
  structure maps and closed under composition, tensor product and adjoint. -/
  neutral : ∀ U V : List (Fin pieces), Submodule L.K (R.OMap (R.jflat base U) (R.jflat base V))
  neutral_proj : ∀ {U V} f, f ∈ neutral U V → compress laws proj f = f
  neutral_bimodule : ∀ {U W} f, f ∈ neutral U W → R.LeftLinear f ∧
    (∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.jflat base W)) (WordIdx R.letterDim (R.jflat base W)) L.K)) *
          atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.jflat base U)) (WordIdx R.letterDim (R.jflat base U)) L.K))) ∧
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat base U))
      (wordPassage (R.refPassage laws) (R.jflat base W)) (atUnit (R.regAlgebra laws) f)
  neutral_id : ∀ U, projWord laws proj U ∈ neutral U U
  neutral_mul : ∀ a, compress laws proj (letterMul laws a) ∈ neutral [a, a] [a]
  neutral_unit : ∀ a, compress laws proj (letterUnit laws a) ∈ neutral [] [a]
  neutral_symm : ∀ a c, compress laws proj (symm laws pass a c) ∈ neutral [a, c] [c, a]
  neutral_comp : ∀ {U V W} (f : R.OMap (R.jflat base U) (R.jflat base V))
    (g : R.OMap (R.jflat base V) (R.jflat base W)),
    f ∈ neutral U V → g ∈ neutral V W → ocomp laws g f ∈ neutral U W
  neutral_tensor : ∀ {U V U' V'} (f : R.OMap (R.jflat base U) (R.jflat base V))
    (g : R.OMap (R.jflat base U') (R.jflat base V')),
    f ∈ neutral U V → g ∈ neutral U' V' →
      ocast R (jflat_append base U U').symm (jflat_append base V V').symm (otensor laws f g) ∈
        neutral (U ++ U') (V ++ V')
  neutral_adj : ∀ {U V} (f : R.OMap (R.jflat base U) (R.jflat base V)),
    f ∈ neutral U V → oadj laws f ∈ neutral V U
  /-- **Every neutral map passes every physical letter by the supplied passages** (Lemma 15.16, the projection
  rule; Lemma 15.24). -/
  pass_natural : ∀ {U V} (f : R.OMap (R.jflat base U) (R.jflat base V)) (b : Fin R.letters),
    f ∈ neutral U V →
      ocomp laws (passWord laws pass b V) (otensor laws f (oid laws [b])) =
        ocomp laws (otensor laws (oid laws [b]) f) (passWord laws pass b U)
  /-- **The unit of the letter algebra of a piece is neutral** (Lemma 15.17: `H_Y = Y Y^v` for the selected
  piece `Y`, with unit `id_Y`): the reader of the piece bent by the cup lies in the range of `Q_a`. -/
  proj_unit : ∀ a, ocomp laws (proj a) (pieceCup laws reader a) = pieceCup laws reader a
  /-- The minimal available projections (for Theorem 15.20): self-adjoint central idempotents. -/
  avail : Set (R.Reg → L.K)
  avail_central : ∀ z ∈ avail, R.IsCentral z ∧ R.prod z z = z ∧ R.star z = z
  avail_ne_zero : ∀ z ∈ avail, z ≠ 0
  /-- There are finitely many available supports (for Theorem 15.20). -/
  avail_finite : avail.Finite
  /-- The block spinor of a vertex of a tree state, as a finite table at its coupon, its labels and, at each
  output, the piece, its accumulated twist and its accumulated parity (`none` at internal outputs;
  `treeOutputKeysP`) (Theorem 15.20: the block density of a vertex is the graded marginal of the whole density, on
  one of finitely many rays determined by the vertex, the selected pieces, the slot twists carried to them by
  inserted states and the parities of those states' compressed coupons, and the even projection of a
  coupon may be spanned by a vector of either parity; Lemma 15.24: the vertex table records the component
  reached at its gap), the available support of the member reached at the gap of the vertex being a key. -/
  blockTree : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → avail →
    (Fin (R.signature.output k).length → Option (Fin pieces × R.Perms × ZMod 2)) → Fin blockCount
  /-- The block spinor of a cap of a cap system, keyed at the component reached at its gap and at each input by the
  piece, its accumulated twist and its accumulated parity (`capInputKeysP`). -/
  blockCap : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → avail →
    (Fin (R.signature.input k).length → Option (Fin pieces × R.Perms × ZMod 2)) → Fin blockCount

/-- **The letter algebras lie on the pieces** (Lemma 15.17: `H_Y = Y Y^v` for the selected piece `Y`): the first leg
of the letter algebra of a piece is read by the reader of the piece. -/
def VerLetters.OnPieces {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws) :
    Prop :=
  ∀ a, ocomp laws (otensor laws (S.reader a) (oid laws [R.dual (S.base a)])) (S.proj a) = S.proj a

/-- **The fresh blocks of block tables** (for Theorem 15.20): the blocks of the tree table at the state
coupons and of the cap table at the cap coupons, read on a word of pieces over the outputs (inputs) of the coupon
with the trivial twist and parity zero at every output (input), at the component `z` reached at its gap. The
verification data at a component carry a block state at the fresh blocks of that component only; the block at any
other key is the graded marginal of a tree or cap density (Theorem 15.20: each block density is the marginal of the
actual whole density taken by the neutral units). -/
def FreshBlockOf {L : ExactFieldPresentation} (R : RecordDatum L) {p m : ℕ} (A : Set (R.Reg → L.K))
    (base : Fin p → Fin R.letters)
    (blockTree : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → A →
      (Fin (R.signature.output k).length → Option (Fin p × R.Perms × ZMod 2)) → Fin m)
    (blockCap : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → A →
      (Fin (R.signature.input k).length → Option (Fin p × R.Perms × ZMod 2)) → Fin m) (z : A) (b : Fin m) : Prop :=
  (∃ (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (U : List (Fin p)), R.signature.input k = [] ∧
      U.map base = R.signature.output k ∧ b = blockTree k lab z fun j => (U[j.val]?).map fun q => (q, 1, 0)) ∨
    (∃ (k : Fin R.signature.coupons) (lab : Fin 6 → R.Perms) (U : List (Fin p)), R.signature.output k = [] ∧
      U.map base = R.signature.input k ∧ b = blockCap k lab z fun j => (U[j.val]?).map fun q => (q, 1, 0))

/-- The fresh blocks of the shared data at the component `z`. -/
def VerLetters.FreshBlock {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)
    (z : S.avail) (b : Fin S.blockCount) : Prop :=
  FreshBlockOf R S.avail S.base S.blockTree S.blockCap z b

/-- **The fresh keys** (Section 15): a state coupon with its labels and a word of pieces over its outputs, or a cap
coupon with its labels and a word of pieces over its inputs. -/
abbrev FreshKeyOf {L : ExactFieldPresentation} (R : RecordDatum L) {p : ℕ} (base : Fin p → Fin R.letters) : Type :=
  (Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) ×
      {U : List (Fin p) // R.signature.input k = [] ∧ U.map base = R.signature.output k}) ⊕
    (Σ k : Fin R.signature.coupons, (Fin 6 → R.Perms) ×
      {U : List (Fin p) // R.signature.output k = [] ∧ U.map base = R.signature.input k})

/-- The word of pieces of a fresh key. -/
def FreshKeyOf.sites {L : ExactFieldPresentation} {R : RecordDatum L} {p : ℕ} {base : Fin p → Fin R.letters} :
    FreshKeyOf R base → List (Fin p)
  | .inl x => x.2.2.1
  | .inr x => x.2.2.1

/-- **The fresh block of a fresh key at a component**: the tree block of a state coupon, the cap block of a cap
coupon, with the trivial twist and parity zero at every output (input). -/
def freshBlockOf {L : ExactFieldPresentation} {R : RecordDatum L} {p m : ℕ} {A : Set (R.Reg → L.K)}
    {base : Fin p → Fin R.letters}
    (blockTree : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → A →
      (Fin (R.signature.output k).length → Option (Fin p × R.Perms × ZMod 2)) → Fin m)
    (blockCap : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) → A →
      (Fin (R.signature.input k).length → Option (Fin p × R.Perms × ZMod 2)) → Fin m) (z : A) :
    FreshKeyOf R base → Fin m
  | .inl ⟨k, lab, U⟩ => blockTree k lab z fun j => (U.1[j.val]?).map fun q => (q, 1, 0)
  | .inr ⟨k, lab, U⟩ => blockCap k lab z fun j => (U.1[j.val]?).map fun q => (q, 1, 0)

/-- **The blocks keyed at a support**: the blocks of the tree and cap tables there. -/
def VerLetters.KeyedAt {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)
    (z : R.Reg → L.K) (b : Fin S.blockCount) : Prop :=
  ∃ hz : z ∈ S.avail, (∃ k lab o, S.blockTree k lab ⟨z, hz⟩ o = b) ∨ (∃ k lab o, S.blockCap k lab ⟨z, hz⟩ o = b)

/-- **The shared data read with other parities of the spin bases** (Lemma 15.17: the parity of each pair is read
from its two blocks at the member). -/
abbrev VerLetters.withParity {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)
    (par : Fin S.pieces → ℕ → ZMod 2) : VerLetters R laws :=
  { S with parity := par }

/-- **The piece moved by a slot permutation** (as `VerificationData.pieceTw`, on the shared data). -/
def VerLetters.pieceTwS {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws)
    (g : R.Perms) (p : Fin S.pieces) : Fin S.pieces :=
  if h : ∃ i, S.pieceAt (S.base p) (some i) = p then
    S.pieceAt (S.base p) (some (R.readerAct g (S.base p) h.choose))
  else p

/-- **The verification data at one component** (Theorems 13.32 and 15.20 and Lemmas 15.17 and 15.24): the
component `e`, the supplied passages cut by it, the actual neutral maps with the complex super fibre `ω`,
and the densities of the record's trees. -/
structure VerComp {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws) where
  /-- (iv) A simple component `e` of the unit (for Theorem 15.20): a central idempotent of `R`. The component
  containing the block `α` of the reading is the one of `VerificationData`; the others are reached from it by
  slot moves and by the transport along words. -/
  comp : R.Reg → L.K
  comp_central : R.IsCentral comp
  comp_idem : R.prod comp comp = comp
  /-- The component is an available support (for Theorem 15.20); in particular it is nonzero. -/
  comp_avail : comp ∈ S.avail
  /-- The block spinors keyed at the component are homogeneous for the parities of the pieces. -/
  blocks_homogeneous : ∀ b, S.KeyedAt comp b → Spinor.Homogeneous S.parity (spin := S.spin) (U := S.blockSites b)
    fun s => S.blockCoeff b (wordIdxNats s)
  /-- **`e` passes the ranges of the letter algebras** (Lemma 15.17: on `H_Y = Y Y^v` both supports are `e`); it
  need not pass the physical letters. -/
  comp_passes_words : ∀ U : List (Fin S.pieces), PassesOn (R.leftMul comp)
    (wordPassage (R.refPassage laws) (R.jflat S.base U)) (atUnit (R.regAlgebra laws) (projWord laws S.proj U))
  /-- (iii) The actual neutral maps between words of pieces (for Theorem 15.20). -/
  actual : ∀ U V : List (Fin S.pieces), Submodule L.K (R.OMap (R.jflat S.base U) (R.jflat S.base V))
  /-- The super fibre `ω` (for Theorem 15.20) on complex readings, in the coordinates of
  `End(S_a)`. -/
  omega : ∀ U V : List (Fin S.pieces), R.OMapC (R.jflat S.base U) (R.jflat S.base V) →ₗ[ℂ]
    SiteMatrix ℂ (pieceSites S.spin S.parity) U V
  /-- Actual maps are cut by `e`. -/
  actual_cut : ∀ U V f, f ∈ actual U V → ocut R comp f = f
  /-- Actual maps are maps between the ranges of the neutral projections. -/
  actual_proj : ∀ U V f, f ∈ actual U V → compress laws S.proj f = f
  /-- Actual maps are bimodule maps `F(U) → F(W)` (Lemmas 13.19, 13.25 and 15.16): left-linear opened
  maps whose value at the unit commutes with left multiplication on its `R` line and is
  right-linear for the passages of the words. -/
  actual_bimodule : ∀ {U W} f, f ∈ actual U W → R.LeftLinear f ∧
    (∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.jflat S.base W)) (WordIdx R.letterDim (R.jflat S.base W)) L.K)) *
          atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim (R.jflat S.base U)) (WordIdx R.letterDim (R.jflat S.base U)) L.K))) ∧
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) (R.jflat S.base U))
      (wordPassage (R.refPassage laws) (R.jflat S.base W)) (atUnit (R.regAlgebra laws) f)
  /-- The identity, the letter algebra structure and the symmetry are actual. -/
  id_mem : ∀ U, ocut R comp (projWord laws S.proj U) ∈ actual U U
  mul_mem : ∀ a, ocut R comp (compress laws S.proj (letterMul laws a)) ∈ actual [a, a] [a]
  unit_mem : ∀ a, ocut R comp (compress laws S.proj (letterUnit laws a)) ∈ actual [] [a]
  symm_mem : ∀ a c, ocut R comp (compress laws S.proj (symm laws S.pass a c)) ∈ actual [a, c] [c, a]
  /-- Closure under composition, tensor product and adjoint. -/
  comp_mem : ∀ {U V W} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base V) (R.jflat S.base W)),
    f ∈ actual U V → g ∈ actual V W → ocomp laws g f ∈ actual U W
  tensor_mem : ∀ {U V U' V'} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base U') (R.jflat S.base V')),
    f ∈ actual U V → g ∈ actual U' V' →
      ocast R (jflat_append S.base U U').symm (jflat_append S.base V V').symm (otensor laws f g) ∈
        actual (U ++ U') (V ++ V')
  adj_mem : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)),
    f ∈ actual U V → oadj laws f ∈ actual V U
  /-- The diagrams (Theorem 15.22: words in a fixed finite list of tensors): they span the actual maps,
  are closed under composition, tensor product and adjoint, and contain the structure maps. -/
  diagrams : ∀ U V : List (Fin S.pieces), Set (R.OMap (R.jflat S.base U) (R.jflat S.base V))
  diagrams_span : ∀ U V, Submodule.span L.K (diagrams U V) = actual U V
  diagrams_comp : ∀ {U V W} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base V) (R.jflat S.base W)),
    f ∈ diagrams U V → g ∈ diagrams V W → ocomp laws g f ∈ diagrams U W
  diagrams_tensor : ∀ {U V U' V'} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base U') (R.jflat S.base V')),
    f ∈ diagrams U V → g ∈ diagrams U' V' →
      ocast R (jflat_append S.base U U').symm (jflat_append S.base V V').symm (otensor laws f g) ∈
        diagrams (U ++ U') (V ++ V')
  diagrams_adj : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)),
    f ∈ diagrams U V → oadj laws f ∈ diagrams V U
  diagrams_id : ∀ U, ocut R comp (projWord laws S.proj U) ∈ diagrams U U
  diagrams_mul : ∀ a, ocut R comp (compress laws S.proj (letterMul laws a)) ∈ diagrams [a, a] [a]
  diagrams_unit : ∀ a, ocut R comp (compress laws S.proj (letterUnit laws a)) ∈ diagrams [] [a]
  diagrams_symm : ∀ a c, ocut R comp (compress laws S.proj (symm laws S.pass a c)) ∈ diagrams [a, c] [c, a]
  /-- **Whole finite type of the diagrams** (for Theorem 15.20): their complex readings lie on
  finitely many projective rays between every two words. -/
  diagrams_finiteType : ∀ U V, (projectiveRay ℂ '' (cplx '' diagrams U V)).Finite
  /-- `ω` is a functor (for Theorem 15.20). -/
  omega_comp : ∀ {U V W} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base V) (R.jflat S.base W)),
    f ∈ actual U V → g ∈ actual V W →
      omega U W (cplx (ocomp laws g f)) = omega V W (cplx g) * omega U V (cplx f)
  /-- `ω` reads the identity of a word of live pieces as the identity (Lemma 15.17: the letter algebras are read under
  their supports; a piece is live when the component does not cut its letter algebra to zero). -/
  omega_id : ∀ U, (∀ p ∈ U, ocut R comp (S.proj p) ≠ 0) → omega U U (cplx (ocut R comp (projWord laws S.proj U))) = 1
  /-- `ω` is monoidal: the tensor product goes to the tensor product of coordinates. -/
  omega_tensor : ∀ {U V U' V'} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V))
    (g : R.OMap (R.jflat S.base U') (R.jflat S.base V')),
    f ∈ actual U V → g ∈ actual U' V' →
      omega (U ++ U') (V ++ V')
          (cplx (ocast R (jflat_append S.base U U').symm (jflat_append S.base V V').symm
            (otensor laws f g))) =
        siteKron (omega U V (cplx f)) (omega U' V' (cplx g))
  /-- `ω` is a `*`-functor. -/
  omega_adj : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)),
    f ∈ actual U V → omega V U (cplx (oadj laws f)) = siteAdj (starRingEnd ℂ) (omega U V (cplx f))
  /-- `ω` is faithful on the component `e`. -/
  omega_faithful : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)),
    f ∈ actual U V → omega U V (cplx f) = 0 → f = 0
  /-- `ω` is faithful on the complex span of the actual maps (Theorem 13.32: faithfulness of the functor
  on the complex linear category). -/
  omega_faithful_span : ∀ {U V} (s : Finset (R.OMap (R.jflat S.base U) (R.jflat S.base V)))
    (z : R.OMap (R.jflat S.base U) (R.jflat S.base V) → ℂ), (∀ f ∈ s, f ∈ actual U V) →
      ∑ f ∈ s, z f • omega U V (cplx f) = 0 → ∑ f ∈ s, z f • cplx f = 0
  /-- Every actual map is read as an even map. -/
  omega_even : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)),
    f ∈ actual U V → omega U V (cplx f) * parityOp (S := pieceSites S.spin S.parity) U =
      parityOp (S := pieceSites S.spin S.parity) V * omega U V (cplx f)
  /-- The letter algebras of the live pieces are the matrix superalgebras `End(S_a)` (for Theorem 15.20). -/
  omega_mul : ∀ a, ocut R comp (S.proj a) ≠ 0 →
    omega [a, a] [a] (cplx (ocut R comp (compress laws S.proj (letterMul laws a)))) =
      siteMul (S := pieceSites S.spin S.parity) a
  omega_unit : ∀ a, ocut R comp (S.proj a) ≠ 0 →
    omega [] [a] (cplx (ocut R comp (compress laws S.proj (letterUnit laws a)))) =
      siteUnit (S := pieceSites S.spin S.parity) a
  /-- The symmetry by cabling of two live pieces is the super flip (for Theorem 15.20). -/
  omega_symm : ∀ a c, ocut R comp (S.proj a) ≠ 0 → ocut R comp (S.proj c) ≠ 0 →
    omega [a, c] [c, a] (cplx (ocut R comp (compress laws S.proj (symm laws S.pass a c)))) =
      siteSwap (S := pieceSites S.spin S.parity) a c
  /-- **The densities of the tree states** (for Theorem 15.20): at a complete labelling the
  root-cut density `h u u^*` of a tree state without grows (`Bend.IsFlatTreeState`) on a word of pieces,
  compressed to the selected pieces, is the action of a diagram. -/
  tree_density : ∀ (U : List (Fin S.pieces)) (t : Expr R.signature [] (U.map S.base)),
    Bend.IsFlatTreeState t → ∀ ℓ : Expr.Labels R.Perms R.readerCount t,
      ∃ y ∈ diagrams [] U,
        act laws S.pass U y = ocomp laws (pieceProj laws S.reader comp U) (ocomp laws (ocut R comp
          (ocomp laws (termOf R laws t ℓ) (oadj laws (termOf R laws t ℓ)))) (pieceProj laws S.reader comp U))
  /-- **The densities of the cup systems** (Theorem 15.20, last sentence; Lemma 15.24). -/
  cup_density : ∀ (U : List (Fin S.pieces)) (c : Expr R.signature (U.map S.base) []),
    IsCapSystem c → ∀ ℓ : Expr.Labels R.Perms R.readerCount c,
      ∃ y ∈ diagrams [] U,
        act laws S.pass U y = ocomp laws (pieceProj laws S.reader comp U) (ocomp laws (ocut R comp
          (ocomp laws (oadj laws (termOf R laws c ℓ)) (termOf R laws c ℓ))) (pieceProj laws S.reader comp U))
  /-- **The cut neutral maps are actual** (Lemma 15.16: the actual maps are the restrictions of actual maps, the
  neutral structure maps among them; Lemma 15.24: the linear category is the span of the diagrams). -/
  cut_neutral_mem : ∀ {U V} (f : R.OMap (R.jflat S.base U) (R.jflat S.base V)), f ∈ S.neutral U V →
    ocut R comp f ∈ actual U V
  /-- **Neutral states of the empty word are scalars on `e`** (Lemma 15.17: `e` is a simple component
  of the unit). -/
  unit_scalar : ∀ g ∈ actual [] [], ∃ c : L.K, g = c • ocut R comp (projWord laws S.proj [])
  /-- The actual neutral state of the block density of each fresh block (Theorem 15.20: the compressed density of
  a state coupon is a nonnegative multiple of an actual projection of rank one). -/
  blockState : ∀ k, S.FreshBlock ⟨comp, comp_avail⟩ k → R.OMap (R.jflat S.base []) (R.jflat S.base (S.blockSites k))
  blockState_mem : ∀ k (hk : S.FreshBlock ⟨comp, comp_avail⟩ k), blockState k hk ∈ actual [] (S.blockSites k)
  blockState_diagram : ∀ k (hk : S.FreshBlock ⟨comp, comp_avail⟩ k), blockState k hk ∈ diagrams [] (S.blockSites k)
  /-- The fibre entries of the diagrams lie in the field of the block coefficients (Lemma 15.24: the
realization is read in
a number field). -/
  diagrams_omega : ∀ U V f, f ∈ diagrams U V → ∀ y x,
    omega U V (cplx f) y x ∈ blockScalarField L S.blockCoeff
  /-- **The block densities are actual** (Theorem 15.20: each block density is an actual neutral state
  up to a scalar): on the live pieces the fibre image of the block state is the graded density of the block
  spinor. -/
  blockState_omega : ∀ k (hk : S.FreshBlock ⟨comp, comp_avail⟩ k), (∀ p ∈ S.blockSites k, ocut R comp (S.proj p) ≠ 0) →
    omega [] (S.blockSites k) (cplx (blockState k hk)) =
      spinorDensity (S.blockSites k) fun s => S.blockCoeff k (wordIdxNats s)

namespace VerComp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerLetters R laws}

/-- **A live piece at a component** (Lemma 15.17: on every verifying component under its supports): the component
does not cut the letter algebra of the piece to zero. -/
def Live (C : VerComp S) (p : Fin S.pieces) : Prop := ocut R C.comp (S.proj p) ≠ 0

/-- **A word of live pieces at a component**: the word is read at the component, and all its letter algebras are cut
there, the component passing each of them. -/
def LiveWord (C : VerComp S) (U : List (Fin S.pieces)) : Prop := ∀ p ∈ U, C.Live p

variable (C : VerComp S)

/-- The empty word is live. -/
theorem liveWord_nil : C.LiveWord [] := fun _ h => absurd h List.not_mem_nil

/-- A word `a :: U` is live exactly when `a` and `U` are. -/
theorem liveWord_cons_iff (a : Fin S.pieces) (U : List (Fin S.pieces)) :
    C.LiveWord (a :: U) ↔ C.Live a ∧ C.LiveWord U := by
  simp [LiveWord]

/-- A one-piece word is live exactly when the piece is. -/
theorem liveWord_singleton_iff (a : Fin S.pieces) : C.LiveWord [a] ↔ C.Live a := by
  simp [LiveWord]

/-- A concatenation is live exactly when both parts are. -/
theorem liveWord_append_iff (U W : List (Fin S.pieces)) : C.LiveWord (U ++ W) ↔ C.LiveWord U ∧ C.LiveWord W := by
  simp only [LiveWord, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- Live words are closed under concatenation. -/
theorem LiveWord.append {C : VerComp S} {U W : List (Fin S.pieces)} (hU : C.LiveWord U) (hW : C.LiveWord W) :
    C.LiveWord (U ++ W) :=
  (C.liveWord_append_iff U W).2 ⟨hU, hW⟩

/-- The left part of a live concatenation is live. -/
theorem LiveWord.left {C : VerComp S} {U W : List (Fin S.pieces)} (h : C.LiveWord (U ++ W)) : C.LiveWord U :=
  ((C.liveWord_append_iff U W).1 h).1

/-- The right part of a live concatenation is live. -/
theorem LiveWord.right {C : VerComp S} {U W : List (Fin S.pieces)} (h : C.LiveWord (U ++ W)) : C.LiveWord W :=
  ((C.liveWord_append_iff U W).1 h).2

/-- Every piece of a live word is live. -/
theorem LiveWord.of_mem {C : VerComp S} {U : List (Fin S.pieces)} (h : C.LiveWord U) {p : Fin S.pieces}
    (hp : p ∈ U) : C.Live p :=
  h p hp

end VerComp

/-- **The verification data of the odd record**: the shared data and the data at one component. -/
structure VerificationData {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
    extends toLetters : VerLetters R laws, toComp : VerComp toLetters

/-- **The component reads the block of the reading**: `ζ_α(e) = 1` (`α ≤ e`, Theorem 15.1). It holds at the component
of the entry calculation; along a slot orbit the reading is `ζ_α ∘ α_g`, and the members reached by the transport
along a word need not satisfy it. -/
def VerificationData.Reads {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    (V : VerificationData R laws) : Prop :=
  ∑ i, R.reading i * V.comp i = 1

/-- **The family of verification components reached from one component** (Section 15): members
indexed by `ι`, each a verification datum with the same shared part; the slot
permutations act on the members (`mv`, the component moved by `α_g`); and the transport of the support
through a word of pieces (`trm`, the member at the right end of the word, or none when the word
vanishes; Lemma 15.17: `h Y = Y k`), at which the states juxtaposed after the word and inserted in a gap act. -/
structure VerFamily {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (S : VerLetters R laws) where
  ι : Type
  /-- The parities of the spin bases of the pieces at each member (Lemma 15.17). -/
  par : ι → Fin S.pieces → ℕ → ZMod 2
  F : ∀ i, VerComp (S.withParity (par i))
  mv : R.Perms → ι → ι
  mv_comp : ∀ g i, R.slotAction g *ᵥ (F (mv g⁻¹ i)).comp = (F i).comp
  trm : ι → List (Fin S.pieces) → Option ι
  trm_some : ∀ i U j, trm i U = some j →
    ocut R (F i).comp (readerWord laws S.reader U) = rcut laws (F j).comp (readerWord laws S.reader U)
  trm_none : ∀ i U, trm i U = none → ocut R (F i).comp (readerWord laws S.reader U) = 0
  /-- The member moved by a slot permutation reads the parities of the pieces moved back (Lemma 15.17). -/
  parity_mv : ∀ g i, par (mv g i) = par i ∘ S.pieceTwS g⁻¹
  /-- Members with one component are equal. -/
  comp_injective : ∀ i j, (F i).comp = (F j).comp → i = j
  /-- The slot permutations act on the members. -/
  mv_inv : ∀ g i, mv g (mv g⁻¹ i) = i

namespace VerSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The piece selected on a letter by the reader slots applied to it (Lemma 15.17). -/
abbrev pieceOf (V : VerSlots R laws) : Fin R.letters → List ℕ → Fin V.pieces :=
  R.pieceOfTable V.pieceAt

/-- The base of the piece of `a` at a reading is `a`. -/
theorem base_pieceOf (V : VerSlots R laws) (a : Fin R.letters) (rs : List ℕ) :
    V.base (V.pieceOf a rs) = a :=
  V.base_pieceAt a _

end VerSlots

/-- A verification datum is read through its shared part where only the shared part is used. -/
instance {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} :
    CoeOut (VerificationData R laws) (VerShared R laws) :=
  ⟨fun V => V.toShared⟩

end SymPlGH.Evaluation.Odd.Record
