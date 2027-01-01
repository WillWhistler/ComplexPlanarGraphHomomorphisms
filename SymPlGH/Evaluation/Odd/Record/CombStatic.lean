module

public import SymPlGH.Evaluation.Odd.Record.CombStaticVecs
public import SymPlGH.Evaluation.Odd.Record.PassValues

/-!
# The static data of the combs over words

Lemma 15.24 (the comb of a word: the keys and the vectors of
its joins, the actions of the letter families, the passage coefficients of a letter across a word, the values of the
letters).

The static data of the combs over words read at the member `i₀` (`combStatic`, an `ElemStatic`): the keys of all
members at the comb (`combKeys`), the vectors of the ambient labels below the length `N` and at it (`combVops`), the
schemes of all members, the vector schemes, the test keys of `i₀` and the Gram key `0`; the actions `Xs b g` of the
letter elements `xs b g` and the passage coefficients `Pi A a' k g = Π^A(xs a' g)_k` at the outgoing frame `k` of the
letter (zero beyond the frames); the right letter at the member reached after the prefix, `nextMember`; the values of a
letter as a right child and as the first letter on the family of all its labels at the corner of the piece
(`isCornerFamily_leafAll`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ## The letter data -/

/-- The number of outgoing frames of a letter: the coordinates of its letter algebra. -/
abbrev dimF (b : Fin V.pieces) : ℕ := Fintype.card (WordIdx R.letterDim (R.jflat V.base [b]))

/-- The outgoing frames of a letter, numbered. -/
def enumF (b : Fin V.pieces) : Fin (V.dimF b) ≃ WordIdx R.letterDim (R.jflat V.base [b]) :=
  (Fintype.equivFin _).symm

variable {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b])

/-- **The actions of the letter elements.** -/
def combXs (b : Fin V.pieces) (g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K :=
  V.sAct [b] (xs b g)

/-- **The passage coefficients of a letter across a word**: the coefficient of the letter element `xs a' g` crossing
`A` at the outgoing frame `k`, zero beyond the frames. -/
def combPi (A : List (Fin V.pieces)) (a' : Fin V.pieces) (k g : Fin d) :
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K :=
  if h : k.val < V.dimF a' then V.passCoeff A a' (xs a' g) (V.enumF a' ⟨k.val, h⟩) else 0

/-! ## The values of the letters -/

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M) (labs : List (List (ℕ × ℕ))) (N : ℕ)

/-- **The value of a letter as a right child** at the member `j`: the tables of all its labels at the corner of the
piece at the keys of all members, the actions of the letter elements, the passage coefficients and their line
insertions (`letterOps`, no flagged products), the vector tables at the vectors of its position; its record. -/
def combRval (j : Fam.ι) (b : Fin V.pieces) : NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R ((V.memberOf Fam j).labelFamily [b] (V.pieceClassCorner Fam j [b]) (V.leafAllLabels [b]))
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
        ((V.allKeysOf Fam eι (.leaf [b])).map (mkey R)) (fun g : Fin d => mkey R (V.combXs xs b g))
        (fun a' k'' k' => hatKey R laws ([b].map V.base) (V.combPi xs [b] a' k'' k'))
        (fun e : Fin 0 => e.elim0)),
    vTab R ((V.memberOf Fam j).labelFamily [b] (V.pieceClassCorner Fam j [b]) (V.leafAllLabels [b]))
      (V.letterVops b), V.leafAllLabels [b]),
   (((V.allKeysOf Fam eι (.leaf [b])).length, d, b.val), ([], [])))

/-- The projected actions of the letter elements at a corner of one piece. -/
abbrev projXs (i₀ : Fam.ι) (a : Fin V.pieces) (D : (V.memberOf Fam i₀).NMor [] [a]) :
    List (Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × WordIdx R.letterDim ([a].map V.base)) L.K) :=
  1 :: List.ofFn fun g : Fin d =>
    (V.memberOf Fam i₀).stateMat [a] D * V.combXs xs a g * (V.memberOf Fam i₀).stateMat [a] D

/-- **The value of the first letter** at the member `i₀`, for its corner `D` and labels: the tables at the keys of
the comb, the actions of the letter elements, the passage coefficients and the products of the flagged projected
actions with them (`nodeList`), the vector tables at the vectors of the comb; the record of its flagged projected
actions (`letterRec`). -/
def fvalOf (i₀ : Fam.ι) (a : Fin V.pieces) (D : (V.memberOf Fam i₀).NMor [] [a]) (ls : List (List (ℕ × ℕ))) :
    NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R ((V.memberOf Fam i₀).labelFamily [a] D ls)
      (CombExt.nodeList ((V.combKeys Fam eι [a]).map (mkey R)) ((List.ofFn (V.combXs (d := d) xs a)).map (mkey R))
        (fun a' (k' g : Fin d) => hatKey R laws ([a].map V.base) (V.combPi xs [a] a' k' g))
        (fun c' a' (k' g : Fin d) =>
        mkey R ((V.projXs (d := d) xs Fam i₀ a D).get
          ((CombExt.opSel ((V.memberOf Fam i₀).labelFamily [a] D ls) (V.projXs (d := d) xs Fam i₀ a D)).get c')) *
          hatKey R laws ([a].map V.base) (V.combPi xs [a] a' k' g)) []),
    vTab R ((V.memberOf Fam i₀).labelFamily [a] D ls) (V.combVops labs N [a]), ls),
   CombExt.letterRec ((V.memberOf Fam i₀).labelFamily [a] D ls) (V.combKeys Fam eι [a]).length a.val
     (fun g : Fin d => (V.memberOf Fam i₀).stateMat [a] D * V.combXs xs a g * (V.memberOf Fam i₀).stateMat [a] D))

/-- **The value of the first letter** at the member `i₀`, on all its labels at the corner of the piece. -/
def combFval (i₀ : Fam.ι) (a : Fin V.pieces) : NodeVal L.K × CombExt.CombE L.K :=
  V.fvalOf xs Fam eι labs N (d := d) i₀ a (V.pieceClassCorner Fam i₀ [a]) (V.leafAllLabels [a])

/-! ## The static data -/

variable {C : Type} [Fintype C] [DecidableEq C]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
