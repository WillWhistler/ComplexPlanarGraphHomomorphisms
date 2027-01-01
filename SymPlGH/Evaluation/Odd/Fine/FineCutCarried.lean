module

public import SymPlGH.Evaluation.Odd.Fine.CarriedCutCrossings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCut

/-!
# The fine cut carried to a further opening of the two strands (Lemma 15.17)

See Lemma 15.17.

Let `c` be a component of the fine opening and `Dl` two opened letters at a component `V'` of a further reference,
indexed like the fine strands. A realization of words from the balanced word category of the fine strands into that of
`Dl` (`WordBridge`), under which the products, units, readers and passage `τ` of the fine strands and the passages of
the crossings of the fine cut through the strands are realizable (`FineCut.Realizable`), carries the fine cut:

* `FineCut.carriedStrands`: the two strands at `V'` with the carried passage `τ`;
* `FineCut.carriedCrossings`: their crossings, the scalar closed arrows coming from the minimality of `V'` among the
  projections passing the two letters (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Symmetric SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  {Y : Type} [Fintype Y] [DecidableEq Y] {m : Matrix Y (Y × Y) ℂ} {η : Matrix Y Unit ℂ}
  {r' : ℕ} {V' : Matrix Y (Fin r') ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV' : CornerData (regularAlg m laws) V'} {hp' : V' * V'ᴴ ∈ regularAlg m laws}
  {Dl : Bool → OpenedLetterData laws std hV' hp'} {hk' : 0 < (cornerRefFrobenius hV').k}

namespace FineCut

variable (c : FineCut d)

/-- The bridges from the balanced word category of the fine strands of `c` to that of `Dl`. -/
abbrev Bridge (Dl : Bool → OpenedLetterData laws std hV' hp') (hk' : 0 < (cornerRefFrobenius hV').k) :=
  WordBridge (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)) (openedLetters Dl)
    (d.fineRead c.R c.hV c.hp c.pass c.hk) (balPositiveRead (openedLetters Dl) hk')

/-- **The structure maps of the fine cut are realizable** (Lemma 15.17): the products, units and readers of the two
strands, the passage `τ` and the passages of the crossings through the two strands. -/
structure Realizable (B : c.Bridge Dl hk') : Prop where
  mulR : B.Nat c.strands.KR.A.mul
  unitR : B.Nat c.strands.KR.A.unit
  projR : ∀ a, B.Nat (c.strands.KR.proj a)
  mulL : B.Nat c.strands.KL.A.mul
  unitL : B.Nat c.strands.KL.A.unit
  projL : ∀ a, B.Nat (c.strands.KL.proj a)
  tau : B.Nat c.strands.τ
  pass : ∀ p l, B.Nat (c.crossings.pass p (letterObj (openedLetters (d.strandLetters c.R c.hV c.hp c.pass)) l))

variable {c} {B : c.Bridge Dl hk'} (hB : c.Realizable B)

/-- **The fine strands carried to `V'`** (Lemma 15.17), with the carried passage `τ`. -/
def carriedStrands : CutStrands (balPositiveRead (openedLetters Dl) hk') :=
  B.cutStrands c.strands hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau

/-- The carried strands are the two letters. -/
theorem carriedStrands_obj (p : Bool) :
    ((carriedStrands hB).strand p).A.obj = letterObj (openedLetters Dl) p := by
  cases p <;> rfl

/-- **The crossings of the carried fine cut** (Lemmas 15.16 and 15.17): the realized crossings,
with the scalar closed arrows from the minimality of `V'` among the projections passing the two letters. -/
def carriedCrossings
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl j).c) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0) :
    CutCrossings (carriedStrands hB) :=
  B.openedCrossings c.crossings hB.mulR hB.unitR hB.projR hB.mulL hB.unitL hB.projL hB.tau hB.pass id
    (carriedStrands_obj hB) hmin

end FineCut

end SymPlGH.Evaluation.Odd.Fine
