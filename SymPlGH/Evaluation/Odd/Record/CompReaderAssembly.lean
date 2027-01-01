module

public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the comparison codes from their actions in the middle (Lemma 15.17)

See Section 15.

The passage of a code `t` through the opened word of a code `J` of the opened family (`familyCable`) keeps the range
of `J` (`familyCable_range`) and restricts to the crossing of `t` into `J` (`familyCable_restrict`). A comparison code
whose points `(a, l)` are supported on their pins `a`, acting in the middle of the pair of its fused letter through an
action `Act` of the coordinates of its opened word natural for every code (the action square), with the action of the
reference points `Q_l` a partition of unity of self-adjoint projections commuting with the passage of the code
through the first letter (`CompJInputs`), has the parts of a reader of the pair (`CompJInputs.parts`): the crossings
keep the reference copy (`openedNewCodes_href`), and the action of the reference points is natural in the middle
(`middleAction_natural`, with `openedNewCodes_col`). With algebraic entries of the action the readers have algebraic
entries (`CompJInputs.reader_algebraic`); with actual readers they are readers of the comparison codes
(`compReadersOfInputs`), and ranked at the rank of their points (`rankedReadersOfInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

section Cable

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt) (J : τ)

/-- **The passage of a code of the opened family through the opened word of a code**: of an outer code its passage
through the opened word, of a new code its cable. -/
def familyCable : ∀ t : Bool ⊕ τ, Matrix (openedIdx S (Dt J).word × ((openedNewCodes Dt L).family.code t).H)
    (((openedNewCodes Dt L).family.code t).H × openedIdx S (Dt J).word) ℂ
  | Sum.inl o => oldCable S o (Dt J).word
  | Sum.inr t => (Dt t).cable (Dt J).word

/-- The passages through the opened word keep the range of the code (old naturality, the cross laws). -/
theorem familyCable_range : ∀ (t : Bool ⊕ τ) (u i : ((openedNewCodes Dt L).family.code t).H),
    passageBlock (familyCable Dt L J t) u i * ((Dt J).emb * (Dt J).embᴴ) =
      ((Dt J).emb * (Dt J).embᴴ) * passageBlock (familyCable Dt L J t) u i
  | Sum.inl o, u, i => (Dt J).oldE o u i
  | Sum.inr t, u, i => L.natE t J u i

/-- The crossings of the codes into the code are the restrictions of their passages through its opened word. -/
theorem familyCable_restrict : ∀ (t : Bool ⊕ τ) (u i : ((openedNewCodes Dt L).family.code t).H),
    passageBlock ((openedNewCodes Dt L).family.T t (Sum.inr J)) u i =
      (Dt J).embᴴ * passageBlock (familyCable Dt L J t) u i * (Dt J).emb
  | Sum.inl o, u, i => passageBlock_oldMix S (Dt J).code (Dt J).word (Dt J).emb o u i
  | Sum.inr _, _, _ => rfl

end Cable

section Inputs

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) (r : ∀ s, S.outer.X s)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The inputs of the reader of the pair of a fused letter by the action of its comparison code in the middle**
(Lemma 15.17): the comparison code is a COPY code whose points `(a, l)` are
supported on their pins `a`; the coordinates of its opened word act on the pair, naturally for every code passing the
first letter, the opened word and the second letter, with algebraic entries; the reference points `ι l = (r, l)`
act by a partition of unity of self-adjoint projections commuting with the passage of the code through the first
letter beside the rest. -/
structure CompJInputs (j : Fin 2) where
  /-- The comparison code is a COPY code. -/
  copy : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).IsCopy
  /-- The labels of the points. -/
  Λ : Type
  [Λfin : Fintype Λ]
  [Λdec : DecidableEq Λ]
  /-- The points are pairs of a point of the one-slot algebra and a label. -/
  e : (Dt (RNatSort.comp j)).code.H ≃ oneSlotPt S × Λ
  /-- Every point is supported on the coordinates of its pin. -/
  hA : ∀ a w x, a ≠ (e x).1 → (Dt (RNatSort.comp j)).emb (a, w) x = 0
  /-- The action of the coordinates of the opened word in the middle of the pair. -/
  Act : openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  /-- The action square: the action is natural for every code. -/
  hAct : ∀ t a c w, passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      a c * Act w = ∑ h₁, ∑ h₂, ∑ w', familyCable Dt L (RNatSort.comp j) t (w', h₂) (h₁, w) • (Act w' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) a h₂))
  /-- The action has algebraic entries. -/
  actAlg : ∀ w u v, IsAlgebraic ℚ (Act w u v)
  herm : ∀ l, (middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l))).IsHermitian
  orth : ∀ l l', middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l)) *
      middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l')) =
    if l = l' then middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l)) else 0
  sum : ∑ l, middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l)) = 1
  comm : ∀ o i l, middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l)) *
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) o i ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) =
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
        (Sum.inr (RNatSort.comp j))) o i ⊗ₖ 1) *
        middleAction (Dt (RNatSort.comp j)).emb Act (e.symm ((r false, r true), l))

attribute [instance] CompJInputs.Λfin CompJInputs.Λdec

variable {L r}

/-- **The parts of the reader of the pair of a fused letter** (Lemma 15.17): the crossings keep the reference copy,
read there by their restrictions, and the action of the reference points is natural in the middle. -/
def CompJInputs.parts (flips : ∀ s, S.outer.PointFlips s (r s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
      if x = r o then 1 else 0) {j : Fin 2} (X : CompJInputs L r j) :
    PairReaderParts (openedNewCodes Dt L) RNatSort.comp j where
  copy := X.copy
  Λ := X.Λ
  ι l := X.e.symm ((r false, r true), l)
  Q l := middleAction (Dt (RNatSort.comp j)).emb X.Act (X.e.symm ((r false, r true), l))
  herm := X.herm
  orth := X.orth
  sum := X.sum
  comm := X.comm
  M t l u := (openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j))
    (X.e.symm ((r false, r true), l.1), l.2) (u.1, X.e.symm ((r false, r true), u.2))
  href t l' u i y :=
    openedNewCodes_href Dt L (RNatSort.comp j) X.e X.hA r flips hflip t l' u i y
  natural t a c l :=
    middleAction_natural (Dt (RNatSort.comp j)).emb (Dt (RNatSort.comp j)).embIso X.Act
      (fun _ _ h => (Prod.ext_iff.mp (X.e.symm.injective h)).2) (X.hAct t)
      (familyCable_range Dt L (RNatSort.comp j) t) (familyCable_restrict Dt L (RNatSort.comp j) t)
      (fun h₂ h₁ l x hx => openedNewCodes_col Dt L (RNatSort.comp j) X.e X.hA r flips hflip t h₂ h₁ l x hx) a c l

/-- **The readers by the action in the middle have algebraic entries** (Section 15). -/
theorem CompJInputs.reader_algebraic (flips : ∀ s, S.outer.PointFlips s (r s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (r o) =
      if x = r o then 1 else 0) {j : Fin 2} (X : CompJInputs L r j) (x u v) :
    IsAlgebraic ℚ ((X.parts flips hflip).reader.proj x u v) := by
  change IsAlgebraic ℚ (refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V'
    (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) (fun l => X.e.symm ((r false, r true), l))
    (fun l => middleAction (Dt (RNatSort.comp j)).emb X.Act (X.e.symm ((r false, r true), l))) x u v)
  have hS : ∀ o i y z, IsAlgebraic ℚ (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) o i y z) := fun o i y z =>
    (openedNewCodes Dt L).charged_algebraic _ (Sum.inr (RNatSort.comp j)) _ _
  have hQ : ∀ l y z, IsAlgebraic ℚ (middleAction (Dt (RNatSort.comp j)).emb X.Act
      (X.e.symm ((r false, r true), l)) y z) := fun l y z => by
    unfold middleAction
    rw [Matrix.sum_apply]
    exact AlgEntries.sum _ _ fun w _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact ((Dt (RNatSort.comp j)).embAlgebraic w _).mul (X.actAlg w y z)
  unfold refPassedPartition
  rw [Matrix.sum_apply]
  exact AlgEntries.sum _ _ fun l _ =>
    AlgEntries.mul (hQ l) (AlgEntries.kronecker (hS _ _) AlgEntries.one) u v

end Inputs

section Readers

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {r : ∀ s, S.outer.X s}

end Readers

end SymPlGH.Evaluation.Odd.Record
