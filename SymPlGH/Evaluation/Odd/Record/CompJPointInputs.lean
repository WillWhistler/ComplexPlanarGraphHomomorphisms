module

public import SymPlGH.Evaluation.Odd.Record.CompReaderAssembly
public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReaderTheta
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the comparison codes from the actions of all their points (Lemma 15.17)

Lemma 15.17 (J is brought through W^v by its half-passage, the two C legs act by the right
action on S^v and the left action on S at the matching cut the projections of the distinct points sum to I on
Y_(ij), and the Y_(ij) sum to I on the physical pair; the reader and its adjoint are actual),
Lemma 15.17.

A comparison code whose coordinates of the opened word act in the middle of the pair of its fused letter, naturally
for every code, the actions `Q_x` of all its points summing to the identity and their passed partition
`Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)` consisting of self-adjoint orthogonal idempotents (`CompJPointInputs`), gives a reader
of the pair with every point as a label (`CompJPointInputs.reader`): the reader of a point `x` is `Θ_x`
(`pointTheta`). The action of a coordinate `(τ, v)` read at the outer pins past the first letter,
`Σ_ρ G_(ρ v) (B_(τ ρ)ᴴ B_(τ ρ) ⊗ 1)`, gives such inputs from a partition of unity in the form of the unit of the code
(`CompJPointInputs.ofPinned`).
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

section Inputs

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The passed partition of the actions of all the points** `Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)`, `Q_y` the action of the
point `y` in the middle and `S` the passage of the comparison code through the first letter. -/
abbrev pointTheta (j : Fin 2)
    (Act : openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (x : (Dt (RNatSort.comp j)).code.H) : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
    (Sum.inr (RNatSort.comp j))) id (middleAction (Dt (RNatSort.comp j)).emb Act) x

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The inputs of the reader of the pair of a fused letter by the actions of all the points of its comparison
code** (Lemma 15.17): the comparison code is a COPY code; the coordinates of its opened word act on the
pair, naturally for every code passing the first letter, the opened word and the second letter, with algebraic
entries; the actions of the points sum to the identity, and their passed partition through the first letter consists
of self-adjoint orthogonal idempotents. -/
structure CompJPointInputs (j : Fin 2) where
  /-- The comparison code is a COPY code. -/
  copy : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).IsCopy
  /-- The action of the coordinates of the opened word in the middle of the pair. -/
  Act : openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  /-- The action square: the action is natural for every code. -/
  hAct : ∀ t a c w, passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      a c * Act w = ∑ h₁, ∑ h₂, ∑ w', familyCable Dt L (RNatSort.comp j) t (w', h₂) (h₁, w) • (Act w' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t) a h₂))
  /-- The action has algebraic entries. -/
  actAlg : ∀ w u v, IsAlgebraic ℚ (Act w u v)
  /-- The passed partition of the points consists of self-adjoint matrices. -/
  thetaHerm : ∀ x, (pointTheta L j Act x).IsHermitian
  /-- The passed partition of the points consists of orthogonal idempotents. -/
  thetaOrth : ∀ x x', pointTheta L j Act x *
    pointTheta L j Act x' =
    if x = x' then pointTheta L j Act x else 0
  /-- The actions of the points sum to the identity. -/
  sum : ∑ x, middleAction (Dt (RNatSort.comp j)).emb Act x = 1

variable {L}

/-- **The reader of the pair of a fused letter with every point as a label** (Lemma 15.17): the crossings read the
points by themselves, and the action of the points is natural in the middle. -/
def CompJPointInputs.reader {j : Fin 2} (X : CompJPointInputs L j) :
    (openedNewCodes Dt L).family.Reader (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)
      (Sum.inr (RNatSort.comp j)) :=
  FrobCodeFamily.Reader.ofPassedPartitionΘ (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)
    (pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j) (Sum.inr (RNatSort.comp j)) X.copy id
    (middleAction (Dt (RNatSort.comp j)).emb X.Act) X.thetaHerm X.thetaOrth X.sum
    (fun t => (openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j)))
    (fun t l' u i y => (Fintype.sum_ite_eq y fun l =>
      (openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp j)) (l', u) (i, l)).symm)
    (fun t a c l => middleAction_natural (Dt (RNatSort.comp j)).emb (Dt (RNatSort.comp j)).embIso X.Act
      Function.injective_id (X.hAct t) (familyCable_range Dt L (RNatSort.comp j) t)
      (familyCable_restrict Dt L (RNatSort.comp j) t) (fun _ _ _ x hx => absurd rfl (hx x)) a c l)

/-- The reader of a point is the passed partition of all the points. -/
theorem CompJPointInputs.reader_proj {j : Fin 2} (X : CompJPointInputs L j) :
    X.reader.proj = refPassedPartition ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) id
      (middleAction (Dt (RNatSort.comp j)).emb X.Act) :=
  rfl

/-- **The readers by the actions of all the points have algebraic entries** (Section 15). -/
theorem CompJPointInputs.reader_algebraic {j : Fin 2} (X : CompJPointInputs L j) (x u v) :
    IsAlgebraic ℚ (X.reader.proj x u v) := by
  rw [X.reader_proj]
  have hS : ∀ o i y z, IsAlgebraic ℚ (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inr (RNatSort.comp j))) o i y z) := fun o i y z =>
    (openedNewCodes Dt L).charged_algebraic _ (Sum.inr (RNatSort.comp j)) _ _
  have hQ : ∀ l y z, IsAlgebraic ℚ (middleAction (Dt (RNatSort.comp j)).emb X.Act l y z) := fun l y z => by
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

section Pinned

variable {A V U Y : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  [Fintype Y] [DecidableEq Y]

end Pinned

section OfPinned

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

end OfPinned

section Readers

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

end Readers

end SymPlGH.Evaluation.Odd.Record
