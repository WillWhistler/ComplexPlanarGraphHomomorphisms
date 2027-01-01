module

public import SymPlGH.Evaluation.Odd.Record.CompJPointInputs
public import SymPlGH.Evaluation.Odd.Record.CompJPinSquare
public import SymPlGH.Evaluation.Odd.Record.CompJPositionSum

/-!
# The readers of a new code from the actions of its points, on any opening (Lemma 15.17)

Lemma 15.17 (Section 15: the points of a copy are read on the copy opened by R).

An opening of a new code `J` of a family of new codes (`CodeOpening`) is a coordinate space `X` with an isometry of
the code into it and, for every code of the family, a passage through the coordinates keeping the range of the code
and restricting to the crossing of the code into `J`. On any opening, coordinates acting in the middle of the pair of
a fused letter, naturally for every code, with the actions of the points summing to the identity and their passed
partition `Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)` self-adjoint orthogonal idempotents (`PointInputsOn`), give a reader of the
pair with every point as a label (`PointInputsOn.reader`). Such inputs come from actions read at the pins past the
first letter (`PointInputsOn.ofPinned`) or from components at the middle positions (`PointInputsOn.ofPositions`), and
an action at a pin passed literally has the action square from the square of the letters
(`CodeOpening.hAct_pinAct`).

The opened words of a family of opened codes are openings (`openedCodeOpening`), and the inputs over them are the
inputs over that opening with the same reader (`CompJPointInputs.toOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Opening

variable (N : FrobNewCodes S) (J : N.τ) (X : Type) [Fintype X] [DecidableEq X]

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **An opening of a new code** (Lemma 15.17): an isometry of the code into the coordinates `X`, with
algebraic entries; for every code of the family a passage through the coordinates which keeps the range of the code
and whose restriction to the code is the crossing of the code into `J`. -/
structure CodeOpening where
  /-- The isometry of the code into the coordinates. -/
  emb : Matrix X (N.family.code (Sum.inr J)).H ℂ
  embIso : embᴴ * emb = 1
  embAlgebraic : ∀ w x, IsAlgebraic ℚ (emb w x)
  /-- The passage of every code of the family through the coordinates. -/
  cable : ∀ t, Matrix (X × (N.family.code t).H) ((N.family.code t).H × X) ℂ
  /-- The passages keep the range of the code. -/
  cable_range : ∀ t u i, passageBlock (cable t) u i * (emb * embᴴ) = (emb * embᴴ) * passageBlock (cable t) u i
  /-- The crossings into the code are the restrictions of the passages. -/
  cable_restrict : ∀ t u i, passageBlock (N.family.T t (Sum.inr J)) u i = embᴴ * passageBlock (cable t) u i * emb

end Opening

section Inputs

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The passed partition of the actions of all the points** on an opening: `Θ_x = Σ_y Q_y (S_(y, x) ⊗ 1)`, `Q_y` the
action of the point `y` in the middle and `S` the passage of the code through the first letter. -/
abbrev CodeOpening.pointTheta (O : CodeOpening N J X) (j : Fin 2)
    (Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (x : (N.family.code (Sum.inr J)).H) :
    Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  refPassedPartition ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) id (middleAction O.emb Act) x

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The inputs of the reader of the pair of a fused letter by the actions of all the points of a new code on an
opening** (Lemma 15.17): the code is a COPY code; the coordinates act on the pair, naturally for every
code passing the first letter, the coordinates and the second letter, with algebraic entries; the actions of the points
sum to the identity, and their passed partition through the first letter consists of self-adjoint orthogonal
idempotents. -/
structure PointInputsOn (O : CodeOpening N J X) (j : Fin 2) where
  /-- The code is a COPY code. -/
  copy : (N.family.code (Sum.inr J)).IsCopy
  /-- The action of the coordinates in the middle of the pair. -/
  Act : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  /-- The action square: the action is natural for every code. -/
  hAct : ∀ t a c w, passageBlock ((frobPairCarrier period N.V' N.W' j).pass t) a c * Act w =
    ∑ h₁, ∑ h₂, ∑ w', O.cable t (w', h₂) (h₁, w) • (Act w' *
      (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass t) h₁ c ⊗ₖ
        passageBlock ((pairRestCarrier period N.V' N.W' j).pass t) a h₂))
  /-- The action has algebraic entries. -/
  actAlg : ∀ w u v, IsAlgebraic ℚ (Act w u v)
  /-- The passed partition of the points consists of self-adjoint matrices. -/
  thetaHerm : ∀ x, (O.pointTheta j Act x).IsHermitian
  /-- The passed partition of the points consists of orthogonal idempotents. -/
  thetaOrth : ∀ x x', O.pointTheta j Act x * O.pointTheta j Act x' = if x = x' then O.pointTheta j Act x else 0
  /-- The actions of the points sum to the identity. -/
  sum : ∑ x, middleAction O.emb Act x = 1

variable {O : CodeOpening N J X} {j : Fin 2}

/-- **The reader of the pair of a fused letter with every point as a label** (Lemma 15.17): the crossings read the
points by themselves, and the action of the points is natural in the middle. -/
def PointInputsOn.reader (Z : PointInputsOn O j) :
    N.family.Reader (frobPairCarrier period N.V' N.W' j) (Sum.inr J) :=
  FrobCodeFamily.Reader.ofPassedPartitionΘ (pairFirstCarrier period N.V' N.W' j)
    (pairRestCarrier period N.V' N.W' j) (Sum.inr J) Z.copy id (middleAction O.emb Z.Act) Z.thetaHerm Z.thetaOrth
    Z.sum (fun t => N.family.T t (Sum.inr J))
    (fun t l' u i y => (Fintype.sum_ite_eq y fun l => N.family.T t (Sum.inr J) (l', u) (i, l)).symm)
    (fun t a c l => middleAction_natural O.emb O.embIso Z.Act Function.injective_id (Z.hAct t) (O.cable_range t)
      (O.cable_restrict t) (fun _ _ _ x hx => absurd rfl (hx x)) a c l)

/-- The reader of a point is the passed partition of all the points. -/
theorem PointInputsOn.reader_proj (Z : PointInputsOn O j) :
    Z.reader.proj = refPassedPartition ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) id
      (middleAction O.emb Z.Act) :=
  rfl

/-- **The readers by the actions of all the points have algebraic entries** (Section 15). -/
theorem PointInputsOn.reader_algebraic (Z : PointInputsOn O j) (x u v) :
    IsAlgebraic ℚ (Z.reader.proj x u v) := by
  rw [Z.reader_proj]
  have hS : ∀ o i y z, IsAlgebraic ℚ (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) o i y z) :=
    fun o i y z => N.charged_algebraic _ (Sum.inr J) _ _
  have hQ : ∀ l y z, IsAlgebraic ℚ (middleAction O.emb Z.Act l y z) := fun l y z => by
    unfold middleAction
    rw [Matrix.sum_apply]
    exact AlgEntries.sum _ _ fun w _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact (O.embAlgebraic w _).mul (Z.actAlg w y z)
  unfold refPassedPartition
  rw [Matrix.sum_apply]
  exact AlgEntries.sum _ _ fun l _ =>
    AlgEntries.mul (hQ l) (AlgEntries.kronecker (hS _ _) AlgEntries.one) u v

end Inputs

section Pinned

variable {N : FrobNewCodes S} {J : N.τ} {A V : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  {O : CodeOpening N J (A × V)} {j : Fin 2}

end Pinned

section Positions

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X] {O : CodeOpening N J X}
  {Pos : Type} [Fintype Pos] [DecidableEq Pos]

/-- **The passed partition of a sum over the positions is the sum of the passed partitions of the components.** -/
theorem CodeOpening.pointTheta_positionSum (O : CodeOpening N J X) (j : Fin 2)
    (θ : Pos → X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (x : (N.family.code (Sum.inr J)).H) :
    O.pointTheta j (positionSum θ) x = ∑ ρ, O.pointTheta j (θ ρ) x :=
  refPassedPartition_positionSum _ id _ θ x

/-- **The inputs of the reader from the components of the action at the middle positions** (Lemma 15.17): the action
`Σ_ρ θ_ρ` natural for every code, components with algebraic entries, the passed partitions of the components
self-adjoint orthogonal idempotents at every position and multiplying to zero at distinct positions, and the actions
of the points of the component at `ρ` summing to `c • P_ρ`, with `c = 1` and `Σ_ρ P_ρ = 1`. -/
def PointInputsOn.ofPositions {j : Fin 2} (copy : (N.family.code (Sum.inr J)).IsCopy)
    (θ : Pos → X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hAct : ∀ t a c w, passageBlock ((frobPairCarrier period N.V' N.W' j).pass t) a c * positionSum θ w =
      ∑ h₁, ∑ h₂, ∑ w', O.cable t (w', h₂) (h₁, w) • (positionSum θ w' *
        (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period N.V' N.W' j).pass t) a h₂)))
    (actAlg : ∀ ρ w u v, IsAlgebraic ℚ (θ ρ w u v))
    (thetaHerm : ∀ ρ x, (O.pointTheta j (θ ρ) x).IsHermitian)
    (thetaOrth : ∀ ρ x x', O.pointTheta j (θ ρ) x * O.pointTheta j (θ ρ) x' =
      if x = x' then O.pointTheta j (θ ρ) x else 0)
    (thetaCross : ∀ ρ ρ' x x', ρ ≠ ρ' → O.pointTheta j (θ ρ) x * O.pointTheta j (θ ρ') x' = 0)
    (Pc : Pos → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (c : ℂ)
    (sumPos : ∀ ρ, ∑ x, middleAction O.emb (θ ρ) x = c • Pc ρ)
    (sumP : ∑ ρ, Pc ρ = 1) (hc : c = 1) :
    PointInputsOn O j where
  copy := copy
  Act := positionSum θ
  hAct := hAct
  actAlg := positionSum_algebraic θ actAlg
  thetaHerm := fun x => by
    rw [O.pointTheta_positionSum]
    exact isHermitian_sum_positions _ fun ρ => thetaHerm ρ x
  thetaOrth := fun x x' => by
    simp only [O.pointTheta_positionSum]
    exact orth_sum_of_components (fun ρ y => O.pointTheta j (θ ρ) y) thetaOrth thetaCross x x'
  sum := sum_middleAction_positionSum _ θ Pc c sumPos sumP hc

end Positions

section Opened

/-- **The opened word of a code of a family of opened codes is an opening of the code** (Lemma 15.17): its isometry,
the passages of the outer codes through the opened word and the cables of the new codes. -/
def openedCodeOpening {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt) (J : τ) :
    CodeOpening (openedNewCodes Dt L) J (openedIdx S (Dt J).word) where
  emb := (Dt J).emb
  embIso := (Dt J).embIso
  embAlgebraic := (Dt J).embAlgebraic
  cable := familyCable Dt L J
  cable_range := familyCable_range Dt L J
  cable_restrict := familyCable_restrict Dt L J

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **The inputs over a family of opened codes are inputs over the opening of the comparison code.** -/
def CompJPointInputs.toOn {j : Fin 2} (Z : CompJPointInputs L j) :
    PointInputsOn (openedCodeOpening Dt L (RNatSort.comp j)) j where
  copy := Z.copy
  Act := Z.Act
  hAct := Z.hAct
  actAlg := Z.actAlg
  thetaHerm := Z.thetaHerm
  thetaOrth := Z.thetaOrth
  sum := Z.sum

end Opened

end SymPlGH.Evaluation.Odd.Record
