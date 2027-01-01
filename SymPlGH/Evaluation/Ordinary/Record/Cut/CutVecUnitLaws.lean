module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsB

/-!
# The unit laws of the copy, the split and the cup for matrix units multiplying the letters

Section 17 (the balanced actions, their associativity and the Frobenius law).

Let vectors `x_{ipq}(a)` of the fibre of the strand at `(a, a)` multiply the letters carrying matrix units on the left
and on the right through actions `actL`, `actR` of the strand (`vecUnitL`, `vecUnitR`; zero on the other letters).
When the coupon map of a role is a map of left modules at the heads of its words, of right modules at their ends, and
its adjoint balances the right action on the first output letter with the left action on the second (`QHeadNat`,
`QTailNat`, `QMidNatAdj`), the role carries the units as `hmCopy`, `hmSplit`, `hmCup` require, for every unit:
the left unit of the input to the first output, the right unit to the last, and the right unit of the first output
balanced against the left unit of the second (`vecUnit_copy`, `vecUnit_split`, `vecUnit_cup`). The balance uses the
adjoints of the multiplications, the multiplications by the reversed units (`balance_out_adj`): no unit need be
self-adjoint, and no sign enters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)
  (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

/-- **A map into a word whose adjoint equalizes the two products of the inserted word is seen alike by the right
multiplication of the first letter and the left multiplication of the second**, when the adjoints of the two blocks
are the multiplications by one vector `u'`. -/
theorem balance_out_adj {N Z : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x))) (u' : ∀ a, R.Idx N a a → ℂ)
    {W : List (Fin n)} (g : F.homSpan Z (ofList σ W))
    (hg : g.1ᴴ * (balR σ actR W).1 = g.1ᴴ * (balL σ actL W).1)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x y : Fin n) (w : List (Fin n)) (hW : W = x :: y :: w)
    (hx : ∀ a b, (H x a b)ᴴ = R.rightMulMat (actR x) (u' b) a)
    (hy : ∀ a b, (H' y a b)ᴴ = R.leftMulMat (actL y) (u' a) b) (a c : Lab) :
    shapeAt Pp.fibre σ H W 0 a c * R.map g a c = shapeAt Pp.fibre σ H' W 1 a c * R.map g a c := by
  have hb := R.balance_in σ Pp (fun z a b => (H z a b)ᴴ) actR actL u' ⟨g.1ᴴ, F.adjoint_mem g.2⟩ hg
    (fun z a b => (H' z a b)ᴴ) x y w hW hx hy a c
  rw [R.map_adjoint, ← R.shapeAt_conjTranspose σ Pp H, ← R.shapeAt_conjTranspose σ Pp H', ← conjTranspose_mul,
    ← conjTranspose_mul] at hb
  have h2 := congrArg conjTranspose hb
  simpa only [conjTranspose_conjTranspose] using h2

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  {Blk : Type} {B : ℕ} (x : Blk → Fin B → Fin B → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- **The left units of matrix-unit vectors on the letters**: through the left action `actL y` on the letters carrying
matrix units, by `x_{ipq}` at the left label; zero on the other letters. -/
def vecUnitL : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ :=
  fun y i p q a b => if carrier y then Rg.leftMulMat (actL y) (x i p q a) b else 0

/-- **The right units of matrix-unit vectors on the letters**: through the right action `actR y`, by `x_{ipq}` at the
right label; zero on the other letters. -/
def vecUnitR : ∀ y : PLetter Lf.period, Blk → Fin B → Fin B → ∀ a b : J₀,
    Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ :=
  fun y i p q a b => if carrier y then Rg.rightMulMat (actR y) (x i p q b) a else 0

variable {carrier actL actR x}

/-- The left vector units at a carrier letter are the left multiplications by the matrix units. -/
theorem vecUnitL_carrier {y : PLetter Lf.period} (hy : carrier y) (i : Blk) (p q : Fin B) (a b : J₀) :
    vecUnitL (Rg := Rg) carrier actL x y i p q a b = Rg.leftMulMat (actL y) (x i p q a) b := by
  simp [vecUnitL, hy]

/-- The right vector units at a carrier letter are the right multiplications by the matrix units. -/
theorem vecUnitR_carrier {y : PLetter Lf.period} (hy : carrier y) (i : Blk) (p q : Fin B) (a b : J₀) :
    vecUnitR (Rg := Rg) carrier actR x y i p q a b = Rg.rightMulMat (actR y) (x i p q b) a := by
  simp [vecUnitR, hy]

section Laws

variable (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
  (hadjL : ∀ y, carrier y → ∀ i p q (a b : J₀),
    (Rg.leftMulMat (actL y) (x i p q a) b)ᴴ = Rg.leftMulMat (actL y) (x i q p a) b)
  (hadjR : ∀ y, carrier y → ∀ i p q (a b : J₀),
    (Rg.rightMulMat (actR y) (x i p q b) a)ᴴ = Rg.rightMulMat (actR y) (x i q p b) a)
include hcA hcX hadjL hadjR

/-- **The unit law of the copy for matrix-unit vectors** (`hmCopy`). -/
theorem vecUnit_copy
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QHeadNat T actL R .copy h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QTailNat T actR R .copy h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QMidNatAdj T actL actR R .copy h) :
    UnitLawCopy T Pp (vecUnitL carrier actL x) (vecUnitR carrier actR x) := by
  intro extra R h i p q a c
  exact ⟨RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actL (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R .copy h) (hL R h) _ _ _ _ (cutSigIn_copy T R) (cutSigOut_copy T R)
      (vecUnitL_carrier hcA i p q) (vecUnitL_carrier hcA i p q) a c,
    RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R .copy h) (hR R h) _ _ [] [(physRoles T R).letter .even] (cutSigIn_copy T R)
      (cutSigOut_copy T R) (vecUnitR_carrier hcA i p q) (vecUnitR_carrier hcA i p q) a c,
    RegularFibre.balance_out_adj Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (fun z => actL (someL (physLetterT T R) z)) (x i q p) (cutCoupon T R .copy h) (hM R h) _ _ _ []
      (cutSigOut_copy T R)
      (fun a b => (congrArg conjTranspose (vecUnitR_carrier hcA i p q a b)).trans
        (hadjR _ hcA i p q a b))
      (fun a b => (congrArg conjTranspose (vecUnitL_carrier hcA i p q a b)).trans
        (hadjL _ hcA i p q a b)) a c⟩

/-- **The unit law of the split for matrix-unit vectors** (`hmSplit`). -/
theorem vecUnit_split
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QHeadNat T actL R (.split o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QTailNat T actR R (.split o) h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNatAdj T actL actR R (.split o) h) :
    UnitLawSplit T Pp (vecUnitL carrier actL x) (vecUnitR carrier actR x) := by
  intro extra R o h i p q a c
  exact ⟨RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actL (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R (.split o) h) (hL R o h) _ _ _ _ (cutSigIn_split T R o) (cutSigOut_split T R o)
      (vecUnitL_carrier (hcX o) i p q) (vecUnitL_carrier (hcX o) i p q) a c,
    RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R (.split o) h) (hR R o h) _ _ [] [(physRoles T R).letter (.odd o)]
      (cutSigIn_split T R o) (cutSigOut_split T R o) (vecUnitR_carrier (hcX o) i p q) (vecUnitR_carrier hcA i p q)
      a c,
    RegularFibre.balance_out_adj Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (fun z => actL (someL (physLetterT T R) z)) (x i q p) (cutCoupon T R (.split o) h) (hM R o h) _ _ _ []
      (cutSigOut_split T R o)
      (fun a b => (congrArg conjTranspose (vecUnitR_carrier (hcX o) i p q a b)).trans
        (hadjR _ (hcX o) i p q a b))
      (fun a b => (congrArg conjTranspose (vecUnitL_carrier hcA i p q a b)).trans
        (hadjL _ hcA i p q a b)) a c⟩

/-- **The unit law of the cup for matrix-unit vectors** (`hmCup`). -/
theorem vecUnit_cup
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QHeadNat T actL R (.cup o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QTailNat T actR R (.cup o) h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNatAdj T actL actR R (.cup o) h) :
    UnitLawCup T Pp (vecUnitL carrier actL x) (vecUnitR carrier actR x) := by
  intro extra R o h i p q a c
  exact ⟨RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actL (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R (.cup o) h) (hL R o h) _ _ _ _ (cutSigIn_cup T R o) (cutSigOut_cup T R o)
      (vecUnitL_carrier hcA i p q) (vecUnitL_carrier (hcX o) i p q) a c,
    RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (x i p q) (cutCoupon T R (.cup o) h) (hR R o h) _ _ [] [(physRoles T R).letter (.odd o)]
      (cutSigIn_cup T R o) (cutSigOut_cup T R o) (vecUnitR_carrier hcA i p q) (vecUnitR_carrier (hcX (!o)) i p q)
      a c,
    RegularFibre.balance_out_adj Rg (someL (physLetterT T R)) Pp _ (fun z => actR (someL (physLetterT T R) z))
      (fun z => actL (someL (physLetterT T R) z)) (x i q p) (cutCoupon T R (.cup o) h) (hM R o h) _ _ _ []
      (cutSigOut_cup T R o)
      (fun a b => (congrArg conjTranspose (vecUnitR_carrier (hcX o) i p q a b)).trans
        (hadjR _ (hcX o) i p q a b))
      (fun a b => (congrArg conjTranspose (vecUnitL_carrier (hcX (!o)) i p q a b)).trans
        (hadjL _ (hcX (!o)) i p q a b)) a c⟩

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
