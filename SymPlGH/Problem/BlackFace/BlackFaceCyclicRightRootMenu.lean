module

public import SymPlGH.Problem.BlackFace.BlackFacePoweredRightSquareRoot
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeftRootMenu
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicLeaf

/-!
# The finite rooted menu on the physical right shore

The right roots are the exchanged left roots at the same residue.
The head has its original right-to-left source leaves. The supplied
splitters retain the right fine-colour coordinate and the wrapped
class work word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.CheckerboardSiteCoupon
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

variable {q : ℕ} {H P : Presentation q q} (R : ResiduePalette P)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    {grade : R.PortCurrent} (perRight : shoreComponent R true grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (rightSquareRows H) q)
    (inhabited : 0 < q) (live : edgeScalar ≠ 0)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

theorem BlackFaceCyclicRightRootMenu.positive_of_period {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega
open BlackFaceCyclicRightRootMenu

include wide leftPeriod rightPeriod in
theorem rightRootPeriod_neutral (g : R.PortCurrent) : period • g = 0 := by
  have zero := checkerboardPoweredLeftRoot_zeroCurrent R period wide leftPeriod rightPeriod (grade := g)
  rwa [checkerboardWorkCurrent_eq,Nat.sub_add_cancel (by omega : 1 ≤ period)] at zero

include torsion chart inhabited in
/-- The right square phase is a root of unity of the given period. -/
theorem checkerboardRightSquarePhase_periodic (a : Fin q) :
    (embed (fieldReaderPhase conj (rightSquareRows H) q a)) ^ period = 1 :=
  checkerboardLeftSquarePhase_periodic (H := H.transpose) (P := P) period embed
    (fun x y => torsion y x) conj chart inhabited a

variable (splits : (k : Fin period) → CheckerboardSiteSplit (R := R) true grade k.val)

/-- The right head uses the actual source edge and its
complementary inverse bundle in the printed order. -/
def checkerboardCyclicRightRootMenu : CheckerboardSiteCouponMenu R true false grade 1 where
  period := period
  positive := positive_of_period wide
  neutral := rightRootPeriod_neutral R period wide leftPeriod rightPeriod grade
  root k := checkerboardPoweredRightSquareRoot R period wide leftPeriod rightPeriod perRight k.val
  split := splits
  head := nativeCheckerboardSiteHead
    (checkerboardCyclicSignedRightArm R period (positive_of_period wide) leftPeriod rightPeriod perRight)
    (checkerboardCyclicNeutralRightUnit R period (positive_of_period wide) leftPeriod rightPeriod)
    (checkerboardCyclicPrimal R)
    (checkerboardCyclicDual R period (positive_of_period wide) leftPeriod rightPeriod)

def BlackFaceCyclicRightRootMenu.rightCoordinate (x : Colour q q true) : Fin q :=
  match x with
  | ⟨.inl _,wrong⟩ => (show False by cases wrong).elim
  | ⟨.inr a,_⟩ => a

/-- The right work state uses the column square classes. -/
def cyclicRightRootWork (x : Colour q q true) (k : Fin period) : PortState P 1 :=
  checkerboardPoweredRightInverseSquareVector embed conj k.val (rightCoordinate x)

variable (splitScale : Fin period → P.field.K)
    (splitLive : ∀ k, splitScale k ≠ 0)
    (splitRead : ∀ k x, (splits k).act (checkerboardWorkState
      (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicRightRootWork period embed conj x) (k.val+1)) x.val) =
      splitScale k • appendState
        (checkerboardWorkState
          (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicRightRootWork period embed conj x) 0) x.val)
        (checkerboardWorkState (cyclicRightRootWork period embed conj x k) x.val))

include block torsion hadamard compatible chart inhabited live splitLive splitRead in
/-- The only work-state reads supplied beyond the cyclic chart are
those of the finite physical splitters. -/
def checkerboardCyclicRightRootMenuWorkRead :
    CyclicSiteWorkRead (checkerboardCyclicRightRootMenu R period wide leftPeriod rightPeriod perRight splits) where
  phase x := embed (fieldReaderPhase conj (rightSquareRows H) q (rightCoordinate x))
  work := cyclicRightRootWork period embed conj
  rootScale k := checkerboardPoweredSquareRootScale (P := P) period edgeScalar k.val
  splitScale := splitScale
  phasePeriod x := checkerboardRightSquarePhase_periodic period embed torsion conj chart inhabited (rightCoordinate x)
  rootLive k := checkerboardPoweredSquareRootScale_ne_zero (P := P) period edgeScalar inhabited live k.val
  splitLive := splitLive
  root k x pins := by
    rcases x with ⟨(a | a),typed⟩
    · have wrong : false = true := typed
      cases wrong
    · exact checkerboardPoweredRightSquareRoot_read R period wide leftPeriod rightPeriod perRight embed edgeScalar
        block torsion hadamard conj compatible chart k.val a pins
  split := splitRead

local notation "Read" => checkerboardCyclicRightRootMenuWorkRead R period wide leftPeriod rightPeriod perRight
  embed edgeScalar block torsion hadamard conj compatible chart inhabited live splits splitScale splitLive splitRead

end SymPlGH.Record
