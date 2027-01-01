module

public import SymPlGH.Problem.BlackFace.BlackFacePoweredSquareRoot
public import SymPlGH.Problem.BlackFace.BlackFaceFiniteCyclicSiteReads

/-!
# The finite rooted menu on the physical left shore

Use work indices below the common period. The last root uses that
whole positive period of copies, keeping the square support when
its charge returns to zero. The actual split rows can be supplied
on the resulting fixed work vectors.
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
    {grade : R.PortCurrent} (perLeft : shoreComponent R false grade = -2)
    (embed : H.field.K →+* P.field.K) (edgeScalar : P.field.K)
    (block : ∀ x y, P.block x y = edgeScalar * embed (H.block x y))
    (torsion : ∀ x y, H.block x y ^ period = 1)
    (hadamard : Matrix.IsHadamard (fun x y => H.field.complexEmbedding (H.block x y)))
    (conj : H.field.K →+* H.field.K)
    (compatible : ∀ z, H.field.complexEmbedding (conj z) = star (H.field.complexEmbedding z))
    (chart : FieldReaderClassChart conj (leftSquareRows H) q)
    (inhabited : 0 < q) (live : edgeScalar ≠ 0)

local notation "one[" x "]" => (fun _ : Fin 1 => x)

theorem BlackFaceCyclicLeftRootMenu.positive_of_period {n : ℕ} (wide : 2 ≤ n) : 0 < n := by omega
open BlackFaceCyclicLeftRootMenu

include leftPeriod rightPeriod in
private theorem rootPeriod_neutral (g : R.PortCurrent) : period • g = 0 := by
  apply Prod.ext
  · change period • g.1 = (0 : ZMod R.leftOrder)
    rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff period R.leftOrder).mpr leftPeriod,zero_mul]
  · change period • g.2 = (0 : ZMod R.rightOrder)
    rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff period R.rightOrder).mpr rightPeriod,zero_mul]

include wide leftPeriod rightPeriod in
/-- The work current at `period - 1` is zero. -/
theorem checkerboardPoweredLeftRoot_zeroCurrent : checkerboardWorkCurrent grade (period-1) = 0 := by
  rw [checkerboardWorkCurrent_eq,Nat.sub_add_cancel (by omega : 1 ≤ period),
    rootPeriod_neutral R period leftPeriod rightPeriod]

include torsion chart inhabited in
/-- The fixed field reading of each square phase has the chosen
period, by dividing a row entry by its class representative. -/
theorem checkerboardLeftSquarePhase_periodic (a : Fin q) :
    (embed (fieldReaderPhase conj (leftSquareRows H) q a)) ^ period = 1 := by
  have powers (x y : Fin q) : (H.block y x ^ 2) ^ period = 1 := by
    rw [pow_right_comm,torsion,one_pow]
  have phase : fieldReaderPhase conj (leftSquareRows H) q a ^ period = 1 :=
    squareClassPhase_periodic (P := H.transpose) chart inhabited period powers a
  rw [← map_pow,phase,map_one]

variable (splits : (k : Fin period) → CheckerboardSiteSplit (R := R) false grade k.val)

def BlackFaceCyclicLeftRootMenu.leftCoordinate (x : Colour q q false) : Fin q :=
  match x with
  | ⟨.inl a,_⟩ => a
  | ⟨.inr _,wrong⟩ => (show False by cases wrong).elim

/-- The finite work word retains the whole represented inverse class
vector next to its original fine-colour coordinate. -/
def cyclicLeftRootWork (x : Colour q q false) (k : Fin period) : PortState P 1 :=
  checkerboardPoweredInverseSquareVector embed conj k.val (leftCoordinate x)

variable (splitScale : Fin period → P.field.K)
    (splitLive : ∀ k, splitScale k ≠ 0)
    (splitRead : ∀ k x, (splits k).act (checkerboardWorkState
      (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicLeftRootWork period embed conj x) (k.val+1)) x.val) =
      splitScale k • appendState
        (checkerboardWorkState
          (checkerboardCyclicScaleAt (positive_of_period wide) (cyclicLeftRootWork period embed conj x) 0) x.val)
        (checkerboardWorkState (cyclicLeftRootWork period embed conj x k) x.val))

end SymPlGH.Record
