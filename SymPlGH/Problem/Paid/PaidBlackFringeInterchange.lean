module

public import SymPlGH.Problem.Native.NativeFringeDecoderReplay

/-!
# Apply one paid interchange to its two original decoder visits

The right fringe keeps its decoder and original input chart.
The left fringe reads the word obtained by bending through the
right fringe's original word, with one genuine cup at the seam.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH NativeOwner PhysicalPassage FixedReference
open CategoryTheory MonoidalCategory ExactPairing

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

variable {A B : MarkedOwnerCut.Category R embed}
  {leftRoot : Passages (fun _ => B) A} {rightRoot : Passages (fun _ => A) B}
  {leftOut : PaidObject A} {rightOut : PaidObject B}

/-- The actual crossing and genuine word dual used at one
interchange. The inverse reads are the right decoder's own
saved opposite passage and original physical crossing. -/
structure PaidFringeInterchange (leftRoot : Passages (fun _ => B) A) (leftOut : PaidObject A)
    (right : PaidRootDecoder rightRoot rightOut) where
  gate : Bool
  crossed : A ⊗ B ≅ B ⊗ A
  passage : A ⊗ right.word ≅ right.word ⊗ A
  crossedInv : crossed.inv = rightRoot gate
  passageInv : passage.inv = right.opposite gate
  passagePay : (leftOut.tensor right.wordCut).Pay (right.wordCut.tensor leftOut) passage.hom
  own : Passages (fun _ => B) right.word
  cube : Natural (PhysicalPassage.pair leftRoot own) (PhysicalPassage.pair own leftRoot) passage.hom
  dual : MarkedOwnerCut.Category R embed
  pairing : ExactPairing right.word dual
  dualCut : PaidObject dual
  dualPass : Passages (fun _ => B) dual
  capPay : letI := pairing
    (dualCut.tensor right.wordCut).Pay PaidObject.empty (ε_ right.word dual)
  cap : letI := pairing
    Natural (PhysicalPassage.pair dualPass own) (PhysicalPassage.unit (fun _ => B)) (ε_ right.word dual)
  cupPay : letI := pairing
    PaidObject.empty.Pay (right.wordCut.tensor dualCut) (η_ right.word dual)

namespace PaidFringeInterchange

variable {right : PaidRootDecoder rightRoot rightOut} (S : PaidFringeInterchange leftRoot leftOut right)

set_option backward.isDefEq.respectTransparency.types false in
/-- The opposite square for the forward exchange comes from
the actual original decoder and the two inverse placements. -/
theorem forward :
    (A ◁ right.decoder) ≫ S.crossed.hom = S.passage.hom ≫ (right.decoder ▷ A) := by
  have decoder := right.square S.gate
  rw [← S.crossedInv,← S.passageInv] at decoder
  calc
    _ = S.passage.hom ≫ (S.passage.inv ≫ (A ◁ right.decoder)) ≫ S.crossed.hom := by simp
    _ = _ := by rw [← decoder]; simp

set_option backward.isDefEq.respectTransparency.types false in
/-- The left decoder after this swap has the exact larger cut
and the restored opposite square used at the next swap. -/
def leftAfter (left : PaidRootDecoder leftRoot leftOut) : PaidRootDecoder leftRoot leftOut := by
  letI := S.pairing
  exact left.replayOnStem right.wordCut S.dualCut S.own S.dualPass S.passagePay S.cube S.capPay S.cap

set_option backward.isDefEq.respectTransparency.types false in
/-- Add the genuine cup before the pair, preserving the existing
input order on the old side. -/
def sewInputs (left : PaidRootDecoder leftRoot leftOut) :
    left.word ⊗ right.word ⟶ right.word ⊗ (S.leftAfter left).word := by
  letI := S.pairing
  exact feed (η_ right.word S.dual) (left.word ⊗ right.word) ≫
    (α_ right.word S.dual (left.word ⊗ right.word)).hom

set_option backward.isDefEq.respectTransparency.types false in
/-- Each original decoder occurs once in the interchange, with
the right word's two new ends restored by the marked cup. -/
theorem crossed_read (left : PaidRootDecoder leftRoot leftOut) :
    (left.decoder ⊗ₘ right.decoder) ≫ S.crossed.hom =
      S.sewInputs left ≫ (right.decoder ⊗ₘ (S.leftAfter left).decoder) := by
  let _ := S.pairing
  change (left.decoder ⊗ₘ right.decoder) ≫ S.crossed.hom =
    (feed (η_ right.word S.dual) (left.word ⊗ right.word) ≫
      (α_ right.word S.dual (left.word ⊗ right.word)).hom) ≫
      (right.decoder ⊗ₘ replayFringe (Wd := S.dual) left.decoder S.passage.hom)
  rw [Category.assoc]
  exact replayFringe_eq (Wd := S.dual) left.decoder right.decoder S.passage.hom S.crossed.hom S.forward

set_option backward.isDefEq.respectTransparency.types false in
/-- The checked host chart identity lets the paid interchange
replace the old pair inside the same ordered host product. -/
theorem hostRead (left : PaidRootDecoder leftRoot leftOut) {Host : MarkedOwnerCut.Category R embed}
    (old : A ⊗ B ⟶ Host) (sorted : B ⊗ A ⟶ Host) (same : old = S.crossed.hom ≫ sorted) :
    (left.decoder ⊗ₘ right.decoder) ≫ old =
      S.sewInputs left ≫ (right.decoder ⊗ₘ (S.leftAfter left).decoder) ≫ sorted := by
  rw [same,← Category.assoc,S.crossed_read,Category.assoc]

end PaidFringeInterchange

end SymPlGH.TwoSorted.MarkedOwnerCut
