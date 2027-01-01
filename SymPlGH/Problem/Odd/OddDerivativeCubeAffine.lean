module

public import SymPlGH.Problem.Odd.OddDerivativeCubeBundles

/-!
# The affine solutions of the six radial face equations

The terminal colours fix the base and the direction on axis two.
The other two directions occur freely and determine all six private
corner colours. A nonzero marked term forces both terminal colours
and both free directions to lie in the required affine support.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.DerivativeCube

open SymPlGH.TwoSorted.StarCube (Corner)

variable {A : Type*} [AddCommGroup A]

/-- The signed additive relation at each face in the common incidence code. -/
def FaceLaw (v : Corner → A) : Prop :=
  v 0 + v 6 = v 2 + v 4 ∧ v 3 + v 5 = v 1 + v 7 ∧
  v 0 + v 5 = v 1 + v 4 ∧ v 3 + v 6 = v 2 + v 7 ∧
  v 0 + v 3 = v 1 + v 2 ∧ v 5 + v 6 = v 4 + v 7

/-- Bit order agrees with the radial frame. -/
def affineCornerColours (x a b c : A) : Corner → A :=
  ![x,x+a,x+b,x+a+b,x+c,x+a+c,x+b+c,x+a+b+c]

/-- The affine corner colouring satisfies the face law. -/
theorem affineCornerColours_faceLaw (x a b c : A) : FaceLaw (affineCornerColours x a b c) := by
  change x + (x+b+c) = (x+b) + (x+c) ∧ (x+a+b) + (x+a+c) = (x+a) + (x+a+b+c) ∧
    x + (x+a+c) = (x+a) + (x+c) ∧ (x+a+b) + (x+b+c) = (x+b) + (x+a+b+c) ∧
    x + (x+a+b) = (x+a) + (x+b) ∧ (x+a+c) + (x+b+c) = (x+c) + (x+a+b+c)
  exact ⟨by abel_nf,by abel_nf,by abel_nf,by abel_nf,by abel_nf,by abel_nf⟩

/-- Every corner colouring is the affine colouring determined by its values at corners 0, 1, 2 and
    4. -/
theorem eq_affineCornerColours {v : Corner → A} (law : FaceLaw v) :
    v = affineCornerColours (v 0) (v 1 - v 0) (v 2 - v 0) (v 4 - v 0) := by
  rcases law with ⟨f0,_,f2,_,f4,f5⟩
  funext i
  fin_cases i
  · rfl
  · change v 1 = v 0 + (v 1 - v 0)
    abel_nf
  · change v 2 = v 0 + (v 2 - v 0)
    abel_nf
  · change v 3 = v 0 + (v 1 - v 0) + (v 2 - v 0)
    have h := congrArg (fun z => z - v 0) f4
    convert h using 1 <;> abel_nf
  · change v 4 = v 0 + (v 4 - v 0)
    abel_nf
  · change v 5 = v 0 + (v 1 - v 0) + (v 4 - v 0)
    have h := congrArg (fun z => z - v 0) f2
    convert h using 1 <;> abel_nf
  · change v 6 = v 0 + (v 2 - v 0) + (v 4 - v 0)
    have h := congrArg (fun z => z - v 0) f0
    convert h using 1 <;> abel_nf
  · change v 7 = v 0 + (v 1 - v 0) + (v 2 - v 0) + (v 4 - v 0)
    have h := congrArg (fun z => z - v 4) f5
    rw [show v 5 = v 1 + v 4 - v 0 by
      convert congrArg (fun z => z - v 0) f2 using 1; abel_nf,
      show v 6 = v 2 + v 4 - v 0 by
      convert congrArg (fun z => z - v 0) f0 using 1; abel_nf] at h
    convert h.symm using 1 <;> abel_nf

/-- With both terminal colours fixed, each pair of free directions
parametrizes exactly one solution of the six additive face laws. -/
def affineCornerEquiv (x y : A) : A × A ≃
    {v : Corner → A // v 0 = x ∧ v 4 = y ∧ FaceLaw v} where
  toFun pair := ⟨affineCornerColours x pair.1 pair.2 (y-x),rfl,
    by change x + (y-x) = y; abel_nf,
    affineCornerColours_faceLaw _ _ _ _⟩
  invFun v := (v.val 1-x,v.val 2-x)
  left_inv pair := by
    change (x + pair.1 - x,x + pair.2 - x) = _
    exact Prod.ext (by abel_nf) (by abel_nf)
  right_inv v := by
    apply Subtype.ext
    have read := eq_affineCornerColours v.property.2.2
    rw [v.property.1,v.property.2.1] at read
    exact read.symm

/-- The six private corners of one affine assignment lie in the
support exactly when its base lies there and its three directions
belong to the support subgroup. -/
theorem privateCorners_mem_coset_iff (L : AddSubgroup A) (shift x a b c : A) :
    (∀ i : Corner, i ≠ 0 → i ≠ 4 → affineCornerColours x a b c i - shift ∈ L) ↔
      x - shift ∈ L ∧ a ∈ L ∧ b ∈ L ∧ c ∈ L := by
  constructor
  · intro all
    have one : x+a-shift ∈ L := all 1 (by decide) (by decide)
    have two : x+b-shift ∈ L := all 2 (by decide) (by decide)
    have three : x+a+b-shift ∈ L := all 3 (by decide) (by decide)
    have five : x+a+c-shift ∈ L := all 5 (by decide) (by decide)
    have base : x-shift ∈ L := by convert L.sub_mem (L.add_mem one two) three using 1; abel_nf
    exact ⟨base,by convert L.sub_mem one base using 1; abel_nf,
      by convert L.sub_mem two base using 1; abel_nf,
      by convert L.sub_mem five one using 1; abel_nf⟩
  · rintro ⟨base,aa,bb,cc⟩ i not0 not4
    fin_cases i
    · exact (not0 rfl).elim
    · change x+a-shift ∈ L
      convert L.add_mem base aa using 1; abel_nf
    · change x+b-shift ∈ L
      convert L.add_mem base bb using 1; abel_nf
    · change x+a+b-shift ∈ L
      convert L.add_mem (L.add_mem base aa) bb using 1; abel_nf
    · exact (not4 rfl).elim
    · change x+a+c-shift ∈ L
      convert L.add_mem (L.add_mem base aa) cc using 1; abel_nf
    · change x+b+c-shift ∈ L
      convert L.add_mem (L.add_mem base bb) cc using 1; abel_nf
    · change x+a+b+c-shift ∈ L
      convert L.add_mem (L.add_mem (L.add_mem base aa) bb) cc using 1; abel_nf

end SymPlGH.TwoSorted.DerivativeCube
