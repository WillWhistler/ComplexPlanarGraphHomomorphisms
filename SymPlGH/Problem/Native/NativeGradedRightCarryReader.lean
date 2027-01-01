module

public import SymPlGH.Problem.Marked.MarkedClassProbeRestriction
public import SymPlGH.Problem.Native.NativeGradedRightCarryPassage

/-!
# The marked reader on the original fine-class chart

Insert the actual neutral class projector beside the charged
identity on each side of the full passage. The resulting operator
keeps the original charged port and reads the matched fine label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq I] [DecidableEq J] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" d "]" => (fun _ : Fin 1 => d)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "D" => (H * T.neutralChart)
local notation "W" => (H * T.carryChart)
local notation "input" => Fin.append p[0] p[d]
local notation "output" => Fin.append p[d] p[0]
local notation "two" => Fin.append site site

/-- A balanced support square for the concrete sequential map
gives the COPY laws, isometry and coisometry on the carry chart. -/
theorem carryPassage_blocks
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (left : CheckerboardBlockProjections L) (right : CheckerboardBlockProjections M)
    (support :
      let B := T.fusionᴴ * T.fusion
      let S := successiveCarrierPassage L M
      S * ((1 : Matrix I I ℂ) ⊗ₖ B) = (B ⊗ₖ (1 : Matrix I I ℂ)) * S) :
    CheckerboardBlockProjections
      (rightCarryPassage T.parent (embed ∘ T.transition) (successiveCarrierPassage L M)) := by
  let U := T.fusionᴴ
  let S := successiveCarrierPassage L M
  have iso : Uᴴ * U = 1 := by
    change (T.fusionᴴ)ᴴ * T.fusionᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose, T.fusion_coisometry]
  have keep (x y : I) (a : J → ℂ) :
      ∃ b, passageBlock S x y *ᵥ (U *ᵥ a) = U *ᵥ b := by
    refine ⟨passageBlock (restrictProbePassage U S) x y *ᵥ a, ?_⟩
    rw [Matrix.mulVec_mulVec, restrictProbePassage_block_slide_of_projection S U iso
      (by simpa only [U, Matrix.conjTranspose_conjTranspose] using support), ← Matrix.mulVec_mulVec]
  exact (successiveRightCarry_blocks L M left right).restrictProbe U iso keep

/-- If both passages send every matched basis vector to its swap, the right carry passage of their
    composite does so too. -/
theorem carryPassage_at_matched
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (first : ∀ y, L *ᵥ Pi.single (y,T.parent (T.fine y)) 1 = Pi.single (T.parent (T.fine y),y) 1)
    (last : ∀ y, M *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1) (y : I) :
    rightCarryPassage T.parent (embed ∘ T.transition) (successiveCarrierPassage L M) *ᵥ
      Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1 :=
  rightCarryPassage_at_matched T.fine T.parent _ T.transitionUnit _
    (successiveRightCarry_at_matched L M T.fine T.parent first last) y

/-- The restriction to the neutral class read uses the true
identity projection of the charged line twice. -/
def placedClassPassage (G : MarkedRectangularOperator R two two input output)
    (mirror : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R two two input output :=
  placedClassProbeRestriction T.fineProj (T.placedCarryIdentity mirror) G

/-- The scale of the class passage. -/
abbrev classPassageScale (conj : P.field.K →+* P.field.K) (s : P.field.K) : P.field.K :=
  (T.carryIdentityScale conj * T.fineScale) * (s * (T.fineScale * T.carryIdentityScale conj))

omit [DecidableEq I] in
/-- The class passage scale is nonzero for a nonzero scalar. -/
theorem classPassageScale_ne_zero (conj : P.field.K →+* P.field.K) {s : P.field.K} (live : s ≠ 0) :
    T.classPassageScale conj s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (T.carryIdentityScale_ne_zero conj) T.fineLive)
    (mul_ne_zero live (mul_ne_zero T.fineLive (T.carryIdentityScale_ne_zero conj)))

/-- The actual class restriction has the original charged port,
the original fine basis, and the exact product of field scales. -/
theorem placedClassPassage_table
    (G : MarkedRectangularOperator R two two input output)
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (A : Matrix (J × I) (I × J) ℂ) (s : P.field.K)
    (read : G.table.map embed = embed s • (orderedProductChart W H * A * (orderedProductChart H W)ᴴ)) :
    (T.placedClassPassage G mirror).table.map embed = embed (T.classPassageScale conj s) •
      (orderedProductChart W D * rightCarryClassPassage T.neutralChart A * (orderedProductChart D W)ᴴ) := by
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have wIso := physicalChart_isometry (colour := colour) T.carryChart T.carryChart_isometry
  exact table_map_placedClassProbeRestriction T.fineProj (T.placedCarryIdentity mirror) G embed
    H T.neutralChart W hIso wIso A T.fineScale (T.carryIdentityScale conj) s T.fineRead
    (T.placedCarryIdentity_table mirror conj compatible edge left right complete) read

/-- If a passage sends every matched basis vector to its swap, the right carry class passage fixes
    every diagonal class vector. -/
theorem classPassage_at_matched
    (A : Matrix (J × I) (I × J) ℂ)
    (matchAt : ∀ y, A *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (j : J) :
    rightCarryClassPassage T.neutralChart A *ᵥ Pi.single (j,j) 1 = Pi.single (j,j) 1 :=
  rightCarryClassPassage_at_matched T.neutralChart T.neutralChart_isometry A T.fine
    (by intro y k off; simp [neutralChart, phasedClassChart, off]) matchAt j

end SymPlGH.TwoSorted.NativeCarryChart
