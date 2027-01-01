module

public import SymPlGH.Problem.Native.NativeChannelChoiProjection
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# A native channel from a marked factor

Sew a placed factor to its actual adjoint over the whole
auxiliary word. An isometric auxiliary chart removes its
redundant coordinates. The identity action reads the
normalizing multiplier in the original coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH Matrix ChannelProjection
open scoped Matrix Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {I Y Z : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Fintype Z] [DecidableEq Z]
variable {auxiliary : Fin n → Bool} {side : Bool} {current : Fin n → R.PortCurrent}

local notation "Host" => neutralChannelWord side
local notation "Colour" => Fin l ⊕ Fin r

variable (F : MarkedRectangularOperator R auxiliary (neutralChannelWord side) current 0)
variable (colour : I ↪ (Fin l ⊕ Fin r)) (aux : Y ↪ (Fin n → Fin l ⊕ Fin r))
variable (embed : P.field.K →+* ℂ) (mirror : MarkedMirrorPlacement R)

local notation "pins" => physicalChannelNumbering colour

omit [Fintype I] [DecidableEq I] in
/-- The actual Gram uses the auxiliary chart once on either side
of the seam. Its isometry cancels in the complete word sum. -/
theorem table_nativeFactorGram
    (complete : ∀ a, (∀ i, shoreSide (a i) = auxiliary i) → a ∈ Set.range aux)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (U : Matrix (I × I) Z ℂ) (J : Matrix Y Z ℂ) (scale : P.field.K)
    (iso : Jᴴ * J = 1)
    (read : (F.table.submatrix pins aux).map embed = embed scale • (U * Jᴴ)) :
    (((F.adjoint mirror).series F).table.submatrix pins pins).map embed =
      (embed scale * star (embed scale)) • (U * Uᴴ) := by
  have adjoint : ((F.adjoint mirror).table.submatrix aux pins).map embed =
      ((F.table.submatrix pins aux).map embed)ᴴ := by
    ext y x
    change ((F.adjoint mirror).table.map embed) (aux y) (pins x) = _
    rw [F.table_map_adjoint mirror embed edge left right]
    rfl
  rw [table_series_submatrix _ _ _ _ _ complete, Matrix.map_mul, adjoint, read,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc U Jᴴ,
    ← Matrix.mul_assoc Jᴴ J, iso, Matrix.one_mul]

private theorem nativeFactorGram_diagonalRow (U : Matrix (I × I) (I × I) ℂ) (i : I) :
    (∑ j : I, U (i,i) (j,j)) = (U *ᵥ entries (1 : Matrix I I ℂ)) (i,i) := by
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, entries, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Read the normalized channel on the original physical host.
Its placement scale is the diagonal row sum of its field table. -/
theorem exists_nativeFactorChannelPlacement [Nonempty I]
    (complete : ∀ a, (∀ i, shoreSide (a i) = auxiliary i) → a ∈ Set.range aux)
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y)))
    (U : Matrix (I × I) Z ℂ)
    (J : Matrix Y Z ℂ) (scale : P.field.K) (scaleLive : scale ≠ 0) {mass : ℂ} (mass_live : mass ≠ 0)
    (iso : Jᴴ * J = 1)
    (read : (F.table.submatrix pins aux).map embed = embed scale • (U * Jᴴ))
    (identity : let T := mass⁻¹ • adjacentChoiOperator (U * Uᴴ)
      T *ᵥ entries (1 : Matrix I I ℂ) = entries 1) :
    let T := mass⁻¹ • adjacentChoiOperator (U * Uᴴ)
    ∃ G : MarkedRectangularOperator R Host Host 0 0,
      ∃ s : P.field.K, s ≠ 0 ∧ (G.table.submatrix pins pins).map embed = embed s • T := by
  let T := mass⁻¹ • adjacentChoiOperator (U * Uᴴ)
  let K := (F.adjoint mirror).series F
  let G := K.rotateNeutralChannel
  have gram := F.table_nativeFactorGram colour aux embed mirror complete edge left right U J scale iso read
  have raw : (G.table.submatrix pins pins).map embed =
      (embed scale * star (embed scale)) • adjacentChoiOperator (U * Uᴴ) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change embed (K.rotateNeutralChannel.table ![colour a,colour b] ![colour c,colour d]) = _
    rw [K.table_rotateNeutralChannel]
    exact congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (c,a) (d,b)) gram
  let scalar := (embed scale * star (embed scale)) * mass
  have placed : (G.table.submatrix pins pins).map embed = scalar • T := by
    rw [raw]
    simp only [scalar, T, smul_smul, mul_assoc, mul_inv_cancel₀ mass_live, mul_one]
  let i := Classical.choice ‹Nonempty I›
  let s := ∑ j : I, G.table (pins (i,i)) (pins (j,j))
  have rowSum : ∑ j : I, T (i,i) (j,j) = 1 := by
    rw [nativeFactorGram_diagonalRow, show T *ᵥ entries (1 : Matrix I I ℂ) = entries 1 from identity]
    change (1 : Matrix I I ℂ) i i = 1
    exact Matrix.one_apply_eq i
  have coeff (j : I) : embed (G.table (pins (i,i)) (pins (j,j))) = scalar * T (i,i) (j,j) :=
    congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (i,i) (j,j)) placed
  have exactScale : embed s = scalar := by
    change embed (∑ j : I, G.table (pins (i,i)) (pins (j,j))) = scalar
    rw [map_sum]
    simp only [coeff, ← Finset.mul_sum, rowSum, mul_one]
  have scaleNonzero : embed scale ≠ 0 := (map_ne_zero embed).mpr scaleLive
  have scalarLive : scalar ≠ 0 := mul_ne_zero (mul_ne_zero scaleNonzero (star_ne_zero.mpr scaleNonzero)) mass_live
  exact ⟨G,s,(map_ne_zero embed).mp (exactScale ▸ scalarLive),exactScale.symm ▸ placed⟩

end SymPlGH.TwoSorted.MarkedRectangularOperator
