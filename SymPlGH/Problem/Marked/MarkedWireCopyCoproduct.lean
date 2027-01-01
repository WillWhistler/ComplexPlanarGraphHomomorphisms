module

public import SymPlGH.Problem.Marked.MarkedWireCopyProduct
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Native.NativeMatrixHostProduct
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead
public import SymPlGH.Core.CopyExchangeProjection

/-!
# The actual coordinate diagonal on the matrix host

Take the genuine marked adjoint of the COPY product. Its
two output pins are in the original row-column order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.UniformNeutralMarkedOperator

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (wire : UniformNeutralMarkedOperator R side 1 1) (mirror : MarkedMirrorPlacement R)

local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side

/-- The original neutral wire supplies the placed diagonal inclusion. -/
def wireCopyCoproduct : MarkedRectangularOperator R site host 0 0 :=
  ((wireCopyProduct wire).adjoint mirror).castWordsAndCurrents rfl
    (by funext i; fin_cases i <;> rfl) rfl rfl

variable {I : Type} [DecidableEq I]
  (colour : I ↪ (Fin l ⊕ Fin r)) (embed : P.field.K →+* ℂ)

local notation "pin" => singleHostNumbering colour
local notation "pins" => physicalChannelNumbering colour

/-- Both original wire scalars are conjugated on the genuine mate. -/
theorem table_map_wireCopyCoproduct
    (t : P.field.K) (identity : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then t else 0)
    (conjugate : P.field.K →+* P.field.K) (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m y, embed (P.rightFields.get (mirror.rightLabel m) y) = star (embed (P.rightFields.get m y))) :
    ((wireCopyCoproduct wire mirror).table.submatrix pins pin).map embed =
      embed (conjugate (t^2)) • (coordinateCopy : Matrix (I×I) I ℂ) := by
  ext ⟨i,j⟩ a
  rw [wireCopyCoproduct,table_castWordsAndCurrents]
  change ((wireCopyProduct wire).adjoint mirror).table.map embed (pins (i,j)) (pin a) = _
  rw [(wireCopyProduct wire).table_map_adjoint mirror embed edge left right]
  change star (embed ((wireCopyProduct wire).table (pin a) (pins (i,j)))) = _
  have same : pins (i,j) = Fin.append (pin i) (pin j) := by
    funext k
    fin_cases k <;> rfl
  rw [same,table_wireCopyProduct,identity a i,identity a j,compatible]
  change star (embed ((if a = i then t else 0)*(if a = j then t else 0))) =
    star (embed (t^2)) * (if (i,j) = (a,a) then 1 else 0)
  by_cases equal : (i,j) = (a,a)
  · rw [ite_eq_left (congrArg Prod.fst equal).symm,ite_eq_left (congrArg Prod.snd equal).symm,
      ite_eq_left equal,mul_one,pow_two]
  · rw [ite_eq_right equal,mul_zero]
    by_cases first : a = i
    · have second : ¬a = j := fun h => equal (Prod.ext first.symm h.symm)
      rw [ite_eq_right second,mul_zero,map_zero,star_zero]
    · rw [ite_eq_right first,zero_mul,map_zero,star_zero]

end SymPlGH.TwoSorted.UniformNeutralMarkedOperator
