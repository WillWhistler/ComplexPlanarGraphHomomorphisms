module

public import SymPlGH.Problem.Primary.PrimarySupportTagBlock
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryReverseWord
public import SymPlGH.Problem.TwoSorted.TwoSortedUniformThicken
public import SymPlGH.Problem.SplitPoweredTables
/-!
# The support-tag query on the original primary source

At a site of old degree `d`, the parent query has degree
`copies * d`. It selects that degree's original moment and
inserts the fixed support word only when the tag is active.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators

variable {K A B X Y : Type*} [CommSemiring K]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B]

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)

namespace TwinPhaseCompletionData

/-- The fixed source word supplies its support at grade zero.
The common exact factor accounts for normalization of raw moments. -/
structure PrimarySupportWord (side : Bool) (T : PrimarySupportTag F.K q) where
  labels : List (ShoreMark D.completedPresentation side)
  scale : F.Kˣ
  neutral : EffectiveProduct.markGrade D.completedPalette side labels ≡ 0 [MOD D.gradeOrder]
  read : ∀ i, TwoPrimaryMarkLift.sourceWordValue D.completedPresentation side labels i =
    (scale : F.K) * (if T.supported i then (1 : F.K) else 0)

namespace PrimarySupportWord

variable {D} {side : Bool} {T : PrimarySupportTag F.K q} (W : D.PrimarySupportWord side T)

/-- Only sites with the attached word pay its exact normalization. -/
def factor (degree : ℕ) : F.K := if T.order ∣ degree then 1 else W.scale

/-- The support tag factor is nonzero. -/
theorem factor_ne_zero (degree : ℕ) : W.factor degree ≠ 0 := by
  unfold factor
  split_ifs
  · exact one_ne_zero
  · exact W.scale.ne_zero

end PrimarySupportWord

variable (copies : ℕ) {L R : PrimarySupportTag F.K q}
  (leftWord : D.PrimarySupportWord false L) (rightWord : D.PrimarySupportWord true R)

local notation "P" => D.completedPresentation
local notation "pal" => D.completedPalette

variable {m n : ℕ} (C : Fin n → Fin n → F.K) (row column : Fin q ≃ Fin m × Fin n)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
