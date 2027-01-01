module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Order
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint

/-!
# Mixed returns on fixed supported neutral codes

All operators live in one framed palette. A code is read in its
given isometric inclusion. Native adjoints and series compositions
give the same-sort returns in those same inclusions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

local notation "read" => D.presentation.field.complexEmbedding

/-- An operator on a pair of code spaces, read by a whole native
placement with neutral cuts. -/
def neutralCodeMapBank (input : Fin a → Bool) (output : Fin b → Bool)
    (source : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ) (target : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ) :
    Set (Matrix Y X ℂ) :=
  {T | ∃ G : MarkedRectangularOperator D.residuePalette input output (fun _ => 0) (fun _ => 0),
    ∃ scale : ℂ, scale ≠ 0 ∧ G.table.map read = scale • (target * T * sourceᴴ)}

variable {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {sourceChart : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ}
  {middleChart : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ}
  {targetChart : Matrix (Fin c → Fin l ⊕ Fin r) Z ℂ}

/-- The chart at the common neutral cut is used once in sewing
the two placed operators. -/
theorem neutralCodeMapBank_series (unit : middleChartᴴ * middleChart = 1)
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ}
    (left : A ∈ D.neutralCodeMapBank u v sourceChart middleChart)
    (right : B ∈ D.neutralCodeMapBank v w middleChart targetChart) :
    B*A ∈ D.neutralCodeMapBank u w sourceChart targetChart := by
  obtain ⟨G,s,liveG,readG⟩ := left
  obtain ⟨H,t,liveH,readH⟩ := right
  refine ⟨G.series H,t*s,mul_ne_zero liveH liveG,?_⟩
  rw [G.table_map_series H read,readG,readH,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  calc
    _ = targetChart * (B * ((middleChartᴴ * middleChart) * A)) * sourceChartᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [unit,Matrix.one_mul]

/-- The neutral code map bank is closed under adjoints. -/
theorem neutralCodeMapBank_adjoint
    (mirror : MarkedMirrorPlacement D.residuePalette)
    (edges : ∀ x y, read (D.presentation.block x y ^ (mirror.period-1)) = star (read (D.presentation.block x y)))
    (left : ∀ m x, read (D.presentation.leftFields.get (mirror.leftLabel m) x) =
      star (read (D.presentation.leftFields.get m x)))
    (right : ∀ m y, read (D.presentation.rightFields.get (mirror.rightLabel m) y) =
      star (read (D.presentation.rightFields.get m y)))
    {A : Matrix Y X ℂ} (actual : A ∈ D.neutralCodeMapBank u v sourceChart middleChart) :
    Aᴴ ∈ D.neutralCodeMapBank v u middleChart sourceChart := by
  obtain ⟨G,s,live,entry⟩ := actual
  refine ⟨G.adjoint mirror,star s,star_ne_zero.mpr live,?_⟩
  rw [G.table_map_adjoint mirror read edges left right,entry]
  simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

end SymPlGH.TwoSorted.FramedProductData
