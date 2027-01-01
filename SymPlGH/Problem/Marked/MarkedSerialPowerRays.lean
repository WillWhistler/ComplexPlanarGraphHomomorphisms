module

public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead

/-!
# Literal serial powers on a fixed marked word

The powers keep the original ordered ports and their current. A
complete typed numbering reads the serial seam as multiplication
before and after the coefficient embedding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open scoped Matrix Classical

variable {n l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  (G : MarkedRectangularOperator R word word current current)

/-- The placed witnesses for strictly positive serial powers. -/
def positiveSerialPowers : ℕ → MarkedRectangularOperator R word word current current
  | 0 => G
  | k+1 => (positiveSerialPowers k).series G

variable {I : Type} [Fintype I] [DecidableEq I]
  (number : I ↪ (Fin n → Fin l ⊕ Fin r))
  (complete : ∀ pins, (∀ j, shoreSide (pins j) = word j) → pins ∈ Set.range number)

include complete in
/-- The table of the `k`-th positive serial power is the `(k + 1)`-th power of the table. -/
theorem table_positiveSerialPowers (k : ℕ) :
    (G.positiveSerialPowers k).table.submatrix number number =
      (G.table.submatrix number number) ^ (k + 1) := by
  induction k with
  | zero => simp [positiveSerialPowers]
  | succ k ih =>
    change ((G.positiveSerialPowers k).series G).table.submatrix number number = _
    rw [table_series_submatrix _ _ _ _ _ complete,ih,pow_succ' _ (k+1)]

private def entriesAtCut :
    ((Fin (n+n) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] (I × I → P.field.K) where
  toFun f p := f (operatorContour (number p.2) (number p.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include complete in
/-- Finite marked rays on the original word imply finite rays of
the positive powers of any nonzero rescaling of its exact read. -/
theorem finite_serialPowerRays_of_typedRead
    (embed : P.field.K →+* ℂ) (A : Matrix I I ℂ) (scale : ℂ) (live : scale ≠ 0)
    (read : (G.table.submatrix number number).map embed = scale • A)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    (Set.range (fun k : ℕ => projectiveRay ℂ (A ^ (k+1)))).Finite := by
  let f (k : ℕ) := entriesAtCut number (G.positiveSerialPowers k).gadget.tensor
  have reads := ResidueBoundaryGadget.finite_linearRead_rays
    (fun k => (G.positiveSerialPowers k).gadget) (entriesAtCut number) finite
  change (projectiveRay P.field.K '' Set.range f).Finite at reads
  have embedded := finite_projectiveRays_coefficientMap embed (Set.range f) reads
  let assemble := (matrixFromEntries : (I × I → ℂ) ≃ₗ[ℂ] Matrix I I ℂ).toLinearMap
  apply (finite_projectiveRay_image ℂ assemble _ embedded).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨assemble (embed ∘ f k),⟨_,⟨f k,Set.mem_range_self k,rfl⟩,rfl⟩,?_⟩
  change projectiveRay ℂ (((G.positiveSerialPowers k).table.submatrix number number).map embed) = _
  rw [table_positiveSerialPowers G number complete,Matrix.map_pow,read,smul_pow,
    projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ live)]

end SymPlGH.TwoSorted.MarkedRectangularOperator
