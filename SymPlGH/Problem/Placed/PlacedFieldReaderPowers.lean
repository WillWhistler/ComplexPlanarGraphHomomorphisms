module

public import SymPlGH.Problem.Placed.PlacedFieldReaderGram
public import SymPlGH.Problem.Marked.MarkedBinaryPower

/-!
# Placed serial and parallel powers of the field Gram

Serial powers reuse the two charged control cuts. A parallel join
with the coefficient conjugate gives the squared-modulus Gram.
Both families are read from the same fixed ordered right word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH
open scoped Matrix BigOperators Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {p : Fin 1 → R.PortCurrent}
  (H : MarkedRectangularOperator R rightControl rightControl p p)

/-- The read at precisely the two right control pins. -/
def rightLineRead (P : Presentation l r) :
    ((Fin 2 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] Matrix (Fin r) (Fin r) P.field.K where
  toFun f := Matrix.of fun y z => f (operatorContour (controlPins z) (controlPins y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def serialPowers : ℕ → MarkedRectangularOperator R rightControl rightControl p p
  | 0 => H
  | n+1 => (serialPowers n).series H

private theorem serialPowers_read (n : ℕ) :
    rightLineRead P (serialPowers H n).gadget.tensor =
      H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) ^ (n+1) := by
  induction n with
  | zero => rw [Nat.zero_add,pow_one]; rfl
  | succ n ih =>
    change ((serialPowers H n).series H).table.submatrix (controlEmbedding l r) (controlEmbedding l r) = _
    rw [MarkedRectangularOperator.table_series_submatrix _ _ _ _ _ controlEmbedding_complete]
    change H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) *
      rightLineRead P (serialPowers H n).gadget.tensor = _
    rw [ih,pow_succ' _ (n+1)]

private theorem finite_rays_of_indexed_scalings {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] (source target : ℕ → A)
    (factor : ℕ → K) (nonzero : ∀ n, factor n ≠ 0)
    (read : ∀ n, source n = factor n • target n)
    (finite : (projectiveRay K '' Set.range source).Finite) :
    (projectiveRay K '' Set.range target).Finite := by
  apply finite.subset
  rintro _ ⟨v,⟨n,rfl⟩,rfl⟩
  exact ⟨source n,⟨n,rfl⟩,by rw [read n,projectiveRay_smul_nonzero K _ (nonzero n)]⟩

/-- The original square matrix and all its positive powers have a
finite frame because the actual charged serial joins do. -/
theorem finite_serial_powers_of_actual_rightLine
    (A : Matrix (Fin r) (Fin r) P.field.K) (scale : P.field.K) (live : scale ≠ 0)
    (read : H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) = scale • A)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    (projectiveRay P.field.K '' Set.range (fun n : ℕ => A ^ (n+1))).Finite := by
  apply finite_rays_of_indexed_scalings
    (fun n => rightLineRead P (serialPowers H n).gadget.tensor) _
    (fun n => scale^(n+1)) (fun _ => pow_ne_zero _ live)
  · intro n
    rw [serialPowers_read H,read,smul_pow]
  · exact ResidueBoundaryGadget.finite_linearRead_rays
      (fun n => (serialPowers H n).gadget) (rightLineRead P) finite

private def rightPairRead (P : Presentation l r) :
    ((Fin 2 → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin r × Fin r) → P.field.K) where
  toFun f p := rightLineRead P f p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A right-line record and its coefficient conjugate give the
squared Gram entrywise. All positive Schur powers use literal
parallel copies. -/
theorem finite_schur_powers_of_actual_rightLine
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (A : Matrix (Fin r) (Fin r) P.field.K) (scale : P.field.K) (live : scale ≠ 0)
    (read : H.table.submatrix (controlEmbedding l r) (controlEmbedding l r) = scale • A)
    (mass : ℕ) (mass_live : (mass : P.field.K) ≠ 0)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    (projectiveRay P.field.K '' Set.range (fun n : ℕ => fun p : Fin r × Fin r =>
      (A p.1 p.2 * conj (A p.1 p.2) / (mass : P.field.K)^2) ^ (n+1))).Finite := by
  let N := H.gadget.joinParallel (H.gadget.conjugateMarked M)
  choose powers reads using N.exists_tensor_power
  let factor := scale * conj scale * (mass : P.field.K)^2
  have factorLive : factor ≠ 0 :=
    mul_ne_zero (mul_ne_zero live ((map_ne_zero conj).mpr live)) (pow_ne_zero _ mass_live)
  apply finite_rays_of_indexed_scalings (fun n => rightPairRead P (powers n).tensor) _
    (fun n => factor^(n+1)) (fun _ => pow_ne_zero _ factorLive)
  · intro n
    funext p
    let pins := operatorContour (controlPins (l := l) p.2) (controlPins p.1)
    have coeff : H.gadget.tensor pins = scale * A p.1 p.2 :=
      congrArg (fun B : Matrix (Fin r) (Fin r) P.field.K => B p.1 p.2) read
    have conjugate := H.gadget.conjugateMarked_tensor M (RingHom.id _) conj edge left right pins
    change (H.gadget.conjugateMarked M).tensor pins = conj (H.gadget.tensor pins) at conjugate
    change (powers n).tensor pins = _
    rw [reads]
    change ((H.gadget.joinParallel (H.gadget.conjugateMarked M)).tensor pins) ^ (n+1) = _
    rw [ResidueBoundaryGadget.joinParallel_tensor,conjugate,coeff,map_mul]
    change ((scale * A p.1 p.2) * (conj scale * conj (A p.1 p.2))) ^ (n+1) =
      factor ^ (n+1) * (A p.1 p.2 * conj (A p.1 p.2) / (mass : P.field.K)^2) ^ (n+1)
    rw [← mul_pow]
    congr 1
    dsimp only [factor]
    field_simp
  · exact ResidueBoundaryGadget.finite_linearRead_rays powers (rightPairRead P) finite

end SymPlGH.TwoSorted.FieldReaderCycle
