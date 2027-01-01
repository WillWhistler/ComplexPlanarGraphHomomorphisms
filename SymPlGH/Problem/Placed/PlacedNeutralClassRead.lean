module

public import SymPlGH.Problem.Placed.PlacedNeutralClassCable
public import SymPlGH.Problem.Masked.MaskedNeutralCable
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# Exact read of the neutral original rectangle

The middle sum runs over the original colours. Its terms
are constant on mask classes, so each compressed coefficient
occurs once per colour in the common fibre size.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation

open Matrix SymPlGH.CopyPartition
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {S : Finset (Fin q)}
  (G : PlacedChargedClassCorrelation R embed S)

abbrev PlacedNeutralClassRead.site : Fin 1 → Bool := fun _ => true
open PlacedNeutralClassRead

variable
  (minus : MarkedRectangularOperator R site site
    (fun _ => ((0,-1) : R.PortCurrent)) (fun _ => ((0,-1) : R.PortCurrent)))
  (plus : MarkedRectangularOperator R site site
    (fun _ => ((0,1) : R.PortCurrent)) (fun _ => ((0,1) : R.PortCurrent)))

/-- Remove the two wire scales, the two charged rectangle
scales, and the two factors from the class compression. -/
def neutralScale (minusScale plusScale : P.field.K) : P.field.K :=
  G.scalar^2 * ((minusScale * plusScale) * (S.card : P.field.K)^2)⁻¹

/-- The neutral scale is nonzero for a nonempty mask and nonzero minus and plus scales. -/
theorem neutralScale_ne_zero (minusScale plusScale : P.field.K) (live : S.Nonempty)
    (minusLive : minusScale ≠ 0) (plusLive : plusScale ≠ 0) :
    G.neutralScale minusScale plusScale ≠ 0 := by
  let _ : CharZero P.field.K := P.field.intoQbar.charZero
  apply mul_ne_zero (pow_ne_zero _ G.scalarLive)
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero minusLive plusLive)
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr live).ne')))

private theorem rectangular_read_eq_compressed
    {C : MaskedHadamardClassNumbering (Matrix.of fun a b => embed (P.block a b)) S}
    (F : MaskedDoubleHadamardForm C)
    (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard) (a b i j : Fin q) :
    embed (G.scalar * G.rectangular.table ![.inr a,.inr j] ![.inr i,.inr b]) =
      C.compressedBalancedMap a b (C.column i).1 (C.column j).1 := by
  rw [G.rectangular_read_eq_chargedBlock F hadamard]
  change _ = (C.classInclusionᴴ * balancedPartialMap _ _ a b * C.classInclusion) _ _
  rw [C.compress_balancedPartialMap F hadamard]
  rfl

/-- The actual neutral rectangle reads the compressed diagonal
passage with its two uniform class indicators. -/
theorem neutralRectangle_paid_read
    {C : MaskedHadamardClassNumbering (Matrix.of fun a b => embed (P.block a b)) S}
    (F : MaskedDoubleHadamardForm C) (hadamard : (Matrix.of fun a b => embed (P.block a b)).IsHadamard)
    (minusScale plusScale : P.field.K) (minusLive : minusScale ≠ 0) (plusLive : plusScale ≠ 0)
    (minusRead : ∀ y x : Fin q ⊕ Fin q, minus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide y = true then minusScale else 0)
    (plusRead : ∀ y x : Fin q ⊕ Fin q, plus.table (onePins y) (onePins x) =
      if y = x ∧ shoreSide x = true then plusScale else 0)
    (a b i j : Fin q) :
    embed (G.neutralScale minusScale plusScale *
      (G.neutralRectangle minus plus).table ![.inr a,.inr j] ![.inr i,.inr b]) =
      (S.card : ℂ)⁻¹ * C.neutralPassage (a,(C.column j).1) ((C.column i).1,b) := by
  let D := Fin (Fintype.card (Fin q) / S.card)
  let right (x : Fin q ⊕ Fin q) := G.rectangular.table ![.inr b,x] ![.inr j,.inr a]
  let left (x : Fin q ⊕ Fin q) := G.rectangular.table ![.inr a,x] ![.inr i,.inr b]
  let value (k : D) := C.compressedBalancedMap a b (C.column i).1 k *
    star (C.compressedBalancedMap a b (C.column j).1 k)
  have nonempty : S.Nonempty := ⟨C.anchor.val,C.anchor.property⟩
  have live : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'
  have minusReadLive : embed minusScale ≠ 0 := (map_ne_zero embed).mpr minusLive
  have plusReadLive : embed plusScale ≠ 0 := (map_ne_zero embed).mpr plusLive
  have balance (k : Fin q) :
      C.compressedBalancedMap b a (C.column j).1 (C.column k).1 =
        star (C.compressedBalancedMap a b (C.column j).1 (C.column k).1) :=
    (congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M b a)
      (C.chargedPassage_block_hermitian F hadamard (C.column j).1 (C.column k).1)).symm
  have onRight (k : Fin q) :
      embed (G.scalar * left (.inr k)) * embed (G.scalar * right (.inr k)) = value (C.column k).1 := by
    dsimp only [left,right,value]
    rw [G.rectangular_read_eq_compressed F hadamard a b i k,
      G.rectangular_read_eq_compressed F hadamard b a j k,balance]
  have onLeft (k : Fin q) : left (.inl k) = 0 := by
    apply G.rectangular.table_eq_zero_of_wrong_output
    intro fits
    have impossible := fits (1 : Fin 2)
    change false = true at impossible
    cases impossible
  have sumRead :
      (∑ x : Fin q ⊕ Fin q, embed (G.scalar * left x) * embed (G.scalar * right x)) =
      (S.card : ℂ) * C.neutralPassage (a,(C.column j).1) ((C.column i).1,b) := by
    rw [Fintype.sum_sum_type]
    simp only [onLeft,mul_zero,map_zero,zero_mul,Finset.sum_const_zero,zero_add,onRight]
    calc
      _ = ∑ key : (D × S), value key.1 := Fintype.sum_equiv C.column _ _ (fun _ => rfl)
      _ = _ := by
        simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
          ← Finset.mul_sum]
        rfl
  calc
    _ = ((S.card : ℂ)^2)⁻¹ *
        ∑ x : Fin q ⊕ Fin q, embed (G.scalar * left x) * embed (G.scalar * right x) := by
      rw [G.neutralRectangle_table,G.cable_table_of_equalities minus plus
        minusScale plusScale minusRead plusRead]
      change embed (G.neutralScale minusScale plusScale * ((minusScale * plusScale) *
        ∑ x, left x * right x)) = _
      have term (x : Fin q ⊕ Fin q) :
          embed (G.scalar * left x) * embed (G.scalar * right x) =
            (embed G.scalar)^2 * (embed (left x) * embed (right x)) := by
        simp only [map_mul]
        ring
      simp_rw [term]
      conv_rhs => rw [← Finset.mul_sum]
      simp only [neutralScale,map_mul,map_pow,map_inv₀,map_natCast,map_sum]
      field_simp [live,minusReadLive,plusReadLive]
    _ = _ := by
      rw [sumRead]
      field_simp [live]

end SymPlGH.TwoSorted.PairedSignedStars.PlacedChargedClassCorrelation
