module

public import SymPlGH.Problem.Masked.MaskedAnnulusStationarity
public import SymPlGH.Problem.PairedSignedStarCorrelation

/-!
# Place the four-port charged kernel over its original palette

The grade-zero mask is substituted at the shared private
column. The two untouched charged ports keep opposite
currents, and the scale lies in the original exact field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.PairedSignedStars

open Matrix
open SymPlGH.TwoSorted.PlacedUnaryPalette (singletonNeutralRight singletonNeutralRightLabel)
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

private theorem taggedGadget_localCurrent (common : R.rightOrder = R.leftOrder)
    (marks : List (Fin P.rightFields.length × Fin R.leftOrder))
    (lifts : ∀ mark ∈ marks, mark.2.val ≡ R.right_grade mark.1 [MOD R.rightOrder])
    (grade : (marks.map fun mark => mark.2.val).sum ≡ 0 [MOD R.leftOrder])
    (p : Fin 4) :
    let G := (taggedGadget R R.leftOrder R.leftPositive marks lifts grade).toLocal
      (dvd_refl _) (common ▸ dvd_refl _)
    (G.portCurrent p).2 = ![0,1,0,-1] p := by
  let v : Fin 5 := ![0,4,2,3] p
  let G := (taggedGadget R R.leftOrder R.leftPositive marks lifts grade).toLocal
      (dvd_refl _) (common ▸ dvd_refl _)
  have port : G.ports p = .inr v := rfl
  have noMarks : G.input.rightMarks v = [] := by fin_cases p <;> rfl
  change (G.portCurrent p).2 = _
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent
  rw [port]
  change ((plane R.leftOrder).val.rightDegree v : ZMod R.rightOrder) -
    (G.input.rightMarks v |>.map R.right_grade |>.sum : ℕ) = _
  rw [noMarks,List.map_nil,List.sum_nil,Nat.cast_zero,sub_zero,rightDegree _ R.leftPositive]
  have castOrder : (R.leftOrder : ZMod R.rightOrder) = 0 := by rw [← common,ZMod.natCast_self]
  have castPrevious : ((R.leftOrder - 1 : ℕ) : ZMod R.rightOrder) = -1 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt R.leftPositive),castOrder,Nat.cast_one,zero_sub]
  fin_cases p <;> first | exact castOrder | exact castPrevious | exact Nat.cast_one

/-- An actual ordered four-port kernel for the balanced pair of
stars, with the row-sum scalar paid in the original field. -/
structure PlacedChargedClassCorrelation (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (S : Finset (Fin q)) where
  gadget : ResidueBoundaryGadget R (fun _ : Fin 4 => true)
  scalar : P.field.K
  scalarLive : scalar ≠ 0
  current : ∀ p, (gadget.portCurrent p).2 = ![0,1,0,-1] p
  read : ∀ i j a b, embed (scalar * gadget.tensor ![.inr i,.inr b,.inr j,.inr a]) =
    maskedCorrelation (Matrix.of fun x y => embed (P.block x y)) S a b i j

set_option backward.isDefEq.respectTransparency false in
/-- Substituting an actual grade-zero mask preserves its exact
charged kernel and introduces only the known substitution scalar. -/
theorem nonempty_placedChargedClassCorrelation (embed : P.field.K →+* ℂ)
    (torsion : ∀ x y, embed (P.block x y) ^ R.leftOrder = 1)
    (common : R.rightOrder = R.leftOrder)
    (table : Fin q → P.field.K) (placed : PlacedUnaryField R true 0 (table ∘ rightUnaryIndex))
    (S : Finset (Fin q)) (live : S.Nonempty)
    (maskRead : ∀ j, embed (table j) = if j ∈ S then 1 else 0) :
    Nonempty (PlacedChargedClassCorrelation R embed S) := by
  let A := singletonNeutralRight table placed
  let label := singletonNeutralRightLabel table placed
  let marks : List (Fin A.presentation.rightFields.length × Fin R.leftOrder) :=
    [(label,⟨0,R.leftPositive⟩)]
  have lifts : ∀ mark ∈ marks, mark.2.val ≡ A.residuePalette.right_grade mark.1 [MOD R.rightOrder] := by
    intro mark inside
    have same := List.mem_singleton.mp inside
    subst mark
    exact Nat.ModEq.refl 0
  have grade : (marks.map fun mark => mark.2.val).sum ≡ 0 [MOD R.leftOrder] := Nat.ModEq.refl 0
  let G := (taggedGadget A.residuePalette R.leftOrder R.leftPositive marks lifts grade).toLocal
    (dvd_refl _) (common ▸ dvd_refl _)
  let H := Matrix.of fun a b => embed (P.block a b)
  let F := PlacedUnaryPalette.OpenInput.assemble A G
  let k := PlacedUnaryPalette.OpenInput.totalScale A G
  let scalar : P.field.K := k⁻¹ * ((q : P.field.K)^2)⁻¹
  have kLive : k ≠ 0 := PlacedUnaryPalette.OpenInput.totalScale_ne_zero A G
  have kRead : embed k ≠ 0 := (map_ne_zero embed).mpr kLive
  let _ : CharZero P.field.K := P.field.intoQbar.charZero
  obtain ⟨a,active⟩ := live
  have qLive : (q : P.field.K) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'
  have scalarLive : scalar ≠ 0 := mul_ne_zero (inv_ne_zero kLive) (inv_ne_zero (pow_ne_zero _ qLive))
  refine ⟨⟨F,scalar,scalarLive,?_,?_⟩⟩
  · intro p
    have port : G.ports p = .inr ((![0,4,2,3] : Fin 4 → Fin 5) p) := rfl
    change ((PlacedUnaryPalette.OpenInput.assemble A G).portCurrent p).2 = _
    rw [PlacedUnaryPalette.OpenInput.assemble_rightPortCurrent A G port]
    exact taggedGadget_localCurrent (R := A.residuePalette) common marks lifts grade p
  · intro i j a b
    have markedRead (col : Fin q) :
        embed ((marks.map fun mark => A.presentation.rightFields.get mark.1 col).prod) =
          if col ∈ S then 1 else 0 := by
      change embed (table col * 1) = _
      rw [mul_one,maskRead]
    have raw := taggedGadget_tensor_eq_scaledCorrelation (R := A.residuePalette) embed torsion
      (common ▸ dvd_refl _) marks lifts grade S markedRead i j a b
    have product : embed (scalar * F.tensor ![.inr i,.inr b,.inr j,.inr a]) =
        ((q : ℂ)^2)⁻¹ * embed (G.tensor ![.inr i,.inr b,.inr j,.inr a]) := by
      change embed (scalar * (PlacedUnaryPalette.OpenInput.assemble A G).tensor _) = _
      rw [PlacedUnaryPalette.OpenInput.assemble_tensor]
      change embed ((k⁻¹ * ((q : P.field.K)^2)⁻¹) *
        (k * (show P.field.K from G.tensor ![.inr i,.inr b,.inr j,.inr a]))) = _
      simp only [map_mul,map_inv₀,map_pow,map_natCast]
      calc
        _ = (((q : ℂ)^2)⁻¹ * embed (G.tensor ![.inr i,.inr b,.inr j,.inr a])) *
            ((embed k)⁻¹ * embed k) := by ring
        _ = _ := by rw [inv_mul_cancel₀ kRead,mul_one]
    change embed (G.tensor ![.inr i,.inr b,.inr j,.inr a]) =
      (q : ℂ)^2 * maskedCorrelation H S a b i j at raw
    have orderLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    calc
      _ = ((q : ℂ)^2)⁻¹ * embed (G.tensor ![.inr i,.inr b,.inr j,.inr a]) := product
      _ = ((q : ℂ)^2)⁻¹ * ((q : ℂ)^2 * maskedCorrelation H S a b i j) :=
        congrArg (((q : ℂ)^2)⁻¹ * ·) raw
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ orderLive),one_mul]

end SymPlGH.TwoSorted.PairedSignedStars
