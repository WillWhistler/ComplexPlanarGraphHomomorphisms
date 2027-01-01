module

public import SymPlGH.Problem.Native.NativeCodeHostCup
public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead

/-!
# The native vacuum seed in the normalized atom chart

Two isolated vertices input the all-ones vector to the actual code
projection. The uniform atom is the output in the original physical
colour order. Its length converts the field scalar of the placed
atom to the scalar of the normalized seed column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type}
  [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "pins" => physicalChannelNumbering colour
local notation "host" => neutralChannelWord side

/-- The two neutral isolated vertices as a placed current seed. -/
def uniformPairState (R : ResiduePalette P) (side : Bool) :
    MarkedRectangularOperator R Fin.elim0 (neutralChannelWord side) 0 0 where
  gadget := ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 (neutralChannelWord side))
  entry i := i.elim0
  exit i := by
    rw [ResidueBoundaryGadget.unitBoundary_portCurrent]
    change R.CurrentNeutral (neutralChannelWord side i) (0 - 0)
    cases neutralChannelWord side i <;> simp [ResiduePalette.CurrentNeutral]

omit C [Fintype I] [DecidableEq I] [Nonempty I] in
/-- Both typed ports have the uniform marked read. -/
theorem uniformPairState_table (typed : ∀ i, shoreSide (colour i) = side) (p : I × I) :
    (uniformPairState R side).table (pins p) Fin.elim0 = 1 := by
  change (ResidueBoundaryGadget.unitBoundary R (operatorContour Fin.elim0 host)).tensor
    (operatorContour Fin.elim0 (pins p)) = 1
  rw [ResidueBoundaryGadget.unitBoundary_tensor]
  intro i
  fin_cases i
  · exact typed p.1
  · exact typed p.2

/-- The actual uniform atom places the seed vacuum with neutral
currents on both original output ports. -/
theorem exists_nativeCodePairVacuum (a₀ : Atom) (S : CodeDiagramSeed Atom)
    (vacuumRead : CodeDiagramWord.VacuumRead S (fun _ => a₀))
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = a₀ then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    Nonempty (SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart a₀) 0)
      (codePairInclusion (C.physicalCodeAtomProbeChart a₀) 1) S.vacuum) := by
  let _ : CharZero P.field.K := P.field.charZero
  let J := C.physicalCodeAtomProbeChart a₀
  let α := C.codeAtomLength a₀
  let A := C.split.codeAtom a₀
  let U := uniformPairState R side
  let input : Unit → (Fin 0 → Colour) := fun _ => Fin.elim0
  let ones : Matrix (I × I) Unit ℂ := fun _ _ => 1
  let factor : P.field.K := (Fintype.card I : P.field.K) / (C.split.size a₀ : P.field.K)
  have factorLive : factor ≠ 0 := div_ne_zero
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (Nat.cast_ne_zero.mpr (C.split.size_pos a₀).ne')
  have αLive : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos a₀)).ne'
  obtain ⟨G, s, sLive, read⟩ := C.codePlacement
  let H := U.series G
  have cut := physicalChannelNumbering_complete colour complete
  have inputRead : (U.table.submatrix pins input).map embed = ones := by
    ext p a
    change embed ((uniformPairState R side).table (pins p) Fin.elim0) = 1
    rw [uniformPairState_table typed, map_one]
  have chosen : (H.table.submatrix pins input).map embed = (embed s • C.split.commutantChannel) * ones := by
    change ((U.series G).table.submatrix pins input).map embed = _
    rw [table_series_submatrix _ _ _ _ _ cut, Matrix.map_mul, read, inputRead]
  have onPins (p : I × I) : embed (H.table (pins p) Fin.elim0) = embed (s * factor) * entries A p := by
    have value := congrArg (fun T : Matrix (I × I) Unit ℂ => T p ()) chosen
    change embed (H.table (pins p) Fin.elim0) = ((embed s • C.split.commutantChannel) * ones) p () at value
    have evaluated : (C.split.commutantChannel * ones) p () = embed factor * entries A p := by
      change (C.split.commutantChannel *ᵥ (1 : I × I → ℂ)) p = _
      rw [C.commutantChannel_mulVec_uniform a₀ line]
      simp only [factor, A, map_div₀, map_natCast, Pi.smul_apply, smul_eq_mul]
    rw [value, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, evaluated, map_mul, mul_assoc]
  have full := H.table_map_nullaryNumberedSupport pins cut embed (s * factor) (entries A) onPins
  have scaled : physicalPinChart pins *ᵥ entries A = α • J.col a₀ := by
    rw [show entries A = α • (C.codeAtomProbeChart a₀).col a₀ from C.codeAtomProbeChart_scaled a₀ a₀,
      Matrix.mulVec_smul]
    rfl
  have hostWord : host = fun _ => side := by funext i; fin_cases i <;> rfl
  let placed : UniformNeutralMarkedOperator R side 0 2 :=
    H.castWordsAndCurrents (Subsingleton.elim _ _) hostWord rfl rfl
  let _ : Unique (CodeWordIndex Atom 0) := ⟨⟨Fin.elim0⟩, fun _ => funext fun j => j.elim0⟩
  have vacuumColumn (x : Fin 2 → Colour) (u : CodeWordIndex Atom 0) :
      (codePairInclusion J 1 * S.vacuum) x u = J x a₀ := by
    rw [codePairInclusion_one, Matrix.mul_apply]
    simp [vacuumRead, mul_ite]
  refine ⟨⟨placed, embed (s * factor) * α, mul_ne_zero ((map_ne_zero embed).mpr (mul_ne_zero sLive factorLive)) αLive, ?_⟩⟩
  ext x y
  change embed (placed.table x y) = (embed (s * factor) * α) *
    (codePairInclusion J 1 * S.vacuum * (codePairInclusion J 0)ᴴ) x y
  dsimp only [placed]
  rw [table_castWordsAndCurrents, full, scaled, Matrix.mul_apply, Fintype.sum_unique, vacuumColumn]
  simp [codePairInclusion, mul_assoc]

end SymPlGH.TwoSorted.NativeUniformCodeModel
