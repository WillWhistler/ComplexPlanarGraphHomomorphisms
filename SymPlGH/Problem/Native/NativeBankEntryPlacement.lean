module

public import SymPlGH.Problem.Native.NativeBankCarrier
public import SymPlGH.Problem.Marked.MarkedBankCurrentProduct
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardOpposite
public import SymPlGH.Problem.Native.NativeCurrentMarkedVacuum
public import SymPlGH.Problem.Native.NativeCodeVacuumSeed

/-!
# The marked maps of a bank entry

The current projector and the one-site neutral wire give the
same-shore passage. Projecting the two isolated neutral vertices
gives the marked vacuum. Both are on the original ordered cuts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)
  {root : Fin C.split.blockCount} {classes : Setoid I}

local notation "Colour" => Fin l ⊕ Fin r
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "pins" => physicalChannelNumbering colour
local notation "sitePins" => singleHostNumbering colour
local notation "K" => physicalPinChart sitePins

/-- The literal adjoint of the same-shore passage on the
occupied cut, with its exact field multiplier. -/
theorem exists_markedBankOwnPassage
    (control : CheckerboardEncoderControl R side colour embed)
    (M : NativeBasedCurrentPlacement C root classes) :
    let J := C.carriedAtomProbeChart M.representative root
    let L := C.physicalCarriedAtomChart M.representative root
    let A := checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
    ∃ G : MarkedRectangularOperator R (Fin.append host site) (Fin.append site host) 0 0,
      ∃ s : P.field.Kˣ, G.table.map embed = embed (s : P.field.K) •
        (orderedProductChart K L * Aᴴ * (orderedProductChart L K)ᴴ) := by
  intro J L A
  obtain ⟨G,s,live,numbered⟩ := exists_nativeCheckerboardOpposite_of_placedProjector colour embed
    control.complete J control.wire M.projector control.wireScale M.projectorScale
    control.wireScale.ne_zero M.projectorScale.ne_zero control.readWire M.projectorRead_numbered
    control.mirror control.conjugate control.compatible control.edge control.left control.right
  let G' : MarkedRectangularOperator R (Fin.append site host) (Fin.append host site)
      (Fin.append 0 0) (Fin.append 0 0) := G.castWordsAndCurrents rfl rfl
    (by funext i; fin_cases i <;> rfl) (by funext i; fin_cases i <;> rfl)
  have sameTable : G'.table = G.table := table_castWordsAndCurrents _ _ _ _ _
  have numberedRead :
      (G'.table.submatrix (returnAppendPins pins sitePins) (returnAppendPins sitePins pins)).map embed =
      embed s • transportCodePassage J A := by
    rw [sameTable]
    simpa only [transportCodePassage, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] using numbered
  have read := G'.table_map_numberedCarrierPassage sitePins pins
    (singleHostNumbering_complete colour control.complete)
    (physicalChannelNumbering_complete colour control.complete) embed J A s numberedRead
  rw [sameTable] at read
  let t : P.field.Kˣ := Units.mk0 (control.conjugate s) ((map_ne_zero control.conjugate).mpr live)
  refine ⟨G.adjoint control.mirror,t,?_⟩
  rw [G.table_map_adjoint control.mirror embed control.edge control.left control.right, read,
    Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rfl

/-- The actual bank vacuum is the projection of the two
original isolated unit vertices. The multiplier of its
unnormalized atom column stays in the exact field. -/
theorem exists_markedBankVacuum
    (control : CheckerboardEncoderControl R side colour embed)
    (typed : ∀ i, shoreSide (colour i) = side)
    (line : ∀ a, C.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (M : NativeBasedCurrentPlacement C root classes) :
    ∃ G : MarkedRectangularOperator R Fin.elim0 host 0 0,
      ∃ s : P.field.Kˣ, ∀ y x, embed (G.table y x) =
        embed (s : P.field.K) * C.unnormalizedPhysicalAtomChart M.representative root y root := by
  let _ : CharZero P.field.K := P.field.charZero
  let α := C.codeAtomLength root
  let J := C.carriedAtomProbeChart M.representative root
  let n : P.field.K := (Fintype.card I : ℕ)
  let m : P.field.K := (C.split.size root : ℕ)
  let t := n / m
  let U := uniformPairState R side
  let G := U.series M.projector
  let input : Unit → (Fin 0 → Colour) := fun _ => Fin.elim0
  let ones : Matrix (I × I) Unit ℂ := fun _ _ => 1
  have aLive : α ≠ 0 := C.atomChartLength_live root
  have tLive : t ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr (C.split.size_pos root).ne')
  let s : P.field.Kˣ := Units.mk0 ((M.projectorScale : P.field.K) * t)
    (mul_ne_zero M.projectorScale.ne_zero tLive)
  have aSquare : α * α = embed m := by
    change (Real.sqrt (C.split.size root : ℝ) : ℂ) * (Real.sqrt (C.split.size root : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    exact (map_natCast embed _).symm
  have scaleRead : embed t * α = (Fintype.card I : ℂ) / α := by
    change embed (n / m) * α = _
    rw [map_div₀, ← aSquare]
    rw [show embed n = (Fintype.card I : ℂ) from map_natCast embed _]
    field_simp [aLive]
  have inputRead : (U.table.submatrix pins input).map embed = ones := by
    ext j u
    change embed ((uniformPairState R side).table (pins j) Fin.elim0) = 1
    rw [uniformPairState_table typed, map_one]
  have numbered : (G.table.submatrix pins input).map embed =
      (embed (M.projectorScale : P.field.K) • (J*Jᴴ)) * ones := by
    change ((U.series M.projector).table.submatrix pins input).map embed = _
    rw [table_series_submatrix _ _ _ _ _ (physicalChannelNumbering_complete colour control.complete),
      Matrix.map_mul, M.projectorRead_numbered, inputRead]
  have onPins (p : I × I) : embed (G.table (pins p) Fin.elim0) =
      embed (s : P.field.K) * ((α • J).col root) p := by
    have read := congrArg (fun A : Matrix (I × I) Unit ℂ => A p ()) numbered
    change embed (G.table (pins p) Fin.elim0) =
      ((embed (M.projectorScale : P.field.K) • (J*Jᴴ)) * ones) p () at read
    rw [read, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    change embed (M.projectorScale : P.field.K) * (((J*Jᴴ) *ᵥ (1 : I × I → ℂ)) p) = _
    rw [C.carriedCurrent_projectedVacuum root M.representative M.unit line]
    change embed (M.projectorScale : P.field.K) * (((Fintype.card I : ℂ) / α) * J p root) =
      embed ((M.projectorScale : P.field.K) * t) * (α * J p root)
    rw [map_mul, ← scaleRead]
    simp only [mul_assoc]
  have full := G.table_map_nullaryNumberedSupport pins (physicalChannelNumbering_complete colour control.complete)
    embed (s : P.field.K) ((α • J).col root) onPins
  refine ⟨G,s,?_⟩
  intro z w
  rw [full]
  rfl

end SymPlGH.TwoSorted.NativeUniformCodeModel
