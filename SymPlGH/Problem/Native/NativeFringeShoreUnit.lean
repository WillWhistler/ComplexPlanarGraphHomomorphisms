module

public import SymPlGH.Problem.Native.NativeFringeShoreProduct
public import SymPlGH.Problem.BlackFace.BlackFaceMarkedPoint
public import SymPlGH.Problem.NativeSource.NativeSourceOneEmptyPacket

/-!
# The empty fringe group and its original counit

The empty group contributes the unit from a single unmarked
point on the same shore. Its adjoint is the original uniform
counit used to close the retired group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}

local notation "Colour" => Fin l ⊕ Fin r
local notation "ones" => (Matrix.of (fun (_ : I) (_ : Unit) => (1 : ℂ)))

omit [Fintype I] in
theorem control_shore (H : CheckerboardEncoderControl R side colour embed) (i : I) :
    shoreSide (colour i) = side := by
  have diagonal := H.readWire i i
  rw [ite_eq_left rfl] at diagonal
  by_contra wrong
  have invalid : ¬ ∀ j : Fin 2,
      shoreSide (operatorContour (singleHostNumbering colour i) (singleHostNumbering colour i) j) =
        operatorContour (fun _ : Fin 1 => side) (fun _ : Fin 1 => side) j := by
    intro typed
    have atOutput := typed (Fin.natAdd 1 (0 : Fin 1))
    simp only [operatorContour,Fin.append_right,singleHostNumbering] at atOutput
    exact wrong atOutput
  change H.wire.gadget.tensor (operatorContour (singleHostNumbering colour i) (singleHostNumbering colour i)) = _
    at diagonal
  unfold ResidueBoundaryGadget.tensor at diagonal
  rw [ite_eq_right invalid] at diagonal
  exact H.wireScale.ne_zero diagonal.symm

/-- The unmarked native point on the original one-site control
has the exact uniform column and field factor one. -/
def CheckerboardEncoderControl.paidUnit (H : CheckerboardEncoderControl R side colour embed) :
    (NativePacketCut.empty R embed).PaidMap H.hostPacketCut ones := by
  have charge : shoreComponent R side 0 = -(EffectiveProduct.markGrade R side [] : ZMod (R.shoreOrder side)) := by
    cases side <;> simp [shoreComponent,EffectiveProduct.markGrade] <;> rfl
  let P₀ := markedPointState R side [] 0 charge
  let point : MarkedRectangularOperator R (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => side) 0 0 :=
    P₀.castWordsAndCurrents rfl rfl (Subsingleton.elim _ _) rfl
  let emptyPins : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0,fun _ _ _ => Subsingleton.elim _ _⟩
  let pins := singleHostNumbering colour
  let J : Matrix Unit Unit ℂ := 1
  let K : Matrix I I ℂ := 1
  have empty_complete : ∀ p : Fin 0 → Colour, (∀ i, shoreSide (p i) = Fin.elim0 i) → p ∈ Set.range emptyPins :=
    fun _ _ => ⟨(),Subsingleton.elim _ _⟩
  have emptyChart : physicalPinChart emptyPins = emptyPacketChart := by
    ext x ⟨⟩
    simp [physicalPinChart,emptyPacketChart,Subsingleton.elim x (emptyPins ())]
  have numbered : (point.table.submatrix pins emptyPins).map embed = embed 1 • (K * ones * Jᴴ) := by
    ext i ⟨⟩
    change embed (point.table (pins i) Fin.elim0) = _
    rw [show point.table = P₀.table from table_castWordsAndCurrents _ _ _ _ _,
      show P₀ = markedPointState R side [] 0 charge from rfl,markedPointState_table]
    change embed (if h : shoreSide (colour i) = side then (1 : P.field.K) else 0) = _
    rw [dite_eq_left (control_shore H i)]
    simp [J,K]
  refine ⟨point,1,?_⟩
  have gauge : (NativePacketCut.empty R embed).multiplier H.hostPacketCut 1 = 1 := by
    change embed (1 : P.field.K) * ((1/1 : ℂˣ) : ℂ) = 1
    simp
  rw [gauge,one_smul]
  change point.table.map embed = physicalPinChart pins * ones * emptyPacketChartᴴ
  simpa only [J,K,Matrix.mul_one,emptyChart,map_one,one_smul] using
    point.table_map_numberedCode emptyPins pins empty_complete (singleHostNumbering_complete colour H.complete)
      embed J K ones 1 numbered

/-- Close the original shore by the genuine adjoint of its
uniform point. -/
def CheckerboardEncoderControl.paidCounit (H : CheckerboardEncoderControl R side colour embed) :
    H.hostPacketCut.PaidMap (NativePacketCut.empty R embed) onesᴴ where
  placed := H.paidUnit.placed.adjoint H.mirror
  scale := 1
  read := by
    rw [table_map_adjoint _ _ _ H.edge H.left H.right,H.paidUnit.read]
    have outgoing : (NativePacketCut.empty R embed).multiplier H.hostPacketCut 1 = 1 := by
      change embed (1 : P.field.K) * ((1/1 : ℂˣ) : ℂ) = 1
      simp
    have incoming : H.hostPacketCut.multiplier (NativePacketCut.empty R embed) 1 = 1 := by
      change embed (1 : P.field.K) * ((1/1 : ℂˣ) : ℂ) = 1
      simp
    rw [show H.paidUnit.scale = 1 from rfl,outgoing,incoming]
    simp only [one_smul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

variable [Nonempty I]

theorem uniform_square {H : Matrix I I ℂ} (hadamard : H.IsHadamard) :
    checkerboardSourceCrossing H * ((1 : Matrix I I ℂ) ⊗ₖ ones) =
      (ones ⊗ₖ (1 : Matrix I I ℂ)) * (unitCarrierPassage (H := I))ᴴ := by
  rw [matrixCarrierNaturality_iff_block]
  intro b a
  ext x ⟨⟩
  have step := congrFun (checkerboardSourceCrossing_hostUnit hadamard b a) x
  change (passageBlock (checkerboardSourceCrossing H) b a *ᵥ (1 : I → ℂ)) x = _ at step
  have one : passageBlock (unitCarrierPassage (H := I))ᴴ b a () () = if b = a then 1 else 0 := by
    change star ((1 : Matrix I I ℂ) a b) = _
    by_cases same : b = a
    · subst b
      simp
    · simp [same,Ne.symm same]
  change (passageBlock (checkerboardSourceCrossing H) b a *ᵥ (1 : I → ℂ)) x = _
  rw [step,Matrix.mul_apply]
  simp only [Finset.univ_unique,Finset.sum_singleton,one,Matrix.of_apply,one_mul]
  split <;> rfl

namespace NativeFringePlacement

variable {U : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- The empty product is a paid fringe with the same opposite
square as the physical uniform point. -/
def unit (H : CheckerboardEncoderControl R side (if side then rc else lc) embed) :
    NativeFringePlacement (NativeMarkedSourcePacket.empty (source := source) (a := one) L V) H := by
  refine ⟨by simp,ones,H.paidUnit,?_⟩
  cases side
  · exact uniform_square (source one).hadamard
  · change (checkerboardSourceCrossing (source one).matrix)ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ ones) = _
    rw [← checkerboardSourceCrossing_conjTranspose]
    exact uniform_square (source one).hadamard.conjTranspose

end NativeFringePlacement
end SymPlGH.TwoSorted
