module

public import SymPlGH.Problem.Marked.MarkedOwnerTensorRead
public import SymPlGH.Problem.Native.NativeBankEntryPlacement
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBankEncounter

/-!
# Occupied bank objects on the original two-site word

The two host colours are placed on their one-site cuts. A bank
label is placed on its actual two-site cut, split by its own
projector. The following reads use those same objects for both
physical passages and the marked vacuum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed}

local notation "E" => MarkedOwnerCut.Category R embed
local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "η" => (1 : I → ℂ)

/-- Data of one existing saturated shore with its marked
finite-ray and component hypotheses. -/
structure NativeBankShoreData (C : NativeUniformCodeModel R side colour embed) where
  control : CheckerboardEncoderControl R side colour embed
  typed : ∀ i, shoreSide (colour i) = side
  finiteHost : (ResidueBoundaryGadget.rays R (operatorContour (neutralChannelWord side)
      (neutralChannelWord side))).Finite
  finiteSite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite
  root : Fin C.split.blockCount
  line : ∀ a, C.split.codeAtom a *ᵥ η = if a = root then η else 0
  classes : Setoid I
  size : ℕ
  sizeLive : 0 < size
  sizes : ∀ i, (matrixAverageClass classes i).card = size
  average : C.split.codeAtom root = (matrixClassAverage classes).map Complex.ofReal

namespace NativeBankShoreData

/-- The finite current supports of the selected shore. -/
abbrev Label (D : NativeBankShoreData C) := ActualCurrentBank C D.root D.classes

/-- The complete physical site as an occupied cut. -/
abbrev hostChart (control : CheckerboardEncoderControl R side colour embed) :
    Σ U : E, Chart R embed U :=
  placedChartedCorner R embed (.site side) (physicalPinChart (singleHostNumbering colour))
    (physicalPinChart_isometry _) control.wire (embed (control.wireScale : P.field.K))
    ((map_ne_zero embed).mpr control.wireScale.ne_zero)
    (MarkedCheckerboardWrapper.table_map_encoderControlWire control)

/-- The ordered two-site word retaining the shore of each site. -/
abbrev bankCut (side : Bool) : MarkedOwnerCut (.tensor .site .site) :=
  (.site side : MarkedOwnerCut .site).pair (.site side)

/-- The actual bank projector defines the categorical carrier. -/
abbrev currentChart {root : Atom} {classes : Setoid I}
    (M : NativeBasedCurrentPlacement C root classes) : Σ U : E, Chart R embed U :=
  let J := C.carriedAtomProbeChart M.representative root
  let K := physicalPinChart (physicalChannelNumbering colour)
  placedChartedCorner R embed (bankCut side) (C.physicalCarriedAtomChart M.representative root)
    (by
      change (K * J)ᴴ * (K * J) = 1
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Kᴴ K,
        physicalPinChart_isometry, Matrix.one_mul, C.carriedAtomProbeChart_isometry _ M.iso M.coiso])
    M.projector (embed (M.projectorScale : P.field.K))
    ((map_ne_zero embed).mpr M.projectorScale.ne_zero) M.projectorRead

variable (D : NativeBankShoreData C)

/-- The selected physical cut for an occupied bank label. -/
abbrev labelChart (x : D.Label) : Σ U : E, Chart R embed U := currentChart x.selected

/-- The current passage of a physical host is placed on the
tensor of the two original backing words. -/
theorem exists_placedOccupiedPassage {root : Atom} {classes : Setoid I}
    (M : NativeBasedCurrentPlacement C root classes)
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (A : Matrix (I × Atom) (Atom × I) ℂ)
    (G : MarkedRectangularOperator R (Fin.append (neutralChannelWord side) (fun _ : Fin 1 => oppositeSide))
      (Fin.append (fun _ : Fin 1 => oppositeSide) (neutralChannelWord side)) 0 0)
    (s : P.field.Kˣ)
    (read : G.table.map embed = embed (s : P.field.K) •
      (orderedProductChart (physicalPinChart (singleHostNumbering oppositeColour))
          (C.physicalCarriedAtomChart M.representative root) * A *
        (orderedProductChart (C.physicalCarriedAtomChart M.representative root)
          (physicalPinChart (singleHostNumbering oppositeColour)))ᴴ)) :
    ∃ f : (currentChart M).1 ⊗ (hostChart probe).1 ⟶ (hostChart probe).1 ⊗ (currentChart M).1,
      ((currentChart M).2.tensor (hostChart probe).2).read
        ((hostChart probe).2.tensor (currentChart M).2) f = A := by
  let J := C.physicalCarriedAtomChart M.representative root
  let K := physicalPinChart (singleHostNumbering oppositeColour)
  let x := bankCut side
  let y := MarkedOwnerCut.site oppositeSide
  let placed : Placement R (.tensor (.tensor .site .site) .site) (.tensor .site (.tensor .site .site)) :=
    ⟨x.pair y,y.pair x,G⟩
  let w := embed (s : P.field.K)
  have full := placedRead_of_charts R embed placed (orderedProductChart J K) (orderedProductChart K J)
    A w ((map_ne_zero embed).mpr s.ne_zero) read
  change MixedMatrixCategory.read (normalized R embed placed w) =
    (orderedProductChart K J).submatrix ((y.pair x).numbering Colour) id * A *
      ((orderedProductChart J K).submatrix ((x.pair y).numbering Colour) id)ᴴ at full
  rw [orderedProductChart_numbering (l := l) (r := r) y x K J,
    orderedProductChart_numbering (l := l) (r := r) x y J K] at full
  let B := (currentChart M).2.tensor (hostChart probe).2
  let H := (hostChart probe).2.tensor (currentChart M).2
  exact ⟨Chart.place placed w, B.read_place H placed w A full⟩

variable [Nonempty I]

/-- The categorical marked state of a bank label is the
literal two-unit placement in its chosen original chart. -/
theorem exists_placedOccupiedVacuum (x : D.Label) :
    ∃ v : 𝟙_ E ⟶ (D.labelChart x).1,
      (Chart.unit (R := R) (embed := embed)).read (D.labelChart x).2 v =
        Matrix.of fun (a : Atom) (_ : Unit) => (Pi.single D.root 1 : Atom → ℂ) a := by
  let M := x.selected
  obtain ⟨G,s,read⟩ := C.exists_markedBankVacuum D.control D.typed D.line M
  let chart := D.labelChart x
  let T := chart.2
  let J := C.physicalCarriedAtomChart M.representative D.root
  let S : Matrix (Fin 0 → Colour) Unit ℂ := fun _ _ => 1
  let V : Matrix Atom Unit ℂ := Matrix.of fun a _ => (Pi.single D.root 1 : Atom → ℂ) a
  let vacuumScale := embed (s : P.field.K) * C.codeAtomLength D.root
  have vacuumScaleLive := mul_ne_zero ((map_ne_zero embed).mpr s.ne_zero) (C.atomChartLength_live D.root)
  have scaling : C.unnormalizedPhysicalAtomChart M.representative D.root = C.codeAtomLength D.root • J :=
    Matrix.mul_smul _ _ _
  have full : G.table.map embed = vacuumScale • (J * V * Sᴴ) := by
    ext y z
    have col : (J * V) y () = J y D.root := by
      change (J *ᵥ (Pi.single D.root 1 : Atom → ℂ)) y = J y D.root
      rw [Matrix.mulVec_single_one]
      rfl
    rw [Matrix.map_apply, read, scaling, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_unique, col]
    rw [show Sᴴ () z = 1 from star_one ℂ, mul_one]
    simp only [smul_eq_mul, vacuumScale, mul_assoc]
  let g : Placement R .empty (.tensor .site .site) := ⟨.empty,bankCut side,G⟩
  have morphism := placedRead_of_charts R embed g S J V vacuumScale vacuumScaleLive full
  have unitRead : S.submatrix ((MarkedOwnerCut.empty).numbering Colour) id =
      (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    exact (Matrix.one_apply_eq ()).symm
  change MixedMatrixCategory.read (normalized R embed g vacuumScale) =
    J.submatrix ((bankCut side).numbering Colour) id * V *
      (S.submatrix (MarkedOwnerCut.empty.numbering Colour) id)ᴴ at morphism
  rw [unitRead] at morphism
  let U := Chart.unit (R := R) (embed := embed)
  exact ⟨Chart.place g vacuumScale, U.read_place T g vacuumScale V morphism⟩

end NativeBankShoreData
end SymPlGH.TwoSorted
