module

public import SymPlGH.Problem.Native.NativeLeftSquareChart
public import SymPlGH.Problem.Cyclic.CyclicUnitaryNormalization

/-!
# Exact square charts for the checkerboard source

Representatives of the two physical square classes determine a
common kernel in the exact source field. Its square gauge is
preserved under coefficient extension and uniform edge scaling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Classical

variable {C I K : Type} [Fintype C] [Fintype I] [Field K]
    {conj : K →+* K} {V : C → I → K} {mass : ℕ}
    (chart : FieldReaderClassChart conj V mass)

/-- A numbering of the represented classes preserves their
original colour fibres, including their exact common size. -/
theorem FieldReaderClassChart.numberedFibre_card {n : ℕ}
    (number : FieldReaderClass V ≃ Fin n) (i : Fin n) :
    (Finset.univ.filter fun x => number (fieldReaderClass V x) = i).card = chart.width := by
  let rep := fieldReaderRepresentative V (number.symm i)
  have atIndex : number (fieldReaderClass V rep) = i :=
    (congrArg number (fieldReaderClass_representative V (number.symm i))).trans (number.apply_symm_apply i)
  refine (congrArg Finset.card ?_).trans (chart.size rep)
  change Finset.univ.filter (fun x => number (fieldReaderClass V x) = i) =
    Finset.univ.filter (fun x => fieldReaderClass V x = fieldReaderClass V rep)
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,← atIndex,Equiv.apply_eq_iff_eq]

variable {E : Type} [Field E] (embed : K →+* E)

include chart in
/-- The mapped phase of a class chart is nonzero. -/
theorem FieldReaderClassChart.mappedPhase_ne_zero (x : C) :
    embed (fieldReaderPhase conj V mass x) ≠ 0 := by
  have unit := congrArg embed (chart.unit x)
  rw [map_mul,map_one] at unit
  intro zero
  rw [zero,zero_mul] at unit
  exact zero_ne_one unit

include chart in
/-- The embedded conjugate of a reader phase is the inverse of the embedded phase. -/
theorem FieldReaderClassChart.mappedConjugatePhase_eq_inv (x : C) :
    embed (conj (fieldReaderPhase conj V mass x)) = (embed (fieldReaderPhase conj V mass x))⁻¹ := by
  have unit := congrArg embed (chart.unit x)
  rw [map_mul,map_one] at unit
  exact eq_inv_of_mul_eq_one_right unit

end SymPlGH.Envelope

namespace SymPlGH.Record

open SymPlGH.Envelope SymPlGH.TwoSorted FieldReaderCycle
open scoped Classical

variable {q : ℕ} {P Q : Presentation q q} (conj : P.field.K →+* P.field.K)

/-- The two original representatives read the kernel before
any coefficient extension or uniform edge scaling. -/
def checkerboardSquareRepresentativeBlock (i : FieldReaderClass (leftSquareRows P))
    (j : FieldReaderClass (rightSquareRows P)) : P.field.K :=
  P.block (fieldReaderRepresentative (leftSquareRows P) i)
    (fieldReaderRepresentative (rightSquareRows P) j) ^ 2

variable (left : FieldReaderClassChart conj (leftSquareRows P) q)
    (right : FieldReaderClassChart conj (rightSquareRows P) q)

include left right in
/-- The square charts gauge the checkerboard source into its representative block up to the reader
    phases. -/
theorem checkerboardSquareGauge_of_charts (x y : Fin q) :
    fieldReaderPhase conj (leftSquareRows P) q x * fieldReaderPhase conj (rightSquareRows P) q y *
      checkerboardSquareRepresentativeBlock (fieldReaderClass (leftSquareRows P) x)
        (fieldReaderClass (rightSquareRows P) y) = P.block x y ^ 2 := by
  let rep := fieldReaderRepresentative (leftSquareRows P) (fieldReaderClass (leftSquareRows P) x)
  have row : P.block x y ^ 2 = fieldReaderPhase conj (leftSquareRows P) q x * P.block rep y ^ 2 :=
    left.row x y
  have col : P.block rep y ^ 2 = fieldReaderPhase conj (rightSquareRows P) q y *
      checkerboardSquareRepresentativeBlock (fieldReaderClass (leftSquareRows P) x)
        (fieldReaderClass (rightSquareRows P) y) := right.row y rep
  rw [row,col,mul_assoc]

variable (embed : P.field.K →+* Q.field.K) (edgeScale : Q.field.K)
    (edgeRead : ∀ x y, Q.block x y = edgeScale * embed (P.block x y))

include left right edgeRead in
/-- The physical target's double edge has precisely the same
class phases and the commonly rescaled representative table. -/
theorem checkerboardSquareGauge_of_scaled_charts (x y : Fin q) :
    embed (fieldReaderPhase conj (leftSquareRows P) q x) *
      embed (fieldReaderPhase conj (rightSquareRows P) q y) *
      (edgeScale^2 * embed (checkerboardSquareRepresentativeBlock (fieldReaderClass (leftSquareRows P) x)
        (fieldReaderClass (rightSquareRows P) y))) = Q.block x y ^ 2 := by
  let β := fieldReaderPhase conj (leftSquareRows P) q x
  let η := fieldReaderPhase conj (rightSquareRows P) q y
  let k := checkerboardSquareRepresentativeBlock (fieldReaderClass (leftSquareRows P) x)
    (fieldReaderClass (rightSquareRows P) y)
  calc
    _ = edgeScale^2 * embed (β * η * k) := by
      change embed β * embed η * (edgeScale^2 * embed k) = _
      rw [map_mul,map_mul]
      ac_rfl
    _ = _ := by rw [show β * η * k = P.block x y ^ 2 from checkerboardSquareGauge_of_charts conj left right x y,
      map_pow,edgeRead,mul_pow]

variable {R : ResiduePalette P}

/-- The class charts and their shared width come from the actual
two square returns in the source palette. -/
theorem exists_checkerboardSquareCharts_of_frt (M : MarkedMirrorPlacement R) (positive : 0 < q)
    (compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z))
    (edge : ∀ x y, P.block x y ^ (M.period-1) = conj (P.block x y))
    (leftMark : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
    (rightMark : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
    (unit : ∀ x y, ‖P.field.complexEmbedding (P.block x y)‖ = 1)
    (leftFinite : (ResidueBoundaryGadget.rays R (operatorContour (fun _ : Fin 1 => false)
      (fun _ : Fin 1 => false))).Finite)
    (rightFinite : (ResidueBoundaryGadget.rays R (operatorContour rightControl rightControl)).Finite) :
    ∃ (leftChart : FieldReaderClassChart conj (leftSquareRows P) q)
      (rightChart : FieldReaderClassChart conj (rightSquareRows P) q), leftChart.width = rightChart.width := by
  let read := P.field.complexEmbedding
  obtain ⟨leftChart⟩ := nonempty_leftSquareClassChart_of_frt read conj M positive
    compatible edge leftMark rightMark unit leftFinite
  obtain ⟨rightChart⟩ := nonempty_squareClassChart_of_frt M positive positive read conj
    compatible edge leftMark rightMark unit rightFinite
  let _ : Fintype (FieldReaderClass (leftSquareRows P)) := Fintype.ofFinite _
  let _ : Fintype (FieldReaderClass (rightSquareRows P)) := Fintype.ofFinite _
  have widths := (exists_nativeSquareSourceUnitary conj leftChart rightChart positive compatible M
    (fun x y => (congrArg read (edge x y)).trans (compatible _))
    (fun m x => (congrArg read (leftMark m x)).trans (compatible _))
    (fun m y => (congrArg read (rightMark m y)).trans (compatible _))).1
  exact ⟨leftChart,rightChart,widths⟩

open PlanarCounting.Statement (ExactFieldPresentation)

variable (R : ResiduePalette P) {L : ExactFieldPresentation}
    (embedding : P.field.K →ₐ[ℚ] L.K) (root : L.K)

end SymPlGH.Record
