module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordZ
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCode
public import SymPlGH.Evaluation.Ordinary.Palette.StateChartAlgebraic
public import SymPlGH.Even.Direct.LetterCoordinates

/-!
# Algebraic charts of the record code letter

Lemma 17.29 (the record field contains the entries of the tables; a range with algebraic projection has algebraic
orthonormal coordinates). When the projection
`Π` of the strand is algebraic, so is the range projection `1 ⊗ Π ⊗ Π` of a chart of the record code letter, and its
range has an isometry with algebraic entries; so every algebraic self-adjoint idempotent of the strand has a chart with
algebraic entries (`exists_zChart_algebraic`). Then the chart of every word of the record is algebraic
(`zChartL_algebraic`), and so is the chart of every word of the enlarged record palette (`libChartX_algebraic`). The
centre projection of the strand, once idempotent, is algebraic (`statePZ_algebraic`): it is one diagram of the class
library up to a scalar, compressed by the algebraic chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The centre projection of the strand is algebraic** once it is idempotent: it is one diagram of the library
alphabet of the class library, algebraic up to one nonzero scalar, compressed by the algebraic chart of the strand. -/
theorem statePZ_algebraic (hidem : (statePZ P words).1 * (statePZ P words).1 = (statePZ P words).1)
    (i j : Index (statePalette P words).dim αA) : IsAlgebraic ℚ ((statePZ P words).1 i j) := by
  obtain ⟨F, c, hF⟩ := statePZ_rep (P := P) (words := words) 0
  by_cases hc : c = 0
  · rw [hF, hc, zero_smul]
    exact isAlgebraic_zero
  obtain ⟨κ, hκ, hκalg⟩ := libRead_scaled_mem_algNum L P.scale F
  have hscaled : ∀ i j, κ * c⁻¹ * (statePZ P words).1 i j ∈ algNum := by
    intro i j
    have key := compress_mem_algNum_of_scaled (libChartX P words 0 αA) (libRead (classLibrary L) F)
      (fun i j => stateChartL_mem_algNum P words αA i j) κ hκalg i j
    have e : κ * c⁻¹ * (statePZ P words).1 i j =
        κ * ((libChartX P words 0 αA)ᴴ * libRead (classLibrary L) F * libChartX P words 0 αA) i j := by
      rw [hF]
      change κ * c⁻¹ * (c * ((libChartX P words 0 αA)ᴴ * libRead (classLibrary L) F * libChartX P words 0 αA) i j) = _
      rw [mul_assoc κ, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc, one_mul]
    rw [e]
    exact key
  exact mem_algNum.mp (idempotent_mem_algNum_of_scaled _ hidem (κ * c⁻¹) (mul_ne_zero hκ (inv_ne_zero hc))
    hscaled i j)

/-- **Every algebraic self-adjoint idempotent of the strand has a chart of the record code letter with algebraic
entries.** -/
theorem exists_zChart_algebraic (Pz : (statePalette P words).homSpan αA αA) (hidem : Pz.1 * Pz.1 = Pz.1)
    (hadj : Pz.1ᴴ = Pz.1) (halg : ∀ i j, IsAlgebraic ℚ (Pz.1 i j)) :
    ∃ Z : ZChart P words, Z.proj = Pz ∧ ∀ r a, IsAlgebraic ℚ (Z.iso r a) := by
  classical
  obtain ⟨Z, rfl⟩ := exists_zChart P words Pz hidem hadj
  obtain ⟨S, _, _, J, hJ, hJr, hJalg⟩ := SymPlGH.Record.Direct.exists_algebraicRangeChart Z.iso Z.iso_iso (by
    rw [Z.iso_range]
    intro r s
    rw [← mem_algNum]
    exact mul_mem (one_apply_mem_algNum _ _) (mul_mem (mem_algNum.mpr (halg _ _)) (mem_algNum.mpr (halg _ _))))
  let e := Fintype.equivFin S
  refine ⟨⟨Z.proj, Fintype.card S, J.submatrix id e.symm, ?_, ?_⟩, rfl, fun r a => hJalg r (e.symm a)⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hJ, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ e.symm.bijective, submatrix_id_id, hJr, Z.iso_range]

variable {P words}

/-- With algebraic refinement data, the refined letter charts have algebraic entries. -/
theorem zIota_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) :
    ∀ (a : PLetter L.period) (x : Index (statePalette P words).dim (zWord a)) (k : Fin (zDim Z a)),
      zIota Z a x k ∈ algNum
  | none, x, k => mem_algNum.mpr (hZ x k)
  | some c, x, k => one_apply_mem_algNum (X := Fin (stateDim P (some c))) x k

/-- With algebraic refinement data, the refined word charts have algebraic entries. -/
theorem zChartL_mem_algNum (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) :
    ∀ (X : Word (PLetter L.period)) (i : Index (statePalette P words).dim (zRealize X)) (j : Index (zDim Z) X),
      zChartL Z X i j ∈ algNum
  | .empty, i, j => one_apply_mem_algNum (X := Unit) i j
  | .letter a, i, j => zIota_mem_algNum Z hZ a i j
  | .tensor X Y, i, j => mul_mem (zChartL_mem_algNum Z hZ X i.1 j.1) (zChartL_mem_algNum Z hZ Y i.2 j.2)

/-- **The chart of every word of the record is algebraic** when the chart of the record code letter is. -/
theorem zChartL_algebraic (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) (X : Word (PLetter L.period))
    (i : Index (statePalette P words).dim (zRealize X)) (j : Index (zDim Z) X) :
    IsAlgebraic ℚ (zChartL Z X i j) :=
  mem_algNum.mp (zChartL_mem_algNum Z hZ X i j)

/-- The chart of every word of the record, typed with the dimensions of the record palettes, is algebraic. -/
theorem zChartX_algebraic (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a)) (X : Word (PLetter L.period))
    (i : Index (recordPaletteX P words Z.proj).dim (zRealize X)) (j : Index (recordZPalette P words Z).dim X) :
    IsAlgebraic ℚ (zChartX Z X i j) :=
  zChartL_algebraic Z hZ X i j

variable (P words) in
/-- **The chart of every word of the enlarged record palette is algebraic.** -/
theorem libChartX_algebraic (Pz : (statePalette P words).homSpan αA αA) (X : Word (PLetter L.period))
    (i : Index (fun _ : Unit => L.order) (rL P words X)) (j : Index (recordPaletteX P words Pz).dim X) :
    IsAlgebraic ℚ (libChartX P words Pz X i j) :=
  stateChartL_algebraic P words X i j

end SymPlGH.Evaluation.Ordinary.Palette
