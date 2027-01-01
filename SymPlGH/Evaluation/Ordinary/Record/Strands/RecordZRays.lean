module

public import SymPlGH.Evaluation.Ordinary.Palette.StateZAlgebraic
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableFibreAlg
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreWords

/-!
# The diagrams of the record palette at refined tags are algebraic up to a scalar

See Section 17. A diagram of
the record palette at refined tags reads as a multiple of the compression of a diagram of the enlarged record palette
(`recordZ_compress`), and that diagram as a multiple of the compression of a diagram of the library alphabet of the
class library (`recordX_compress`), which is algebraic up to one nonzero scalar (`libRead_scaled_mem_algNum`). The
charts are algebraic when the chart of the record code letter is (`zChartX_algebraic`, `libChartX_algebraic`). So every
diagram is a nonzero multiple of an algebraic matrix (`recordZ_read'_scaled`), and so is every ray-realized map
(`recordZ_rReal_scaled`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (mem_algNum)
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs (RReal)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **A compression of a matrix algebraic up to a scalar by algebraic matrices is algebraic up to the same scalar.** -/
theorem scaled_compress_algebraic {m n m' n' : Type} [Fintype m] [Fintype m'] (A : Matrix m n ℂ)
    (B : Matrix m m' ℂ) (C : Matrix m' n' ℂ) (hA : ∀ i j, IsAlgebraic ℚ (A i j)) (κ : ℂ)
    (hB : ∀ i j, IsAlgebraic ℚ (κ * B i j)) (hC : ∀ i j, IsAlgebraic ℚ (C i j)) (i : n) (j : n') :
    IsAlgebraic ℚ (κ * (Aᴴ * B * C) i j) := by
  have hB' : ∀ i j, IsAlgebraic ℚ ((κ • B) i j) := fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact hB i j
  have h := isAlgebraic_of_algPolyMat (((algPolyMat_const A hA).conjTranspose.mul (algPolyMat_const _ hB')).mul
    (algPolyMat_const C hC)) i j
  rwa [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at h

/-- **Every diagram of the record palette at refined tags is a nonzero multiple of an algebraic matrix**, when the
chart of the record code letter is algebraic and the expansion of the projection of the strand is represented. -/
theorem recordZ_read'_scaled (scale : L.scale = 1) (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hPz : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Z.proj.1 = c • ((libChartX P words Z.proj αA)ᴴ * libRead (classLibrary L) F * libChartX P words Z.proj αA))
    {X Y : Word (PLetter L.period)} (D : Diagram (recordZPalette P words Z).Gen X Y) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * (recordZPalette P words Z).read' D i j) := by
  obtain ⟨F₁, c₁, h₁⟩ := recordZ_compress Z D
  obtain ⟨F₂, c₂, h₂⟩ := recordX_compress P words Z.proj hPz F₁
  obtain ⟨κ, hκ, hκalg⟩ := libRead_scaled_mem_algNum L scale F₂
  have hin := scaled_compress_algebraic (libChartX P words Z.proj (zRealize Y)) (libRead (classLibrary L) F₂)
    (libChartX P words Z.proj (zRealize X)) (libChartX_algebraic P words Z.proj (zRealize Y)) κ
    (fun i j => mem_algNum.mp (hκalg i j)) (libChartX_algebraic P words Z.proj (zRealize X))
  have hout := scaled_compress_algebraic (zChartX Z Y) _ (zChartX Z X) (zChartX_algebraic Z hZ Y) κ hin
    (zChartX_algebraic Z hZ X)
  have hD : (recordZPalette P words Z).read' D = (c₁ * c₂) • ((zChartX Z Y)ᴴ *
      ((libChartX P words Z.proj (zRealize Y))ᴴ * libRead (classLibrary L) F₂ * libChartX P words Z.proj (zRealize X)) *
      zChartX Z X) := by
    rw [h₁, h₂, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  by_cases hc : c₁ * c₂ = 0
  · refine ⟨1, one_ne_zero, fun i j => ?_⟩
    rw [hD, hc, zero_smul, Matrix.zero_apply, mul_zero]
    exact isAlgebraic_zero
  · refine ⟨κ / (c₁ * c₂), div_ne_zero hκ hc, fun i j => ?_⟩
    rw [hD, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ κ hc]
    exact hout i j

/-- **Every ray-realized map of the record palette at refined tags is a nonzero multiple of an algebraic matrix.** -/
theorem recordZ_rReal_scaled (scale : L.scale = 1) (Z : ZChart P words) (hZ : ∀ r a, IsAlgebraic ℚ (Z.iso r a))
    (hPz : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Z.proj.1 = c • ((libChartX P words Z.proj αA)ᴴ * libRead (classLibrary L) F * libChartX P words Z.proj αA))
    {X Y : Word (PLetter L.period)} {Mx : Mat (recordZPalette P words Z).dim X Y}
    (h : RReal (F := recordZPalette P words Z) Mx) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (κ * Mx i j) := by
  obtain ⟨c, D, rfl⟩ := h
  obtain ⟨κ, hκ, hD⟩ := recordZ_read'_scaled scale Z hZ hPz D
  by_cases hc : c = 0
  · refine ⟨1, one_ne_zero, fun i j => ?_⟩
    rw [hc, zero_smul, Matrix.zero_apply, mul_zero]
    exact isAlgebraic_zero
  · refine ⟨κ / c, div_ne_zero hκ hc, fun i j => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ κ hc]
    exact hD i j

end SymPlGH.Evaluation.Ordinary.Palette
