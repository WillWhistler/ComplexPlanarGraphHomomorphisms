module

public import SymPlGH.Evaluation.Ordinary.Palette.StateProductCode

/-!
# The centre projection of the strand as one represented diagram

See Lemma 17.19. The vacuum pin `P_0 = √d ρ(e_0 ⊗ 1)`, `m_N`, its adjoint, the restricted crossing and the
standard `N` curl are each represented by a single diagram up to scalar on the corresponding words, and
`p = m_N c_{N,N} (θ_N ⊗ 1) m_N^*` uses only the structural strand passage, its restrictions, the vacuum reader and
the structural algebra.

On the palette with field lines on states the neutral part `N` of the strand is cut out by the vacuum pin
`ρ(e_0 ⊗ 1)`, the grade reader of the strand followed by the adjoint of the vacuum point of the code (`vacPinDiag`).
With `d` the rank and `r` the number of the atoms of the code, `P_0` is `d^(1/2)` times this pin, the product of `N` is
`m_N = √r P_0 μ (P_0 ⊗ P_0)` (`mulNDiag`), its unit `η / √r`, its cup `m_N^* η_N` (`cupNDiag`), its crossing the
structural crossing of the strand cut down by `P_0` on all four legs (`crossNDiag`) and its curl the curl of that
crossing with the cup (`curlNDiag`). The centre projection `statePZ` is `m_N c_{N,N} (θ_N ⊗ 1) m_N^*` (`pzDiag`): one
diagram of the enlarged record palette times the scalar `r d^10` collecting the normalizations. Its expansion is a
multiple of one diagram of the library alphabet of the class library (`statePZ_rep`), the representation hypothesis of
`recordZPalette_rays_finite` at a chart with projection `statePZ` (`statePZ_hPz`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-! ## The diagrams -/

/-- **The vacuum pin of the strand**: the grade reader followed by the adjoint of the vacuum point of the code. -/
def vacPinDiag : Diagram (RecordGenX L.period words) αA αA :=
  .comp (.gen (.old (.pal .readA))) (.comp (.tensor (.adjoint (.gen (.old .vacuum))) (.id αA)) (.unitL αA))

/-- **The product of the neutral part**: the product of the strand between vacuum pins. -/
def mulNDiag : Diagram (RecordGenX L.period words) (.tensor αA αA) αA :=
  .comp (.tensor vacPinDiag vacPinDiag) (.comp (.gen .mulA) vacPinDiag)

/-- **The crossing of the neutral part**: the structural crossing of the strand between vacuum pins. -/
def crossNDiag : Diagram (RecordGenX L.period words) (.tensor αA αA) (.tensor αA αA) :=
  .comp (.tensor vacPinDiag vacPinDiag)
    (.comp (.gen (.cross (some CompiledLetter.even) (some CompiledLetter.even))) (.tensor vacPinDiag vacPinDiag))

/-- **The cup of the neutral part**: the unit of the strand followed by the adjoint product of the neutral part. -/
def cupNDiag : Diagram (RecordGenX L.period words) .empty (.tensor αA αA) :=
  .comp (.gen .unitA) (.adjoint mulNDiag)

/-- **The curl of the neutral part**: the curl of its crossing with its cup. -/
def curlNDiag : Diagram (RecordGenX L.period words) αA αA :=
  .comp (.adjoint (.unitL αA))
    (.comp (.tensor cupNDiag (.id αA))
      (.comp (.assoc αA αA αA)
        (.comp (.tensor (.id αA) crossNDiag)
          (.comp (.adjoint (.assoc αA αA αA))
            (.comp (.tensor (.adjoint cupNDiag) (.id αA)) (.unitL αA))))))

/-- **The centre projection of the strand** as a diagram: `m_N c_{N,N} (θ_N ⊗ 1) m_N^*`. -/
def pzDiag : Diagram (RecordGenX L.period words) αA αA :=
  .comp (.adjoint mulNDiag) (.comp (.tensor curlNDiag (.id αA)) (.comp crossNDiag mulNDiag))

/-! ## The centre projection -/

variable (P words)

/-- The normalization `r d^10` of the centre projection: `d` the rank and `r` the number of the atoms of the code. -/
def pzScale : ℂ := (Fintype.card P.atoms.A : ℂ) * (P.atoms.d : ℂ) ^ 10

/-- **The centre projection of the strand** (Lemma 17.19): `m_N c_{N,N} (θ_N ⊗ 1) m_N^*` with the
normalization of `N`, read through the generators of the enlarged record palette (the projection generator does not
occur, so the reading does not depend on the projection of that palette). -/
def statePZ : (statePalette P words).homSpan αA αA :=
  pzScale P • ⟨(recordPaletteX P words 0).read' pzDiag,
    subPalette_homSpan_le _ _ _ _ _ ((recordPaletteX P words 0).read_mem pzDiag)⟩

variable {P words}

/-- The centre projection of the strand is a scaled reading of the record palette. -/
theorem statePZ_val :
    (statePZ P words).1 = pzScale P • (recordPaletteX P words 0).read' pzDiag :=
  rfl

/-- **The centre projection is represented**: its expansion by the chart of the strand is a multiple of one diagram of
the library alphabet of the class library. -/
theorem statePZ_rep (Pz : (statePalette P words).homSpan αA αA) :
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      (statePZ P words).1 =
        c • ((libChartX P words Pz αA)ᴴ * libRead (classLibrary L) F * libChartX P words Pz αA) := by
  have h0 : ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      ((0 : (statePalette P words).homSpan αA αA) : Mat (statePalette P words).dim αA αA) =
        c • ((libChartX P words 0 αA)ᴴ * libRead (classLibrary L) F * libChartX P words 0 αA) :=
    ⟨.id _, 0, by rw [zero_smul]; rfl⟩
  obtain ⟨F, c, h⟩ := recordX_compress P words 0 h0 (pzDiag (L := L) (words := words))
  refine ⟨F, pzScale P * c, ?_⟩
  rw [statePZ_val, h, smul_smul]
  rfl

/-- **The representation hypothesis at a chart with projection `statePZ`**, the input `hPz` of
`recordZPalette_rays_finite`. -/
theorem statePZ_hPz (Z : ZChart P words) (hZ : Z.proj = statePZ P words) :
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words αA) (rL P words αA)) (c : ℂ),
      Z.proj.1 = c • ((libChartX P words Z.proj αA)ᴴ * libRead (classLibrary L) F * libChartX P words Z.proj αA) := by
  rw [hZ]
  exact statePZ_rep (statePZ P words)

end SymPlGH.Evaluation.Ordinary.Palette
