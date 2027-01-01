module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXRoute
public import SymPlGH.Evaluation.Ordinary.Palette.StateCutTags
public import SymPlGH.Evaluation.Ordinary.Palette.StatePlainPalette

/-!
# The total grade reader of an odd strand at a reading, pinned at the opened points

See Section 43. At every reading of the palette with field lines on states the total grade reader of
an odd strand is routed through its pair (`stateReadX_G_routed`, from `stateReadX_route` and `diag_routeDiag`): into
the pair (`pairOpenR`), the grade readers of both strands, the passage back (`passBackR`), the group law (`addR`), back
from the pair (`pairCloseR`, the adjoint of `pairOpenR`). When the opened points pass the code passage past the strand
literally, the passage back is the identity at every opened point (`passBackR_pt`); when the group law sends `p_g ⊗ p_h`
to a multiple of `p_(g+h)` (`AddPassLiteral`), the reader pinned at a tag is that multiple of the compression of the
tensor products of the pinned grade readers (`stateReadX_pinned_routed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "κ" => (Word.letter (none : PLetter L.period))

/-- A generator of the palette as a generated map. -/
def stateGenH {X Y : Word (PLetter L.period)} (g : (statePalette P words).Gen X Y) :
    (statePalette P words).homSpan X Y :=
  ⟨(statePalette P words).read g, (statePalette P words).gen_mem g⟩

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The read projection of an odd strand into its pair**, at a reading. -/
def pairOpenR (o : Bool) : R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w αA ⊗ R.w αA :=
  R.G (stateGenH P words (pairOpenG P words o)) ≫ (R.e αA αA).hom

/-- **The read projection of an odd strand back from its pair**, at a reading. -/
def pairCloseR (o : Bool) : R.w αA ⊗ R.w αA ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  (R.e αA αA).inv ≫ R.G (stateGenH P words (pairCloseG P words o))

/-- **The passage back of the code across the strand**: the adjoint of the passage of the code past the strand. -/
def passBackR : R.w αA ⊗ R.w κ ⟶ R.w κ ⊗ R.w αA :=
  (R.e αA κ).inv ≫ d.adjoint (R.G (stateCodePassage P words αA)) ≫ (R.e κ αA).hom

/-- **The group law of the code**, at a reading. -/
def addR : R.w κ ⊗ R.w κ ⟶ R.w κ :=
  (R.e κ κ).inv ≫ R.G (stateGenH P words (statePaletteGen P words .kAdd))

/-- **The total grade reader of an odd strand is routed through its pair** at every reading: into the pair, the grade
readers of both strands, the second code leg passed back across the first strand, the group law, back from the
pair. -/
theorem stateReadX_G_routed (o : Bool) :
    R.G (stateReadX P words o) ≫ (R.e κ (.letter (some (CompiledLetter.odd o)))).hom =
      pairOpenR P words R o ≫
        ((R.G (stateReadA P words) ≫ (R.e κ αA).hom) ⊗ₘ (R.G (stateReadA P words) ≫ (R.e κ αA).hom)) ≫
          routeCode (passBackR P words R) ≫ (addR P words R ▷ (R.w αA ⊗ R.w αA)) ≫
            (R.w κ ◁ pairCloseR P words R o) := by
  have h1 : R.G (stateReadX P words o) =
      R.diag (fun g => stateGenH P words g) (routedReadXDiag P words o) :=
    (R.G_congr (stateReadX_route P words o)).trans (R.G_read' _ _)
  rw [h1]
  simp only [routedReadXDiag, GeneratedReading.diag_comp, GeneratedReading.diag_routeDiag]
  simp only [GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [pairOpenR, pairCloseR, passBackR, addR, Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [MonoidalCategory.tensorHom_def ((R.e κ κ).inv ≫ R.G (stateGenH P words (statePaletteGen P words .kAdd)))]
  rfl

/-- A generator whose matrix is the adjoint of the matrix of another reads as the adjoint of its reading. -/
theorem statePalette_read_adjoint {X Y : Word (PLetter L.period)} (g : (statePalette P words).Gen X Y)
    (g' : (statePalette P words).Gen Y X) (h : g'.1 = g.1ᴴ) :
    (statePalette P words).read g' = ((statePalette P words).read g)ᴴ := by
  change (stateChartL P words X)ᴴ * g'.1 * stateChartL P words Y =
    ((stateChartL P words Y)ᴴ * g.1 * stateChartL P words X)ᴴ
  rw [h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The pair closing generator is the adjoint of the pair opening generator. -/
theorem pairCloseG_val_adjoint (o : Bool) : (pairCloseG P words o).1 = (pairOpenG P words o).1ᴴ := by
  change hostProjX P o = (hostProjX P o)ᴴ
  rw [hostProjX, conjTranspose_mul, conjTranspose_conjTranspose]

/-- The read projection back from the pair is the adjoint of the read projection into the pair. -/
theorem pairCloseR_eq_adjoint (o : Bool) : pairCloseR P words R o = d.adjoint (pairOpenR P words R o) := by
  have hm : (stateGenH P words (pairCloseG P words o)).1 = (stateGenH P words (pairOpenG P words o)).1ᴴ :=
    statePalette_read_adjoint P words _ _ (pairCloseG_val_adjoint P words o)
  rw [pairOpenR, pairCloseR, d.adjoint_comp, R.e_unitary, ← R.G_adjoint]
  exact congrArg _ (R.G_congr hm)

/-- **The passage back is the identity at every opened point** that passes the code passage past the strand
literally: it is the adjoint of the half-braiding of the sum of units. -/
theorem passBackR_pt [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D : ℕ} (O : OpenedPoints d (R.w κ) D)
    (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) (h : Fin D) :
    passBackR P words R ≫ (d.adjoint (O.pt h) ▷ R.w αA) =
      (R.w αA ◁ d.adjoint (O.pt h)) ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
  have hb : passBackR P words R = d.adjoint (O.sumCentral.half (R.w αA)).hom := by
    rw [passBackR, statePassage_central P words R O hpass, d.adjoint_comp, d.adjoint_comp, R.e_unitary,
      GeneratedReading.adjoint_e_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hb]
  exact O.sumCentral.adjoint_half_pt (R.w αA) h

/-- **The group law of the code at the opened points**: the group law sends `p_g ⊗ p_h` to `c p_(g+h)`. -/
def AddPassLiteral {D : ℕ} (O : OpenedPoints d (R.w κ) D) (c : ℂ) (add : Fin D → Fin D → Fin D) : Prop :=
  ∀ g h, (λ_ (𝟙_ Q)).inv ≫ (O.pt g ⊗ₘ O.pt h) ≫ addR P words R = c • O.pt (add g h)

/-- **The total grade reader of an odd strand pinned at a tag** (Theorem 17.23, `E_k = j* Π_k j`): when the
opened points pass the code passage past the strand literally and the group law sends `p_g ⊗ p_h` to `c p_(g+h)`, the
reader pinned at `k` is `c` times the compression through the pair of the sum over `g + h = k` of the tensor
products of
the pinned grade readers. -/
theorem stateReadX_pinned_routed [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {D : ℕ} (O : OpenedPoints d (R.w κ) D)
    (o : Bool) (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ} (hc : c ≠ 0)
    {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) (k : Fin D) :
    R.pinned O (stateReadX P words o) k =
      c • (pairOpenR P words R o ≫
        (∑ gh ∈ Finset.univ.filter (fun gh : Fin D × Fin D => add gh.1 gh.2 = k),
          R.pinned O (stateReadA P words) gh.1 ⊗ₘ R.pinned O (stateReadA P words) gh.2) ≫
        pairCloseR P words R o) := by
  have hfun : R.G (c⁻¹ • stateReadX P words o) ≫ (R.e κ (.letter (some (CompiledLetter.odd o)))).hom =
      pairOpenR P words R o ≫
        ((R.G (stateReadA P words) ≫ (R.e κ αA).hom) ⊗ₘ (R.G (stateReadA P words) ≫ (R.e κ αA).hom)) ≫
          routeCode (passBackR P words R) ≫ ((c⁻¹ • addR P words R) ▷ (R.w αA ⊗ R.w αA)) ≫
            (R.w κ ◁ pairCloseR P words R o) := by
    rw [R.G_smul, Linear.smul_comp, stateReadX_G_routed]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  have hadd' : ∀ g h, (λ_ (𝟙_ Q)).inv ≫ (O.pt g ⊗ₘ O.pt h) ≫ (c⁻¹ • addR P words R) = O.pt (add g h) := by
    intro g h
    rw [Linear.comp_smul, Linear.comp_smul, hadd g h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hroute := R.pinned_routed O (c⁻¹ • stateReadX P words o) (stateReadA P words) (pairOpenR P words R o)
    (pairCloseR P words R o) (passBackR P words R) (c⁻¹ • addR P words R) add hfun
    (passBackR_pt P words R O hpass) hadd' k
  have hlin : R.pinned O (c⁻¹ • stateReadX P words o) k = c⁻¹ • R.pinned O (stateReadX P words o) k := by
    unfold GeneratedReading.pinned
    rw [R.G_smul, Linear.smul_comp]
  rw [hlin] at hroute
  calc R.pinned O (stateReadX P words o) k = c • (c⁻¹ • R.pinned O (stateReadX P words o) k) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    _ = _ := by rw [hroute]

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
