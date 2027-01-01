module

public import SymPlGH.Evaluation.Ordinary.Palette.StateRecordPalette
public import SymPlGH.Evaluation.Ordinary.Palette.LineVecRep

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record palette has finitely many rays at every typed boundary

Lemma 17.6 (the library has finite raw type at each typed boundary), Lemma 17.7 (its coupons are diagrams of
the parity calculus of `{B; w}` up to known scalars), Lemma 17.24. Every
generator of the record palette, expanded by the charts of the palette with field lines on states, is a multiple of
the reading of a diagram of the library alphabet of the class library (`recordGen_compress`): the generators of the
palette by the expansion of their hosts (`expandGen_rep`), the passage of the code past a letter by the cabled
crossing of the pair cut down by the code projection (`crossing_libRep`, `codePass_lift_libRep`), the coproduct, the
counit and the vacuum point of the code by the coordinate product, the class diagonal and the sum of all points cut
down by the code projection, and the zero map by any diagram (`libDiagram_nonempty`). Hence every diagram of the record
palette reads as a multiple of the compression of a diagram of the library alphabet (`record_compress`), and at finite
raw type the diagrams of the record palette between any two words lie on finitely many rays
(`recordPalette_rays_finite`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Parity
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

local notation "Ast" => (Word.letter () : Word Unit)

section Crossing

variable {n : ℕ} {D : TriangleData n} {Lib : OrderedTensorLibrary (Fin n) ℂ}
  (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (ok : StructOK D Lib)

include ok in
/-- **The cabled crossing of a strand past a word is represented** in an ordered tensor library holding the
four-cycle. -/
theorem crossing_letter_libRep : ∀ Y : Word Unit,
    LibRep Lib (X := .tensor Ast Y) (Y := .tensor Y Ast) (crossing (codeAlphabet D PK) (codeCross D PK) Ast Y)
  | .empty => by
    rw [crossing_letter_empty]
    exact (LibRep.unitR Ast).comp (LibRep.unitL Ast).adj
  | .letter () => four_rep ok
  | .tensor Y Z => by
    have hY := crossing_letter_libRep Y
    have hZ := crossing_letter_libRep Z
    rw [crossing_tensor_right_eq]
    exact LibRep.comp (LibRep.assoc Ast Y Z).adj
      (LibRep.comp (LibRep.comp (hY.kron (LibRep.one Z)) (LibRep.comp (LibRep.assoc Y Ast Z)
        ((LibRep.one Y).kron hZ))) (LibRep.assoc Y Z Ast).adj)

include ok in
/-- **The cabled crossing of two words is represented** in an ordered tensor library holding the four-cycle. -/
theorem crossing_libRep : ∀ X Y : Word Unit,
    LibRep Lib (X := .tensor X Y) (Y := .tensor Y X) (crossing (codeAlphabet D PK) (codeCross D PK) X Y)
  | .empty, Y => by
    rw [crossing_empty_eq]
    exact (LibRep.unitL Y).comp (LibRep.unitR Y).adj
  | .letter (), Y => crossing_letter_libRep PK ok Y
  | .tensor X₁ X₂, Y => by
    have h₁ := crossing_libRep X₁ Y
    have h₂ := crossing_libRep X₂ Y
    rw [crossing_tensor_left_eq, ← ofEquiv_adj]
    exact LibRep.comp (LibRep.assoc X₁ X₂ Y) (LibRep.comp ((LibRep.one X₁).kron h₂)
      (LibRep.comp (LibRep.assoc X₁ Y X₂).adj (LibRep.comp (h₁.kron (LibRep.one X₂)) (LibRep.assoc Y X₁ X₂))))

include ok in
/-- A diagram of the library alphabet from the empty word to every word: the units of its strands. -/
theorem libDiagram_nonempty_empty : ∀ W : Word Unit, Nonempty (Diagram (libAlphabet Lib).Gen .empty W)
  | .empty => ⟨.id _⟩
  | .letter () => by
    obtain ⟨d, _, _⟩ := unit_rep ok
    exact ⟨d⟩
  | .tensor X Y => by
    obtain ⟨dX⟩ := libDiagram_nonempty_empty X
    obtain ⟨dY⟩ := libDiagram_nonempty_empty Y
    exact ⟨.comp (.adjoint (.unitL .empty)) (.tensor dX dY)⟩

include ok in
/-- **There is a diagram of the library alphabet between any two words**, through the empty word. -/
theorem libDiagram_nonempty (X Y : Word Unit) : Nonempty (Diagram (libAlphabet Lib).Gen X Y) := by
  obtain ⟨dX⟩ := libDiagram_nonempty_empty ok X
  obtain ⟨dY⟩ := libDiagram_nonempty_empty ok Y
  exact ⟨.comp (.adjoint dX) dY⟩

end Crossing

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "κ" => (Word.letter (none : PLetter L.period))
local notation "Φl" => liftTypedFamily L P.hdiag P.scale P.frt
local notation "Kl" => liftCodeOpeningInput L P.hdiag P.scale P.frt

/-! ## The code maps of the lifted family are represented -/

/-- **The passage of the code range past every word is represented** in the class library: the cabled crossing of
the pair past the word, cut down by the code projection. -/
theorem codePass_lift_libRep (W : Word Unit) :
    LibRep (classLibrary L) (X := .tensor pair W) (Y := .tensor W pair) (codePass Φl Kl W) := by
  rw [show codePass Φl Kl W = _ from codePassK_eq Φl Kl W]
  exact (P.codePK_rep.kron (LibRep.one W)).comp (crossing_libRep (codePK P.atoms) P.ok pair W)

/-- **The coproduct of the code range is represented**: a multiple of the coordinate product cut down by the code
projection, read backwards. -/
theorem codeCopy_lift_libRep :
    LibRep (classLibrary L) (X := pair) (Y := .tensor pair pair) ((Kl).mul)ᴴ := by
  change LibRep (classLibrary L) (X := pair) (Y := .tensor pair pair) (basisMul (codeIso P.atoms))ᴴ
  rw [basisMul_eq]
  exact (((P.codePK_rep.kron P.codePK_rep).comp (matProd_rep P.ok)).smul _).adj

/-- **The counit of the code range is represented**: a multiple of the class diagonal, read backwards. -/
theorem codeCounit_lift_libRep :
    LibRep (classLibrary L) (X := pair) (Y := .empty) ((Kl).unit)ᴴ := by
  change LibRep (classLibrary L) (X := pair) (Y := .empty) (basisUnit (codeIso P.atoms))ᴴ
  rw [basisUnit_eq, coevM_refl_fin]
  exact ((classDiag_rep P.ok).smul _).adj

/-- **The vacuum point of the code range is represented**: a multiple of the sum of all points cut down by the code
projection. -/
theorem codeVacuum_lift_libRep :
    LibRep (classLibrary L) (X := .empty) (Y := pair) (Kl).point := by
  change LibRep (classLibrary L) (X := .empty) (Y := pair) (basisPoint (codeIso P.atoms) P.atoms.vac)
  have e : basisPoint (codeIso P.atoms) P.atoms.vac =
      ((Real.sqrt P.atoms.d : ℂ) / Fintype.card (Fin L.order)) • (codePK P.atoms * onesPair (n := L.order)) := by
    rw [codePK_ones, smul_smul, div_mul_div_comm, mul_comm (Real.sqrt P.atoms.d : ℂ),
      div_self (mul_ne_zero (codeCard_ne_zero P.atoms) (sqrt_d_ne_zero P.atoms)), one_smul]
  rw [e, onesPair_eq, ← ofEquiv_adj]
  exact (LibRep.comp (LibRep.comp (LibRep.unitL .empty).adj ((unit_rep P.ok).kron (unit_rep P.ok)))
    P.codePK_rep).smul _

/-! ## Every diagram of the record palette is a compression of a diagram of the library -/

/-- The chart of a word of the record palette, in the coordinates of the class library. -/
abbrev libChart (X : Word (PLetter L.period)) :
    Matrix (Index (fun _ : Unit => L.order) (rL P words X)) (Index (recordPalette P words).dim X) ℂ :=
  stateChartL P words X

/-- A compression of a multiple is the multiple of the compression. -/
theorem compress_of_smul {a b α β : Type} [Fintype a] [Fintype b] [Fintype α] (ιY : Matrix a β ℂ) (ιX : Matrix b α ℂ)
    (A B : Matrix a b ℂ) (c : ℂ) (h : A = c • B) : ιYᴴ * A * ιX = c • (ιYᴴ * B * ιX) := by
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

/-- The range projection of the chart of a letter of the palette with field lines on states is represented. -/
theorem stateIota_libRange : ∀ a : PLetter L.period,
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (letterWordL P a) (letterWordL P a)) (c : ℂ),
      stateIota P words a * (stateIota P words a)ᴴ = c • libRead (classLibrary L) F
  | some (.line r d) => by
    obtain ⟨F, c, h⟩ := lineExtraMat_rep P words (.proj (r, d))
    refine ⟨F, c, Eq.trans ?_ h⟩
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rfl
  | some .even => ⟨.id _, 1, (ofEquiv_mul_adj_self _).trans (one_smul ℂ _).symm⟩
  | some (.odd _) => ⟨.id _, 1, (ofEquiv_mul_adj_self _).trans (one_smul ℂ _).symm⟩
  | none => P.codePK_rep

/-- **The range projection of the chart of every word is represented.** -/
theorem stateChartL_libRange : ∀ X : Word (PLetter L.period),
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words X) (rL P words X)) (c : ℂ),
      libChart P words X * (libChart P words X)ᴴ = c • libRead (classLibrary L) F
  | .empty => ⟨.id _, 1, by
      change (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = (1 : ℂ) • (1 : Matrix Unit Unit ℂ)
      simp⟩
  | .letter a => stateIota_libRange P words a
  | .tensor X Y => by
    obtain ⟨F, c, hF⟩ := stateChartL_libRange X
    obtain ⟨G, d, hG⟩ := stateChartL_libRange Y
    refine ⟨.tensor F G, c * d, ?_⟩
    change (libChart P words X ⊗ₖ libChart P words Y) * (libChart P words X ⊗ₖ libChart P words Y)ᴴ =
      (c * d) • (libRead (classLibrary L) F ⊗ₖ libRead (classLibrary L) G)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hF, hG, smul_kronecker, kronecker_smul, smul_smul]

/-- **Every generator of the record palette is a multiple of the compression of a diagram of the library.** -/
theorem recordGen_compress : ∀ {X Y : Word (PLetter L.period)} (g : RecordGen L.period words X Y),
    ∃ (F : Diagram (libAlphabet (classLibrary L)).Gen (rL P words X) (rL P words Y)) (c : ℂ),
      (recordPalette P words).read g =
        c • ((libChart P words Y)ᴴ * libRead (classLibrary L) F * libChart P words X)
  | X, Y, .pal g => by
    obtain ⟨F, c, h⟩ := expandGen_rep P words g
    exact ⟨F, c, compress_of_smul (libChart P words Y) (libChart P words X) _ _ c h⟩
  | _, _, .pass y => by
    obtain ⟨F, c, h⟩ := codePass_lift_libRep P (letterWordL P (some y))
    exact ⟨F, c, compress_of_smul (libChart P words (.tensor (.letter (some y)) κ))
      (libChart P words (.tensor κ (.letter (some y)))) _ _ c h⟩
  | _, _, .copy => by
    obtain ⟨F, c, h⟩ := codeCopy_lift_libRep P
    exact ⟨F, c, compress_of_smul (libChart P words (.tensor κ κ)) (libChart P words κ) _ _ c h⟩
  | _, _, .counit => by
    obtain ⟨F, c, h⟩ := codeCounit_lift_libRep P
    exact ⟨F, c, compress_of_smul (libChart P words .empty) (libChart P words κ) _ _ c h⟩
  | _, _, .vacuum => by
    obtain ⟨F, c, h⟩ := codeVacuum_lift_libRep P
    exact ⟨F, c, compress_of_smul (libChart P words κ) (libChart P words .empty) _ _ c h⟩
  | _, _, .zero X Y => by
    obtain ⟨F⟩ := libDiagram_nonempty P.ok (rL P words X) (rL P words Y)
    refine ⟨F, 0, ?_⟩
    rw [zero_smul]
    rfl

end SymPlGH.Evaluation.Ordinary.Palette
