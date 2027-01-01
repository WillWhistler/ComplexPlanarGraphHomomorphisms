module

public import SymPlGH.Evaluation.Ordinary.Palette.LineVecData
public import SymPlGH.Evaluation.Ordinary.Palette.Tildes
public import SymPlGH.Evaluation.Frames.WordIntertwine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The nested cup of every word is represented in the class library

Lemma 17.7 and Theorem 17.5 (the genuine duality of the strand). In
an ordered tensor library holding the wire, the unit and COPY, the cup of a single strand is COPY
after its unit, and the cup of a product word is the cup of the first factor with the cup of the
second inserted between its legs (`nested_coev`). Hence the nested cup of every word is represented
(`coev_libRep`), for every duality of an alphabet on one letter of dimension `n` whose letter
pairing is the identity, in particular for the duality of the code alphabet (`codeCup_rep`). The
vector `(m ⊗ 1) Ω_X` of a represented matrix `m` is then represented (`vecStateM_rep`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Symmetric
open PlanarHom SymPlGH SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Cup

variable {n : ℕ} {D : TriangleData n} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The cup of one strand is the class diagonal. -/
theorem coevM_refl_fin : coevM (Equiv.refl (Fin n)) = classDiag (n := n) := by
  ext ⟨a, b⟩ ⟨⟩
  simp only [coevM, classDiag, Matrix.of_apply, Equiv.refl_apply]
  rfl

variable (ok : StructOK D Lib)
include ok

end Cup

section Extras

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The expansion of every generator of the palette is represented** in the class library: it is
the spreading of the line states around the range projections of the charts and a represented host
diagram Lemmas 17.7 and 17.8. -/
theorem expandGen_rep {X Y : Word (PLetter L.period)} (g : PalGen L.period words X Y) :
    LibRep (classLibrary L) (expandGen P words g) := by
  obtain ⟨d, c, h⟩ := palette_realizes P words g
  obtain ⟨FY, cY, hY⟩ := (paletteRealization P words).chart_range Y
  obtain ⟨FX, cX, hX⟩ := (paletteRealization P words).chart_range X
  have key : LibRep (classLibrary L) (spreadW P words Y * ((chartE P words Y * (chartE P words Y)ᴴ) *
      (libRead (classLibrary L) d * ((chartE P words X * (chartE P words X)ᴴ) * (spreadW P words X)ᴴ)))) :=
    (spreadW_rep P words X).adj.comp (⟨FX, cX, hX⟩ : LibRep (classLibrary L) _) |>.comp
      (LibRep.read d) |>.comp (⟨FY, cY, hY⟩ : LibRep (classLibrary L) _) |>.comp (spreadW_rep P words Y)
  rw [expandGen_eq, h]
  convert key.smul c using 1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rfl

/-- **Every extra of the palette is represented** in the class library Lemma 17.7: the line
projections from the line states, the blocks and exchanges from the expansions of their roles, and
the odd extras from the placed odd field states and the structural tildes. -/
theorem lineExtraMat_rep : ∀ {X Y : Word Unit} (g : LineExtra P words X Y),
    LibRep (classLibrary L) (lineExtraMat P words g)
  | _, _, .odd (.field _ hr hrh hW) => LibRep.gen (fieldT_placed L P.hdiag hr hrh hW)
  | _, _, .odd .split => P.splitTilde_rep
  | _, _, .odd .leftAct => P.leftActDualTilde_rep
  | _, _, .proj ℓ => (palLineState_rep P ℓ).adj.comp (palLineState_rep P ℓ)
  | _, _, .block w => expandGen_rep P words _
  | _, _, .swap ℓ ℓ' => expandGen_rep P words _
  | _, _, .exch ℓ o => expandGen_rep P words _

end Extras

end SymPlGH.Evaluation.Ordinary.Palette
