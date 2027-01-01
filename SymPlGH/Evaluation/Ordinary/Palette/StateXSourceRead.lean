module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralRight
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceDual

/-!
# The four source relations of the edge at a reading

Lemma 17.20: in a fibre, `U(a_b z) = (-1)^(|a||z|) (U z) Φ_c(a_c)` and `U(z a_c) = (-1)^(|a||z|) Ψ_b(a_b) (U z)`.

At a reading of the palette with field lines on states, on both odd strands, let `x` be a state of the strand in the
range of a map `Q₀` whose host matrix is the vacuum atom, passing the crossing of the strand past the odd strand
literally. Then the source relation of the right action on the vacuum (`sourceRightO_palette_vac`) reads
`U* (z ↦ z x) U = (z ↦ Ψ(x) z)` (`sourceO_splitActX`), and the source relation of the left action with the edge on the
left (`sourceLeftU_palette_vac`) reads `U* (z ↦ x z) U = (z ↦ z Φ(x))` (`sourceU_leftActX`), with `Ψ = psiH`,
`Φ = phiUH`. The edge being an isometry onto
the read projection which the actions absorb, the right action of `x` passes the edge as the left action of `Ψ(x)`
(`splitActX_comp_edgeReadX`), and the left action of `x` as the right action of `Φ(x)` (`leftActX_comp_edgeReadX`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The source conjugate of the right action of an odd strand after the crossing, applied to a state passing the
crossing literally**, is the conjugate of the right action of the state by the edge, after the read projection. -/
theorem sourceRightO_read_point (o : Bool) (x : 𝟙_ Q ⟶ R.w αA)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
        R.diag (fun g => stateGenH P words g) (sourceRightODiag P words o) =
      pairOpenR P words R o ≫ pairCloseR P words R o ≫ d.adjoint (edgeReadX P words R o) ≫
        splitActX P words R o x ≫ edgeReadX P words R o := by
  have hp : (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
      (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words o)) ≫ (R.e (.letter (some (CompiledLetter.odd o))) αA).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) := hpass
  simp only [sourceRightODiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% hp,
    Iso.inv_hom_id_assoc, tensorHom_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  simp only [splitActX, edgeReadX, Category.assoc]

/-- **The source relation at a reading** on both odd strands Lemma 17.20: for a state in the range of a map
of the strand whose host matrix is the vacuum atom, passing the crossing of the strand past the odd strand literally,
the conjugate of its right action by the edge is the left action of its image under `Ψ`. -/
theorem sourceO_splitActX (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    d.adjoint (edgeReadX P words R o) ≫ splitActX P words R o x ≫ edgeReadX P words R o =
      leftActX P words R o (x ≫ R.G (psiH P words o)) := by
  have H := congrArg R.G (sourceRightO_palette_vac P o Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsr : R.G (sourceRightOH P words o) = R.diag (fun g => stateGenH P words g) (sourceRightODiag P words o) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceRightODiag P words o))
  have hla : R.G (leftActH P words o) = R.diag (fun g => stateGenH P words g) (leftActDiag P words o) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (leftActDiag P words o))
  rw [hsr, hla] at H
  have H' := congrArg (fun f => (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
    (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id] at H'
  rw [← comp_whiskerRight_assoc, hxQ, ← comp_whiskerRight_assoc, hxQ, sourceRightO_read_point P words R o x hpass,
    reassoc_of% (proj_comp_adjoint_edgeReadX P words R o)] at H'
  rw [H']
  simp only [leftActX, comp_whiskerRight, Category.assoc]

/-- **The source conjugate of the left action of an odd strand after the inverse crossing, the edge on the left,
applied to a state passing the crossing literally**, is the conjugate of the left action of the state by the edge,
after the read projection. -/
theorem sourceLeftU_read_point (o : Bool) (x : 𝟙_ Q ⟶ R.w αA)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫
        (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
        R.diag (fun g => stateGenH P words g) (sourceLeftUDiag P words o) =
      pairOpenR P words R o ≫ pairCloseR P words R o ≫ d.adjoint (edgeReadX P words R o) ≫
        leftActX P words R o x ≫ edgeReadX P words R o := by
  have hiso : R.G (stateGenH P words (crossGenAX P words o)) ≫
      d.adjoint (R.G (stateGenH P words (crossGenAX P words o))) = 𝟙 _ := by
    rw [← R.G_adjoint, ← R.G_comp, ← R.G_one]
    exact R.G_congr (crossGenAX_isometry P words o)
  have hp : (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫
      ((R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words o)) ≫ (R.e (.letter (some (CompiledLetter.odd o))) αA).hom) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) := hpass
  have hc : ((R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words o)) ≫ (R.e (.letter (some (CompiledLetter.odd o))) αA).hom) ≫
      ((R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
        d.adjoint (R.G (stateGenH P words (crossGenAX P words o))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd o)))).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hiso, Iso.inv_hom_id]
  have hback : (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫
      (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
        d.adjoint (R.G (stateGenH P words (crossGenAX P words o))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd o)))).hom =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) := by
    generalize (R.e αA (.letter (some (CompiledLetter.odd o)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words o)) ≫
        (R.e (.letter (some (CompiledLetter.odd o))) αA).hom = c₁ at hp hc
    generalize (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫
      d.adjoint (R.G (stateGenH P words (crossGenAX P words o))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd o)))).hom = c₂ at hc ⊢
    have e1 : (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) =
        (ρ_ _).hom ≫ (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd o)))) ≫ c₁ := by
      rw [hp]
      simp
    rw [e1]
    simp only [Category.assoc]
    rw [hc, Category.comp_id]
  simp only [sourceLeftUDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [tensorHom_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% hback,
    Iso.inv_hom_id_assoc, id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [leftActX, edgeReadX, Category.assoc]

/-- **The source relation at a reading** on both odd strands, the edge on the left Lemma 17.20: for a state in
the range of a map of the strand whose host matrix is the vacuum atom, passing the crossing of the strand past the odd
strand literally, the conjugate of its left action by the edge is the right action of its image under `Φ`. -/
theorem sourceU_leftActX (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    d.adjoint (edgeReadX P words R o) ≫ leftActX P words R o x ≫ edgeReadX P words R o =
      splitActX P words R o (x ≫ R.G (phiUH P words o)) := by
  have H := congrArg R.G (sourceLeftU_palette_vac P o Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsl : R.G (sourceLeftUH P words o) = R.diag (fun g => stateGenH P words g) (sourceLeftUDiag P words o) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceLeftUDiag P words o))
  have hra : R.G (rightActH P words o) =
      R.diag (fun g => stateGenH P words g) (.adjoint (splitDiagS P words o)) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (.adjoint (splitDiagS P words o)))
  rw [hsl, hra] at H
  have H' := congrArg (fun f => (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd o))) ◁ x) ≫
    (R.e (.letter (some (CompiledLetter.odd o))) αA).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom] at H'
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hxQ, ← MonoidalCategory.whiskerLeft_comp_assoc, hxQ,
    sourceLeftU_read_point P words R o x hpass, reassoc_of% (proj_comp_adjoint_edgeReadX P words R o)] at H'
  rw [H']
  simp only [splitActX, GeneratedReading.diag, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **The right action of a state passes the edge as the left action of its image under `Ψ`** (Section 17). -/
theorem splitActX_comp_edgeReadX (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    splitActX P words R o x ≫ edgeReadX P words R o =
      edgeReadX P words R o ≫ leftActX P words R o (x ≫ R.G (psiH P words o)) := by
  rw [← sourceO_splitActX P words R o Q₀ hQ x hxQ hpass, ← Category.assoc,
    edgeReadX_comp_adjoint P words R o, ← Category.assoc, proj_comp_splitActX P words R o x]

/-- **The left action of a state passes the edge as the right action of its image under `Φ`** (Section 17). -/
theorem leftActX_comp_edgeReadX (o : Bool) (Q₀ : (statePalette P words).homSpan αA αA)
    (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac) (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    leftActX P words R o x ≫ edgeReadX P words R o =
      edgeReadX P words R o ≫ splitActX P words R o (x ≫ R.G (phiUH P words o)) := by
  rw [← sourceU_leftActX P words R o Q₀ hQ x hxQ hpass, ← Category.assoc,
    edgeReadX_comp_adjoint P words R o, ← Category.assoc, proj_comp_leftActX P words R o x]

end SymPlGH.Evaluation.Ordinary.Palette
