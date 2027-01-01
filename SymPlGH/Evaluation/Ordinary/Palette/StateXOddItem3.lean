module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXOddPoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateXUnitComm
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding

/-!
# The total grade readers of the odd strands commute with the non-adjacent actions of the odd points

Theorem 17.23 (`E_k` commutes with the right action of `N`: in the fibre, by Lemma 17.20, conjugation by `U`
turns each homogeneous right action into a left neutral action times a parity operator); Lemma 17.16 (the odd
neutral coefficients pass the crossing with the half-braiding of the fermion).

Let `z : W → A` be a point from an object `W` with a half-braiding `β`, passing the crossing of the strand past an odd
strand with `β`. On `X` the source relation of the palette becomes, at the reading,
`β ≫ (U* ▷ W) ≫ (z acting on the right) ≫ U = (Ψ z acting on the left)` (`source_splitActXW`), and in the mirror on
`X̄`, `β⁻¹ ≫ (W ◁ U) ≫ (z acting on the left) ≫ U* = (Φ z acting on the right)` (`source_leftActXW_false`). The
half-braiding is natural, so the total grade reader, which commutes with `U`, `U*` and the adjacent actions of the
points in the range of the neutral pin (item 1), commutes with the non-adjacent action of `z`
(`pinned_readX_comm_splitActXW_pass`, `pinned_readX_comm_leftActXW_false_pass`).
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
  {Wd : Type} (words : Wd → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))
local notation "Xo" => (Word.letter (some (CompiledLetter.odd true) : PLetter L.period))
local notation "Xb" => (Word.letter (some (CompiledLetter.odd false) : PLetter L.period))

section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {W : Q}

/-! ## The unit laws of the products with points -/

/-- The unit is a left unit for the product with a map into the strand. -/
theorem prodSW_unit (z : W ⟶ R.w αA) : prodSW P words R (unitReadA P words R) z = z := by
  unfold prodSW
  rw [tensorHom_def', Category.assoc, unitReadA_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The unit is a right unit for the product with a map into the strand. -/
theorem prodWS_unit (z : W ⟶ R.w αA) : prodWS P words R z (unitReadA P words R) = z := by
  unfold prodWS
  rw [MonoidalCategory.tensorHom_def, Category.assoc, mulReadA_unit, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The pair projection is absorbed on the left of the split action on `W`. -/
theorem proj_comp_splitActXW (o : Bool) (z : W ⟶ R.w αA) :
    ((pairOpenR P words R o ≫ pairCloseR P words R o) ▷ W) ≫ splitActXW P words R o z = splitActXW P words R o z := by
  rw [← splitActX_unit, splitActX_splitActXW, prodSW_unit]

/-- The pair projection is absorbed on the right of the split action on `W`. -/
theorem splitActXW_comp_proj (o : Bool) (z : W ⟶ R.w αA) :
    splitActXW P words R o z ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) = splitActXW P words R o z := by
  rw [← splitActX_unit, splitActXW_splitActX, prodWS_unit]

/-- The pair projection is absorbed on the left of the left action on `W`. -/
theorem proj_comp_leftActXW (o : Bool) (z : W ⟶ R.w αA) :
    (W ◁ (pairOpenR P words R o ≫ pairCloseR P words R o)) ≫ leftActXW P words R o z = leftActXW P words R o z := by
  rw [← leftActX_unit, leftActX_leftActXW, prodWS_unit]

/-- The pair projection is absorbed on the right of the left action on `W`. -/
theorem leftActXW_comp_proj (o : Bool) (z : W ⟶ R.w αA) :
    leftActXW P words R o z ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) = leftActXW P words R o z := by
  rw [← leftActX_unit, leftActXW_leftActX, prodSW_unit]

/-! ## The source relations for points passing with a half-braiding -/

/-- **The source conjugate of the right action of `X` after the crossing, applied to a point passing the crossing
with a half-braiding**, is the half-braiding followed by the conjugate of the right action of the point by the edge. -/
theorem sourceRight_read_pointW (β : HalfBraiding W) (z : W ⟶ R.w αA)
    (hpass : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) :
    (z ▷ R.w Xo) ≫ (R.e αA Xo).inv ≫ R.diag (fun g => stateGenH P words g) (sourceRightDiag P words) =
      (β.β (R.w Xo)).hom ≫ ((pairOpenR P words R true ≫ pairCloseR P words R true ≫
        d.adjoint (edgeReadX P words R true)) ▷ W) ≫ splitActXW P words R true z ≫ edgeReadX P words R true := by
  have hp : (z ▷ R.w Xo) ≫ ((R.e αA Xo).inv ≫ R.G (stateGenH P words (crossGenAX P words true)) ≫
      (R.e Xo αA).hom) = (β.β (R.w Xo)).hom ≫ (R.w Xo ◁ z) := hpass
  simp only [sourceRightDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [id_tensorHom, ← whisker_exchange_assoc, reassoc_of% hp, HalfBraiding.naturality_assoc, tensorHom_id,
    whisker_exchange_assoc]
  simp only [splitActXW, splitReadX, edgeReadX, d.adjoint_comp, R.e_unitary, comp_whiskerRight, Category.assoc]

/-- **The source relation on `X` for a point passing with a half-braiding** (Lemmas 17.20 and 17.16): for
a point in the range of `Q` passing the crossing of the strand past `X` with `β`,
`β ≫ (U* ▷ W) ≫ (z acting on the right) ≫ U = (Ψ z acting on the left)`. -/
theorem source_splitActXW (Q₀ : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q₀)
    (β : HalfBraiding W) (z : W ⟶ R.w αA) (hzQ : z ≫ R.G Q₀ = z)
    (hpass : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) :
    (β.β (R.w Xo)).hom ≫ (d.adjoint (edgeReadX P words R true) ▷ W) ≫ splitActXW P words R true z ≫
        edgeReadX P words R true =
      leftActXW P words R true (z ≫ R.G (psiRightH P words)) := by
  have H := congrArg R.G (sourceRight_palette P words Q₀ hblock)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsr : R.G (sourceRightH P words) = R.diag (fun g => stateGenH P words g) (sourceRightDiag P words) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceRightDiag P words))
  have hla : R.G (leftActH P words true) = R.diag (fun g => stateGenH P words g) (leftActDiag P words true) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (leftActDiag P words true))
  rw [hsr, hla] at H
  have H' := congrArg (fun f => (z ▷ R.w Xo) ≫ (R.e αA Xo).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id, ← comp_whiskerRight_assoc, hzQ,
    reassoc_of% hzQ] at H'
  rw [sourceRight_read_pointW P words R β z hpass, proj_comp_adjoint_edgeReadX] at H'
  rw [H']
  rfl

/-- **The mirrored source conjugate on `X̄`, applied to a point passing the crossing with a half-braiding**, is the
inverse half-braiding followed by the conjugate of the left action of the point by the edge. -/
theorem sourceLeft_read_pointW (β : HalfBraiding W) (z : W ⟶ R.w αA)
    (hpass : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) :
    (R.w Xb ◁ z) ≫ (R.e Xb αA).inv ≫ R.diag (fun g => stateGenH P words g) (sourceLeftDiag P words) =
      ((pairOpenR P words R false ≫ pairCloseR P words R false) ▷ W) ≫ (β.β (R.w Xb)).inv ≫
        (W ◁ edgeReadX P words R false) ≫ leftActXW P words R false z ≫ d.adjoint (edgeReadX P words R false) := by
  have hiso : R.G (stateGenH P words (crossGenAX P words false)) ≫
      d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) = 𝟙 _ := by
    rw [← R.G_adjoint, ← R.G_comp, ← R.G_one]
    exact R.G_congr (crossGenAX_isometry P words false)
  have hp : (z ▷ R.w Xb) ≫ ((R.e αA Xb).inv ≫ R.G (stateGenH P words (crossGenAX P words false)) ≫
      (R.e Xb αA).hom) = (β.β (R.w Xb)).hom ≫ (R.w Xb ◁ z) := hpass
  have hc : ((R.e αA Xb).inv ≫ R.G (stateGenH P words (crossGenAX P words false)) ≫ (R.e Xb αA).hom) ≫
      ((R.e Xb αA).inv ≫ d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫ (R.e αA Xb).hom) =
        𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hiso, Iso.inv_hom_id]
  have hback : (R.w Xb ◁ z) ≫ (R.e Xb αA).inv ≫ d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫
      (R.e αA Xb).hom = (β.β (R.w Xb)).inv ≫ (z ▷ R.w Xb) := by
    generalize (R.e αA Xb).inv ≫ R.G (stateGenH P words (crossGenAX P words false)) ≫ (R.e Xb αA).hom = c₁ at hp hc
    generalize (R.e Xb αA).inv ≫ d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫
      (R.e αA Xb).hom = c₂ at hc ⊢
    have e1 : (R.w Xb ◁ z) = (β.β (R.w Xb)).inv ≫ (z ▷ R.w Xb) ≫ c₁ := by
      rw [hp, Iso.inv_hom_id_assoc]
    rw [e1]
    simp only [Category.assoc]
    rw [hc, Category.comp_id]
  simp only [sourceLeftDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [tensorHom_id, whisker_exchange_assoc, reassoc_of% hback, id_tensorHom, ← whisker_exchange_assoc]
  simp only [leftActXW, leftReadX, edgeReadX, Category.assoc]

/-- **The source relation on `X̄` for a point passing with a half-braiding** (Lemmas 17.20 and 17.16):
for a point in the range of `Q` passing the crossing of the strand past `X̄` with `β`,
`β⁻¹ ≫ (W ◁ U) ≫ (z acting on the left) ≫ U* = (Φ z acting on the right)`. -/
theorem source_leftActXW_false (Q₀ : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀)
    (β : HalfBraiding W) (z : W ⟶ R.w αA) (hzQ : z ≫ R.G Q₀ = z)
    (hpass : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) :
    (β.β (R.w Xb)).inv ≫ (W ◁ edgeReadX P words R false) ≫ leftActXW P words R false z ≫
        d.adjoint (edgeReadX P words R false) =
      splitActXW P words R false (z ≫ R.G (phiLeftH P words)) := by
  have H := congrArg R.G (sourceLeft_palette P words Q₀ hblock)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsl : R.G (sourceLeftH P words) = R.diag (fun g => stateGenH P words g) (sourceLeftDiag P words) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceLeftDiag P words))
  have hra : R.G (rightActH P words false) =
      R.diag (fun g => stateGenH P words g) (.adjoint (splitDiagS P words false)) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (.adjoint (splitDiagS P words false)))
  rw [hsl, hra] at H
  have H' := congrArg (fun f => (R.w Xb ◁ z) ≫ (R.e Xb αA).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc, hzQ,
    reassoc_of% hzQ] at H'
  have hβ : ((pairOpenR P words R false ≫ pairCloseR P words R false) ▷ W) ≫ (β.β (R.w Xb)).inv ≫
      (W ◁ edgeReadX P words R false) = (β.β (R.w Xb)).inv ≫ (W ◁ edgeReadX P words R false) := by
    have hn : ((pairOpenR P words R false ≫ pairCloseR P words R false) ▷ W) ≫ (β.β (R.w Xb)).inv =
        (β.β (R.w Xb)).inv ≫ (W ◁ (pairOpenR P words R false ≫ pairCloseR P words R false)) := by
      rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hn, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, proj_comp_edgeReadX]
  rw [sourceLeft_read_pointW P words R β z hpass, reassoc_of% hβ] at H'
  rw [H']
  simp only [splitActXW, splitReadX, GeneratedReading.diag, d.adjoint_comp, R.e_unitary]

end Reading

/-! ## Item 3 for the odd points -/

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels d Lab}
  {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {cg : ℂ} {shift : Fin D → Lab → Lab}
  (HG : GradeTagsA P words R Pl (fun t => cg • statePinA P words R O t) shift)
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t)) {add : Fin D → Fin D → Fin D}
  (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) add) (hcomm : ∀ g h, add g h = add h g)
  (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
  (hcancel : ∀ g h k, add g k = add h k → g = h)
  (hpass : PassLiteral P words R O (Word.letter (some CompiledLetter.even : PLetter L.period))
    (stateCodePassage P words (Word.letter (some CompiledLetter.even : PLetter L.period)))) {c : ℂ} (hc : c ≠ 0)
  (hadd : AddPassLiteral P words R O c add)
  (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac)
  (hQ₀ : R.G Q₀ = cg • statePinA P words R O e) {W : Q}

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The commutation of `E_k` with the right action of `N` on `X`, for an odd point**
(Theorem 17.23 and Lemma 17.16): the total grade reader of `X` commutes with the right action
through the split of a point in the range
of the neutral pin passing the crossing of the strand past `X` with a half-braiding of its source. -/
theorem pinned_readX_comm_splitActXW_pass_ofF (β : HalfBraiding W) (z : W ⟶ R.w αA)
    (hz : z ≫ (cg • statePinA P words R O e) = z)
    (hzp : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) (k : Fin D) :
    (R.pinned O (stateReadX P words true) k ▷ W) ≫ splitActXW P words R true z =
      splitActXW P words R true z ≫ R.pinned O (stateReadX P words true) k := by
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  have hU := pinned_readX_comm_edgeReadX_ofF P words R O true HF hgm hcomm hassoc he hcancel hpass hc hadd k
  have hzQ : z ≫ R.G Q₀ = z := by rw [hQ₀]; exact hz
  have hΨr := congrArg R.G (psiRightH_vacuum P Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp] at hΨr
  have hyQ : (z ≫ R.G (psiRightH P words)) ≫ R.G Q₀ = z ≫ R.G (psiRightH P words) := by
    calc (z ≫ R.G (psiRightH P words)) ≫ R.G Q₀ = (z ≫ R.G Q₀) ≫ R.G (psiRightH P words) ≫ R.G Q₀ := by
          rw [hzQ, Category.assoc]
      _ = (z ≫ R.G Q₀) ≫ R.G (psiRightH P words) := by rw [Category.assoc, Category.assoc, hΨr]
      _ = z ≫ R.G (psiRightH P words) := by rw [hzQ]
  have hy : (z ≫ R.G (psiRightH P words)) ≫ (cg • statePinA P words R O e) = z ≫ R.G (psiRightH P words) := by
    rw [← hQ₀]; exact hyQ
  have hL := pinned_readX_comm_leftActXW P words R O hpass hc hadd (z ≫ R.G (psiRightH P words))
    (fun g => (neutral_comm_pinnedW_ofF P words R O HF hgm he hr _ hy g).1) k
  have hS := source_splitActXW P words R Q₀ (hblock_vacuum_atom P Q₀ hQ) β z hzQ hzp
  have hSd : splitActXW P words R true z = (edgeReadX P words R true ▷ W) ≫ (β.β (R.w Xo)).inv ≫
      leftActXW P words R true (z ≫ R.G (psiRightH P words)) ≫ d.adjoint (edgeReadX P words R true) := by
    rw [← hS]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, edgeReadX_comp_adjoint, splitActXW_comp_proj, proj_comp_splitActXW]
  have hβ : (R.pinned O (stateReadX P words true) k ▷ W) ≫ (β.β (R.w Xo)).inv =
      (β.β (R.w Xo)).inv ≫ (W ◁ R.pinned O (stateReadX P words true) k) := by
    rw [Iso.comp_inv_eq, Category.assoc, HalfBraiding.naturality, Iso.inv_hom_id_assoc]
  rw [hSd]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, hU.1, comp_whiskerRight_assoc, reassoc_of% hβ, reassoc_of% hL, hU.2]

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The commutation of `E_k` with the left action of `N` on `X̄`, for an odd point** (Lemma 17.8, the mirror;
Lemma 17.16): the total grade reader of the dual commutes with the left action of a point in the range of the
neutral pin passing the crossing of the strand past the dual with a half-braiding of its source. -/
theorem pinned_readX_comm_leftActXW_false_pass_ofF (β : HalfBraiding W) (z : W ⟶ R.w αA)
    (hz : z ≫ (cg • statePinA P words R O e) = z)
    (hzp : R.OddPointPasses β z
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) (k : Fin D) :
    (W ◁ R.pinned O (stateReadX P words false) k) ≫ leftActXW P words R false z =
      leftActXW P words R false z ≫ R.pinned O (stateReadX P words false) k := by
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  have hU := pinned_readX_comm_edgeReadX_ofF P words R O false HF hgm hcomm hassoc he hcancel hpass hc hadd k
  have hzQ : z ≫ R.G Q₀ = z := by rw [hQ₀]; exact hz
  have hΦr := congrArg R.G (phiLeftH_vacuum P Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp] at hΦr
  have hyQ : (z ≫ R.G (phiLeftH P words)) ≫ R.G Q₀ = z ≫ R.G (phiLeftH P words) := by
    calc (z ≫ R.G (phiLeftH P words)) ≫ R.G Q₀ = (z ≫ R.G Q₀) ≫ R.G (phiLeftH P words) ≫ R.G Q₀ := by
          rw [hzQ, Category.assoc]
      _ = (z ≫ R.G Q₀) ≫ R.G (phiLeftH P words) := by rw [Category.assoc, Category.assoc, hΦr]
      _ = z ≫ R.G (phiLeftH P words) := by rw [hzQ]
  have hy : (z ≫ R.G (phiLeftH P words)) ≫ (cg • statePinA P words R O e) = z ≫ R.G (phiLeftH P words) := by
    rw [← hQ₀]; exact hyQ
  have hR := pinned_readX_comm_splitActXW P words R O hpass hc hadd (z ≫ R.G (phiLeftH P words))
    (fun g => (neutral_comm_pinnedW_ofF P words R O HF hgm he hr _ hy g).2) k
  have hS := source_leftActXW_false P words R Q₀ (hblock_vacuum_false_atom P Q₀ hQ) β z hzQ hzp
  have hLd : leftActXW P words R false z = (W ◁ d.adjoint (edgeReadX P words R false)) ≫ (β.β (R.w Xb)).hom ≫
      splitActXW P words R false (z ≫ R.G (phiLeftH P words)) ≫ edgeReadX P words R false := by
    rw [← hS]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, adjoint_comp_edgeReadX, leftActXW_comp_proj, proj_comp_leftActXW]
  rw [hLd]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hU.2, MonoidalCategory.whiskerLeft_comp_assoc,
    HalfBraiding.naturality_assoc, reassoc_of% hR, hU.1]

end SymPlGH.Evaluation.Ordinary.Palette
