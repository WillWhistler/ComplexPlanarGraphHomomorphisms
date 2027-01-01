module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource
public import SymPlGH.Evaluation.Ordinary.Palette.StateXAdjacent
public import SymPlGH.Evaluation.Ordinary.Palette.StateXNeutralPass

/-!
# The total grade reader of an odd strand commutes with the non-adjacent action of the neutral states

Theorem 17.23 (`E_k` commutes with the right action of `N`: in the fibre, by Lemma 17.20, conjugation by `U`
turns each homogeneous right action into a left neutral action times a parity operator, and the commutation with
the left action and with the edge and evenness apply), and Lemma 17.20.

On `X` the right action through the split reaches the class leg of the pair past its second leg, and on `X̄` the left
action reaches the class leg past the first leg; these are the non-adjacent actions. At a reading:

* the edge `U` of an odd strand is unitary on the range of the read projection `P_X` (`edgeReadX_comp_adjoint`,
  `adjoint_comp_edgeReadX`);
* a neutral state passing the crossing of the strand past `X` literally turns the source relation of the palette
  into the source relation at the reading, `U* (z ↦ z x) U = (z ↦ Ψ(x) z)` (`source_splitActX`), and in the mirror
  (6.3) into `U (z ↦ x z) U* = (z ↦ z Φ(x))` on `X̄` (`source_leftActX_false`);
* so the right action of a neutral state on `X` is the conjugate by `U` of the left action of a neutral state, and the
  reader, which commutes with `U`, `U*` (item 2) and the left actions of the neutral states (item 1), commutes with it
  (`pinned_readX_comm_splitActX_neutral`); likewise on `X̄` (`pinned_readX_comm_leftActX_false_neutral`).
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


section Reading

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **A map commuting with a unitary on the range of a projection and with a map conjugate to an action of the range
commutes with that action**: if `U U* = P`, `P A = A = A P`, `U* A U = B`, and `E` commutes with `U`, `U*` and `B`, then
`E` commutes with `A` (`A = U B U*`). -/
theorem comm_of_conj {X : Q} (E A B U Pp : X ⟶ X) (hUU : U ≫ d.adjoint U = Pp) (hPA : Pp ≫ A = A)
    (hAP : A ≫ Pp = A) (hS : d.adjoint U ≫ A ≫ U = B) (hEU : E ≫ U = U ≫ E)
    (hEU' : E ≫ d.adjoint U = d.adjoint U ≫ E) (hEB : E ≫ B = B ≫ E) : E ≫ A = A ≫ E := by
  have hA : A = U ≫ B ≫ d.adjoint U := by
    rw [← hS]
    calc A = Pp ≫ A ≫ Pp := by rw [hAP, hPA]
      _ = U ≫ (d.adjoint U ≫ A ≫ U) ≫ d.adjoint U := by
        rw [← hUU]
        simp only [Category.assoc]
  rw [hA]
  simp only [← Category.assoc]
  rw [hEU]
  simp only [Category.assoc]
  rw [reassoc_of% hEB, hEU']

/-- **The edge of an odd strand at a reading.** -/
def edgeReadX (o : Bool) :
    R.w (.letter (some (CompiledLetter.odd o))) ⟶ R.w (.letter (some (CompiledLetter.odd o))) :=
  R.diag (fun g => stateGenH P words g) (edgeDiagS P words o)

/-- The reading of the projection diagram of an odd strand is opening followed by closing its pair. -/
theorem projDiagX_read (o : Bool) :
    R.diag (fun g => stateGenH P words g) (projDiagX P words o) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  simp only [projDiagX, GeneratedReading.diag, pairOpenR, pairCloseR, Category.assoc, Iso.hom_inv_id_assoc]

/-- **The edge is an isometry onto the range of the read projection** at every reading: `U* U = P_X`. -/
theorem edgeReadX_comp_adjoint (o : Bool) :
    edgeReadX P words R o ≫ d.adjoint (edgeReadX P words R o) = pairOpenR P words R o ≫ pairCloseR P words R o := by
  have h := diag_eq_of_read' P words R (edgeUnit_route P words o)
  rw [← projDiagX_read]
  exact h

/-- **The edge is a coisometry onto the range of the read projection** at every reading: `U U* = P_X`. -/
theorem adjoint_comp_edgeReadX (o : Bool) :
    d.adjoint (edgeReadX P words R o) ≫ edgeReadX P words R o = pairOpenR P words R o ≫ pairCloseR P words R o := by
  have h := diag_eq_of_read' P words R (edgeUnit'_route P words o)
  rw [← projDiagX_read]
  exact h

/-- The pair projection is absorbed by the edge reader. -/
theorem proj_comp_edgeReadX (o : Bool) :
    pairOpenR P words R o ≫ pairCloseR P words R o ≫ edgeReadX P words R o = edgeReadX P words R o := by
  have h := diag_eq_of_read' P words R (projEdge_route P words o)
  rw [← Category.assoc, ← projDiagX_read]
  exact h

/-- The pair projection is absorbed by the adjoint edge reader. -/
theorem proj_comp_adjoint_edgeReadX (o : Bool) :
    pairOpenR P words R o ≫ pairCloseR P words R o ≫ d.adjoint (edgeReadX P words R o) =
      d.adjoint (edgeReadX P words R o) := by
  have h := diag_eq_of_read' P words R (projEdgeAdj_route P words o)
  rw [← Category.assoc, ← projDiagX_read]
  exact h

/-! ## The unit laws of the product of states -/

/-- The unit is a left unit for the product of states. -/
theorem prodStates_unit_left (x : 𝟙_ Q ⟶ R.w αA) : prodStates P words R (unitReadA P words R) x = x := by
  unfold prodStates
  rw [tensorHom_def', Category.assoc, unitReadA_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The unit is a right unit for the product of states. -/
theorem prodStates_unit_right (x : 𝟙_ Q ⟶ R.w αA) : prodStates P words R x (unitReadA P words R) = x := by
  unfold prodStates
  rw [MonoidalCategory.tensorHom_def, Category.assoc, mulReadA_unit, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

/-- The pair projection is absorbed on the left of the split action. -/
theorem proj_comp_splitActX (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    (pairOpenR P words R o ≫ pairCloseR P words R o) ≫ splitActX P words R o x = splitActX P words R o x := by
  rw [← splitActX_unit, splitActX_comp, prodStates_unit_left]

/-- The pair projection is absorbed on the right of the split action. -/
theorem splitActX_comp_proj (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    splitActX P words R o x ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) = splitActX P words R o x := by
  rw [← splitActX_unit, splitActX_comp, prodStates_unit_right]

/-- The pair projection is absorbed on the left of the left action. -/
theorem proj_comp_leftActX (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    (pairOpenR P words R o ≫ pairCloseR P words R o) ≫ leftActX P words R o x = leftActX P words R o x := by
  rw [← leftActX_unit, leftActX_comp, prodStates_unit_right]

/-- The pair projection is absorbed on the right of the left action. -/
theorem leftActX_comp_proj (o : Bool) (x : 𝟙_ Q ⟶ R.w αA) :
    leftActX P words R o x ≫ (pairOpenR P words R o ≫ pairCloseR P words R o) = leftActX P words R o x := by
  rw [← leftActX_unit, leftActX_comp, prodStates_unit_left]

/-! ## The source relations at a reading -/

/-- **The source conjugate of the right action of `X` after the crossing, applied to a state passing the crossing
literally**, is the conjugate of the right action of the state by the edge, after the read projection. -/
theorem sourceRight_read_point (x : 𝟙_ Q ⟶ R.w αA)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) :
    (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd true)))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd true)))).inv ≫
        R.diag (fun g => stateGenH P words g) (sourceRightDiag P words) =
      pairOpenR P words R true ≫ pairCloseR P words R true ≫ d.adjoint (edgeReadX P words R true) ≫
        splitActX P words R true x ≫ edgeReadX P words R true := by
  have hp : (x ▷ R.w (.letter (some (CompiledLetter.odd true)))) ≫
      (R.e αA (.letter (some (CompiledLetter.odd true)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words true)) ≫ (R.e (.letter (some (CompiledLetter.odd true))) αA).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd true))) ◁ x) := hpass
  simp only [sourceRightDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, reassoc_of% hp,
    Iso.inv_hom_id_assoc, tensorHom_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
  simp only [splitActX, edgeReadX, Category.assoc]

/-- **The source relation on `X`** (Lemma 17.20): for a state in the range of `Q` passing the crossing of the
strand past `X` literally, the conjugate of its right action by the edge is the left action of its image under `Ψ`,
`U* (z ↦ z x) U = (z ↦ Ψ(x) z)`. -/
theorem source_splitActX (Q₀ : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * oddPassBlock (crossClassX P words true) y x * hostA P words Q₀ =
      oddPassBlock (crossClassX P words true) y x * hostA P words Q₀)
    (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) :
    d.adjoint (edgeReadX P words R true) ≫ splitActX P words R true x ≫ edgeReadX P words R true =
      leftActX P words R true (x ≫ R.G (psiRightH P words)) := by
  have H := congrArg R.G (sourceRight_palette P words Q₀ hblock)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsr : R.G (sourceRightH P words) = R.diag (fun g => stateGenH P words g) (sourceRightDiag P words) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceRightDiag P words))
  have hla : R.G (leftActH P words true) = R.diag (fun g => stateGenH P words g) (leftActDiag P words true) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (leftActDiag P words true))
  rw [hsr, hla] at H
  have H' := congrArg (fun f => (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd true)))) ≫
    (R.e αA (.letter (some (CompiledLetter.odd true)))).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_id] at H'
  rw [← comp_whiskerRight_assoc, hxQ, ← comp_whiskerRight_assoc, hxQ, sourceRight_read_point P words R x hpass,
    reassoc_of% (proj_comp_adjoint_edgeReadX P words R true)] at H'
  rw [H']
  simp only [leftActX, comp_whiskerRight, Category.assoc]

/-- **The mirrored source conjugate on `X̄`, applied to a state passing the crossing literally**, is the conjugate of
the left action of the state by the edge, after the read projection. -/
theorem sourceLeft_read_point (x : 𝟙_ Q ⟶ R.w αA)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) :
    (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd false))) ◁ x) ≫
        (R.e (.letter (some (CompiledLetter.odd false))) αA).inv ≫
        R.diag (fun g => stateGenH P words g) (sourceLeftDiag P words) =
      pairOpenR P words R false ≫ pairCloseR P words R false ≫ edgeReadX P words R false ≫
        leftActX P words R false x ≫ d.adjoint (edgeReadX P words R false) := by
  have hiso : R.G (stateGenH P words (crossGenAX P words false)) ≫
      d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) = 𝟙 _ := by
    rw [← R.G_adjoint, ← R.G_comp, ← R.G_one]
    exact R.G_congr (crossGenAX_isometry P words false)
  have hp : (x ▷ R.w (.letter (some (CompiledLetter.odd false)))) ≫
      ((R.e αA (.letter (some (CompiledLetter.odd false)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words false)) ≫ (R.e (.letter (some (CompiledLetter.odd false))) αA).hom) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd false))) ◁ x) := hpass
  have hc : ((R.e αA (.letter (some (CompiledLetter.odd false)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words false)) ≫ (R.e (.letter (some (CompiledLetter.odd false))) αA).hom) ≫
      ((R.e (.letter (some (CompiledLetter.odd false))) αA).inv ≫
        d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd false)))).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hiso, Iso.inv_hom_id]
  have hback : (R.w (.letter (some (CompiledLetter.odd false))) ◁ x) ≫
      (R.e (.letter (some (CompiledLetter.odd false))) αA).inv ≫
        d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd false)))).hom =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd false)))) := by
    generalize (R.e αA (.letter (some (CompiledLetter.odd false)))).inv ≫
      R.G (stateGenH P words (crossGenAX P words false)) ≫
        (R.e (.letter (some (CompiledLetter.odd false))) αA).hom = c₁ at hp hc
    generalize (R.e (.letter (some (CompiledLetter.odd false))) αA).inv ≫
      d.adjoint (R.G (stateGenH P words (crossGenAX P words false))) ≫
        (R.e αA (.letter (some (CompiledLetter.odd false)))).hom = c₂ at hc ⊢
    have e1 : (R.w (.letter (some (CompiledLetter.odd false))) ◁ x) =
        (ρ_ _).hom ≫ (λ_ _).inv ≫ (x ▷ R.w (.letter (some (CompiledLetter.odd false)))) ≫ c₁ := by
      rw [hp]
      simp
    rw [e1]
    simp only [Category.assoc]
    rw [hc, Category.comp_id]
  simp only [sourceLeftDiag, GeneratedReading.diag, Category.assoc, Iso.inv_hom_id_assoc, projDiagX_read]
  rw [tensorHom_id, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% hback,
    Iso.inv_hom_id_assoc, id_tensorHom, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  simp only [leftActX, edgeReadX, Category.assoc]

/-- **The source relation on `X̄`** (Lemma 17.20): for a state in the range of `Q` passing the crossing of the
strand past `X̄` literally, the conjugate of its left action by the edge is the right action of its image under `Φ`,
`U (z ↦ x z) U* = (z ↦ z Φ(x))`. -/
theorem source_leftActX_false (Q₀ : (statePalette P words).homSpan αA αA)
    (hblock : ∀ y x, fourBlock P.tri y x * (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀ =
      (oddPassBlock (crossClassX P words false) y x)ᴴ * hostA P words Q₀)
    (x : 𝟙_ Q ⟶ R.w αA) (hxQ : x ≫ R.G Q₀ = x)
    (hpass : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) :
    edgeReadX P words R false ≫ leftActX P words R false x ≫ d.adjoint (edgeReadX P words R false) =
      splitActX P words R false (x ≫ R.G (phiLeftH P words)) := by
  have H := congrArg R.G (sourceLeft_palette P words Q₀ hblock)
  rw [R.G_comp, R.G_comp, R.G_comp, R.G_tensor, R.G_tensor, R.G_one] at H
  have hsl : R.G (sourceLeftH P words) = R.diag (fun g => stateGenH P words g) (sourceLeftDiag P words) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (sourceLeftDiag P words))
  have hra : R.G (rightActH P words false) =
      R.diag (fun g => stateGenH P words g) (.adjoint (splitDiagS P words false)) :=
    (R.G_congr rfl).trans (R.G_read' (fun g => stateGenH P words g) (.adjoint (splitDiagS P words false)))
  rw [hsl, hra] at H
  have H' := congrArg (fun f => (ρ_ _).inv ≫ (R.w (.letter (some (CompiledLetter.odd false))) ◁ x) ≫
    (R.e (.letter (some (CompiledLetter.odd false))) αA).inv ≫ f) H
  simp only [Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom] at H'
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hxQ, ← MonoidalCategory.whiskerLeft_comp_assoc, hxQ,
    sourceLeft_read_point P words R x hpass, reassoc_of% (proj_comp_edgeReadX P words R false)] at H'
  rw [H']
  simp only [splitActX, GeneratedReading.diag, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-! ## The non-adjacent action of the neutral states commutes with the total grade reader -/

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

/-- Left multiplication by zero is zero. -/
theorem lmulA_zero : lmulA P words R 0 = 0 := by
  unfold lmulA
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- Right multiplication by zero is zero. -/
theorem rmulA_zero : rmulA P words R 0 = 0 := by
  unfold rmulA
  rw [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- A neutral state multiplies every pinned grade reader of the strand into itself, on both sides: the multiplications
by neutral states commute with the grade factors Lemma 17.19. -/
theorem neutral_comm_pinned_ofF {D : ℕ}
    (O : OpenedPoints d (R.w (.letter none)) D) {cg : ℂ}
    (HG : GradeFactorsA P words R (fun t => cg • statePinA P words R O t)) {mulIdx : Fin D → Fin D → Fin D}
    (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) mulIdx) {t₀ : Fin D}
    (hl : ∀ k, mulIdx t₀ k = k) (hr : ∀ k, mulIdx k t₀ = k) (y : 𝟙_ Q ⟶ R.w αA)
    (hy : y ≫ (cg • statePinA P words R O t₀) = y) (g : Fin D) :
    (R.pinned O (stateReadA P words) g ≫ lmulA P words R y = lmulA P words R y ≫ R.pinned O (stateReadA P words) g) ∧
      (R.pinned O (stateReadA P words) g ≫ rmulA P words R y =
        rmulA P words R y ≫ R.pinned O (stateReadA P words) g) := by
  by_cases hcg : cg = 0
  · have hy0 : y = 0 := by rw [← hy, hcg, zero_smul, Limits.comp_zero]
    rw [hy0, lmulA_zero, rmulA_zero]
    simp
  · have h := GradeFactorsA.comm_neutral P words R HG hgm hl hr hy g
    rw [Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul] at h
    rw [GeneratedReading.pinned_eq_pin]
    exact ⟨smul_right_injective _ hcg h.1, smul_right_injective _ hcg h.2⟩

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
