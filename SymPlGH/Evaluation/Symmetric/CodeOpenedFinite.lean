module

public import SymPlGH.Evaluation.Symmetric.CodeFibreGenerator
public import SymPlGH.Evaluation.Symmetric.ComponentInputs

/-!
# The first opening of a realized code has finite Hom spaces

See Theorem 13.16. Every fibre vector of every object of the literal code
category is the image of the point tuple of the word of `n` code letters (`codeFibre_generator`),
and the Hom spaces of the ranges are finite-dimensional (`ranges_finiteDimensional`). So every arrow
of the first opening is read from that word and the point tuple, and its Hom spaces are
finite-dimensional (`CodeRealization.opened_finiteDimensional`); so are those of each unit component,
a quotient of the first opening (`CodeRealization.component_finiteDimensional`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening CodeOpeningData CodeGenerator
open scoped Matrix

variable {n : ℕ} {x₀ : Fin n}

local notation "CA" => ordinary n (CodeGen n) (codeGenRead x₀)

variable (x₀) in
/-- The point tuple as a fibre vector of the word of `n` code letters. -/
def tupleFibre : (codeFibre n x₀).obj (codeWordObject (x₀ := x₀) (pw n)) :=
  ⟨tupleVec n, LinearMap.mem_range.mpr ⟨tupleVec n, by
    exact Matrix.one_mulVec _⟩⟩

/-- **The point tuple generates the coordinate fibre.** -/
theorem codeFibre_generator (A : CodeCategory n x₀) (x : (codeFibre n x₀).obj A) :
    ∃ f : codeWordObject (x₀ := x₀) (pw n) ⟶ A, (codeFibre n x₀).map f (tupleFibre x₀) = x := by
  obtain ⟨xv, hx⟩ := x
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
  obtain ⟨M, hM, eM⟩ := exists_mem_mulVec x₀ A.obj.X.word y
  let p : Matrix (Word.Index (fun _ : Bool => n) A.obj.X.word)
    (Word.Index (fun _ : Bool => n) A.obj.X.word) ℂ := Obj.read A.obj.p
  have hp : p * p = p := by
    change Obj.read A.obj.p * Obj.read A.obj.p = Obj.read A.obj.p
    rw [← Obj.read_comp, A.obj.idem]
  refine ⟨ObjectProperty.homMk ⟨Obj.ofMem (X := ⟨pw n⟩) (Y := A.obj.X) (p * M)
    ((CA).comp_mem hM A.obj.p.2), ?_⟩, ?_⟩
  · apply Obj.read_injective
    change (p * (p * M)) * (1 : Matrix (Word.Index (fun _ : Bool => n) (pw n))
      (Word.Index (fun _ : Bool => n) (pw n)) ℂ) = p * M
    rw [Matrix.mul_one, ← Matrix.mul_assoc, hp]
  · apply Subtype.ext
    change (p * M) *ᵥ tupleVec n = xv
    rw [← Matrix.mulVec_mulVec, eM, ← hy]
    rfl

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- The matrix of a map of ranges. -/
def rangeRead (P Q : Φ.Ranges) : (P ⟶ Q) →ₗ[ℂ] Word.Mat F₁.dim P.obj.X.word Q.obj.X.word where
  toFun f := Obj.read f.hom.f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The Hom spaces of the ranges are finite-dimensional.** -/
theorem ranges_finiteDimensional (P Q : Φ.Ranges) : FiniteDimensional ℂ (P ⟶ Q) :=
  Module.Finite.of_injective (rangeRead P Q) fun _ _ h =>
    ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (Obj.read_injective h))

namespace CodeRealization

variable {Kin : Structural.CodeOpeningInput Φ.passage} (R : CodeRealization Φ Kin n x₀)

/-- **The first opening of a realized code has finite-dimensional Hom spaces.** -/
theorem opened_finiteDimensional (X Y : R.toData.Opened₁) : FiniteDimensional ℂ (X ⟶ Y) := by
  have : FiniteDimensional ℂ ((centralImage R.J).obj (codeWordObject (x₀ := x₀) (pw n)) ⊗
      (show Φ.Ranges from X) ⟶ (show Φ.Ranges from Y)) := ranges_finiteDimensional _ _
  exact finiteDimensional_hom_of_generator (I := centralImage R.J) (F := codeFibre n x₀)
    (codeWordObject (pw n)) (tupleFibre x₀) codeFibre_generator

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear
  component_congruence component_whisker_stable componentPreadditive componentLinear
  to_component_additive to_component_linear

/-- **A unit component of the first opening of a realized code has finite-dimensional Hom
spaces.** -/
theorem component_finiteDimensional (χ : R.toData.ComponentDatum) (X Y : R.toData.Component χ) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  have := R.opened_finiteDimensional X.as Y.as
  exact Module.Finite.of_surjective ((toComponent χ).mapLinearMap ℂ (X := X.as) (Y := Y.as))
    (toComponent_map_surjective χ)

end CodeRealization

end SymPlGH.Evaluation.Symmetric
