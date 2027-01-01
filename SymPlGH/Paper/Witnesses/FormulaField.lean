module

public import SymPlGH.Statement.FiniteQbarPresentationExtension
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Statement.QbarComplexEmbedding
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# One exact field for the constants of the evaluation formula

For Theorem 4.1: every division in the formula has a fixed nonzero denominator
from a finite list, and the powers are evaluated in a fixed extension.

* `exists_formulaField`: two exact fields `F`, `F₀` and finitely many
  algebraic complex numbers lie in one exact field `L`: there are ring maps
  `F → L`, `F₀ → L` compatible with the fixed complex embeddings, and every
  constant is the complex value of an element of `L`.
* `expPoly_polytime`: in a fixed exact field, every exponential polynomial
  `d ↦ ∑_i a_i β_i^d` is computable in polynomial time from the unary
  exponent `d`, output in rational coordinates.
* `exists_retraction`: values of `L` in the image of `F` are read back in
  the coordinates of `F` by a fixed rational-linear map, in polynomial time.

The bit encoding of an exact field is the canonical encoding of its
rational coordinate vector (`exactValueBits`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped BigOperators

/-! ### Exact fields as coordinate presentations -/

/-- An exact field with its rational coordinates, as a presentation with
an empty palette. -/
def exactCarrier (E : ExactFieldPresentation) : SymPlGH.Statement.Presentation 0 where
  K := E.K
  dimension := E.dimension
  coordinates := E.coordinates
  intoQbar := E.intoQbar
  palette := { left := [], right := [] }

/-- The bit encoding of a value of an exact field by its rational
coordinates. -/
abbrev exactValueBits (E : ExactFieldPresentation) : BitEncoding E.K :=
  (exactCarrier E).bitEncoding

/-- An intermediate field containing the images of the coordinate basis
of an exact field contains the image of every value. -/
theorem intoQbar_mem_of_basis (E : ExactFieldPresentation) (M : IntermediateField ℚ Qbar)
    (h : ∀ j, E.intoQbar ((Module.Basis.ofEquivFun E.coordinates) j) ∈ M) (value : E.K) :
    E.intoQbar value ∈ M := by
  let basis := Module.Basis.ofEquivFun E.coordinates
  have hdecomp : value = ∑ j, basis.repr value j • basis j := (basis.sum_repr value).symm
  rw [hdecomp, map_sum]
  refine IntermediateField.sum_mem _ fun j _ => ?_
  have hmap : E.intoQbar (basis.repr value j • basis j) =
      basis.repr value j • E.intoQbar (basis j) := by
    simp only [Algebra.smul_def, map_mul]
    congr 1
    rw [eq_ratCast (algebraMap ℚ E.K) (basis.repr value j),
      eq_ratCast (algebraMap ℚ Qbar) (basis.repr value j)]
    exact map_ratCast E.intoQbar _
  rw [hmap]
  exact M.smul_mem (h j)

/-- The ring map of an exact field into an intermediate field of `Qbar`
containing its image. -/
def intoIntermediate (E : ExactFieldPresentation) (M : IntermediateField ℚ Qbar)
    (h : ∀ value : E.K, E.intoQbar value ∈ M) : E.K →+* M where
  toFun value := ⟨E.intoQbar value, h value⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp
  map_zero' := by apply Subtype.ext; simp
  map_add' _ _ := by apply Subtype.ext; simp

/-- The exact field of a finite-dimensional intermediate field of `Qbar`,
with the rational coordinates of a chosen basis. -/
def intermediateExactField (M : IntermediateField ℚ Qbar) [FiniteDimensional ℚ M] :
    ExactFieldPresentation where
  K := M
  dimension := Module.finrank ℚ M
  coordinates := (Module.finBasis ℚ M).equivFun
  intoQbar := M.val.toRingHom

/-! ### The common field -/

section Common

open scoped Classical

/-- The field generated over `ℚ` by the two exact fields `F`, `F₀` and a
finite set of constants of `Qbar`. -/
abbrev formulaQbarField (F F₀ : ExactFieldPresentation) (constants : Finset Qbar) :
    IntermediateField ℚ Qbar :=
  SymPlGH.Statement.finiteQbarField
    ((exactCarrier F).basisImages ∪ (exactCarrier F₀).basisImages ∪ constants)

/-- The common exact field of `F`, `F₀` and the constants. -/
def formulaField (F F₀ : ExactFieldPresentation) (constants : Finset Qbar) :
    ExactFieldPresentation :=
  intermediateExactField (formulaQbarField F F₀ constants)

theorem left_mem_formulaQbarField (F F₀ : ExactFieldPresentation) (constants : Finset Qbar)
    (value : F.K) : F.intoQbar value ∈ formulaQbarField F F₀ constants := by
  refine intoQbar_mem_of_basis F _ (fun j => ?_) value
  apply SymPlGH.Statement.mem_finiteQbarField
  refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

theorem right_mem_formulaQbarField (F F₀ : ExactFieldPresentation) (constants : Finset Qbar)
    (value : F₀.K) : F₀.intoQbar value ∈ formulaQbarField F F₀ constants := by
  refine intoQbar_mem_of_basis F₀ _ (fun j => ?_) value
  apply SymPlGH.Statement.mem_finiteQbarField
  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- **One exact field for the constants** (for Theorem 4.1). Two exact fields
and finitely many algebraic complex numbers lie in one exact field `L`: ring
maps from both fields into `L` keep the complex values, and every constant is
the complex value of an element of `L`. -/
theorem exists_formulaField (F F₀ : ExactFieldPresentation) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i)) :
    ∃ (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : F₀.K →+* L.K) (k : ι → L.K),
      (∀ x, L.complexEmbedding (e x) = F.complexEmbedding x) ∧
      (∀ x, L.complexEmbedding (e₀ x) = F₀.complexEmbedding x) ∧
      ∀ i, L.complexEmbedding (k i) = c i := by
  classical
  choose a ha using fun i =>
    SymPlGH.Statement.qbarEmbed_surjective_on_algebraic SymPlGH.Bridge.qbarComplexEmbedding (c i)
        (hc i)
  let S : Finset Qbar := Finset.univ.image a
  have haS : ∀ i, a i ∈ formulaQbarField F F₀ S := fun i => by
    apply SymPlGH.Statement.mem_finiteQbarField
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  refine ⟨formulaField F F₀ S, intoIntermediate F _ (left_mem_formulaQbarField F F₀ S),
    intoIntermediate F₀ _ (right_mem_formulaQbarField F F₀ S), fun i => ⟨a i, haS i⟩,
    fun _ => rfl, fun _ => rfl, fun i => ha i⟩

end Common

/-! ### Exponential polynomials in polynomial time -/

section Programs

variable {n : ℕ} (P : SymPlGH.Statement.Presentation n)

/-- The program evaluating `∑ a β^d` over a list of pairs `(a, β)` at a
unary exponent `d`. -/
def expPolyProgram : List (P.K × P.K) →
    Program ℕ P.K unaryNatBitEncoding P.bitEncoding
  | [] => constant unaryNatBitEncoding P.bitEncoding 0
  | t :: rest =>
      P.additionProgram.comp
        ((P.multiplicationProgram.comp
            ((constant unaryNatBitEncoding P.bitEncoding t.1).fanout
              (P.fieldPowerMarkersProgram.comp
                ((constant unaryNatBitEncoding P.bitEncoding t.2).fanout unaryMarkers)))).fanout
          (expPolyProgram rest))

theorem expPolyProgram_run (terms : List (P.K × P.K)) (d : ℕ) :
    (expPolyProgram P terms).run d = (terms.map fun t => t.1 * t.2 ^ d).sum := by
  induction terms with
  | nil => simp [expPolyProgram, constant_run]
  | cons t rest ih =>
      simp only [expPolyProgram, Program.comp_run, Program.fanout_run, constant_run,
        SymPlGH.Statement.Presentation.fieldPowerMarkersProgram_run,
        SymPlGH.Statement.Presentation.multiplicationProgram_run,
        SymPlGH.Statement.Presentation.additionProgram_run, ih, List.map_cons, List.sum_cons]
      simp [unaryMarkers]

end Programs

/-- **Exponential polynomials are polynomial-time** (for Theorem 4.1). In a
fixed exact field, `d ↦ ∑_i a_i β_i^d` is computable in polynomial time
from the unary exponent `d`. -/
theorem expPoly_polytime (E : ExactFieldPresentation) {ι : Type} [Fintype ι] (a β : ι → E.K) :
    PolytimeComputable unaryNatBitEncoding (exactValueBits E) (fun d => ∑ i, a i * β i ^ d) := by
  classical
  let terms : List ((exactCarrier E).K × (exactCarrier E).K) :=
    Finset.univ.toList.map fun i => (a i, β i)
  have h : ∀ d, (∑ i, a i * β i ^ d) = (expPolyProgram (exactCarrier E) terms).run d := by
    intro d
    rw [expPolyProgram_run]
    simp only [terms, List.map_map, Function.comp_def]
    exact (Finset.sum_map_toList _ _).symm
  rw [show (fun d => ∑ i, a i * β i ^ d) =
      (expPolyProgram (exactCarrier E) terms).run from funext h]
  exact (expPolyProgram (exactCarrier E) terms).polytime

/-- **Reading back the coordinates of a subfield.** For a ring map
`e : F → L` of exact fields there is a map `L → F`, computable in polynomial
time, sending `e x` back to `x`. -/
theorem exists_retraction (F L : ExactFieldPresentation) (e : F.K →+* L.K) :
    ∃ r : L.K → F.K, (∀ x, r (e x) = x) ∧
      PolytimeComputable (exactValueBits L) (exactValueBits F) r := by
  let f := SymPlGH.Statement.fieldEmbeddingRetraction (exactCarrier F) (exactCarrier L)
    e.toRatAlgHom
  refine ⟨f, fun x => SymPlGH.Statement.fieldEmbeddingRetraction_apply (exactCarrier F)
    (exactCarrier L) e.toRatAlgHom x, ?_⟩
  exact (SymPlGH.Statement.rationalLinearProgram (exactCarrier L) (exactCarrier F) f).polytime

end SymPlGH.Paper.Witnesses
