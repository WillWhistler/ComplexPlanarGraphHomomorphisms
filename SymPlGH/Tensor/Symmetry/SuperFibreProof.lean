module

public import SymPlGH.Tensor.Symmetry.SuperBends
public import SymPlGH.Tensor.Symmetry.SuperFrameExists
public import SymPlGH.Tensor.Symmetry.SuperWordBraid
public import SymPlGH.Tensor.Symmetry.OrdinaryWords
public import SymPlGH.Tensor.Symmetry.Exchanged

/-!
# The unitary super fibre

Theorem 13.32 and Lemma 15.16: a faithful
symmetric *-functor omega into super Hilbert spaces, positive partial traces in omega being
ordinary partial traces without a parity weight.

The proof assembles the steps. The symmetry is changed by the sign of the simple summands
(Theorem 13.32, `changedSymmetric`), and the generator `D` gets cups exchanged by the changed
symmetry (`exists_exchanged`). The ordinary fibre on the words in `D, D̄` for the changed symmetry
(`nonempty_ordinaryWordFibre`) reads word maps and the changed symmetry of words as the flip
(`exists_wordReading`). Every object has a frame in these words (`exists_frame`) and coordinates,
the empty word on the unit (`coordOf`). The coordinate reading is a faithful unitary tensor
functor (`SuperCoords`, `SuperCoherence`), the parity is read as an even self-adjoint involution
and the original symmetry as the super flip (`SuperBraiding`), and positive bends are ordinary
(`SuperBends`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Limits
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Fibres SymPlGH.Decision.Spaces.Words
open SymPlGH.CompactOpening OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

universe u v

section Words

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [Preadditive T] [Linear ℂ T]
  [MonoidalPreadditive T] [MonoidalLinear ℂ T]

/-- **A reading of word maps for a symmetry with exchanged cups**, reading the symmetry of words
as the flip. -/
theorem exists_wordReading (sym : SymmetricCategory T) (d : MonoidalDagger T)
    (unitary : ∀ X Y : T, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (unit : ScalarSimple (𝟙_ T))
    (rows : ∀ X : T, d.toComplexDagger.RowState X) (fin : ∀ X Y : T, FiniteDimensional ℂ (X ⟶ Y))
    (V : Bool → T) (r : 𝟙_ T ⟶ V false ⊗ V true) (s : 𝟙_ T ⟶ V true ⊗ V false)
    (cups : ConjugateCups T d V r s) (hex : s ≫ (β_ (V true) (V false)).hom = r) :
    ∃ ω : WordReading d V, ∀ U W : Word Bool,
      ω.map (U := .tensor U W) (U' := .tensor W U) (β_ (real V U) (real V W)).hom =
        ofEquiv (Equiv.prodComm (Word.Index (fun _ : Bool => ω.n) U)
          (Word.Index (fun _ : Bool => ω.n) W)) := by
  obtain ⟨ω⟩ := nonempty_ordinaryWordFibre cups hex unitary unit (rows _) rows fin _ le_rfl
  exact ⟨ω.toReading, ω.map_braiding_word⟩

/-- The snakes of a conjugate pair, in the form of conjugate cups. -/
theorem conjugateCups_of_pair {d : MonoidalDagger T} {X : T} (P : ConjugatePair d X) :
    ConjugateCups T d (fun b => cond b X P.dual) P.r P.s := by
  constructor
  · change (λ_ X).inv ≫ (P.s ▷ X) ≫ (α_ X P.dual X).hom ≫ (X ◁ d.adjoint P.r) ≫ (ρ_ X).hom = 𝟙 X
    calc _ = (λ_ X).inv ≫ (P.s ▷ X ≫ (α_ X P.dual X).hom ≫ X ◁ d.adjoint P.r) ≫ (ρ_ X).hom := by
          simp only [Category.assoc]
      _ = 𝟙 X := by rw [P.zag]; simp
  · change (λ_ P.dual).inv ≫ (P.r ▷ P.dual) ≫ (α_ P.dual X P.dual).hom ≫
      (P.dual ◁ d.adjoint P.s) ≫ (ρ_ P.dual).hom = 𝟙 P.dual
    have z := congrArg d.adjoint P.zig
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint]
      at z
    have hα : d.adjoint (α_ P.dual X P.dual).inv = (α_ P.dual X P.dual).hom := by
      rw [← d.adjoint_associator, d.adjoint_adjoint]
    have hlu : d.adjoint (λ_ P.dual).inv = (λ_ P.dual).hom := by
      rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    rw [hα, hlu, d.adjoint_rightUnitor] at z
    calc _ = (λ_ P.dual).inv ≫ (P.r ▷ P.dual ≫ (α_ P.dual X P.dual).hom ≫
          P.dual ◁ d.adjoint P.s) ≫ (ρ_ P.dual).hom := by simp only [Category.assoc]
      _ = 𝟙 P.dual := by rw [← Category.assoc (P.r ▷ P.dual), z]; simp

end Words

section Fibre

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RightRigidCategory C] [IsIdempotentComplete C] [HasFiniteBiproducts C]

/-- The parity of a tensor power of an object of vanishing parity vanishes. -/
theorem parity_tensorPow {d : MonoidalDagger C} (S : SymmetricSetting d) {V0 : C}
    (h : S.parity V0 = 0) : ∀ m, S.parity (SymPlGH.tensorPow C V0 m) = 0
  | 0 => S.parity_unit
  | m + 1 => by
    change S.parity (SymPlGH.tensorPow C V0 m ⊗ V0) = 0
    rw [S.parity_tensor, parity_tensorPow S h m, h]
    simp

/-- **Trace test for a retract generator**: if the generator has cups exchanged by the original
symmetry, every parity vanishes. -/
theorem parity_eq_zero_of_retractGenerator {d : MonoidalDagger C} (S : SymmetricSetting d)
    {V0 : C} (gen : SymPlGH.RetractGeneratedBy C V0) (P : ConjugatePair d V0)
    (hP : P.r ≫ (β_ P.dual V0).hom = P.s) (Y : C) : S.parity Y = 0 := by
  have h0 := S.parity_eq_zero_of_exchanged P hP
  obtain ⟨k, ns, ι, π, h⟩ := gen Y
  refine S.parity_eq_zero_of_retract ι π h ?_
  refine biproduct.hom_ext' _ _ fun i => ?_
  rw [S.parity_natural, parity_tensorPow S h0, Limits.zero_comp, Limits.comp_zero]

/-- **The unitary super fibre with its parity**: the reading of the sign projection is `γ`, so
`γ = 1` on objects with cups exchanged by the original symmetry, and everywhere when the generator
has such cups. -/
theorem exists_unitarySuperFibre (d : MonoidalDagger C)
    (hunit : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : SymPlGH.HasFinDimHom C)
    (unit : ScalarSimple (𝟙_ C)) (V0 : C) (hgen : SymPlGH.RetractGeneratedBy C V0) :
    ∃ ω : UnitarySuperFibre C d,
      (∀ (X : C) (P : ConjugatePair d X), P.r ≫ (β_ P.dual X).hom = P.s → ω.γ X = 1) ∧
      ((∃ P : ConjugatePair d V0, P.r ≫ (β_ P.dual V0).hom = P.s) → ∀ X : C, ω.γ X = 1) := by
  have ranges : HasProjectionRanges d.toComplexDagger := hasProjectionRanges_of_isIdempotentComplete
  let S : SymmetricSetting d := ⟨hunit, unit, rows, fun A => fin A A, ranges⟩
  obtain ⟨P, hP⟩ := S.exists_exchanged V0
  let V : Bool → C := fun b => cond b V0 P.dual
  have hex : P.s ≫ (S.changedBraiding V0 P.dual).hom = P.r := by
    rw [← hP, Category.assoc, S.changed_symmetry, Category.comp_id]
  obtain ⟨ω, hβ⟩ := exists_wordReading S.changedSymmetric d S.changed_unitary unit rows
    (fun X Y => fin X Y) V P.r P.s (conjugateCups_of_pair P) hex
  have frames : ∀ Y : C, WordFrame d V Y := fun Y =>
    Classical.choice (exists_frame V rows (fun A => fin A A) ranges hgen Y)
  let c := coordOf ω frames
  have hc : c (𝟙_ C) = unitCoord ω := coordOf_unit ω frames
  have h1 : (c (𝟙_ C)).m = 1 := by
    change (coordOf ω frames (𝟙_ C)).m = 1
    rw [coordOf_unit]
    rfl
  have hγ : ∀ X : C, S.parity X = 0 → gamma S c X = 1 := by
    intro X hX
    rw [gamma, gradeArrow, hX, smul_zero, sub_zero, cmap_id]
  refine ⟨{
    n := fun Y => (c Y).m
    γ := gamma S c
    map := cmap c
    J := Jmat c
    involution := gamma_sq S c
    selfAdjoint := gamma_adjoint S c
    injective := @fun _ _ => cmap_injective c
    map_id := cmap_id c
    map_comp := cmap_comp c
    map_adjoint := cmap_adjoint c
    even := gamma_even S c
    j_unitary := j_unitary c
    J_even := j_gamma S c
    j_natural := j_natural c
    J_assoc := J_assoc c
    unit_dim := h1
    unit_even := gamma_unit S c
    J_unitLeft := J_unitLeft c hc h1
    j_unitRight := j_unitRight c hc h1
    braiding := cmap_braiding S hβ c
    positiveBends := positive_bends S hβ c hc h1 }, ?_, ?_⟩
  · intro X Q hQ
    exact hγ X (S.parity_eq_zero_of_exchanged Q hQ)
  · rintro ⟨Q, hQ⟩ X
    exact hγ X (parity_eq_zero_of_retractGenerator S hgen Q hQ X)

end Fibre

/-- **The unitary super fibre** (Theorem 13.32): a symmetric `ℂ`-linear
monoidal dagger category with the finiteness and positivity of the text, a scalar-simple unit and a
retract tensor generator has a faithful unitary symmetric functor into super Hilbert spaces whose
positive bends are the ordinary ones. -/
theorem unitarySuperFibreStatement : UnitarySuperFibreStatement.{u, v} := by
  intro C _ _ _ _ _ _ _ _ _ _ _ d hunit rows fin unit gen
  obtain ⟨V0, hgen⟩ := gen
  exact ⟨(exists_unitarySuperFibre d hunit rows fin unit V0 hgen).choose⟩

end SymPlGH.Tensor.Symmetry
