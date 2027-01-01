module

public import SymPlGH.Paper.OddMomentEnvelopeStandard
public import SymPlGH.Paper.OddMomentSquaresReduce

/-!
# The setting of Lemma 43.6 in the ranges of the direct sums of strings

The ranges of the projections on the direct sums of strings (`Fam F`) have orthogonal sums of every finite family
(`fam_hasOrthSums`), faithful positive functionals (`famRows`), finite-dimensional maps (`fam_finiteDimensional`),
a scalar-simple unit (`fam_unit_scalarSimple`), and a size, the number of coordinates of the underlying direct sum,
that is `1` at the unit, multiplicative and bounds the vectors (`famSize`). With half-braidings `Z` of the wires
`Z_P` and their duals `Q`, they form the setting of central wires of Lemma 43.6 (`famSetup`), and the lemma holds
there with no further hypothesis (`squares_reduce_fam`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {L : Type} (F : Alphabet L)

/-- **The ranges have orthogonal sums** of every finite family. -/
theorem fam_hasOrthSums : HasOrthSums (famDagger F) :=
  fun n B => range_has_orth_sums (Env.hasOrthSums (F := F)) n B

/-- **The trace of the underlying direct sum**, restricted to a range. -/
def famRows (X : Fam F) : (famDagger F).toComplexDagger.RowState X :=
  rangeRowState X (Env.traceRowState X.obj.X)

theorem fam_finiteDimensional (X Y : Fam F) : FiniteDimensional ℂ (X ⟶ Y) :=
  range_finiteDimensional _ (fun X Y => Env.env_finiteDimensional X Y) X Y

theorem fam_unit_scalarSimple : ScalarSimple (𝟙_ (Fam F)) :=
  range_unit_scalarSimple _ (Env.unit_scalarSimple F)

variable {F}

/-- The size of a range: the number of coordinates of the underlying direct sum. -/
def famSize (X : Fam F) : ℕ := Env.size X.obj.X

theorem famSize_unit : famSize (𝟙_ (Fam F)) ≤ 1 := (Env.size_unit (F := F)).le

theorem famSize_tensor (X Y : Fam F) : famSize (X ⊗ Y) ≤ famSize X * famSize Y :=
  (Env.size_tensor X.obj.X Y.obj.X).le

theorem finrank_fam_le (X : Fam F) : Module.finrank ℂ (𝟙_ (Fam F) ⟶ X) ≤ famSize X := by
  haveI := Env.env_finiteDimensional (𝟙_ (Env F)) X.obj.X
  calc Module.finrank ℂ (𝟙_ (Fam F) ⟶ X)
      ≤ Module.finrank ℂ (𝟙_ (Env F) ⟶ X.obj.X) :=
        LinearMap.finrank_le_finrank_of_injective (f := underlyingLinear _ (𝟙_ (Fam F)) X)
          (DaggerKaroubi.underlying_injective _)
    _ ≤ famSize X := Env.finrank_unit_hom_le X.obj.X

/-- **The setting of the central wires** in the ranges of the direct sums of strings: the half-braidings `Z` of the
wires `Z_P` and their duals `Q` are all the data. -/
def famSetup {Λ : Type} {Zl : Λ → Fam F} (Z : CentralLetters Zl (famDagger F)) (Q : CentralDuals Z) :
    PairSetup (famDagger F) Zl where
  Z := Z
  Q := Q
  rows := famRows F
  fin := fam_finiteDimensional F
  ne := (fam_unit_scalarSimple F).id_ne_zero
  hcu := fun f _ => (fam_unit_scalarSimple F).scalar f

/-- **Lemma 43.6, squares reduce**, in the ranges of the direct sums of strings, with the orthogonal sums of the
ranges (`fam_hasOrthSums`) and no further hypothesis on the family. -/
theorem squares_reduce_fam {Λ : Type} {Zl : Λ → Fam F} (Z : CentralLetters Zl (famDagger F)) (Q : CentralDuals Z)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (lt : Γ → Λ) (Pc : Γ → Fam F)
    (hPD : PairData (famDagger F) Pc (fun p => Zl (lt p))) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) :
    SquaresReduce (famSetup Z Q) lt (fam_hasOrthSums F) Pc :=
  squares_reduce_of_setting (famSetup Z Q) lt (fam_hasOrthSums F) Pc hPD selfDual (fam_unit_scalarSimple F)
    famSize famSize_unit famSize_tensor finrank_fam_le

end SymPlGH.Paper.OddMoment
