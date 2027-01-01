module

public import SymPlGH.Evaluation.Symmetric.CodeExtension
public import SymPlGH.Evaluation.Symmetric.CodeData
public import SymPlGH.Decision.Spaces.Fibres.Concrete
public import SymPlGH.Decision.Spaces.Fibres.Ranges
public import SymPlGH.Literature.CompactOpeningUnitaryFibreInputs
public import SymPlGH.Literature.CompactOpeningTrivialSector
public import SymPlGH.Tensor.Opening.UnitCharacters
public import SymPlGH.Tensor.Opening.OrbitPointed

/-!
# Unit characters of the opening with extras

See Section 17 (the faithful expectation and the character lemma) with
Lemma 16.4. The ranges with extras carry the faithful positive row
state of the matrix trace at every object (`extRangeRowState`). For a realized code and any
extension of its first opening by extras, the expectation of the coend carries the trace at the
unit to a faithful row state of the extended opening at its unit, and the character lemma at the
unit then gives a unit character of the extended opening (`CodeRealization.exists_unitCharacter`).
So every extension carries a component datum (`CodeRealization.exists_componentDatum`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open SymPlGH.NeutralReconstruction

/-- **The trace row state of the ranges with extras**: the trace of the underlying word. -/
def extRangeRowState (F₂ : Alphabet Unit) (P : ExtRanges F₂) :
    (extRangeDagger F₂).toComplexDagger.RowState P :=
  Fibres.rangeRowState P (Fibres.traceRowState F₂ P.obj.X)

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {n : ℕ} {x₀ : Fin n}

namespace CodeRealization

variable (R : CodeRealization Φ Kin n x₀) (X : R.toData.Extension)

attribute [local instance] CodeOpeningData.Extension.openedMonoidal₂

section Linear

variable [(centralImage R.J).Additive] [(centralImage R.J).Linear ℂ]

include R in
/-- The central image of an extension is additive when the realization is. -/
theorem extension_additive : (centralImage X.J').Additive :=
  haveI : (centralImage R.toData.J).Additive := inferInstanceAs (centralImage R.J).Additive
  Functor.additive_of_iso X.τ.symm

include R in
/-- The central image of an extension is linear when the realization is. -/
theorem extension_linear : (centralImage X.J').Linear ℂ :=
  haveI : (centralImage R.toData.J).Linear ℂ := inferInstanceAs ((centralImage R.J).Linear ℂ)
  Functor.linear_of_iso (R := ℂ) X.τ.symm

/-- **A faithful row state of the extended opening at the unit**: the trace at the unit of the
ranges with extras, after the expectation onto the unit sector. -/
def extensionUnitRow :
    X.openedDagger₂.toComplexDagger.RowState (𝟙_ X.Opened₂) :=
  haveI := R.extension_additive X
  haveI := R.extension_linear X
  haveI : R.toData.fib.Additive := inferInstanceAs (codeFibre n x₀).Additive
  haveI : R.toData.fib.Linear ℂ := inferInstanceAs ((codeFibre n x₀).Linear ℂ)
  haveI : R.toData.fib.Faithful := inferInstanceAs (codeFibre n x₀).Faithful
  haveI : MonoidalPreadditive R.toData.S := inferInstanceAs (MonoidalPreadditive (CodeCategory n x₀))
  haveI : MonoidalLinear ℂ R.toData.S := inferInstanceAs (MonoidalLinear ℂ (CodeCategory n x₀))
  expectRowStateOfUnitaryCoordinates (S := R.toData.S) R.toData.daggerS
    (extRangeDagger (extendAlphabet F₁ X.E X.t)) (centralImage X.J') R.toData.fib fibreBasis
    (fun f => fibre_preserves f) fibre_unitaryTensor fibre_unitRead X.preserves' X.unitUnitary'
    X.tensorUnitary' R.toData.decomposition R.toData.unitSector_iso
    (fun k => fibreDimension_pos_of_id_ne_zero (S := R.toData.S) R.toData.fib fibreBasis _
      k.2.id_ne_zero)
    (extRangeRowState _ (𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t))))

/-- The unit of the extended opening is live. -/
theorem extension_one_ne_zero : (1 : End (𝟙_ X.Opened₂)) ≠ 0 := by
  have := R.extension_additive X
  have := R.extension_linear X
  have : R.toData.fib.Additive := inferInstanceAs (codeFibre n x₀).Additive
  have : R.toData.fib.Linear ℂ := inferInstanceAs ((codeFibre n x₀).Linear ℂ)
  intro e
  have h0 : (𝟙 (𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t))) :
      𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t)) ⟶ 𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t))) = 0 := by
    apply source_injective (I := centralImage X.J') (F := R.toData.fib) R.toData.decomposition
      R.toData.unitSector_iso
    have z : source (I := centralImage X.J') (F := R.toData.fib)
        (0 : 𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t)) ⟶ 𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t))) = 0 := by
      simpa using source_smul (I := centralImage X.J') (F := R.toData.fib) (0 : ℂ)
        (𝟙 (𝟙_ (ExtRanges (extendAlphabet F₁ X.E X.t))))
    rw [z]
    exact congrArg End.asHom e
  have h1 := congrArg (fun f => Obj.read (DaggerKaroubi.underlying _ f)) h0
  have h2 : (1 : Matrix Unit Unit ℂ) = 0 := h1
  exact one_ne_zero (congrFun (congrFun h2 ()) ())

/-- **The extended opening has a unit character** (Lemma 13.33, the character lemma at the unit,
with the faithful row state of the trace through the expectation). -/
theorem exists_unitCharacter : Nonempty (UnitCharacter X.openedDagger₂) := by
  let _ : MonoidalPreadditive X.Opened₂ := monoidal_opened_preadditive X.J' R.toData.fib
  obtain ⟨c, hstar, hpos, -⟩ := unit_characters_separate X.openedDagger₂
    (fun f => X.opened_square_bound₂ f) (R.extensionUnitRow X) (R.extension_one_ne_zero X)
  exact ⟨UnitCharacter.ofAlgHom X.openedDagger₂ c hstar hpos⟩

end Linear

end CodeRealization

end SymPlGH.Evaluation.Symmetric
