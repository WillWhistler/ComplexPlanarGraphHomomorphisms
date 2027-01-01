module

public import SymPlGH.Paper.Section15StepsLiftsCalculusCentral
public import SymPlGH.Decision.Spaces.Pair.BraidedEnvelope
public import SymPlGH.Decision.Spaces.Pair.TargetSums
public import SymPlGH.Decision.Spaces.Fibres.Ranges
public import SymPlGH.Evaluation.Odd.Detectors.AmbientStates

@[expose] public section

/-!
# Section 15.11, Lemma 15.49: the symmetric calculus of the lifts, with sums and ranges

A calculus in the sense of Section 13.4 has as its wires the empty string and, with any wires, their strings, their
finite sums and the ranges of the projections among their maps. For the lifts these are built in three steps.

* The strings of lifts with the passages of the lifts through them (`LiftCalc.centralLetters`) are a symmetric
  monoidal dagger category (`LiftCalc.Strs`, the symmetric words of the central letters), whose symmetry is the
  passage of one string through another, lcLetter by lcLetter, and is unitary.
* Their finite sums (`LiftCalc.Sums`, the matrix envelope) form a symmetric monoidal dagger category: the passage of two
  sums is that of their summands at the exchanged addresses (`matSymmetric`); it is unitary
  (`LiftCalc.sums_braiding_unitary`); every finite family has an orthogonal sum (`LiftCalc.sums_orthSums`).
* The wires of the calculus (`LiftCalc.Wire`) are the ranges of the self-adjoint projections on the finite sums of
  strings. They contain the empty string, are closed under strings (the monoidal structure), finite orthogonal sums
  (`LiftCalc.wire_orthSums`) and ranges of projections (`LiftCalc.wire_ranges`); the passages are unitary
  (`LiftCalc.wire_braiding_unitary`), pass a string one wire after the other in either argument, commute with all maps
  and are inverse to the opposite passages (the symmetric structure `LiftCalc.wireSymmetric`); the maps between two
  wires form a finite-dimensional space with a faithful positive trace on each wire.

`LiftCalc.IsSymmetricCalculus` collects these properties; `LiftCalc.isSymmetricCalculus` proves them.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Paper.Section15Steps.LiftCalculus

open CategoryTheory MonoidalCategory Idempotents Matrix SymPlGH.Evaluation.Frames SymPlGH.Paper.Section15Steps
  SymPlGH.MatrixEnvelope SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
  SymPlGH.Decision.Spaces.Pair
open scoped Matrix Kronecker

/-! ### The matrix envelope of a symmetric category -/

section Envelope

universe u v

variable {S : Type u} [Category.{v} S] [Preadditive S] [MonoidalCategory S] [MonoidalPreadditive S]
  [SymmetricCategory S]

/-- **The matrix envelope of a symmetric category is symmetric**: the passage of two sums followed by the opposite
passage is the identity, address by address. -/
@[instance_reducible]
def matSymmetric : SymmetricCategory (Mat_ S) :=
  { matBraided with
    symmetry := fun X Y => by
      change (braidingIso X Y).hom ≫ (braidingIso Y X).hom = 𝟙 _
      rw [braidingIso_hom, braidingIso_hom, route_trans, ← route_refl]
      refine route_same' _ _ _ _ (Equiv.ext fun _ => rfl) fun i => heq_of_eq ?_
      exact SymmetricCategory.symmetry _ _ }

end Envelope

variable {F : CodeFamily Bool} {N : ℕ} {sort : Fin N → Bool}

namespace LiftCalc

variable (C : LiftCalc F sort)

/-! ### The strings of lifts -/

/-- **The strings of lifts** with their passages: the symmetric words of the central letters. -/
abbrev Strs : Type := Decision.Spaces.Sharp.SymWords (fun a : C.A.ι => C.lcLetter a)

/-- The symmetric structure of the strings: the passage of one string through another, lcLetter by lcLetter. -/
@[instance_reducible]
def strsSymmetric : SymmetricCategory C.Strs := Decision.Spaces.Sharp.symWordsSymmetric C.lcCentralLetters

/-- The adjoint on the strings. -/
def strsDagger : MonoidalDagger C.Strs := Decision.Spaces.Sharp.symWordsDagger _ (LcObj.lcMonoidalDagger C)

/-! ### Finite sums of strings -/

/-- **The finite sums of strings of lifts**: the matrix envelope of the strings. -/
abbrev Sums : Type 1 := Mat_ C.Strs

/-- **The passages of finite sums of strings**: those of the summands at the exchanged addresses. -/
@[instance_reducible]
def sumsSymmetric : SymmetricCategory C.Sums :=
  letI := C.strsSymmetric
  matSymmetric

/-- The adjoint on the finite sums: the adjoints of the transposed entries. -/
def sumsDagger : MonoidalDagger C.Sums := Evaluation.Odd.Detectors.Envelope.monoidalDagger C.strsDagger

/-- **The passages of finite sums of strings are unitary.** -/
theorem sums_braiding_unitary (X Y : C.Sums) :
    letI := C.sumsSymmetric
    C.sumsDagger.adjoint (β_ X Y).hom = (β_ X Y).inv := by
  letI := C.strsSymmetric
  exact Evaluation.Odd.Detectors.Envelope.adjoint_routeIso C.strsDagger (X := MatrixEnvelope.tensorObj X Y)
    (Y := MatrixEnvelope.tensorObj Y X) (Equiv.prodComm X.ι Y.ι)
    (fun i => β_ (X.X i.1) (Y.X i.2))
    (fun i => Decision.Spaces.Sharp.symWords_braiding_unitary C.lcCentralLetters (X.X i.1) (Y.X i.2))

/-- **Every finite family of sums of strings has an orthogonal sum.** -/
theorem sums_orthSums : HasOrthSums C.sumsDagger := fun n A =>
  ⟨Evaluation.Odd.Detectors.Envelope.envSumObj A, ⟨Evaluation.Odd.Detectors.Envelope.envSumDecomp (d := C.strsDagger) A⟩⟩

theorem strs_finiteDimensional (U W : C.Strs) : FiniteDimensional ℂ (U ⟶ W) :=
  Decision.Spaces.Sharp.symWords_finiteDimensional LcObj.lcFiniteDimensional U W

theorem sums_finiteDimensional (X Y : C.Sums) : FiniteDimensional ℂ (X ⟶ Y) :=
  Evaluation.Odd.Detectors.Envelope.finiteDimensional C.strs_finiteDimensional X Y

/-- Faithful positive traces on the finite sums of strings. -/
def sumsRowState (X : C.Sums) : C.sumsDagger.toComplexDagger.RowState X :=
  Evaluation.Odd.Detectors.Envelope.rowState C.strsDagger
    (Decision.Spaces.Sharp.symWordsRowState (LcObj.lcRowState C)) X

/-! ### The wires: ranges of projections on finite sums of strings -/

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

instance : (projectionProperty C.sumsDagger.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal C.sumsDagger

/-- **The wires of the calculus of lifts**: the ranges of the self-adjoint projections on the finite sums of strings
of lifts. -/
abbrev LcWire : Type 1 := DaggerKaroubi C.sumsDagger.toComplexDagger

/-- The adjoint on the wires. -/
def wireDagger : MonoidalDagger C.LcWire := DaggerKaroubi.monoidalDagger C.sumsDagger

/-- **The passages of the wires**: those of the finite sums of strings, cut to the ranges. -/
@[instance_reducible]
def wireSymmetric : SymmetricCategory C.LcWire :=
  letI := C.sumsSymmetric
  letI : SymmetricCategory (Karoubi C.Sums) := IdempotentCompletion.symmetric
  inferInstance

/-- **The passages of the wires are unitary.** -/
theorem wire_braiding_unitary (U V : C.LcWire) :
    letI := C.wireSymmetric
    C.wireDagger.adjoint (β_ U V).hom = (β_ U V).inv := by
  letI := C.sumsSymmetric
  letI : SymmetricCategory (Karoubi C.Sums) := IdempotentCompletion.symmetric
  exact Decision.Spaces.Fibres.range_braiding_unitary C.sumsDagger C.sums_braiding_unitary U V

/-- **The wires are closed under finite orthogonal sums.** -/
theorem wire_orthSums : HasOrthSums C.wireDagger := fun n B =>
  range_has_orth_sums C.sums_orthSums n B

/-- **The wires are closed under ranges of projections.** -/
theorem wire_ranges : HasProjectionRanges C.wireDagger.toComplexDagger := by
  intro X q idem sa
  have hidem : q.hom.f ≫ q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) idem
  have hsa : C.sumsDagger.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) sa
  let B : C.LcWire := ⟨⟨X.obj.X, q.hom.f, hidem⟩, hsa⟩
  refine ⟨B, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ?_, ?_⟩
  · change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p, hidem]
  · change X.obj.p ≫ q.hom.f ≫ q.hom.f = q.hom.f
    rw [hidem, Karoubi.p_comp]
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)

theorem wire_finiteDimensional (U V : C.LcWire) : FiniteDimensional ℂ (U ⟶ V) :=
  Decision.Spaces.Fibres.range_finiteDimensional C.sumsDagger.toComplexDagger C.sums_finiteDimensional U V

/-- Faithful positive traces on the wires. -/
def wireRowState (U : C.LcWire) : C.wireDagger.toComplexDagger.RowState U :=
  Decision.Spaces.Fibres.rangeRowState U (C.sumsRowState U.obj.X)

/-! ### The lifts as wires -/

/-- The finite sum with one summand, a one-lcLetter string. -/
abbrev sumsLetter (a : C.A.ι) : C.Sums := ⟨Unit, fun _ => Decision.Spaces.Word.letter a⟩

/-- **The wire of a lift**: the range of the identity on its one-lcLetter string. -/
def wireLetter (a : C.A.ι) : C.LcWire := ⟨(toKaroubi C.Sums).obj (C.sumsLetter a), C.sumsDagger.adjoint_id _⟩

/-- **A lifted map, as a map of wires.** -/
def wireGen {a b : C.A.ι} {f : Matrix (C.A.L b) (C.A.L a) ℂ} (hf : f ∈ C.gen a b) :
    C.wireLetter a ⟶ C.wireLetter b :=
  ObjectProperty.homMk ((toKaroubi C.Sums).map
    (fun (_ : Unit) (_ : Unit) => (LcObj.ofMor (C.genW f) (LcIsMor.gen hf) : C.lcLetter a ⟶ C.lcLetter b)))

theorem wireGen_entry {a b : C.A.ι} {f : Matrix (C.A.L b) (C.A.L a) ℂ} (hf : f ∈ C.gen a b) :
    (((C.wireGen hf).hom.f () () : C.lcLetter a ⟶ C.lcLetter b) : C.lcLetter a ⟶ C.lcLetter b).1 = C.genW f := rfl

/-- **The passage of the wires of two lifts is the passage `c_{a,b}`.** -/
theorem wire_braiding_letter (a b : C.A.ι) :
    letI := C.wireSymmetric
    (((β_ (C.wireLetter a) (C.wireLetter b)).hom.hom.f ((), ()) ((), ()) :
      C.lcLetter a ⊗ C.lcLetter b ⟶ C.lcLetter b ⊗ C.lcLetter a) : C.lcLetter a ⊗ C.lcLetter b ⟶ C.lcLetter b ⊗ C.lcLetter a).1 =
      C.crossW a b := by
  letI := C.strsSymmetric
  letI := C.sumsSymmetric
  letI : SymmetricCategory (Karoubi C.Sums) := IdempotentCompletion.symmetric
  change (((𝟙 (C.sumsLetter a) ⊗ₘ 𝟙 (C.sumsLetter b)) ≫ (β_ (C.sumsLetter a) (C.sumsLetter b)).hom)
    ((), ()) ((), ())).1 = _
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
  change ((braidingIso (C.sumsLetter a) (C.sumsLetter b)).hom ((), ()) ((), ())).1 = _
  rw [braidingIso_hom]
  erw [route_apply]
  change (C.lcHb a (C.lcLetter b)).1 = _
  rw [lcHb_letter]
  rfl

/-! ### The symmetric calculus -/

/-- **The lifts form a symmetric calculus** (Section 13.4): the wires (ranges of the self-adjoint projections on the
finite sums of strings of lifts) contain the empty string and are closed under strings (the monoidal structure), finite
orthogonal sums and ranges of projections; the maps between two wires form a finite-dimensional space, with a faithful
positive trace on the maps of each wire to itself; for any two wires the passage `P_{U,V}` satisfies
`P^* = P^{-1} = P_{V,U}`, passes a string one wire after the other in either argument, and commutes with all maps; the
passage of the wires of two lifts is `c_{a,b}`, and the lifted maps are maps of the calculus. -/
def IsSymmetricCalculus : Prop :=
  letI := C.wireSymmetric
  HasOrthSums C.wireDagger ∧ HasProjectionRanges C.wireDagger.toComplexDagger ∧
  (∀ U V : C.LcWire, FiniteDimensional ℂ (U ⟶ V)) ∧ Nonempty (∀ U : C.LcWire, C.wireDagger.toComplexDagger.RowState U) ∧
  (∀ U V : C.LcWire, C.wireDagger.adjoint (β_ U V).hom = (β_ U V).inv ∧ (β_ U V).inv = (β_ V U).hom) ∧
  (∀ U V W : C.LcWire, (β_ U (V ⊗ W)).hom =
    (α_ U V W).inv ≫ (β_ U V).hom ▷ W ≫ (α_ V U W).hom ≫ V ◁ (β_ U W).hom ≫ (α_ V W U).inv) ∧
  (∀ U V W : C.LcWire, (β_ (U ⊗ V) W).hom =
    (α_ U V W).hom ≫ U ◁ (β_ V W).hom ≫ (α_ U W V).inv ≫ (β_ U W).hom ▷ V ≫ (α_ W U V).hom) ∧
  (∀ {U U' : C.LcWire} (V : C.LcWire) (f : U ⟶ U'), f ▷ V ≫ (β_ U' V).hom = (β_ U V).hom ≫ V ◁ f) ∧
  (∀ (U : C.LcWire) {V V' : C.LcWire} (g : V ⟶ V'), U ◁ g ≫ (β_ U V').hom = (β_ U V).hom ≫ g ▷ U) ∧
  (∀ a b : C.A.ι, (((β_ (C.wireLetter a) (C.wireLetter b)).hom.hom.f ((), ()) ((), ()) :
      C.lcLetter a ⊗ C.lcLetter b ⟶ C.lcLetter b ⊗ C.lcLetter a) : C.lcLetter a ⊗ C.lcLetter b ⟶ C.lcLetter b ⊗ C.lcLetter a).1 =
      C.crossW a b) ∧
  (∀ (a b : C.A.ι) (f : Matrix (C.A.L b) (C.A.L a) ℂ), f ∈ C.gen a b →
    ∃ g : C.wireLetter a ⟶ C.wireLetter b, ((g.hom.f () () : C.lcLetter a ⟶ C.lcLetter b) : C.lcLetter a ⟶ C.lcLetter b).1 =
      C.genW f)

/-- **Lemma 15.49, the symmetric calculus**: the calculus of lifts is a symmetric calculus. -/
theorem isSymmetricCalculus : C.IsSymmetricCalculus := by
  letI := C.wireSymmetric
  refine ⟨C.wire_orthSums, C.wire_ranges, C.wire_finiteDimensional, ⟨C.wireRowState⟩,
    fun U V => ⟨C.wire_braiding_unitary U V, (SymmetricCategory.braiding_swap_eq_inv_braiding U V).symm⟩, fun U V W => BraidedCategory.braiding_tensor_right_hom U V W,
    fun U V W => BraidedCategory.braiding_tensor_left_hom U V W,
    fun {_ _} V f => BraidedCategory.braiding_naturality_left f V,
    fun U {_ _} g => BraidedCategory.braiding_naturality_right U g,
    C.wire_braiding_letter, fun a b f hf => ⟨C.wireGen hf, C.wireGen_entry hf⟩⟩

end LiftCalc

end SymPlGH.Paper.Section15Steps.LiftCalculus
