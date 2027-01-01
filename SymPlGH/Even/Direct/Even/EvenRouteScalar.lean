module

public import SymPlGH.Even.Direct.RecordCommonAssembly
public import SymPlGH.Statement.ScalarLedgerMapProgram
public import SymPlGH.Statement.CoefficientFieldEmbedding
public import SymPlGH.Problem.Fielded.FieldedLedgerOutput

/-!
# The scalar of the even route: field factor, correction ledger and the size of the value

Lemmas 14.34 and 14.38 (Section 14), Lemmas 14.37 and 14.38, Lemma 14.37 (the constants of the island owners), with
Lemma 17.29. The replay gives the outside factor in the
field `𝔽` of the datum and the scalar `c` as a ledger of `𝔽`; the record lives in `L`, reached by
`ι : 𝔽 → L`. The field factor of the route is `ι` applied to the outside factor, computed by the fixed
rational matrix of `ι` (`routeFactor`). The correction ledger is the image of `c` in the ledger of `L`
by a homomorphism `φ` with `S_D(φ l) = ι(l)` (the group S_D: `S_D` contains the fixed constants of which `c` is a
product), divided by the ledger of the scale of the expansion, the product of the island constants of
Lemma 14.37 (`routeCorrection`). Then the scalar identity of the route holds (`routeScalar_eq`), and the
value read in `L` has polynomial size, being a fixed rational-linear image of a value of polynomial size
in `𝔽` (`routeValueSize`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField

variable {q d : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {Prog : Type} {progBits : BitEncoding Prog}
  {L : ExactFieldPresentation}

/-- **The field factor of the route**: `ι` of the outside factor (Section 14), by the fixed rational
matrix of `ι` on coordinates. -/
def routeFactor (ι : D.presentation.field.K →ₐ[ℚ] L.K) (design : DirectDesign D (G := G) (k := k) d Prog progBits) :
    Program (Input D) L.K (InputBits D) (fieldBits L) :=
  (SymPlGH.Statement.rationalLinearProgram (Base D d) (L.toMatrixValuePresentation d) ι.toLinearMap).comp
    design.factor

/-- Running the program `routeFactor ι design` on `x` returns `ι (design.factor.run x)`. -/
@[simp] theorem routeFactor_run (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (design : DirectDesign D (G := G) (k := k) d Prog progBits) (x : Input D) :
    (routeFactor ι design).run x = ι (design.factor.run x) := rfl

variable {G' : Type} [CommGroup G'] [Fintype (CommGroup.torsion G')] {k' : ℕ}

/-- **The correction ledger of the route** (Lemmas 14.34, 14.37 and 14.38): the image of the replay ledger by
`φ`, divided by the ledger of the scale of the expansion. -/
def routeCorrection (design : DirectDesign D (G := G) (k := k) d Prog progBits)
    (φ : ScalarLedger G k →* ScalarLedger G' k')
    (scale : Program (Input D) (ScalarLedger G' k') (InputBits D) (scalarLedgerBits G' k')) :
    Program (Input D) (ScalarLedger G' k') (InputBits D) (scalarLedgerBits G' k') :=
  divideLedgerProgram.comp (((ledgerMapProgram φ).comp design.correctionAt).fanout scale)

/-- Running the program `routeCorrection design φ scale` on `x` returns `φ (design.replay.run x).2 /
scale.run x`. -/
@[simp] theorem routeCorrection_run (design : DirectDesign D (G := G) (k := k) d Prog progBits)
    (φ : ScalarLedger G k →* ScalarLedger G' k')
    (scale : Program (Input D) (ScalarLedger G' k') (InputBits D) (scalarLedgerBits G' k')) (x : Input D) :
    (routeCorrection design φ scale).run x = φ (design.replay.run x).2 / scale.run x := by
  simp [routeCorrection]

/-- **The scalar identity of the route** (Section 14): the outside factor times the replay ledger,
read in `L`, is the field factor times the correction ledger times the scale of the expansion. -/
theorem routeScalar_eq [NumberField (Fld D d)] [NumberField L.K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (Fld D d))))
    (embedding : ScalarLedger G k →* S.unit (Fld D d))
    (ι : D.presentation.field.K →ₐ[ℚ] L.K) (design : DirectDesign D (G := G) (k := k) d Prog progBits)
    (units : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 L.K)))
    (ledgerEmbedding : ScalarLedger G' k' →* units.unit L.K)
    (φ : ScalarLedger G k →* ScalarLedger G' k')
    (φ_val : ∀ l, ((ledgerEmbedding (φ l)).val : L.K) = ι ((embedding l).val : Fld D d))
    (scale : Program (Input D) (ScalarLedger G' k') (InputBits D) (scalarLedgerBits G' k'))
    (compileScale : Prog → L.K)
    (scale_val : ∀ x, compileScale (design.replay.run x).1 = ((ledgerEmbedding (scale.run x)).val : L.K))
    (x : Input D) :
    ι (design.factor.run x) * ι (ledgerValue S embedding (design.replay.run x).2) =
      (routeFactor ι design).run x * ((ledgerEmbedding ((routeCorrection design φ scale).run x)).val : L.K) *
        compileScale (design.replay.run x).1 := by
  rw [routeFactor_run, routeCorrection_run, scale_val, map_div]
  have hs : ((ledgerEmbedding (scale.run x)).val : L.K) ≠ 0 := Units.ne_zero _
  rw [mul_assoc, Subgroup.coe_div, Units.val_div_eq_div_val, div_mul_cancel₀ _ hs, φ_val]

/-- The fielded input underlying a connected input. -/
def routeInputProgram : Program (Input D) (FieldedInput D.presentation) (InputBits D) (fieldedInputBits D.presentation) :=
  (Program.eraseSubtype _ _).comp ((Program.eraseSubtype _ _).comp
    ((Program.eraseSubtype _ _).comp (Program.eraseSubtype _ _)))

/-- **The value read in `L` has polynomial size** Section 2, Lemma 14.38: the value in the field of the
datum has polynomial size, and `ι` is a fixed rational-linear map on coordinates. -/
theorem routeValueSize (ι : D.presentation.field.K →ₐ[ℚ] L.K) :
    PolynomialOutputSize (InputBits D) (fieldBits L)
      (fun x : Input D => ι (fieldedValue D.presentation x.val.val.val.val)) :=
  (SymPlGH.Statement.rationalLinearProgram (Base D 0) (L.toMatrixValuePresentation 0) ι.toLinearMap).outputSize.comp
    ((fieldedValue_coordinateOutputSize (d := 0) D.presentation).comp (routeInputProgram (D := D)).outputSize)

end SymPlGH.Record.Direct
