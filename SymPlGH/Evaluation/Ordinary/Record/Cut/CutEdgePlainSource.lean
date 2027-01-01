module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgePlain
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgeCoupon
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineFields
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceRead
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSourceDualVac
public import SymPlGH.Evaluation.Ordinary.Palette.StateVacPin
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The source facts of the edge at the cut in the plain case from the reading

Lemmas 17.20 and 17.27.

Let the matrix units `f` of the neutral algebra be states with coordinates `cc` in orthonormal points `u` of the
strand, the coordinates having a left inverse `D`, the points passing the crossings literally, and the vacuum pin
reading as the projection onto the points. At the cut the edge of an odd letter reads as a multiple `s U` of the edge
of the odd strand in the range of its letter (`cutEdgeP_eq_smul`), and the units are the actions of the states
through the same range (`cutLetterUnitL_oddAt`, `cutLetterUnitR_oddAt`).

* `U* U = U U* = P` on the read projection (`cutEdgeRange_comp_adjoint`, `cutEdgeRange_adjoint_comp`), so on the fibre
  `E* E = E E* = |s|² P` or `E = 0`.
* The right action of a state passes the edge as the left action of its image under `Ψ`, and the left action as the
  right action of its image under `Φ` (`splitActX_comp_edgeReadX`, `leftActX_comp_edgeReadX`); `Ψ` and `Φ` keep the
  vacuum (`psiH_vacuum`, `phiUH_vacuum`), so the images are combinations of the units with closed scalars as
  coefficients (`expand_of_range`), which act on the fibre at `(a, c)` by their values at `a` on the left and at `c`
  on the right (`fibreMor_comp_lact`, `fibreMor_comp_ract`).

These are the source facts of the edge in the plain case (`cutEdgeSourceP_of_reading`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits cutReadProj PointsOrth
  PointsPass)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

/-! ## The units and the edge through the range of a letter -/

section Range

variable (f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA))

/-- The left units on an odd letter are the left actions through the range of the letter. -/
theorem cutLetterUnitL_oddAt (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitL pd Rd f (some c) i p q =
      cutInclAt pd Rd c _ hc ≫ Palette.leftActX (PD) (PW) Rd o (f i p q) ≫ cutOutAt pd Rd c _ hc := by
  subst hc
  rfl

/-- The right units on an odd letter are the right actions through the range of the letter. -/
theorem cutLetterUnitR_oddAt (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o) (i : Blk) (p q : Fin B) :
    cutLetterUnitR pd Rd f (some c) i p q =
      cutInclAt pd Rd c _ hc ≫ Palette.splitActX (PD) (PW) Rd o (f i p q) ≫ cutOutAt pd Rd c _ hc := by
  subst hc
  rfl

variable (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o)

/-- The adjoint of the inclusion of the range of a letter is its projection. -/
theorem adjoint_cutInclAt :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutInclAt pd Rd c _ hc) = cutOutAt pd Rd c _ hc := by
  subst hc
  exact Rd.adjoint_rangeIncl (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _

/-- The adjoint of the projection onto the range of a letter is its inclusion. -/
theorem cutOutAt_adjoint :
    (DaggerKaroubi.monoidalDagger d).adjoint (cutOutAt pd Rd c _ hc) = cutInclAt pd Rd c _ hc := by
  subst hc
  exact Rd.adjoint_rangeOut (Palette.stateZRealization (PD) (PW) pd.Z) (Palette.stateZRealization_expands pd.Z) _

/-- **The edge in the range of an odd letter is an isometry onto the read projection**: `U U* = P`. -/
theorem cutEdgeRange_comp_adjoint :
    (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) ≫
        (DaggerKaroubi.monoidalDagger d).adjoint
          (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) =
      cutInclAt pd Rd c _ hc ≫ (Palette.pairOpenR (PD) (PW) Rd o ≫ Palette.pairCloseR (PD) (PW) Rd o) ≫
        cutOutAt pd Rd c _ hc := by
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutInclAt,
    cutOutAt_adjoint]
  simp only [Category.assoc]
  rw [reassoc_of% (cutOutAt_inclAt pd Rd c _ hc), reassoc_of% (Palette.edgeReadX_comp_adjoint (PD) (PW) Rd o)]

/-- **The edge in the range of an odd letter is a coisometry onto the read projection**: `U* U = P`. -/
theorem cutEdgeRange_adjoint_comp :
    (DaggerKaroubi.monoidalDagger d).adjoint
        (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) ≫
        (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) =
      cutInclAt pd Rd c _ hc ≫ (Palette.pairOpenR (PD) (PW) Rd o ≫ Palette.pairCloseR (PD) (PW) Rd o) ≫
        cutOutAt pd Rd c _ hc := by
  rw [(DaggerKaroubi.monoidalDagger d).adjoint_comp, (DaggerKaroubi.monoidalDagger d).adjoint_comp, adjoint_cutInclAt,
    cutOutAt_adjoint]
  simp only [Category.assoc]
  rw [reassoc_of% (cutOutAt_inclAt pd Rd c _ hc), reassoc_of% (Palette.adjoint_comp_edgeReadX (PD) (PW) Rd o)]

variable (Q₀ : (statePalette (PD) (PW)).homSpan αA αA) (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)

include hQ in
/-- **The right action of a state passes the edge in the range of an odd letter as the left action of its image
under `Ψ`.** -/
theorem cutRange_splitAct_edge (x : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA) (hxQ : x ≫ Rd.G Q₀ = x)
    (hpass : Rd.PointPasses x
      (Rd.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (cutInclAt pd Rd c _ hc ≫ Palette.splitActX (PD) (PW) Rd o x ≫ cutOutAt pd Rd c _ hc) ≫
        (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) =
      (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) ≫
        (cutInclAt pd Rd c _ hc ≫ Palette.leftActX (PD) (PW) Rd o (x ≫ Rd.G (Palette.psiH (PD) (PW) o)) ≫
          cutOutAt pd Rd c _ hc) := by
  simp only [Category.assoc]
  rw [reassoc_of% (cutOutAt_inclAt pd Rd c _ hc), reassoc_of% (cutOutAt_inclAt pd Rd c _ hc),
    reassoc_of% (Palette.splitActX_comp_edgeReadX (PD) (PW) Rd o Q₀ hQ x hxQ hpass)]

include hQ in
/-- **The left action of a state passes the edge in the range of an odd letter as the right action of its image
under `Φ`.** -/
theorem cutRange_leftAct_edge (x : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA) (hxQ : x ≫ Rd.G Q₀ = x)
    (hpass : Rd.PointPasses x
      (Rd.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (cutInclAt pd Rd c _ hc ≫ Palette.leftActX (PD) (PW) Rd o x ≫ cutOutAt pd Rd c _ hc) ≫
        (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) =
      (cutInclAt pd Rd c _ hc ≫ Palette.edgeReadX (PD) (PW) Rd o ≫ cutOutAt pd Rd c _ hc) ≫
        (cutInclAt pd Rd c _ hc ≫ Palette.splitActX (PD) (PW) Rd o (x ≫ Rd.G (Palette.phiUH (PD) (PW) o)) ≫
          cutOutAt pd Rd c _ hc) := by
  simp only [Category.assoc]
  rw [reassoc_of% (cutOutAt_inclAt pd Rd c _ hc), reassoc_of% (cutOutAt_inclAt pd Rd c _ hc),
    reassoc_of% (Palette.leftActX_comp_edgeReadX (PD) (PW) Rd o Q₀ hQ x hxQ hpass)]

end Range

/-! ## The images of the units on the fibre -/

section Expand

variable {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA)}
  (cc : Blk × Fin B × Fin B → Fin k → ℂ) {D : Fin k → Blk × Fin B × Fin B → ℂ}
  (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  (o : Bool) (c : CompiledLetter Lf.period) (hc : c = .odd o)

include hDM in
/-- **The left action of a state in the range of the points, on the fibre at `(a, b)`**, is the combination of the
left actions of the states with coordinates `cc` by the values at `a` of its coefficients. -/
theorem fibre_leftAct_expand {z : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA} (hz : z ≫ pointsProj dK u = z)
    (a b : Lab) :
    (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd c _ hc ≫ Palette.leftActX (PD) (PW) Rd o z ≫ cutOutAt pd Rd c _ hc) a b =
      repU (fun j r s => (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd c _ hc ≫ Palette.leftActX (PD) (PW) Rd o (coordPt u (cc (j, r, s))) ≫
          cutOutAt pd Rd c _ hc) a b)
        (fun j => Matrix.of fun r s => Palette.evL dK Pl a (Palette.stateCoeff Rd u D z (j, r, s))) := by
  conv_lhs => rw [Palette.expand_of_range cc D hDM hz]
  rw [Palette.leftActX_sum, Preadditive.sum_comp, Preadditive.comp_sum, GeneratedReading.fibreMor_sum, repU_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Palette.leftActX_scalar, Category.assoc, lact_sandwich, Palette.fibreMor_comp_lact]
  simp only [Matrix.of_apply]

include hDM in
/-- **The right action of a state in the range of the points, on the fibre at `(a, b)`**, is the combination of the
right actions of the states with coordinates `cc` by the values at `b` of its coefficients. -/
theorem fibre_splitAct_expand {z : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA} (hz : z ≫ pointsProj dK u = z)
    (a b : Lab) :
    (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd c _ hc ≫ Palette.splitActX (PD) (PW) Rd o z ≫ cutOutAt pd Rd c _ hc) a b =
      repU (fun j r s => (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd c _ hc ≫ Palette.splitActX (PD) (PW) Rd o (coordPt u (cc (j, r, s))) ≫
          cutOutAt pd Rd c _ hc) a b)
        (fun j => Matrix.of fun r s => Palette.evL dK Pl b (Palette.stateCoeff Rd u D z (j, r, s))) := by
  conv_lhs => rw [Palette.expand_of_range cc D hDM hz]
  rw [Palette.splitActX_sum, Preadditive.sum_comp, Preadditive.comp_sum, GeneratedReading.fibreMor_sum, repU_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Palette.splitActX_scalar, Category.assoc, ract_sandwich, Palette.fibreMor_comp_ract]
  simp only [Matrix.of_apply]

end Expand

/-! ## The edge on the fibre -/

section FibreEdge

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}

set_option hygiene false in
local notation "Ec" o => (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫ Palette.edgeReadX (PD) (PW) Rd o ≫
  cutOutAt pd Rd _ _ (cutL_eq (.odd o)))

/-- The fibre of the adjoint edge times the edge is the fibre of the pair projection. -/
theorem cutEdgeFibre_adj_mul (o : Bool) (a c : Lab) :
    ((cutReadingB pd Rd).fibreMor Pl (Ec o) a c)ᴴ * (cutReadingB pd Rd).fibreMor Pl (Ec o) a c =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        (Palette.pairOpenR (PD) (PW) Rd o ≫ Palette.pairCloseR (PD) (PW) Rd o) ≫
          cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c := by
  rw [← GeneratedReading.fibreMor_adjoint, ← GeneratedReading.fibreMor_comp, cutEdgeRange_comp_adjoint]

/-- The fibre of the edge times its adjoint is the fibre of the pair projection. -/
theorem cutEdgeFibre_mul_adj (o : Bool) (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (Ec o) a c * ((cutReadingB pd Rd).fibreMor Pl (Ec o) a c)ᴴ =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        (Palette.pairOpenR (PD) (PW) Rd o ≫ Palette.pairCloseR (PD) (PW) Rd o) ≫
          cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c := by
  rw [← GeneratedReading.fibreMor_adjoint, ← GeneratedReading.fibreMor_comp, cutEdgeRange_adjoint_comp]

variable (o : Bool) (Q₀ : (statePalette (PD) (PW)).homSpan αA αA)
  (hQ : Palette.hostA (PD) (PW) Q₀ = (PD).atoms.P (PD).atoms.vac)
  (x : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA) (hxQ : x ≫ Rd.G Q₀ = x)
  (hpass : Rd.PointPasses x
    (Rd.G (Palette.stateLetterCross (PD) (PW) (some CompiledLetter.even) (some (CompiledLetter.odd o)))))

include hQ hxQ hpass in
/-- The fibre of the edge intertwines the split actions on the two sides. -/
theorem cutEdgeFibre_splitAct (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (Ec o) a c * (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫ Palette.splitActX (PD) (PW) Rd o x ≫
          cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.leftActX (PD) (PW) Rd o (x ≫ Rd.G (Palette.psiH (PD) (PW) o)) ≫
            cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c *
        (cutReadingB pd Rd).fibreMor Pl (Ec o) a c := by
  rw [← GeneratedReading.fibreMor_comp, ← GeneratedReading.fibreMor_comp,
    cutRange_splitAct_edge o _ (cutL_eq (.odd o)) Q₀ hQ x hxQ hpass]

include hQ hxQ hpass in
/-- The fibre of the edge intertwines the left actions on the two sides. -/
theorem cutEdgeFibre_leftAct (a c : Lab) :
    (cutReadingB pd Rd).fibreMor Pl (Ec o) a c * (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫ Palette.leftActX (PD) (PW) Rd o x ≫
          cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.splitActX (PD) (PW) Rd o (x ≫ Rd.G (Palette.phiUH (PD) (PW) o)) ≫
            cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c *
        (cutReadingB pd Rd).fibreMor Pl (Ec o) a c := by
  rw [← GeneratedReading.fibreMor_comp, ← GeneratedReading.fibreMor_comp,
    cutRange_leftAct_edge o _ (cutL_eq (.odd o)) Q₀ hQ x hxQ hpass]

end FibreEdge

/-! ## The source facts -/

/-- A family at transposed indices is represented by the transposed coefficients. -/
theorem repU_transpose {n : Type} [Fintype n] (F : Blk → Fin B → Fin B → Matrix n n ℂ) (K : BlockAlg Blk B) :
    repU (fun j r s => F j s r) K = repU F (fun j => (K j)ᵀ) := by
  simp only [repU_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

/-- A multiple of an intertwiner intertwines. -/
theorem smul_mul_comm_of {n : Type} [Fintype n] (s : ℂ) (U X Y : Matrix n n ℂ) (h : U * X = Y * U) :
    (s • U) * X = Y * (s • U) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, h]

/-- A multiple of a matrix with `Uᴴ U = P` has `(s U)ᴴ (s U) = |s|² P`. -/
theorem smul_conjTranspose_mul_smul {n : Type} [Fintype n] (s : ℂ) (U Pm : Matrix n n ℂ) (h : Uᴴ * U = Pm) :
    (s • U)ᴴ * (s • U) = (star s * s) • Pm := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h]

/-- A multiple of a matrix with `U Uᴴ = P` has `(s U) (s U)ᴴ = |s|² P`. -/
theorem smul_mul_conjTranspose_smul {n : Type} [Fintype n] (s : ℂ) (U Pm : Matrix n n ℂ) (h : U * Uᴴ = Pm) :
    (s • U) * (s • U)ᴴ = (star s * s) • Pm := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, mul_comm]

section Source

variable {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA)}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
  (horth : PointsOrth Rd u) (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hpass : PointsPass Rd u)
  (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA,
    a ≫ Rd.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK u)
  (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))

open scoped Notation.fc

include horth hvp in
/-- A state with coordinates in the points is fixed by the vacuum pin. -/
theorem coordPt_comp_vacPin (x : Fin k → ℂ) : coordPt u x ≫ Rd.G (Palette.stateVacPin (PD) (PW)) = coordPt u x := by
  rw [hvp (coordPt u x)]
  exact coordPt_comp_pointsProj horth x

include horth hvp in
/-- **`Ψ` keeps the states with coordinates in the points in the range of the points.** -/
theorem psiH_coordPt_range (o : Bool) (x : Fin k → ℂ) :
    (coordPt u x ≫ Rd.G (Palette.psiH (PD) (PW) o)) ≫ pointsProj dK u =
      coordPt u x ≫ Rd.G (Palette.psiH (PD) (PW) o) := by
  have h := congrArg Rd.G (Palette.psiH_vacuum (PD) o (Palette.stateVacPin (PD) (PW))
    (Palette.stateVacPin_host (PD) (PW)))
  rw [Rd.G_comp, Rd.G_comp, Rd.G_comp] at h
  rw [← hvp, Category.assoc]
  conv_lhs => rw [← coordPt_comp_vacPin horth hvp x, Category.assoc, h]
  rw [← Category.assoc, coordPt_comp_vacPin horth hvp x]

include horth hvp in
/-- **`Φ` keeps the states with coordinates in the points in the range of the points.** -/
theorem phiUH_coordPt_range (o : Bool) (x : Fin k → ℂ) :
    (coordPt u x ≫ Rd.G (Palette.phiUH (PD) (PW) o)) ≫ pointsProj dK u =
      coordPt u x ≫ Rd.G (Palette.phiUH (PD) (PW) o) := by
  have h := congrArg Rd.G (Palette.phiUH_vacuum (PD) o (Palette.stateVacPin (PD) (PW))
    (Palette.stateVacPin_host (PD) (PW)))
  rw [Rd.G_comp, Rd.G_comp, Rd.G_comp] at h
  rw [← hvp, Category.assoc]
  conv_lhs => rw [← coordPt_comp_vacPin horth hvp x, Category.assoc, h]
  rw [← Category.assoc, coordPt_comp_vacPin horth hvp x]

variable (T) in
/-- **The edge of an odd letter on its fibre is a multiple of the edge of the odd strand in the range of the
letter.** -/
theorem cutEdgeP_eq_smul {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) :
    ∃ s : ℂ, ∀ a c : Lab, cutEdgeP pd Rd Pl T Rf o h a c =
      s • (cutReadingB pd Rd).fibreMor Pl
        (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫ Palette.edgeReadX (PD) (PW) Rd o ≫
          cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c := by
  obtain ⟨s, hs⟩ := cutReadingB_G_edgeLetter pd Rd T Rf o h
  refine ⟨s, fun a c => ?_⟩
  change (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G (edgeLetter (pd := pd) T Rf o h)) a c = _
  erw [hs, GeneratedReading.fibreMor_smul]
  rfl

include hRP in
/-- The read projection of an odd letter on its fibre through the range of the letter. -/
theorem cutPXP_eq (o : Bool) (a b : Lab) :
    cutPXP pd Rd Pl o a b = (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
      (Palette.pairOpenR (PD) (PW) Rd o ≫ Palette.pairCloseR (PD) (PW) Rd o) ≫
        cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a b := by
  change (cutReadingB pd Rd).fibreMor Pl ((cutReadingB pd Rd).G (cutRPX pd o)) a b = _
  rw [G_cutRPX pd Rd hRP o]

include horth hDM hpass hvp hRP in
/-- **The source facts of the edge in the plain case at a reading** (Lemma 17.20): for matrix units with
coordinates in orthonormal points passing the crossings literally, the coordinates having a left inverse, and the
vacuum pin reading as the projection onto the points. -/
theorem cutEdgeSourceP_of_reading :
    CutEdgeSourceP pd Rd (fun i p q => coordPt u (cc (i, p, q))) Pl T where
  unitary Rf o h a c := by
    obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
    by_cases h0 : s = 0
    · left
      rw [hs a c, h0]
      exact zero_smul _ _
    · right
      have e₁ := cutEdgeFibre_adj_mul (pd := pd) (Rd := Rd) (Pl := Pl) o a c
      have e₂ := cutEdgeFibre_mul_adj (pd := pd) (Rd := Rd) (Pl := Pl) o a c
      refine ⟨star s * s, ?_, ?_, mul_ne_zero (star_ne_zero.mpr h0) h0, by rw [star_mul, star_star]⟩
      · rw [hs a c, cutPXP_eq hRP]
        exact smul_conjTranspose_mul_smul s _ _ e₁
      · rw [hs a c, cutPXP_eq hRP]
        exact smul_mul_conjTranspose_smul s _ _ e₂
  right Rf o h a c i p q := by
    obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
    have hR : cutRuP pd Rd (fun i p q => coordPt u (cc (i, p, q))) Pl o a c i p q =
        (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.splitActX (PD) (PW) Rd o (coordPt u (cc (i, q, p))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c :=
      congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g a c)
        (cutLetterUnitR_oddAt (fun i p q => coordPt u (cc (i, p, q))) o _ (cutL_eq (.odd o)) i q p)
    have hL : (fun j r s' => (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.leftActX (PD) (PW) Rd o (coordPt u (cc (j, r, s'))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c) =
        cutLuP pd Rd (fun i p q => coordPt u (cc (i, p, q))) Pl o a c :=
      funext fun j => funext fun r => funext fun s' => (congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g a c)
        (cutLetterUnitL_oddAt (fun i p q => coordPt u (cc (i, p, q))) o _ (cutL_eq (.odd o)) j r s')).symm
    have key := cutEdgeFibre_splitAct (pd := pd) (Rd := Rd) (Pl := Pl) o (Palette.stateVacPin (PD) (PW))
      (Palette.stateVacPin_host (PD) (PW)) _ (coordPt_comp_vacPin horth hvp (cc (i, q, p)))
      (Palette.coordPt_passes hpass _ (some (.odd o))) a c
    rw [fibre_leftAct_expand cc hDM Pl o _ (cutL_eq (.odd o)) (psiH_coordPt_range horth hvp o _) a c, hL] at key
    exact ⟨_, by rw [hs a c, hR]; exact smul_mul_comm_of s _ _ _ key⟩
  left Rf o h a c i p q := by
    obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
    have hR : cutLuP pd Rd (fun i p q => coordPt u (cc (i, p, q))) Pl o a c i p q =
        (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.leftActX (PD) (PW) Rd o (coordPt u (cc (i, p, q))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c :=
      congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g a c)
        (cutLetterUnitL_oddAt (fun i p q => coordPt u (cc (i, p, q))) o _ (cutL_eq (.odd o)) i p q)
    have hL : (fun j r s' => (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
          Palette.splitActX (PD) (PW) Rd o (coordPt u (cc (j, r, s'))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) a c) =
        fun j r s' => cutRuP pd Rd (fun i p q => coordPt u (cc (i, p, q))) Pl o a c j s' r :=
      funext fun j => funext fun r => funext fun s' => (congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g a c)
        (cutLetterUnitR_oddAt (fun i p q => coordPt u (cc (i, p, q))) o _ (cutL_eq (.odd o)) j r s')).symm
    have key := cutEdgeFibre_leftAct (pd := pd) (Rd := Rd) (Pl := Pl) o (Palette.stateVacPin (PD) (PW))
      (Palette.stateVacPin_host (PD) (PW)) _ (coordPt_comp_vacPin horth hvp (cc (i, p, q)))
      (Palette.coordPt_passes hpass _ (some (.odd o))) a c
    rw [fibre_splitAct_expand cc hDM Pl o _ (cutL_eq (.odd o)) (phiUH_coordPt_range horth hvp o _) a c, hL] at key
    exact ⟨_, by
      rw [hs a c, hR]
      exact smul_mul_comm_of s _ _ _ (key.trans (congrArg (· * _) (repU_transpose _ _)))⟩

include horth hDM hpass hvp hRP in
/-- **The source facts of the edge in the plain case for matrix units with coordinates in the points.** -/
theorem cutEdgeSourceP_of_coords {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA)}
    (hfc : ∀ i p q, f i p q = coordPt u (cc (i, p, q))) : CutEdgeSourceP pd Rd f Pl T := by
  have e : f = fun i p q => coordPt u (cc (i, p, q)) := funext fun i => funext fun p => funext fun q => hfc i p q
  subst e
  exact cutEdgeSourceP_of_reading horth hDM hpass hvp hRP

end Source

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
