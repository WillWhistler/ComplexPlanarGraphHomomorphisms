module

public import SymPlGH.Paper.Section17StepsCoordsAtCut
public import SymPlGH.Paper.Section17CoordsJuxtapositionOddCut
public import SymPlGH.Paper.Section17CoordsPassageGradeZero
public import SymPlGH.Paper.Section17HiddenStructureLabels
public import SymPlGH.Evaluation.Symmetric.OrbitCutPoints
public import SymPlGH.Evaluation.Symmetric.OrbitCutTransparentScalar
public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlphaUnits

/-!
# Lemma 17.17 (the coordinates are matrices)

The closed diagrams at the face labels, for (CR3): in the pointed cut category of a selected orbit, the face labels
are the roster cuts (and, with the odd generator, the pairs of roster cuts with the exponent of the fermion). A closed
diagram `ϑ` of the completion acts on the roster cut of left point `a • χ` by the number `χ(α_a⁻¹(ϑ))`
(`evL_roster_cutClosed_alpha`), its value at the face label; it does not depend on the element `a` of the coset
(`closedValue_coset`); a number is read as that number (`evL_roster_cutClosed_smul`). The coordinates of a closed
scalar at two face labels are its value at the left label times the identity (`fibreMor_lact`).

`lemma_17_17` states the lemma, every clause, in the coordinates of the fibre over the pairs at the fermionic cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary

section ClosedValue

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "J" => completedOrbitIdeal N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "act" => completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso
local notation "chart" => completedOrbitUnitPointChart N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "Lq" => completedOrbitCutLabels N S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point
local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

/-- The closed diagrams of the completion form a commutative C⋆-algebra. -/
local instance coordsLemmaUnitAlgebra : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

/-- **The closed diagram `ϑ` of the completion in the pointed cut category.** -/
def cutClosed (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) : 𝟙_ (OC) ⟶ 𝟙_ (OC) :=
  ObjectProperty.homMk (⟨(q).map θ, by
    change 𝟙 _ ≫ (q).map θ ≫ 𝟙 _ = (q).map θ
    rw [Category.id_comp, Category.comp_id]⟩ : (𝟙_ (OC)).obj ⟶ (𝟙_ (OC)).obj)

/-- **The left point of a roster cut**, a character in the orbit of `χ`. -/
def rosterLeftPoint (r : OrbitRoster S) : completedUnitSpectrum N :=
  letI := S.finiteLabels
  letI := (act)
  ((show (Lq).ArrowRoster (chart) from r).1.as.val : completedUnitSpectrum N)

/-- The left point of a roster cut lies in the orbit of `χ`. -/
theorem rosterLeftPoint_mem (r : OrbitRoster S) :
    letI := (act)
    ∃ a : Ab, rosterLeftPoint S r = a • S.point := by
  let := S.finiteLabels
  let := (act)
  obtain ⟨a, ha⟩ := ((show (Lq).ArrowRoster (chart) from r).1.as.val).2
  exact ⟨a, ha.symm⟩

/-- **The value of a closed diagram at a roster cut** is its value at the left point of the cut. -/
theorem evL_roster_cutClosed
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : OrbitRoster S) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    Palette.evL (DOC) (orbitRosterPointed S squares) r (cutClosed S θ) =
      completedUnitSpectrumChart N θ (rosterLeftPoint S r) := by
  letI := S.finiteLabels
  letI := (act)
  have h := rosterCut_leftUnit S squares r (cutClosed S θ)
  have e : Palette.evL (DOC) (orbitRosterPointed S squares) r (cutClosed S θ) =
      orbitCutRead S (cutClosed S θ) (show (Lq).ArrowRoster (chart) from r).1.as.val :=
    PointedLabels.coeff_eq _ r h
  rw [e]
  exact completedOrbitUnitRead_map N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
    S.labels.tensorIso S.point θ _

/-- `α_a⁻¹(ϑ)` is the transport of `ϑ` along the inverse of the simple wire of `a`. -/
theorem hiddenAutomorphism_symm_asHom (a : Ab) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom =
      unitTransportLinear (S.labels.inverse a) θ :=
  rfl

/-- `χ(α_a⁻¹(ϑ))` is the value of `ϑ` at `a • χ`. -/
theorem chart_hiddenAutomorphism_symm (a : Ab) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    letI := (act)
    completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom
      S.point = completedUnitSpectrumChart N θ (a • S.point) := by
  rw [hiddenAutomorphism_symm_asHom]
  exact completedOrbit_chart_transport S a θ S.point

/-- **The value at the face label**: at a roster cut of left point `a • χ` a closed diagram `ϑ` acts by
`χ(α_a⁻¹(ϑ))`. -/
theorem evL_roster_cutClosed_alpha
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : OrbitRoster S) (a : Ab) (ha : letI := (act); rosterLeftPoint S r = a • S.point)
    (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    Palette.evL (DOC) (orbitRosterPointed S squares) r (cutClosed S θ) =
      completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom
        S.point := by
  letI := (act)
  rw [evL_roster_cutClosed, ha, chart_hiddenAutomorphism_symm]

/-- **The value does not depend on the element chosen in the coset.** -/
theorem closedValue_coset (a a' : Ab) (h : letI := (act); a • S.point = a' • S.point)
    (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom
        S.point =
      completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a').symm (End.of θ)).asHom
        S.point := by
  letI := (act)
  rw [chart_hiddenAutomorphism_symm, chart_hiddenAutomorphism_symm, h]

/-- **A number is read as that number** at every roster cut. -/
theorem evL_roster_cutClosed_smul
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (r : OrbitRoster S) (z : ℂ) :
    Palette.evL (DOC) (orbitRosterPointed S squares) r (cutClosed S (z • 𝟙 (𝟙_ N.Completed))) = z := by
  rw [evL_roster_cutClosed, map_smul, completedUnitSpectrumChart_id]
  simp

/-- **The value at a face label of the fermionic cut** (a pair of roster cuts with the exponent of the fermion) is
the value at the roster cut it names. -/
theorem evL_fermionLabels_cutClosed
    {squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}
    (cf : CutFermion S squares) (ℓ : cf.Pairs × Bool) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    Palette.evL (DOC) cf.labels ℓ (cutClosed S θ) =
      completedUnitSpectrumChart N θ
        (rosterLeftPoint S ((orbitRosterPointed S squares).fermionSplit cf.square cf.free ℓ)) :=
  evL_roster_cutClosed S squares _ θ

end ClosedValue

section ClosedScalars

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab) {L' : Type} {F : Alphabet L'}
  (R' : GeneratedReading d F)

/-- **The coordinates of a closed scalar** `κ` acting on a word, between two labels `a` and `b`, are its value at
`a` times the identity. -/
theorem fibreMor_lact (X : Word L') (κ : 𝟙_ Q ⟶ 𝟙_ Q) (a b : Lab) :
    R'.fibreMor Pl (Palette.lact κ (R'.w X)) a b = Palette.evL d Pl a κ • 1 := by
  have h := Palette.fibreMor_comp_lact Pl R' (𝟙 (R'.w X)) κ a b
  rw [Category.id_comp, GeneratedReading.fibreMor_id] at h
  exact h

end ClosedScalars

/-! ## The clauses -/

section CutClause

open SymPlGH.Paper.EdgeMirrorCut SymPlGH.Paper.CoordsMatrices SymPlGH.Paper.Section17Steps SymPlGH.Paper.EdgeCut
open SymPlGH.Evaluation.Parity Word
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.group
  SymPlGH.Evaluation.Symmetric.CodeOpeningData.OpenedGrades.fintype

/-- **Lemma 17.17 at every fermionic cut**: at every presentation with a nonzero moment at an odd degree and at the
quantifiers of `CutFermionSharedG`, the shared data of the records exist with, in the coordinates of the fibre over
the pairs (even and odd parts): every coordinate space of finite dimension; the coordinate space of the part of grade
`t` of the colour wire between `a` and `c` zero unless `c = g_t · a`; (CR1) composition and adjoints, (CR2) `J`
unitary carrying tensor products of coordinates to the coordinates of tensor products, (CR3) the coordinate space of
the empty word `ℂ` at equal face labels and zero otherwise with closed diagrams of the calculus of the problem read as
their numbers, (CR4) injectivity; the coordinate space of the wire `A₀` of grade zero between two different face labels
zero, and (CR5′) the coordinates of the passage of `A₀` through every letter the signed exchange; and the odd generator:
no even part, zero between different face labels, spanned between `b` and `b` by the unit vector `o_b`, with the
passage (17.odd-passage). -/
def CoordsCutClause : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period],
    CutFermionSharedG (Φ := liftTypedFamily Lf (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).hdiag
        (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).scale (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀).frt)
      (Kin := SymPlGH.Evaluation.Ordinary.Palette.liftFamilyInput (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀))
      (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)
      (@CoordsFull q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _)

theorem coordsCutClause : CoordsCutClause := fun Lf hdiag scale frt _ hr₀ hrh₀ hW₀ _ =>
  coords_full_at Lf hdiag scale frt hr₀ hrh₀ hW₀

end CutClause

section JuxtapositionClause

open SymPlGH.Evaluation.Ordinary Word OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-- **(CR2) with the odd generator** in a regular fibre with the move of the fermion: `J` is a unitary from
`⊕_b C_{a,b}(Y) ⊗ C_{b,c}(Y')` onto `C_{a,c}(Y Y')`; on `t ⊗ t'` it is `(1 ⊗ t') t` after the move of the wire `f^s`
of `t` through the second word, the two wires `f` contracted by the square of the fermion when both are odd; it carries
the tensor product of the coordinates of `f` and `f'` to the coordinates of `f ⊗ f'`; it multiplies parities; and the
two ways of reading a string of three words agree. -/
def FermionJuxtaposition {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (R : RegularFermionFibre F J₀) : Prop :=
  (∀ (X Y : Word L) (a c : J₀),
      (R.fermionJ X Y a c)ᴴ * R.fermionJ X Y a c = 1 ∧ R.fermionJ X Y a c * (R.fermionJ X Y a c)ᴴ = 1) ∧
    (∀ (X Y : Word L) (a b c : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) (u : Bool),
      (fun o => (R.fermionJ X Y a c *ᵥ relTensorVec b x y) ⟨u, o⟩) =
        ∑ s : Bool, R.J X Y (a, false) (c, u) *ᵥ
          relTensorVec (I₁ := fun bs => R.Idx X (a, false) bs) (I₂ := fun bs => R.Idx Y bs (c, u))
            (b, s) (fun i => x ⟨s, i⟩) (fun j => (R.moveBy Y c (b, s) *ᵥ y) ⟨u, j⟩)) ∧
    (∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : J₀)
      (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ),
      R.fermionMap ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
        R.fermionJ X' Y' a c *ᵥ relTensorVec b (R.fermionMap f a b *ᵥ x) (R.fermionMap g b c *ᵥ y)) ∧
    (∀ (X Y : Word L) (a c b : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ) (s t : ℂ),
      R.fermionParity X a b *ᵥ x = s • x → R.fermionParity Y b c *ᵥ y = t • y →
      R.fermionParity (.tensor X Y) a c *ᵥ (R.fermionJ X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.fermionJ X Y a c *ᵥ relTensorVec b x y)) ∧
    (∀ (X Y Z : Word L) (a b c d : J₀) (x : R.fermionIdx X a b → ℂ) (y : R.fermionIdx Y b c → ℂ)
      (z : R.fermionIdx Z c d → ℂ),
      R.fermionMap ⟨ofEquiv (Equiv.prodAssoc (Index F.dim X) (Index F.dim Y) (Index F.dim Z)),
          F.read_mem (.assoc X Y Z)⟩ a d *ᵥ
        (R.fermionJ (.tensor X Y) Z a d *ᵥ relTensorVec c (R.fermionJ X Y a c *ᵥ relTensorVec b x y) z) =
        R.fermionJ X (.tensor Y Z) a d *ᵥ relTensorVec b x (R.fermionJ Y Z b d *ᵥ relTensorVec c y z))

theorem fermionJuxtaposition {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
    (R : RegularFermionFibre F J₀) : FermionJuxtaposition R :=
  fermion_coords_juxtaposition R

end JuxtapositionClause

section JuxtapositionCutClause

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette)
open PlanarCounting.Statement SymPlGH.GHStatement

attribute [local instance] IdempotentCompletion.monoidal karoubiLinear
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

/-- **(CR2) with the odd generator at the fermionic cut**: the map `J` and the coordinates of the fibre over the pairs
at the cut are those of the fibre with the move of the fermion of the cut, so (CR2) holds there in full. -/
def CoordsJuxtapositionCutClause : Prop :=
  ∀ {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
    {Q : Type} [Category.{0} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
    (R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
      (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀)))
    [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
    {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
    (Mv : FermionMove Pl fo ε),
    (cutFibreF pd R Mv).J = (cutFermionFibre pd R Mv).fermionJ ∧
      (∀ {X Y : Word (PLetter Lf.period)} (f : (cutPalB pd).homSpan X Y),
        (cutFibreF pd R Mv).map f = (cutFermionFibre pd R Mv).fermionMap f) ∧
      FermionJuxtaposition (cutFermionFibre pd R Mv)

theorem coordsJuxtapositionCutClause : CoordsJuxtapositionCutClause := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ pd Q _ _ _ _ _ _ d R _ J₀ _ _ Pl fo ε Mv
  exact ⟨(cut_coords_juxtaposition pd R Mv).1, (cut_coords_juxtaposition pd R Mv).2,
    fermionJuxtaposition (cutFermionFibre pd R Mv)⟩

end JuxtapositionCutClause

section GradeZeroClause

open SymPlGH.Paper.CoordsMatrices
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix Word Matrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre RegularFibre)
open SymPlGH.Algebra.SuperStar
open SymPlGH.Algebra.Super (sgn gradingOp)
open scoped Kronecker

universe u v

/-- **(CR5)**: for a wire `N` of grade zero, the range of the projection `p = Σ_i U_i* U_i + Σ_j V_j* V_j` of
orthonormal even points `U_i` and odd points `V_j` (the adjoined maps of Lemma 13.33), and every scale `s` with
`|s| = 1`: the coordinate space of `N` between two different face labels is zero; `ξ ↦ v_N(ξ) ⊗ 1` is a unitary from
the ordinary coordinates of `N` onto its coordinate space between `b` and `b`, for every `b`; it carries the ordinary
coordinates of a map of the scalar calculus to its coordinates; and the coordinates of the passage of `N` through any
wire `Y` are the exchange `ξ ⊗ x ↦ x ⊗ ξ`. -/
def CoordsGradeZeroClause : Prop :=
  ∀ {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
    {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q}
    (Mv : FermionMove P f ε) {L : Type} {F : Alphabet L} (R : GeneratedReading d F)
    (B : FermionBraiding d f ε) {N : Word L} {m m' : ℕ} (U : Fin m → (𝟙_ Q ⟶ R.w N)) (V : Fin m' → (f ⟶ R.w N))
    {A : FinSuperStarAlgebra} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N) (s : ℂ),
    (∀ i i', U i' ≫ d.adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _) →
    (∀ j j', V j' ≫ d.adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _) →
    ∀ (p : R.w N ⟶ R.w N), ∑ i, d.adjoint (U i) ≫ U i + ∑ j, d.adjoint (V j) ≫ V j = p →
    (∀ i, U i ≫ p = U i) → (∀ j, V j ≫ p = V j) → star s * s = 1 →
    (∀ (a b : J₀), a ≠ b → ∀ x : (R.fermionFibre Mv).pairFibre.Idx N a b → ℂ,
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) a b *ᵥ x = x → x = 0) ∧
    (∀ (b : J₀) (ξ ζ : Fin A.N → ℂ),
      star (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ⬝ᵥ R.superComp Mv (B.leftFermion Mv) U V eqv s ζ b =
        FinSuperStarAlgebra.inner ξ ζ) ∧
    (∀ (b : J₀) (ξ : Fin A.N → ℂ),
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ
          R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b = R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ∧
    (∀ (b : J₀) (v : (R.fermionFibre Mv).pairFibre.Idx N b b → ℂ),
      (R.fermionFibre Mv).liftPair (fun a c => R.fibreMor P p a c) b b *ᵥ v = v →
        ∃ ξ : Fin A.N → ℂ, v = R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) ∧
    (∀ (w : R.w N ⟶ R.w N) (Ce : Fin m → Fin m → ℂ) (Co : Fin m' → Fin m' → ℂ),
      (∀ i, U i ≫ w = ∑ k, Ce i k • U k) → (∀ j, V j ≫ w = ∑ k, Co j k • V k) →
      ∀ (b : J₀) (ξ : Fin A.N → ℂ),
        (R.fermionFibre Mv).liftPair (R.fibreMor P w) b b *ᵥ R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b =
          R.superComp Mv (B.leftFermion Mv) U V eqv s (scalarBlockMat eqv Ce Co *ᵥ ξ) b) ∧
    (∀ {Y : Word L} (c : F.homSpan (.tensor N Y) (.tensor Y N)),
      (∀ i, R.PointPasses (U i) (R.G c)) → (∀ j, R.OddPointPasses B.toHalfBraiding (V j) (R.G c)) →
      (∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (GeneratedReading.ptPar (m := m) (m' := m') k) * x (eqv k)) →
      ∀ (ξ : Fin A.N → ℂ), A.γ *ᵥ ξ = ξ → ∀ (b e : J₀) (z : (R.fermionFibre Mv).pairFibre.Idx Y b e → ℂ),
        (R.fermionFibre Mv).pairFibre.map c b e *ᵥ ((R.fermionFibre Mv).pairFibre.J N Y b e *ᵥ
            relTensorVec b (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ b) z) =
          (R.fermionFibre Mv).pairFibre.J Y N b e *ᵥ relTensorVec e z
            (R.superComp Mv (B.leftFermion Mv) U V eqv s ξ e))

theorem coordsGradeZeroClause : CoordsGradeZeroClause.{u, v} := by
  intro Q _ _ _ _ _ _ _ d J₀ _ _ P f ε Mv L F R B N m m' U V A eqv s hu hw p hsum hUp hVp hs
  exact coords_gradeZero Mv R B U V eqv s hu hw p hsum hUp hVp hs

end GradeZeroClause

section ClosedClause

universe u v

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

/-- **(CR3) for the closed diagrams of the completion**: in the pointed cut category of a selected orbit of a
character `χ`, the coordinates of a closed scalar `κ` acting on a word between two face labels are its value at the
left one times the identity; every face label (roster cut) has a left point `a • χ` in the orbit; at it a closed
diagram `ϑ` of the completion has the value `χ(α_a⁻¹(ϑ))`, which does not depend on the element `a` of the coset; a
number is read as that number; and the face labels of the fermionic cut have the values of the roster cuts they name. -/
def CoordsClosedClause : Prop :=
  (∀ {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
      [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {d : MonoidalDagger Q}
      {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels d Lab) {L' : Type} {F : Alphabet L'}
      (R' : GeneratedReading d F) (X : Word L') (κ : 𝟙_ Q ⟶ 𝟙_ Q) (a b : Lab),
      R'.fibreMor Pl (Palette.lact κ (R'.w X)) a b = Palette.evL d Pl a κ • 1) ∧
  ∀ {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    {d : ComplexDagger C} {N : CStarNorm d} [_T : N.TensorContractive]
    {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)
    (squares : ∀ {W X : N.Completed} (f : W ⟶ X),
      ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g),
    letI := completedUnitAction N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
      S.labels.tensorIso
    letI : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N
    (∀ r : OrbitRoster S, ∃ a : Ab, rosterLeftPoint S r = a • S.point) ∧
    (∀ (r : OrbitRoster S) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed),
      Palette.evL (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point) (orbitRosterPointed S squares) r (cutClosed S θ) =
        completedUnitSpectrumChart N θ (rosterLeftPoint S r)) ∧
    (∀ (r : OrbitRoster S) (a : Ab), rosterLeftPoint S r = a • S.point → ∀ θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      Palette.evL (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point) (orbitRosterPointed S squares) r (cutClosed S θ) =
        completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom
          S.point) ∧
    (∀ (a a' : Ab), a • S.point = a' • S.point → ∀ θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a).symm (End.of θ)).asHom
          S.point =
        completedUnitSpectrumChart N ((SymPlGH.Paper.OddMoment.hiddenAutomorphism N S a').symm (End.of θ)).asHom
          S.point) ∧
    (∀ (r : OrbitRoster S) (z : ℂ),
      Palette.evL (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point) (orbitRosterPointed S squares) r (cutClosed S (z • 𝟙 (𝟙_ N.Completed))) = z) ∧
    (∀ (cf : CutFermion S squares) (ℓ : cf.Pairs × Bool) (θ : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed),
      Palette.evL (orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
        S.labels.tensorIso S.point) cf.labels ℓ (cutClosed S θ) =
        completedUnitSpectrumChart N θ
          (rosterLeftPoint S ((orbitRosterPointed S squares).fermionSplit cf.square cf.free ℓ)))

theorem coordsClosedClause : CoordsClosedClause.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro Q _ _ _ _ _ _ _ d Lab _ _ Pl L' F R' X κ a b
    exact fibreMor_lact Pl R' X κ a b
  · intro C _ _ _ _ _ _ d N T Ab _ S squares
    exact ⟨rosterLeftPoint_mem S, fun r θ => evL_roster_cutClosed S squares r θ,
      fun r a ha θ => evL_roster_cutClosed_alpha S squares r a ha θ, fun a a' h θ => closedValue_coset S a a' h θ,
      fun r z => evL_roster_cutClosed_smul S squares r z, fun cf ℓ θ => evL_fermionLabels_cutClosed S cf ℓ θ⟩

end ClosedClause

universe u v

/-- **Lemma 17.17 (the coordinates are matrices).** At every fermionic cut, in the coordinates of the fibre over the
pairs: finite dimension, the grades of the colour wire, (CR1)–(CR4), the zero space of `A₀` between different face
labels, (CR5′) and the odd generator with (17.odd-passage) (`CoordsCutClause`); (CR2) with the odd generator in full,
there and in every regular fibre with the move of the fermion (`CoordsJuxtapositionCutClause`); (CR3) for the closed
diagrams of the completion, their value `χ(α_b⁻¹(ϑ))` at the face labels (`CoordsClosedClause`); and (CR5) for every
wire of grade zero resolved by even and odd points (`CoordsGradeZeroClause`). -/
theorem lemma_17_17_core :
    CoordsCutClause ∧ CoordsJuxtapositionCutClause ∧ CoordsClosedClause.{u, v} ∧ CoordsGradeZeroClause.{u, v} :=
  ⟨coordsCutClause, coordsJuxtapositionCutClause, coordsClosedClause, coordsGradeZeroClause⟩

end SymPlGH.Paper.Section17
