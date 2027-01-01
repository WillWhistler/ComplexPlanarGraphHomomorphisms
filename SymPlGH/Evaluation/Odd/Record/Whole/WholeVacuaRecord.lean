module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLaws

/-!
# The laws of realized vacua on the opened words, read in the corner

Lemma 15.16 (the vacua with their self-passages, their crossings and their
passages through the letters), Lemma 15.17 (the cut by a component).

The record maps of realized vacua read on the opened words (`RecordVacua.rE`, `rM`, `rU`, `rX`, `rQ`, `rP`) satisfy the
laws of a vacuum with its centre column, of its block cuts, of the crossings and of the passages through the letters
(`RecordVacua.RecordLaws`), written in the category of opened words. Read in the corner of the component, they make
the vacua with their block cuts range vacua of the corner (`RecordVacua.vacuaOfLaws`) with the laws of the crossings
and the passages (`RecordVacua.vacuaOfLaws_laws`): each law of the corner is represented by the same law of its
representatives. So the whole lifts of the vacua satisfy their laws when the cup and cap squares hold
(`RecordVacua.wholeLifts_laws_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre)
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws)

/-! ### The record maps read on the opened words -/

/-- The host of a vacuum as an opened word. -/
abbrev rH (v : X.V) : WordCat laws := ⟨X.host v⟩

/-- The projection of a vacuum read on its host. -/
abbrev rE (v : X.V) : X.rH v ⟶ X.rH v := wordRd laws (X.e v)

/-- The product of a vacuum read on its host. -/
abbrev rM (v : X.V) : X.rH v ⊗ X.rH v ⟶ X.rH v := wordRd laws (X.mul v)

/-- The unit of a vacuum read on its host. -/
abbrev rU (v : X.V) : 𝟙_ (WordCat laws) ⟶ X.rH v := wordRd laws (X.unit v)

/-- The crossing of two vacua read on their hosts. -/
abbrev rX (v w : X.V) : X.rH v ⊗ X.rH w ⟶ X.rH w ⊗ X.rH v := wordRd laws (X.vcross v w)

/-- A block cut of a vacuum read on its host. -/
abbrev rQ (v : X.V) (i : X.ι v) : X.rH v ⟶ X.rH v := wordRd laws (X.Q v i)

/-- The passage of a vacuum through a letter read on the opened words. -/
abbrev rP (v : X.V) (c : Fin R.letters) : X.rH v ⊗ (⟨[c]⟩ : WordCat laws) ⟶ (⟨[c]⟩ : WordCat laws) ⊗ X.rH v :=
  wordRd laws (X.pass v c)

/-- **The laws of realized vacua on the opened words** (Lemmas 15.16 and 15.17):
each vacuum is a dagger special Frobenius algebra on the range of its projection with a unitary self-adjoint
self-crossing satisfying the braid relation and a centre column of size the inverse block dimension; its block cuts are
central self-adjoint projections natural for the self-crossing with the two block facts, the squared norm of the unit
cut by a block being the block dimension times the support of the block; the crossings of two vacua are
supported, unitary and involutive, natural for the product and the unit, satisfy the braid relations and pass the block
cuts; the passages through every letter are supported and unitary on the range, natural for the product and the unit,
passed by the crossings, and pass the block cuts. The block dimension is positive. -/
structure RecordLaws : Prop where
  b_pos : ∀ v, 0 < X.b v
  e_idem : ∀ v, X.rE v ≫ X.rE v = X.rE v
  e_adj : ∀ v, (wordDagger laws).adjoint (X.rE v) = X.rE v
  mul_supp : ∀ v, (X.rE v ⊗ₘ X.rE v) ≫ X.rM v ≫ X.rE v = X.rM v
  unit_supp : ∀ v, X.rU v ≫ X.rE v = X.rU v
  self_supp : ∀ v, (X.rE v ⊗ₘ X.rE v) ≫ X.rX v v ≫ (X.rE v ⊗ₘ X.rE v) = X.rX v v
  mul_assoc : ∀ v, (X.rM v ▷ X.rH v) ≫ X.rM v = (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫ (X.rH v ◁ X.rM v) ≫ X.rM v
  unit_mul : ∀ v, (λ_ (X.rH v)).inv ≫ (X.rU v ▷ X.rH v) ≫ X.rM v = X.rE v
  mul_unit : ∀ v, (ρ_ (X.rH v)).inv ≫ (X.rH v ◁ X.rU v) ≫ X.rM v = X.rE v
  special : ∀ v, (wordDagger laws).adjoint (X.rM v) ≫ X.rM v = X.rE v
  frobenius : ∀ v, (X.rH v ◁ (wordDagger laws).adjoint (X.rM v)) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).inv ≫
    (X.rM v ▷ X.rH v) = X.rM v ≫ (wordDagger laws).adjoint (X.rM v)
  self_unitary : ∀ v, X.rX v v ≫ (wordDagger laws).adjoint (X.rX v v) = X.rE v ⊗ₘ X.rE v
  self_adjoint : ∀ v, (wordDagger laws).adjoint (X.rX v v) = X.rX v v
  self_mul : ∀ v, (X.rM v ▷ X.rH v) ≫ X.rX v v = (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫ (X.rH v ◁ X.rX v v) ≫
    (α_ (X.rH v) (X.rH v) (X.rH v)).inv ≫ (X.rX v v ▷ X.rH v) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫
      (X.rH v ◁ X.rM v)
  self_unit : ∀ v, (λ_ (X.rH v)).inv ≫ (X.rU v ▷ X.rH v) ≫ X.rX v v = X.rE v ≫ (ρ_ (X.rH v)).inv ≫ (X.rH v ◁ X.rU v)
  self_braid : ∀ v, (X.rX v v ▷ X.rH v) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫ (X.rH v ◁ X.rX v v) ≫
      (α_ (X.rH v) (X.rH v) (X.rH v)).inv ≫ (X.rX v v ▷ X.rH v) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).hom =
    (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫ (X.rH v ◁ X.rX v v) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).inv ≫
      (X.rX v v ▷ X.rH v) ≫ (α_ (X.rH v) (X.rH v) (X.rH v)).hom ≫ (X.rH v ◁ X.rX v v)
  centre_adjoint : ∀ v, (wordDagger laws).adjoint (sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v)) =
    sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v)
  centre_column : ∀ v, (wordDagger laws).adjoint (X.rM v) ≫
      (X.rH v ◁ sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v)) ≫ X.rM v =
    (((X.b v : ℝ) : ℂ))⁻¹ • X.rE v
  Q_idem : ∀ v i, X.rQ v i ≫ X.rQ v i = X.rQ v i
  Q_adj : ∀ v i, (wordDagger laws).adjoint (X.rQ v i) = X.rQ v i
  Q_supp : ∀ v i, X.rQ v i ≫ X.rE v = X.rQ v i
  Q_mul_left : ∀ v i, (X.rQ v i ▷ X.rH v) ≫ X.rM v = X.rM v ≫ X.rQ v i
  Q_mul_right : ∀ v i, (X.rH v ◁ X.rQ v i) ≫ X.rM v = X.rM v ≫ X.rQ v i
  Q_self_left : ∀ v i, (X.rQ v i ▷ X.rH v) ≫ X.rX v v = X.rX v v ≫ (X.rH v ◁ X.rQ v i)
  Q_self_right : ∀ v i, (X.rH v ◁ X.rQ v i) ≫ X.rX v v = X.rX v v ≫ (X.rQ v i ▷ X.rH v)
  Q_centre : ∀ v i, X.rQ v i ≫ sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v) ≫ X.rQ v i =
    (((X.b v : ℝ) : ℂ))⁻¹ • ((wordDagger laws).adjoint (X.rU v ≫ X.rQ v i) ≫ X.rU v ≫ X.rQ v i)
  Q_norm : ∀ v i, X.rU v ≫ X.rQ v i ≫ (wordDagger laws).adjoint (X.rU v) = (((X.b v : ℝ) : ℂ)) • X.sW v i
  cross_supp : ∀ v w, (X.rE v ⊗ₘ X.rE w) ≫ X.rX v w ≫ (X.rE w ⊗ₘ X.rE v) = X.rX v w
  cross_unitary : ∀ v w, X.rX v w ≫ (wordDagger laws).adjoint (X.rX v w) = X.rE v ⊗ₘ X.rE w
  cross_inv : ∀ v w, X.rX v w ≫ X.rX w v = X.rE v ⊗ₘ X.rE w
  cross_mul : ∀ v w, (X.rM v ▷ X.rH w) ≫ X.rX v w = (α_ (X.rH v) (X.rH v) (X.rH w)).hom ≫ (X.rH v ◁ X.rX v w) ≫
    (α_ (X.rH v) (X.rH w) (X.rH v)).inv ≫ (X.rX v w ▷ X.rH v) ≫ (α_ (X.rH w) (X.rH v) (X.rH v)).hom ≫
      (X.rH w ◁ X.rM v)
  cross_unit : ∀ v w, (X.rU v ▷ X.rH w) ≫ X.rX v w =
    (λ_ (X.rH w)).hom ≫ X.rE w ≫ (ρ_ (X.rH w)).inv ≫ (X.rH w ◁ X.rU v)
  cross_braid : ∀ x y z, (X.rX x y ▷ X.rH z) ≫ ((α_ (X.rH y) (X.rH x) (X.rH z)).hom ≫ (X.rH y ◁ X.rX x z) ≫
      (α_ (X.rH y) (X.rH z) (X.rH x)).inv ≫ (X.rX y z ▷ X.rH x) ≫ (α_ (X.rH z) (X.rH y) (X.rH x)).hom) =
    ((α_ (X.rH x) (X.rH y) (X.rH z)).hom ≫ (X.rH x ◁ X.rX y z) ≫ (α_ (X.rH x) (X.rH z) (X.rH y)).inv ≫
      (X.rX x z ▷ X.rH y) ≫ (α_ (X.rH z) (X.rH x) (X.rH y)).hom) ≫ (X.rH z ◁ X.rX x y)
  cross_cut_left : ∀ v w i, (X.rQ v i ▷ X.rH w) ≫ X.rX v w = X.rX v w ≫ (X.rH w ◁ X.rQ v i)
  cross_cut_right : ∀ v w j, (X.rH v ◁ X.rQ w j) ≫ X.rX v w = X.rX v w ≫ (X.rQ w j ▷ X.rH v)
  pass_supp : ∀ c v, (X.rE v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE v) = X.rP v c
  pass_unitary : ∀ c v, X.rP v c ≫ (wordDagger laws).adjoint (X.rP v c) = X.rE v ▷ (⟨[c]⟩ : WordCat laws)
  pass_unitary' : ∀ c v, (wordDagger laws).adjoint (X.rP v c) ≫ X.rP v c = (⟨[c]⟩ : WordCat laws) ◁ X.rE v
  pass_mul : ∀ c v, (X.rM v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
    (α_ (X.rH v) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP v c) ≫
      (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP v c ▷ X.rH v) ≫
        (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH v)).hom ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rM v)
  pass_unit : ∀ c v, (X.rU v ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c =
    (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rU v)
  pass_braid : ∀ c v w, (X.rX v w ▷ (⟨[c]⟩ : WordCat laws)) ≫
      ((α_ (X.rH w) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH w ◁ X.rP v c) ≫
        (α_ (X.rH w) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP w c ▷ X.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH w) (X.rH v)).hom) =
    ((α_ (X.rH v) (X.rH w) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP w c) ≫
      (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH w)).inv ≫ (X.rP v c ▷ X.rH w) ≫
        (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH w)).hom) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rX v w)
  pass_cut : ∀ c v i, (X.rQ v i ▷ (⟨[c]⟩ : WordCat laws)) ≫ X.rP v c = X.rP v c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rQ v i)

/-! ### Representatives in the corner -/

/-- The adjoint product corner represents the adjoint product reading. -/
theorem rep_adj_cmul (v : X.V) :
    Corner.Rep (X.dag.adjoint (X.cmul v)) ((wordDagger laws).adjoint (X.rM v)) :=
  rep_adjoint' (X.isCut_HH v v) (X.isCut_H v) (X.rep_cmul v)

/-- The adjoint unit corner represents the adjoint unit reading. -/
theorem rep_adj_cunit (v : X.V) :
    Corner.Rep (X.dag.adjoint (X.cunit v)) ((wordDagger laws).adjoint (X.rU v)) :=
  rep_adjoint' X.isCut_unit (X.isCut_H v) (X.rep_cunit v)

/-- The adjoint crossing corner represents the adjoint crossing reading. -/
theorem rep_adj_ccross (v w : X.V) :
    Corner.Rep (X.dag.adjoint (X.ccross v w)) ((wordDagger laws).adjoint (X.rX v w)) :=
  rep_adjoint' (X.isCut_HH v w) (X.isCut_HH w v) (X.rep_ccross v w)

/-- The adjoint passage corner represents the adjoint passage reading. -/
theorem rep_adj_cpass (v : X.V) (c : Fin R.letters) :
    Corner.Rep (X.dag.adjoint (X.cpass v c)) ((wordDagger laws).adjoint (X.rP v c)) :=
  rep_adjoint' (X.isCut_tensor (X.isCut_H v) (X.isCut_K _)) (X.isCut_tensor (X.isCut_K _) (X.isCut_H v))
    (X.rep_cpass v c)

/-- The adjoint cut unit corner represents the adjoint cut unit reading. -/
theorem rep_adj_unitQ (v : X.V) (i : X.ι v) :
    Corner.Rep (X.dag.adjoint (X.cunit v ≫ X.cQ v i)) ((wordDagger laws).adjoint (X.rU v ≫ X.rQ v i)) :=
  rep_adjoint' X.isCut_unit (X.isCut_H v) (Corner.rep_comp (X.rep_cunit v) (X.rep_cQ v i))

/-- The adjoint vacuum corner represents the adjoint vacuum reading. -/
theorem rep_adj_ce (v : X.V) : Corner.Rep (X.dag.adjoint (X.ce v)) ((wordDagger laws).adjoint (X.rE v)) :=
  rep_adjoint' (X.isCut_H v) (X.isCut_H v) (X.rep_ce v)

/-- The adjoint block projection corner represents the adjoint block projection reading. -/
theorem rep_adj_cQ (v : X.V) (i : X.ι v) :
    Corner.Rep (X.dag.adjoint (X.cQ v i)) ((wordDagger laws).adjoint (X.rQ v i)) :=
  rep_adjoint' (X.isCut_H v) (X.isCut_H v) (X.rep_cQ v i)

/-- **The support of a block as an endomorphism of the unit of the corner.** -/
def csW (v : X.V) (i : X.ι v) : 𝟙_ X.Cat ⟶ 𝟙_ X.Cat :=
  X.cMk X.isCut_unit X.isCut_unit (X.sW v i) (by
    change lact X.oW (𝟙_ (WordCat laws)) ≫ X.sW v i = X.sW v i
    rw [lact_unit]
    exact wordCentral_comp X.central (X.s_central v i) (by rw [IsCentral.prod_comm R (X.s_central v i), X.s_le]))

/-- The block unit corner represents the block unit. -/
theorem rep_csW (v : X.V) (i : X.ι v) : Corner.Rep (X.csW v i) (X.sW v i) := X.rep_cMk _ _ _ _

/-- The separability corner represents the separability map of the readings. -/
theorem rep_sepMorW (v : X.V) : Corner.Rep (sepMorW X.dag (X.cmul v) (X.cunit v) (X.ccross v v))
    (sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v)) := by
  unfold sepMorW
  exact Corner.rep_comp (Corner.rep_leftUnitor_inv _) (Corner.rep_comp
    (Corner.rep_whiskerRight (Corner.rep_comp (X.rep_cunit v) (X.rep_adj_cmul v)) _)
    (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp
      (Corner.rep_whiskerLeft _ (Corner.rep_comp (X.rep_ccross v v) (X.rep_cmul v))) (X.rep_cmul v))))

/-- The adjoint separability corner represents the adjoint separability map. -/
theorem rep_adj_sepMorW (v : X.V) :
    Corner.Rep (X.dag.adjoint (sepMorW X.dag (X.cmul v) (X.cunit v) (X.ccross v v)))
      ((wordDagger laws).adjoint (sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v))) :=
  rep_adjoint' (X.isCut_H v) (X.isCut_H v) (X.rep_sepMorW v)

/-! ### Representatives with an open target

Each representative is stated for an arbitrary arrow of the type of the representatives equal to it, so that it
applies by reducible unification; the equations are closed afterwards. -/

/-- Representation is preserved along equality of the represented maps. -/
theorem rep_of {A B : X.Cat} {φ : A ⟶ B} {F G : A.obj.obj.X ⟶ B.obj.obj.X} (h : Corner.Rep φ G) (hF : F = G) :
    Corner.Rep φ F :=
  hF ▸ h

/-- The vacuum corner represents any map equal to the vacuum reading. -/
theorem rep_ce_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X} (hF : F = X.rE v) :
    Corner.Rep (X.ce v) F :=
  X.rep_of (X.rep_ce v) hF

/-- The product corner represents any map equal to the product reading. -/
theorem rep_cmul_of (v : X.V) {F : (X.H v ⊗ X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X} (hF : F = X.rM v) :
    Corner.Rep (X.cmul v) F :=
  X.rep_of (X.rep_cmul v) hF

/-- The unit corner represents any map equal to the unit reading. -/
theorem rep_cunit_of (v : X.V) {F : (𝟙_ X.Cat).obj.obj.X ⟶ (X.H v).obj.obj.X} (hF : F = X.rU v) :
    Corner.Rep (X.cunit v) F :=
  X.rep_of (X.rep_cunit v) hF

/-- The crossing corner represents any map equal to the crossing reading. -/
theorem rep_ccross_of (v w : X.V) {F : (X.H v ⊗ X.H w).obj.obj.X ⟶ (X.H w ⊗ X.H v).obj.obj.X}
    (hF : F = X.rX v w) : Corner.Rep (X.ccross v w) F :=
  X.rep_of (X.rep_ccross v w) hF

/-- The block projection corner represents any map equal to its reading. -/
theorem rep_cQ_of (v : X.V) (i : X.ι v) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X} (hF : F = X.rQ v i) :
    Corner.Rep (X.cQ v i) F :=
  X.rep_of (X.rep_cQ v i) hF

/-- The passage corner represents any map equal to its reading. -/
theorem rep_cpass_of (v : X.V) (c : Fin R.letters)
    {F : (X.H v ⊗ X.K [c]).obj.obj.X ⟶ (X.K [c] ⊗ X.H v).obj.obj.X} (hF : F = X.rP v c) :
    Corner.Rep (X.cpass v c) F :=
  X.rep_of (X.rep_cpass v c) hF

/-- The adjoint vacuum corner represents any map equal to the adjoint vacuum reading. -/
theorem rep_adj_ce_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rE v)) : Corner.Rep (X.dag.adjoint (X.ce v)) F :=
  X.rep_of (X.rep_adj_ce v) hF

/-- The adjoint block projection corner represents any map equal to its adjoint reading. -/
theorem rep_adj_cQ_of (v : X.V) (i : X.ι v) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rQ v i)) : Corner.Rep (X.dag.adjoint (X.cQ v i)) F :=
  X.rep_of (X.rep_adj_cQ v i) hF

/-- The adjoint product corner represents any map equal to the adjoint product reading. -/
theorem rep_adj_cmul_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (X.H v ⊗ X.H v).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rM v)) : Corner.Rep (X.dag.adjoint (X.cmul v)) F :=
  X.rep_of (X.rep_adj_cmul v) hF

/-- The adjoint unit corner represents any map equal to the adjoint unit reading. -/
theorem rep_adj_cunit_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (𝟙_ X.Cat).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rU v)) : Corner.Rep (X.dag.adjoint (X.cunit v)) F :=
  X.rep_of (X.rep_adj_cunit v) hF

/-- The adjoint crossing corner represents any map equal to the adjoint crossing reading. -/
theorem rep_adj_ccross_of (v w : X.V) {F : (X.H w ⊗ X.H v).obj.obj.X ⟶ (X.H v ⊗ X.H w).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rX v w)) : Corner.Rep (X.dag.adjoint (X.ccross v w)) F :=
  X.rep_of (X.rep_adj_ccross v w) hF

/-- The adjoint passage corner represents any map equal to the adjoint passage reading. -/
theorem rep_adj_cpass_of (v : X.V) (c : Fin R.letters)
    {F : (X.K [c] ⊗ X.H v).obj.obj.X ⟶ (X.H v ⊗ X.K [c]).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rP v c)) : Corner.Rep (X.dag.adjoint (X.cpass v c)) F :=
  X.rep_of (X.rep_adj_cpass v c) hF

/-- The adjoint cut unit corner represents any map equal to its adjoint reading. -/
theorem rep_adj_unitQ_of (v : X.V) (i : X.ι v) {F : (X.H v).obj.obj.X ⟶ (𝟙_ X.Cat).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (X.rU v ≫ X.rQ v i)) :
    Corner.Rep (X.dag.adjoint (X.cunit v ≫ X.cQ v i)) F :=
  X.rep_of (X.rep_adj_unitQ v i) hF

/-- The separability corner represents any map equal to the separability map. -/
theorem rep_sepMorW_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X}
    (hF : F = sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v)) :
    Corner.Rep (sepMorW X.dag (X.cmul v) (X.cunit v) (X.ccross v v)) F :=
  X.rep_of (X.rep_sepMorW v) hF

/-- The adjoint separability corner represents any map equal to the adjoint separability map. -/
theorem rep_adj_sepMorW_of (v : X.V) {F : (X.H v).obj.obj.X ⟶ (X.H v).obj.obj.X}
    (hF : F = (wordDagger laws).adjoint (sepMorW (wordDagger laws) (X.rM v) (X.rU v) (X.rX v v))) :
    Corner.Rep (X.dag.adjoint (sepMorW X.dag (X.cmul v) (X.cunit v) (X.ccross v v))) F :=
  X.rep_of (X.rep_adj_sepMorW v) hF

/-- The associator represents any map equal to the associator of the readings. -/
theorem rep_associator_hom_of (A B C : X.Cat) {F : ((A ⊗ B) ⊗ C).obj.obj.X ⟶ (A ⊗ (B ⊗ C)).obj.obj.X}
    (hF : F = (α_ A.obj.obj.X B.obj.obj.X C.obj.obj.X).hom) : Corner.Rep (α_ A B C).hom F :=
  X.rep_of (Corner.rep_associator_hom A B C) hF

/-- The inverse associator represents any map equal to the inverse associator of the readings. -/
theorem rep_associator_inv_of (A B C : X.Cat) {F : (A ⊗ (B ⊗ C)).obj.obj.X ⟶ ((A ⊗ B) ⊗ C).obj.obj.X}
    (hF : F = (α_ A.obj.obj.X B.obj.obj.X C.obj.obj.X).inv) : Corner.Rep (α_ A B C).inv F :=
  X.rep_of (Corner.rep_associator_inv A B C) hF

/-- The left unitor represents any map equal to the left unitor of the readings. -/
theorem rep_leftUnitor_hom_of (A : X.Cat) {F : (𝟙_ X.Cat ⊗ A).obj.obj.X ⟶ A.obj.obj.X}
    (hF : F = (λ_ A.obj.obj.X).hom) : Corner.Rep (λ_ A).hom F :=
  X.rep_of (Corner.rep_leftUnitor_hom A) hF

/-- The inverse left unitor represents any map equal to the inverse left unitor of the readings. -/
theorem rep_leftUnitor_inv_of (A : X.Cat) {F : A.obj.obj.X ⟶ (𝟙_ X.Cat ⊗ A).obj.obj.X}
    (hF : F = (λ_ A.obj.obj.X).inv) : Corner.Rep (λ_ A).inv F :=
  X.rep_of (Corner.rep_leftUnitor_inv A) hF

/-- The right unitor represents any map equal to the right unitor of the readings. -/
theorem rep_rightUnitor_hom_of (A : X.Cat) {F : (A ⊗ 𝟙_ X.Cat).obj.obj.X ⟶ A.obj.obj.X}
    (hF : F = (ρ_ A.obj.obj.X).hom) : Corner.Rep (ρ_ A).hom F :=
  X.rep_of (Corner.rep_rightUnitor_hom A) hF

/-- The inverse right unitor represents any map equal to the inverse right unitor of the readings.
-/
theorem rep_rightUnitor_inv_of (A : X.Cat) {F : A.obj.obj.X ⟶ (A ⊗ 𝟙_ X.Cat).obj.obj.X}
    (hF : F = (ρ_ A.obj.obj.X).inv) : Corner.Rep (ρ_ A).inv F :=
  X.rep_of (Corner.rep_rightUnitor_inv A) hF

/-- The identity represents any map equal to the identity. -/
theorem rep_id_of (A : X.Cat) {F : A.obj.obj.X ⟶ A.obj.obj.X} (hF : F = 𝟙 A.obj.obj.X) : Corner.Rep (𝟙 A) F :=
  X.rep_of (Corner.rep_id A) hF

/-- The block unit corner represents any map equal to the block unit. -/
theorem rep_csW_of (v : X.V) (i : X.ι v) {F : (𝟙_ X.Cat).obj.obj.X ⟶ (𝟙_ X.Cat).obj.obj.X} (hF : F = X.sW v i) :
    Corner.Rep (X.csW v i) F :=
  X.rep_of (X.rep_csW v i) hF

/-- Representatives of the composites of the maps of the vacua in the corner: the rules of the representatives
applied by reducible unification, then the open targets closed by their equations. -/
local macro "vac_rep" : tactic => `(tactic| focus
  repeat' (first
    | with_reducible apply Corner.rep_comp
    | with_reducible apply Corner.rep_tensorHom
    | with_reducible apply Corner.rep_whiskerRight
    | with_reducible apply Corner.rep_whiskerLeft
    | with_reducible apply Corner.rep_smul
    | with_reducible apply RecordVacua.rep_ce_of
    | with_reducible apply RecordVacua.rep_cmul_of
    | with_reducible apply RecordVacua.rep_cunit_of
    | with_reducible apply RecordVacua.rep_ccross_of
    | with_reducible apply RecordVacua.rep_cQ_of
    | with_reducible apply RecordVacua.rep_cpass_of
    | with_reducible apply RecordVacua.rep_adj_ce_of
    | with_reducible apply RecordVacua.rep_adj_cQ_of
    | with_reducible apply RecordVacua.rep_adj_cmul_of
    | with_reducible apply RecordVacua.rep_adj_cunit_of
    | with_reducible apply RecordVacua.rep_adj_ccross_of
    | with_reducible apply RecordVacua.rep_adj_cpass_of
    | with_reducible apply RecordVacua.rep_adj_unitQ_of
    | with_reducible apply RecordVacua.rep_sepMorW_of
    | with_reducible apply RecordVacua.rep_adj_sepMorW_of
    | with_reducible apply RecordVacua.rep_associator_hom_of
    | with_reducible apply RecordVacua.rep_associator_inv_of
    | with_reducible apply RecordVacua.rep_leftUnitor_hom_of
    | with_reducible apply RecordVacua.rep_leftUnitor_inv_of
    | with_reducible apply RecordVacua.rep_rightUnitor_hom_of
    | with_reducible apply RecordVacua.rep_rightUnitor_inv_of
    | with_reducible apply RecordVacua.rep_id_of
    | with_reducible apply RecordVacua.rep_csW_of)
  all_goals exact rfl)

/-- A law of the corner from the same law of the representatives. -/
local macro "vac_law " t:term : tactic => `(tactic| focus
  apply Corner.Rep.eq
  · vac_rep
  · vac_rep
  · exact congrArg (fun k => _ ≫ k) $t)

variable {X}

/-! ### The vacua of the corner -/

/-- **A vacuum with its centre column in the corner** (Lemma 15.17): the projection, product, unit and self-crossing
of a vacuum read in the corner, with the block dimension. -/
abbrev vacOfLaws (h : X.RecordLaws) (v : X.V) : RangeCentre X.dag (X.H v) where
  e := X.ce v
  e_idem := by vac_law h.e_idem v
  e_adj := by vac_law h.e_adj v
  mul := X.cmul v
  mul_supp := by vac_law h.mul_supp v
  unit := X.cunit v
  unit_supp := by vac_law h.unit_supp v
  self := X.ccross v v
  self_supp := by vac_law h.self_supp v
  mul_assoc := by vac_law h.mul_assoc v
  unit_mul := by vac_law h.unit_mul v
  mul_unit := by vac_law h.mul_unit v
  special := by vac_law h.special v
  frobenius := by vac_law h.frobenius v
  self_unitary := by vac_law h.self_unitary v
  self_adjoint := by vac_law h.self_adjoint v
  self_mul := by vac_law h.self_mul v
  self_unit := by vac_law h.self_unit v
  self_braid := by vac_law h.self_braid v
  dB := (X.b v : ℝ)
  dB_pos := Nat.cast_pos.mpr (h.b_pos v)
  centre_adjoint := by vac_law h.centre_adjoint v
  centre_column := by vac_law h.centre_column v

/-- **The block cuts of a vacuum in the corner** (Lemma 15.17), with the supports of the
blocks. -/
abbrev cutsOfLaws (h : X.RecordLaws) (v : X.V) : (vacOfLaws h v).BlockCuts (X.ι v) where
  Q := X.cQ v
  sB := X.csW v
  idem i := by vac_law h.Q_idem v i
  adj i := by vac_law h.Q_adj v i
  supp i := by vac_law h.Q_supp v i
  mul_left i := by vac_law h.Q_mul_left v i
  mul_right i := by vac_law h.Q_mul_right v i
  self_left i := by vac_law h.Q_self_left v i
  self_right i := by vac_law h.Q_self_right v i
  centre i := by vac_law h.Q_centre v i
  norm i := by vac_law h.Q_norm v i

/-- **The vacua with their block cuts as range vacua of the corner**, read by the record maps. -/
abbrev vacuaOfLaws (h : X.RecordLaws) : X.Vacua where
  vac := vacOfLaws h
  cuts := cutsOfLaws h
  vac_e _ := rfl
  vac_mul _ := rfl
  vac_unit _ := rfl
  vac_self _ := rfl
  cuts_Q _ _ := rfl
  cuts_s _ _ := rfl
  dB_eq _ := rfl

/-- **The crossings and the passages of the vacua satisfy their laws in the corner** (Lemma 15.16). -/
theorem vacuaOfLaws_laws (h : X.RecordLaws) : (vacuaOfLaws h).Laws where
  cross_supp v w := by vac_law h.cross_supp v w
  cross_unitary v w := by vac_law h.cross_unitary v w
  cross_inv v w := by vac_law h.cross_inv v w
  cross_mul v w := by vac_law h.cross_mul v w
  cross_unit v w := by vac_law h.cross_unit v w
  cross_braid x y z := by vac_law h.cross_braid x y z
  cross_cut_left v w i := by vac_law h.cross_cut_left v w i
  cross_cut_right v w j := by vac_law h.cross_cut_right v w j
  pass_supp c v := by vac_law h.pass_supp c v
  pass_unitary c v := by vac_law h.pass_unitary c v
  pass_unitary' c v := by vac_law h.pass_unitary' c v
  pass_mul c v := by vac_law h.pass_mul c v
  pass_unit c v := by vac_law h.pass_unit c v
  pass_braid c v w := by vac_law h.pass_braid c v w
  pass_cut c v i := by vac_law h.pass_cut c v i

/-- **The whole lifts of realized vacua satisfy their laws** when the record maps satisfy theirs on the opened words
and the passages through the cups and the caps are trivial (Lemmas 15.16 and 15.17). -/
theorem wholeLifts_laws_of (h : X.RecordLaws) (hcc : X.CupCap) : X.wholeLifts.Laws :=
  wholeLifts_laws (vacuaOfLaws_laws h) hcc

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
