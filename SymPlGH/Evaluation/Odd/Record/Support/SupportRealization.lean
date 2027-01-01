module

public import SymPlGH.Evaluation.Odd.Record.RealizeTensor
public import SymPlGH.Evaluation.Odd.Record.VerMonoidal
public import SymPlGH.Evaluation.Odd.Codes.BlockLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record realization of the lifted block is a support letter (Lemmas 15.16 and 15.17)

Lemma 15.16 (verification at the common reference), Lemma 15.17.

The lifted graded block `T` (`Codes.BlockCutLift`) lives in the opened category over the old reference `K'`, inside
the transported `C = W Wᵛ` (an isometry `j` into the chain word of the wire and its dual). Letters with wires
(`OpeningWireFamily`) realize the maps of chain words on the opened words of the record. `SupportRealization`
states that a support letter `x` of a verification component is this realization: its projection, product, unit
and symmetry, read by the component (`VComponent.rd`), are the realized range projection, product, unit and
self-crossing of `T`, cut on the left by the central support of the letter and the component, and the component
on the empty word is the realized unit, cut.

The transported laws of `T` (`BlockCutLift.loop`, `unitNorm`, `sep`) then hold for the readings of the support
letter: the loop `μ^† μ = τ(1)` (`SupportRealization.rd_loop`), the unit norm `η η^† = τ(1)`
(`SupportRealization.rd_unitNorm`) and the separability equation (`SupportRealization.rd_sep`). The cut is a
projection on the range of the letter and on the component (`cut_laws`, `SupportRealization.cut_x`,
`SupportRealization.cut_nil`), because the projection of the letter and the component are projections of the
verification category. An isometry carries the separability morphism (`sepMorW_isometry`) and reading carries
tensor products (`OpeningWireFamily.tmap_realizeAt`), so the separability equation of `T`, conjugated by `j`, is read
as the separability equation of the letter; the projections of the verification category absorb the cuts between
the tensor factors.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Selection
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Symmetric

/-- The left action of an endomorphism of the unit commutes with every map, in a composite. -/
theorem unitLeft_comm_assoc {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
    (z : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) {X Y W : BimCat F} (f : X ⟶ Y) (h : Y ⟶ W) :
    f ≫ unitLeft z Y ≫ h = unitLeft z X ≫ f ≫ h := by
  rw [← Category.assoc, ← unitLeft_natural, Category.assoc]

/-- **The cut laws** (pure algebra of a central cut): a left action `c` of an endomorphism of the unit commuting with a
self-adjoint idempotent `r`, such that `c r` is a self-adjoint idempotent, is a projection on the range of `r`:
`c c r = c r`, `c^* r = c r`, `c^* c r = c r` and `c c^* r = c r`. -/
theorem cut_laws {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {X : BimCat F}
    (z : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (r : X ⟶ X) (hr : r ≫ r = r) (hra : BimCat.adj r = r)
    (hP : (unitLeft z X ≫ r) ≫ (unitLeft z X ≫ r) = unitLeft z X ≫ r)
    (hPa : BimCat.adj (unitLeft z X ≫ r) = unitLeft z X ≫ r) :
    unitLeft z X ≫ unitLeft z X ≫ r = unitLeft z X ≫ r ∧
      unitLeft (BimCat.adj z) X ≫ r = unitLeft z X ≫ r ∧
      unitLeft (BimCat.adj z) X ≫ unitLeft z X ≫ r = unitLeft z X ≫ r ∧
      unitLeft z X ≫ unitLeft (BimCat.adj z) X ≫ r = unitLeft z X ≫ r := by
  have hadj : BimCat.adj (unitLeft z X) = unitLeft (BimCat.adj z) X :=
    unitLeft_adjoint (d := BimCat.bimMonoidalDagger (F := F)) z X
  have nat : ∀ (w : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)) (h : X ⟶ X), r ≫ unitLeft w X ≫ h = unitLeft w X ≫ r ≫ h :=
    fun w h => by rw [← Category.assoc, ← unitLeft_natural, Category.assoc]
  have h1 : unitLeft z X ≫ unitLeft z X ≫ r = unitLeft z X ≫ r := by
    have e := hP
    simp only [Category.assoc] at e
    rw [nat, hr] at e
    exact e
  have h2 : unitLeft (BimCat.adj z) X ≫ r = unitLeft z X ≫ r := by
    have e := hPa
    rw [BimCat.adj_comp_bim', hra, hadj, ← unitLeft_natural] at e
    exact e
  have h1' : unitLeft (BimCat.adj z) X ≫ unitLeft (BimCat.adj z) X ≫ r = unitLeft (BimCat.adj z) X ≫ r := by
    have e := congrArg BimCat.adj h1
    simp only [BimCat.adj_comp_bim', hra, hadj, Category.assoc] at e
    rw [nat, ← unitLeft_natural] at e
    exact e
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← h2, h1', h2]
  · rw [h2, h1]

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.OpeningWireFamily

variable {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : RecordDatum.OpeningWireFamily laws π P) (hπ : Function.Surjective π) (D : VComponent laws)

/-- The record word of a concatenation of pieces with record words of words of indices. -/
theorem jflat_append_eq {U U' : List (Fin D.G.pieces)} {l l' : List Wf.ι}
    (hU : R.jflat D.G.base U = Wf.letterWord l) (hU' : R.jflat D.G.base U' = Wf.letterWord l') :
    R.jflat D.G.base (U ++ U') = Wf.letterWord (l ++ l') :=
  (R.jflat_append D.G.base U U').trans ((congrArg₂ (· ++ ·) hU hU').trans (Wf.letterWord_append l l').symm)

/-- The record word of the empty word of pieces is that of the empty word of indices. -/
theorem jflat_nil_eq : R.jflat D.G.base ([] : List (Fin D.G.pieces)) = Wf.letterWord [] := rfl

/-- **A map of chain words read on the words of pieces** whose record words are those of the chain words. -/
def realizeAt {U V : List (Fin D.G.pieces)} {l l' : List Wf.ι} (hU : R.jflat D.G.base U = Wf.letterWord l)
    (hV : R.jflat D.G.base V = Wf.letterWord l') (f : Wf.chainWord l ⟶ Wf.chainWord l') : D.obj U ⟶ D.obj V :=
  eqToHom (congrArg (R.openedObj laws) hU) ≫ Wf.realize hπ f ≫ eqToHom (congrArg (R.openedObj laws) hV).symm

variable {Wf hπ D}

/-- Realisation is multiplicative. -/
theorem realizeAt_comp {U V W : List (Fin D.G.pieces)} {l l' l'' : List Wf.ι}
    (hU : R.jflat D.G.base U = Wf.letterWord l) (hV : R.jflat D.G.base V = Wf.letterWord l')
    (hW : R.jflat D.G.base W = Wf.letterWord l'') (f : Wf.chainWord l ⟶ Wf.chainWord l')
    (g : Wf.chainWord l' ⟶ Wf.chainWord l'') :
    Wf.realizeAt hπ D hU hV f ≫ Wf.realizeAt hπ D hV hW g = Wf.realizeAt hπ D hU hW (f ≫ g) := by
  simp only [realizeAt, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Wf.realize_comp hπ]

/-- Realisation commutes with the adjoint. -/
theorem realizeAt_adj {U V : List (Fin D.G.pieces)} {l l' : List Wf.ι}
    (hU : R.jflat D.G.base U = Wf.letterWord l) (hV : R.jflat D.G.base V = Wf.letterWord l')
    (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    BimCat.adj (Wf.realizeAt hπ D hU hV f) = Wf.realizeAt hπ D hV hU (BimCat.adj f) := by
  simp only [realizeAt, BimCat.adj_comp_bim', adj_eqToHom_bim, Wf.realize_adj hπ, Category.assoc]

/-- Realisation commutes with scalar multiplication. -/
theorem realizeAt_smul {U V : List (Fin D.G.pieces)} {l l' : List Wf.ι}
    (hU : R.jflat D.G.base U = Wf.letterWord l) (hV : R.jflat D.G.base V = Wf.letterWord l') (c : ℂ)
    (f : Wf.chainWord l ⟶ Wf.chainWord l') :
    Wf.realizeAt hπ D hU hV (c • f) = c • Wf.realizeAt hπ D hU hV f := by
  simp only [realizeAt, Wf.realize_smul hπ, Linear.smul_comp, Linear.comp_smul]

end RecordDatum.OpeningWireFamily

namespace VComponent

variable (D : VComponent laws)

end VComponent

/-- **The record realization of a lifted graded block is a support letter** (for Lemma 27.12):
the support letter `x` of the component `D` is the letter algebra of the wire (`word`); the lifted block `T` sits in
the transported `C = W Wᵛ` by an isometry `j`; the projection, the product, the unit and the symmetry of `x`,
read by the component, are the realizations of the range projection `j^* j`, the product, the unit and the
self-crossing of `T`, cut on the left by `cut` (the central support `h_x` of the letter and the component); and the
component on the empty word is the realized unit, cut (the component lies under the central support of the letter
and the support of the wires, Lemma 15.17). -/
structure SupportRealization (D : VComponent laws) (x : Fin D.G.pieces) {K' : Type} [Ring K'] [Algebra ℂ K']
    [StarRing K'] {Fo : RefFrobenius K'} {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} (hπ : Function.Surjective π)
    {P : PullSupport (R.refFrobenius laws) Fo π} (Wf : RecordDatum.OpeningWireFamily laws π P)
    {act : ActualClass (BimCat.bimMonoidalDagger (F := Fo))} {Λ : Type} {ltr : Λ → BimCat Fo}
    {N : SymmetricNeutralFamily act ltr} {Bk : Codes.BlockReading (BimCat.bimMonoidalDagger (F := Fo))}
    {E : Set Bk.Pt} {A : SuperCutAlgebra} {a : Fin A.superBlocks.r} (T : BlockCutLift N Bk E A a) where
  /-- The index of the wire among the letters with wires. -/
  iV : Wf.ι
  /-- The index of the dual wire among the letters with wires. -/
  iVd : Wf.ι
  /-- The support letter is the letter algebra `[V, Vᵛ]` of the wire. -/
  word : R.jflat D.G.base [x] = Wf.letterWord [iV, iVd]
  /-- The lifted block inside the transported `C = W Wᵛ`. -/
  j : N.obj T.mem ⟶ Wf.chainWord [iV, iVd]
  j_iso : j ≫ BimCat.adj j = 𝟙 _
  /-- The cut by the central support of the letter and by the component, an endomorphism of the unit. -/
  cut : 𝟙_ (BimCat (R.refFrobenius laws)) ⟶ 𝟙_ (BimCat (R.refFrobenius laws))
  /-- The projection of the support letter is the realized range projection of the lift, cut. -/
  read_id : D.rd (.id [x]) =
    eqToHom (congrArg (R.openedObj laws) word) ≫ unitLeft cut _ ≫ Wf.realize hπ (BimCat.adj j ≫ j) ≫
      eqToHom (congrArg (R.openedObj laws) word).symm
  /-- The product of the support letter is the realized product of the lift, cut. -/
  read_mul : D.rd (.mul x) =
    eqToHom (congrArg (R.openedObj laws) (Wf.jflat_append_eq D word word)) ≫ unitLeft cut _ ≫
      Wf.realize hπ ((Wf.chainWordAppend [iV, iVd] [iV, iVd]).hom ≫ (BimCat.adj j ⊗ₘ BimCat.adj j) ≫
        T.mul ≫ j) ≫
      eqToHom (congrArg (R.openedObj laws) word).symm
  /-- The unit of the support letter is the realized unit of the lift, cut. -/
  read_unit : D.rd (.unit x) =
    unitLeft cut _ ≫ Wf.realize hπ (l := []) (l' := [iV, iVd]) (T.unit ≫ j) ≫
      eqToHom (congrArg (R.openedObj laws) word).symm
  /-- The symmetry of the support letter with itself is the realized self-crossing of the lift, cut. -/
  read_symm : D.rd (.symm x x) =
    eqToHom (congrArg (R.openedObj laws) (Wf.jflat_append_eq D word word)) ≫ unitLeft cut _ ≫
      Wf.realize hπ ((Wf.chainWordAppend [iV, iVd] [iV, iVd]).hom ≫ (BimCat.adj j ⊗ₘ BimCat.adj j) ≫
        (N.cross T.mem T.mem).map ≫ (j ⊗ₘ j) ≫ (Wf.chainWordAppend [iV, iVd] [iV, iVd]).inv) ≫
      eqToHom (congrArg (R.openedObj laws) (Wf.jflat_append_eq D word word)).symm
  /-- The component on the empty word is the realized unit, cut: the component lies under the central support `h_x`
  of the letter and under the support `p` of the wires (Lemma 15.17, `T_i := h_i ^B_i^o`). -/
  read_nil : D.rd (.id []) = unitLeft cut _ ≫ Wf.realize hπ (l := []) (l' := []) (𝟙 _)

namespace SupportRealization

variable {D : VComponent laws} {x : Fin D.G.pieces} {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K']
  {Fo : RefFrobenius K'} {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {hπ : Function.Surjective π}
  {P : PullSupport (R.refFrobenius laws) Fo π} {Wf : RecordDatum.OpeningWireFamily laws π P}
  {act : ActualClass (BimCat.bimMonoidalDagger (F := Fo))} {Λ : Type} {ltr : Λ → BimCat Fo}
  {N : SymmetricNeutralFamily act ltr} {Bk : Codes.BlockReading (BimCat.bimMonoidalDagger (F := Fo))}
  {E : Set Bk.Pt} {A : SuperCutAlgebra} {a : Fin A.superBlocks.r} {T : BlockCutLift N Bk E A a}
  (S : SupportRealization D x hπ Wf T)

/-- The identification of the record word of `[x, x]` with the record word of the wire twice. -/
theorem word₂ : R.jflat D.G.base [x, x] = Wf.letterWord ([S.iV, S.iVd] ++ [S.iV, S.iVd]) :=
  Wf.jflat_append_eq D S.word S.word

/-- The range projection `j^* j` of the lift. -/
abbrev Q : Wf.chainWord [S.iV, S.iVd] ⟶ Wf.chainWord [S.iV, S.iVd] := BimCat.adj S.j ≫ S.j

/-- The realized product of the lift. -/
abbrev M : Wf.chainWord ([S.iV, S.iVd] ++ [S.iV, S.iVd]) ⟶ Wf.chainWord [S.iV, S.iVd] :=
  (Wf.chainWordAppend [S.iV, S.iVd] [S.iV, S.iVd]).hom ≫ (BimCat.adj S.j ⊗ₘ BimCat.adj S.j) ≫ T.mul ≫ S.j

/-- The unit of the lift, from the chain word of the empty word. -/
def unitC (_S : SupportRealization D x hπ Wf T) : Wf.chainWord [] ⟶ N.obj T.mem := T.unit

/-- The realized unit of the lift. -/
abbrev Un : Wf.chainWord [] ⟶ Wf.chainWord [S.iV, S.iVd] := S.unitC ≫ S.j

/-- The realized self-crossing of the lift. -/
abbrev Sx : Wf.chainWord ([S.iV, S.iVd] ++ [S.iV, S.iVd]) ⟶ Wf.chainWord ([S.iV, S.iVd] ++ [S.iV, S.iVd]) :=
  (Wf.chainWordAppend [S.iV, S.iVd] [S.iV, S.iVd]).hom ≫ (BimCat.adj S.j ⊗ₘ BimCat.adj S.j) ≫
    (N.cross T.mem T.mem).map ≫ (S.j ⊗ₘ S.j) ≫ (Wf.chainWordAppend [S.iV, S.iVd] [S.iV, S.iVd]).inv

/-- The support projection is idempotent. -/
theorem Q_idem : S.Q ≫ S.Q = S.Q := by
  simp only [Q, Category.assoc]
  rw [reassoc_of% S.j_iso]

/-- The support projection is self-adjoint. -/
theorem Q_adj : BimCat.adj S.Q = S.Q := by
  rw [Q, BimCat.adj_comp_bim', BimCat.adj_adj_host]

/-- The adjoint of the support product is the composite of the adjoint inclusions and the inverse
concatenation. -/
theorem adj_M : BimCat.adj S.M = BimCat.adj S.j ≫ BimCat.adj T.mul ≫ (S.j ⊗ₘ S.j) ≫
    (Wf.chainWordAppend [S.iV, S.iVd] [S.iV, S.iVd]).inv := by
  simp only [M, BimCat.adj_comp_bim', BimCat.adj_tensorHom_bim, BimCat.adj_adj_host, Wf.adj_chainWordAppend_hom,
    Category.assoc]

/-- **The loop of the realized product**: `M^† M = τ(1) j^* j`. -/
theorem M_loop : BimCat.adj S.M ≫ S.M = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • S.Q := by
  have hT : BimCat.adj T.mul ≫ T.mul = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • 𝟙 (N.obj T.mem) := T.loop
  rw [adj_M]
  simp only [M, Category.assoc, Iso.inv_hom_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, S.j_iso, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    reassoc_of% hT, Linear.smul_comp, Category.id_comp, Linear.comp_smul]

/-- **The norm of the realized unit**: `U U^† = τ(1)`. -/
theorem Un_norm : S.Un ≫ BimCat.adj S.Un = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • 𝟙 (Wf.chainWord []) := by
  have hT : S.unitC ≫ BimCat.adj S.unitC = (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • 𝟙 (Wf.chainWord []) :=
    T.unitNorm
  rw [Un, BimCat.adj_comp_bim', Category.assoc, reassoc_of% S.j_iso, hT]

/-- The projection of the support letter, read. -/
theorem rd_id_eq : D.rd (.id [x]) = unitLeft S.cut _ ≫ Wf.realizeAt hπ D S.word S.word S.Q := by
  rw [S.read_id, OpeningWireFamily.realizeAt, ← Category.assoc (eqToHom _), ← unitLeft_natural,
    Category.assoc]

/-- The product of the support letter, read. -/
theorem rd_mul_eq : D.rd (.mul x) = unitLeft S.cut _ ≫ Wf.realizeAt hπ D S.word₂ S.word S.M := by
  rw [S.read_mul, OpeningWireFamily.realizeAt, ← Category.assoc (eqToHom _), ← unitLeft_natural,
    Category.assoc]
  rfl

/-- The unit of the support letter, read. -/
theorem rd_unit_eq : D.rd (.unit x) =
    unitLeft S.cut _ ≫ Wf.realizeAt hπ D (Wf.jflat_nil_eq D) S.word S.Un := by
  rw [S.read_unit]
  unfold OpeningWireFamily.realizeAt
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- The component on the empty word, read. -/
theorem rd_nil_eq : D.rd (.id []) =
    unitLeft S.cut _ ≫ Wf.realizeAt hπ D (Wf.jflat_nil_eq D) (Wf.jflat_nil_eq D) (𝟙 (Wf.chainWord [])) := by
  rw [S.read_nil]
  unfold OpeningWireFamily.realizeAt
  erw [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **The cut is a projection on the range of the support letter.** -/
theorem cut_x :
    unitLeft S.cut (D.obj [x]) ≫ unitLeft S.cut (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q =
        unitLeft S.cut (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q ∧
      unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q =
        unitLeft S.cut (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q ∧
      unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫ unitLeft S.cut (D.obj [x]) ≫
          Wf.realizeAt hπ D S.word S.word S.Q =
        unitLeft S.cut (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q ∧
      unitLeft S.cut (D.obj [x]) ≫ unitLeft (BimCat.adj S.cut) (D.obj [x]) ≫
          Wf.realizeAt hπ D S.word S.word S.Q =
        unitLeft S.cut (D.obj [x]) ≫ Wf.realizeAt hπ D S.word S.word S.Q :=
  cut_laws S.cut _ (by rw [OpeningWireFamily.realizeAt_comp, S.Q_idem])
    (by rw [OpeningWireFamily.realizeAt_adj, S.Q_adj])
    (by rw [← S.rd_id_eq]; exact D.id_comp_mem (D.rd_mem _))
    (by rw [← S.rd_id_eq]; exact VWord.adj_rd_id (D := D) [x])

/-- **The cut is a projection on the component on the empty word.** -/
theorem cut_nil :
    unitLeft S.cut (D.obj []) ≫ unitLeft (BimCat.adj S.cut) (D.obj []) ≫
        Wf.realizeAt hπ D (Wf.jflat_nil_eq D) (Wf.jflat_nil_eq D) (𝟙 (Wf.chainWord [])) =
      unitLeft S.cut (D.obj []) ≫ Wf.realizeAt hπ D (Wf.jflat_nil_eq D) (Wf.jflat_nil_eq D) (𝟙 (Wf.chainWord [])) :=
  (cut_laws S.cut _ (by rw [OpeningWireFamily.realizeAt_comp, Category.id_comp])
    (by rw [OpeningWireFamily.realizeAt_adj, show BimCat.adj (𝟙 (Wf.chainWord [])) = 𝟙 _ from
      BimCat.bimDagger.adjoint_id _])
    (by rw [← S.rd_nil_eq]; exact D.id_comp_mem (D.rd_mem _))
    (by rw [← S.rd_nil_eq]; exact VWord.adj_rd_id (D := D) [])).2.2.2

include S in
/-- **The loop of the support letter** (Lemma 15.16): `μ^† μ = τ(1)` on its reading. -/
theorem rd_loop : BimCat.adj (D.rd (.mul x)) ≫ D.rd (.mul x) =
    (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • D.rd (.id [x]) := by
  have hadj : BimCat.adj (unitLeft S.cut (D.obj [x, x])) = unitLeft (BimCat.adj S.cut) (D.obj [x, x]) :=
    unitLeft_adjoint (d := BimCat.bimMonoidalDagger) S.cut _
  rw [S.rd_mul_eq, S.rd_id_eq, BimCat.adj_comp_bim', hadj, OpeningWireFamily.realizeAt_adj, Category.assoc,
    unitLeft_comm_assoc, unitLeft_comm_assoc, OpeningWireFamily.realizeAt_comp, S.M_loop,
    OpeningWireFamily.realizeAt_smul, Linear.comp_smul, Linear.comp_smul, S.cut_x.2.2.1]

include S in
/-- **The unit norm of the support letter** (Lemma 15.16): `η η^† = τ(1)` on the component. -/
theorem rd_unitNorm : D.rd (.unit x) ≫ BimCat.adj (D.rd (.unit x)) =
    (((A.blockAlgebra a).loopValue : ℝ) : ℂ) • D.rd (.id []) := by
  have hadj : BimCat.adj (unitLeft S.cut (D.obj [])) = unitLeft (BimCat.adj S.cut) (D.obj []) :=
    unitLeft_adjoint (d := BimCat.bimMonoidalDagger) S.cut _
  rw [S.rd_unit_eq, S.rd_nil_eq, BimCat.adj_comp_bim', hadj, OpeningWireFamily.realizeAt_adj, Category.assoc,
    ← Category.assoc (Wf.realizeAt hπ D _ _ S.Un), OpeningWireFamily.realizeAt_comp, S.Un_norm,
    OpeningWireFamily.realizeAt_smul, Linear.smul_comp, Linear.comp_smul, ← unitLeft_natural, S.cut_nil]

/-- The first tensor factor of the separability morphism of the support letter, as a map of chain words: the cup
of the lift tensored with the identity. -/
abbrev F1 : Wf.chainWord ([] ++ [S.iV, S.iVd]) ⟶
    Wf.chainWord ([S.iV, S.iVd] ++ ([S.iV, S.iVd] ++ [S.iV, S.iVd])) :=
  (Wf.chainWordAppend [] [S.iV, S.iVd]).hom ≫ ((S.Un ≫ BimCat.adj S.M) ⊗ₘ 𝟙 _) ≫
    (Wf.chainWordAppend ([S.iV, S.iVd] ++ [S.iV, S.iVd]) [S.iV, S.iVd]).inv

/-- The second tensor factor: the identity tensored with the self-crossing followed by the product. -/
abbrev F2 : Wf.chainWord ([S.iV, S.iVd] ++ ([S.iV, S.iVd] ++ [S.iV, S.iVd])) ⟶
    Wf.chainWord ([S.iV, S.iVd] ++ [S.iV, S.iVd]) :=
  (Wf.chainWordAppend [S.iV, S.iVd] ([S.iV, S.iVd] ++ [S.iV, S.iVd])).hom ≫ (𝟙 _ ⊗ₘ (S.Sx ≫ S.M)) ≫
    (Wf.chainWordAppend [S.iV, S.iVd] [S.iV, S.iVd]).inv

end SupportRealization

end SymPlGH.Evaluation.Odd.Record
