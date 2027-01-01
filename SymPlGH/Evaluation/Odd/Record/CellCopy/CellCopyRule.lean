module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyNatural
public import SymPlGH.Evaluation.Odd.Record.FamVacProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRuleRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of the vacuum lift of the cell at a word of all the shores (Section 15)

Lemma 15.16 (an A-bimodule projection on `F_A(T)` is a `K′`-bimodule projection of this
realisation, extended by zero on its ambient word through the isometric inclusion, to which the projection rule
applies), Lemma 15.17 (the copy at the position pairs `c`), Lemma 15.16.

On the words of all the shores at the cell (`CellCopyOld`, `CellCopyNatural`), as `cellRule_of_compress_range` at the
cell:

* `cable_natural_reindex_both`: a cable natural for a matrix read through equivalences of the coordinates of the word
  and of the lift is natural for the matrix;
* `realizedLift`, `realize_realizedLift`: the map of words with a given realization, over any realized alphabet;
* `copyExtOfCompress`, `copyExtOfCompress_actual`: a member `x` of the opened bank read as a supported map of the words
  with projection letters over the joint opening;
* `extHom_copyExtOfCompress`, `copyLiftOfExt`, `copyTransportE_extHom_smul`: its transport is the opening of `x`;
* `copyTransportE_injective`, `CopyRangeFixed`: the transport is faithful; the range of the realization of a word;
* `copyRule_of_compress_range`: **a cable satisfying the rule of the vacuum lift of the cell for the maps of words of
  all the shores satisfies it for an idempotent multiple of a member of the opened bank on the range of the
  realization**; with `copyOld_wordNatural` and `famVacLift_projRule`, `copyOld_rule_of_compress_range`: **the old cable
  of the vacuum lift of the cell through a word of all the shores is natural for such a member**;
* `copyPairsSummand_rule_range`: **the rule for a summand `J_c` of the pairs** at a word of all the shores, read
  through equivalences of the coordinates of the word and of the lift, the form consumed per copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-- **A cable natural for a matrix read through equivalences of the coordinates of both sides is natural for the
matrix**: reading the rows and columns of `Old` through `e` on the coordinates of the word and `F` on those of the
lift carries the rule for `reindex (1 × e) (1 × e) G` to the rule for `G`. -/
theorem cable_natural_reindex_both {K A A' Z Z' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (e : A ≃ A') (F : Z ≃ Z') (Old : Matrix ((K × A') × Z') (Z' × (K × A')) ℂ) (G : Matrix (K × A) (K × A) ℂ)
    (h : Old * ((1 : Matrix Z' Z' ℂ) ⊗ₖ Matrix.reindex ((Equiv.refl K).prodCongr e) ((Equiv.refl K).prodCongr e) G) =
      (Matrix.reindex ((Equiv.refl K).prodCongr e) ((Equiv.refl K).prodCongr e) G ⊗ₖ (1 : Matrix Z' Z' ℂ)) * Old) :
    Old.submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) * ((1 : Matrix Z Z ℂ) ⊗ₖ G) =
      (G ⊗ₖ (1 : Matrix Z Z ℂ)) * Old.submatrix (Prod.map (Prod.map id e) F) (Prod.map F (Prod.map id e)) := by
  set Gr := Matrix.reindex ((Equiv.refl K).prodCongr e) ((Equiv.refl K).prodCongr e) G with hGr
  have er : (Prod.map (Prod.map id e) F : (K × A) × Z → (K × A') × Z') =
      ⇑(((Equiv.refl K).prodCongr e).prodCongr F) := rfl
  have ec : (Prod.map F (Prod.map id e) : Z × (K × A) → Z' × (K × A')) =
      ⇑(F.prodCongr ((Equiv.refl K).prodCongr e)) := rfl
  have hl : ((1 : Matrix Z' Z' ℂ) ⊗ₖ Gr).submatrix (F.prodCongr ((Equiv.refl K).prodCongr e))
      (F.prodCongr ((Equiv.refl K).prodCongr e)) = (1 : Matrix Z Z ℂ) ⊗ₖ G := by
    ext ⟨z, k, a⟩ ⟨z', k', a'⟩
    simp [hGr, Matrix.reindex_apply, Matrix.one_apply, F.injective.eq_iff]
  have hr : (Gr ⊗ₖ (1 : Matrix Z' Z' ℂ)).submatrix (((Equiv.refl K).prodCongr e).prodCongr F)
      (((Equiv.refl K).prodCongr e).prodCongr F) = G ⊗ₖ (1 : Matrix Z Z ℂ) := by
    ext ⟨⟨k, a⟩, z⟩ ⟨⟨k', a'⟩, z'⟩
    simp [hGr, Matrix.reindex_apply, Matrix.one_apply, F.injective.eq_iff]
  rw [er, ec, ← hl, ← hr, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

section RealizedLift

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca] [MonoidalPreadditive Ca]
  [MonoidalLinear ℂ Ca] {dC : MonoidalDagger Ca} {actC : Structure.ActualClass dC} {DC : Chains.ChainData dC actC}
  {L : Type} (A : Detectors.Alpha.Realized DC L)

/-- **The map of words with a given realization**: `ι_U g ι_Vᴴ`. -/
def realizedLift {U V : FreeMonoidalCategory L} (g : DC.wordObj (A.rword U) ⟶ DC.wordObj (A.rword V)) :
    Detectors.Alpha.aread A.obj U ⟶ Detectors.Alpha.aread A.obj V :=
  A.rincl U ≫ g ≫ dC.adjoint (A.rincl V)

/-- The realization of the map with a given realization `g` is `g` cut by the range projections. -/
theorem realize_realizedLift {U V : FreeMonoidalCategory L}
    (g : DC.wordObj (A.rword U) ⟶ DC.wordObj (A.rword V)) :
    A.realize (realizedLift A g) = A.rproj U ≫ g ≫ A.rproj V := by
  simp only [Detectors.Alpha.Realized.realize, realizedLift, Detectors.Alpha.Realized.rproj, Category.assoc]

end RealizedLift

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc

/-! ### The maps of the words of all the shores read from the members of the opened bank -/

/-- **The map of the words with projection letters of all the shores read from a member of the opened bank**:
`J_u ι F(x) ι⁻¹ J_wᴴ`. -/
def copyExtOfCompress {U W : Detectors.Alpha.AWords (FObjY)}
    {x : Matrix (Fin Y.O.k × FYw[W]) (Fin Y.O.k × FYw[U]) ℂ} (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) W)) :
    (FExtY).wordObj ((FAlphY).rword U) ⟶ (FExtY).wordObj ((FAlphY).rword W) :=
  InducedCategory.homMk (ReadWords.extJ (jFY) ((FExtY).wordObj ((FAlphY).rword U)) ≫
    (((FWIsoY) ((FBaseY) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫ ((FWIsoY) ((FBaseY) W)).inv) ≫
    (FDagY).adjoint (ReadWords.extJ (jFY) ((FExtY).wordObj ((FAlphY).rword W))))

/-- **The map read from a member of the opened bank is a supported map over the joint opening** (Section 15). -/
theorem copyExtOfCompress_actual {U W : Detectors.Alpha.AWords (FObjY)}
    {x : Matrix (Fin Y.O.k × FYw[W]) (Fin Y.O.k × FYw[U]) ℂ} (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) W)) :
    copyExtOfCompress Y hx ∈ (FActY).actual :=
  ⟨_, Fine.frameAct_mem_of_compress Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) (BBY) hx,
    rfl⟩

/-- A map between two splittings: `a ≫ (b ≫ g ≫ c) ≫ d = g` when `a ≫ b = 𝟙` and `c ≫ d = 𝟙`. -/
theorem comp_cancel_ends {C : Type*} [Category C] {X Y Z W : C} {a : X ⟶ Y} {b : Y ⟶ X} {c : Z ⟶ W}
    {d : W ⟶ Z} (h1 : a ≫ b = 𝟙 X) (h2 : c ≫ d = 𝟙 Z) (g : X ⟶ Z) : a ≫ (b ≫ g ≫ c) ≫ d = g := by
  rw [Category.assoc, reassoc_of% h1, Category.assoc, h2, Category.comp_id]

/-- **The transport of the map read from a member to the base words is the opening of the member**, at words whose
isometries into their base words are unitary. -/
theorem extHom_copyExtOfCompress {U W : Detectors.Alpha.AWords (FObjY)}
    {x : Matrix (Fin Y.O.k × FYw[W]) (Fin Y.O.k × FYw[U]) ℂ} (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) W))
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U))) (hJW : (FJCY) ((FExtY).wordObj ((FAlphY).rword W))) :
    ReadWords.extHom (jFY) (copyExtOfCompress Y hx) =
      InducedCategory.homMk (((FWIsoY) ((FBaseY) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
        ((FWIsoY) ((FBaseY) W)).inv) := by
  apply InducedCategory.hom_ext
  exact comp_cancel_ends hJU hJW _

/-- **The map of words of all the shores with a given realization `A`**: `ι_U A ι_Wᴴ`. -/
def copyLiftOfExt {U W : Detectors.Alpha.AWords (FObjY)}
    (A : (FExtY).wordObj ((FAlphY).rword U) ⟶ (FExtY).wordObj ((FAlphY).rword W)) : U ⟶ W :=
  InducedCategory.homMk (realizedLift (FAlphY) A)

/-- **The transport of a scaled map read from a member is the scaled opening of the member.** -/
theorem copyTransportE_extHom_smul {U W : Detectors.Alpha.AWords (FObjY)}
    {x : Matrix (Fin Y.O.k × FYw[W]) (Fin Y.O.k × FYw[U]) ℂ} (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) W))
    (t : ℂ) (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U))) (hJW : (FJCY) ((FExtY).wordObj ((FAlphY).rword W))) :
    copyTransportE Y (t • copyExtOfCompress Y hx) =
      t • BimCat.mat (OpenedCarrierData.cmpHom
        (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
        (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) W))
        x hx.1) := by
  have eS : ReadWords.extHom (jFY) (t • copyExtOfCompress Y hx) =
      t • ReadWords.extHom (jFY) (copyExtOfCompress Y hx) := by
    apply InducedCategory.hom_ext
    simp only [ReadWords.extHom, InducedCategory.homMk_hom, ReadWords.smul_hom, Linear.smul_comp,
      Linear.comp_smul]
  have eX := extHom_copyExtOfCompress Y hx hJU hJW
  have e3 := eS.trans (congrArg (t • ·) eX)
  have e2 := congrArg (fun f => OpenedCarrierData.wmat (Fine.wordTransport Y.O.res (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (PcY) (passcY) f.hom)) e3
  have e : Fine.wordTransport Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY)
      (t • (((FWIsoY) ((FBaseY) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫ ((FWIsoY) ((FBaseY) W)).inv)) =
        t • OpenedCarrierData.cmpHom x hx.1 := by
    unfold Fine.wordTransport
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  exact e2.trans ((congrArg BimCat.mat e).trans (BimCat.mat_smul _ _))

/-- **The transport of the maps of the words with projection letters of all the shores is faithful.** -/
theorem copyTransportE_injective {U W : Detectors.Alpha.AWords (FObjY)}
    {φ ψ : (FExtY).wordObj ((FAlphY).rword U) ⟶ (FExtY).wordObj ((FAlphY).rword W)}
    (h : copyTransportE Y φ = copyTransportE Y ψ) : φ = ψ := by
  unfold copyTransportE at h
  have h1 := BimCat.mat_injective h
  have h2 : (ReadWords.extHom (jFY) φ).hom = (ReadWords.extHom (jFY) ψ).hom := by
    have h3 := congrArg (fun k => ((FWIsoY) _).hom ≫ k ≫ ((FWIsoY) _).inv) h1
    simpa only [Fine.wordTransport, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id] using h3
  apply InducedCategory.hom_ext
  have h4 := congrArg (fun k => ReadWords.extJ (jFY) ((FExtY).wordObj ((FAlphY).rword U)) ≫ k ≫
    (FDagY).adjoint (ReadWords.extJ (jFY) ((FExtY).wordObj ((FAlphY).rword W)))) h2
  simp only [ReadWords.extHom, InducedCategory.homMk_hom, Category.assoc,
    ReadWords.extJ_iso (fun a => ((FRngY) a).iso), Category.comp_id] at h4
  simpa only [← Category.assoc, ReadWords.extJ_iso (fun a => ((FRngY) a).iso), Category.id_comp] using h4

/-- **The range of the realization of a word of all the shores holds a matrix**: the transport of the range projection
of the realization of the word (the transport of its identity) fixes it on both sides. -/
def CopyRangeFixed (U : Detectors.Alpha.AWords (FObjY))
    (G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ) : Prop :=
  copyTransportE Y ((FAlphY).rproj U) * G = G ∧ G * copyTransportE Y ((FAlphY).rproj U) = G

/-- **The projection rule on the range of the realization of a word of all the shores, for a rule `Pn` of the maps of
words** (Section 15): if every idempotent multiple of an actual map of words satisfies `Pn`, a cable natural for every
map of words of all the shores whose realization satisfies `Pn` is natural for `G = t F(x)`, `t x` idempotent and `G`
in the range of the realization of `U`, at a word whose isometry into its base word is unitary. -/
theorem copyRule_of_compress_range_of (Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop)
    (hP : ∀ {T : List Bool} {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, A ∈ (FActY).actual → ∀ t : ℂ,
      (t • A) ≫ (t • A) = t • A → Pn (t • A))
    {U : Detectors.Alpha.AWords (FObjY)} {x : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) U)) (t : ℂ) (hidem : (t • x) * (t • x) = t • x)
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U)))
    {G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hG : t • BimCat.mat (OpenedCarrierData.cmpHom
      (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      x hx.1) = G)
    (hEG : CopyRangeFixed Y U G) {Z : Type} [Fintype Z] [DecidableEq Z]
    (Old : Matrix ((Fin Y.O.k × FYw[U]) × Z) (Z × (Fin Y.O.k × FYw[U])) ℂ)
    (hrule : ∀ f : U ⟶ U, Pn ((FAlphY).realize f.hom) →
      Old * ((1 : Matrix Z Z ℂ) ⊗ₖ (FCTY) f) = ((FCTY) f ⊗ₖ (1 : Matrix Z Z ℂ)) * Old) :
    Old * ((1 : Matrix Z Z ℂ) ⊗ₖ G) = (G ⊗ₖ (1 : Matrix Z Z ℂ)) * Old := by
  have hFA := (copyTransportE_extHom_smul Y hx t hJU hJU).trans hG
  have hGG : G * G = G := by
    rw [← hG, show BimCat.mat _ = _ from Fine.wmat_cmpHom_whole _ hx.1]
    exact hidem
  have hnat := hP (copyExtOfCompress_actual Y hx) t
    (copyTransportE_injective Y ((copyTransportE_comp Y _ _).trans
      ((congrArg₂ (· * ·) hFA hFA).trans (hGG.trans hFA.symm))))
  have c := ((congrArg (copyTransportE Y) (realize_realizedLift (FAlphY) (t • copyExtOfCompress Y hx))).trans
    (copyTransportE_comp Y _ _)).trans (congrArg (· * _) (copyTransportE_comp Y _ _))
  have g2 := c.trans (congrArg (fun b => copyTransportE Y ((FAlphY).rproj U) * b *
    copyTransportE Y ((FAlphY).rproj U)) hFA)
  have g4 := (congrArg (· * copyTransportE Y ((FAlphY).rproj U)) hEG.1).trans hEG.2
  have cG := g2.trans g4
  have hreal := copyTransportE_injective Y (cG.trans hFA.symm)
  have h := hrule (copyLiftOfExt Y (t • copyExtOfCompress Y hx)) ((congrArg Pn hreal).mpr hnat)
  have hCT := (copyTransport_eq_copyTransportE Y (copyLiftOfExt Y (t • copyExtOfCompress Y hx))).trans cG
  exact (congrArg (fun N => Old * ((1 : Matrix Z Z ℂ) ⊗ₖ N) = (N ⊗ₖ (1 : Matrix Z Z ℂ)) * Old) hCT).mp h

/-- **The projection rule of the vacuum lift `x₀` of the cell at the words of all the shores** (Lemma 15.16), at
the idempotent multiples of the actual maps. -/
theorem copyVacRule (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x₀ : Bool) {T : List Bool}
    {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T} (hA : A ∈ (FActY).actual) (t : ℂ)
    (idem : (t • A) ≫ (t • A) = t • A) :
    WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀)).wordPassage (t • A) :=
  famVacLift_projRule Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) lxfer
    (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀) hA t idem

/-- **The projection rule on the range of the realization of a word of all the shores** (Section 15): a
cable satisfying the rule of the vacuum lift `x₀` of the cell for every map of words of all the shores whose
realization the lift passes naturally satisfies the rule for `G = t F(x)`, `t x` idempotent and `G` in the range of
the realization of `U`, at a word whose isometry into its base word is unitary. -/
theorem copyRule_of_compress_range (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x₀ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)} {x : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) U)) (t : ℂ) (hidem : (t • x) * (t • x) = t • x)
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U)))
    {G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hG : t • BimCat.mat (OpenedCarrierData.cmpHom
      (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      x hx.1) = G)
    (hEG : CopyRangeFixed Y U G) {Z : Type} [Fintype Z] [DecidableEq Z]
    (Old : Matrix ((Fin Y.O.k × FYw[U]) × Z) (Z × (Fin Y.O.k × FYw[U])) ℂ)
    (hrule : ∀ f : U ⟶ U, WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀)).wordPassage
        ((FAlphY).realize f.hom) →
      Old * ((1 : Matrix Z Z ℂ) ⊗ₖ (FCTY) f) = ((FCTY) f ⊗ₖ (1 : Matrix Z Z ℂ)) * Old) :
    Old * ((1 : Matrix Z Z ℂ) ⊗ₖ G) = (G ⊗ₖ (1 : Matrix Z Z ℂ)) * Old :=
  copyRule_of_compress_range_of Y (fun A => WordNatural ((FVacY) (cellLiftSide Y.M Y.O (cellPair₀ Y) x₀)).wordPassage A)
    (fun hA t idem => copyVacRule Y lxfer x₀ hA t idem)
    hx t hidem hJU hG hEG Old hrule

/-- **The old cable of a strand through a word of all the shores is natural for an idempotent multiple of a member of
the opened bank on the range of the realization of the word** (Section 15), when its passages are natural for every
map whose realization satisfies a rule `Pn` holding at the idempotent multiples of the actual maps. -/
theorem strandCopyOld_rule_of_compress_range (Pn : ∀ {T : List Bool}, ((FExtY).wordObj T ⟶ (FExtY).wordObj T) → Prop)
    (hP : ∀ {T : List Bool} {A : (FExtY).wordObj T ⟶ (FExtY).wordObj T}, A ∈ (FActY).actual → ∀ t : ℂ,
      (t • A) ≫ (t • A) = t • A → Pn (t • A))
    (Zw : Detectors.Alpha.AWords (FObjY)) (p : ∀ U, Zw ⊗ U ⟶ U ⊗ Zw)
    (hnat : ∀ {U : Detectors.Alpha.AWords (FObjY)} (f : U ⟶ U), Pn ((FAlphY).realize f.hom) →
      (Zw ◁ f) ≫ p U = p U ≫ (f ▷ Zw))
    {U : Detectors.Alpha.AWords (FObjY)} {x : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) U)) (t : ℂ) (hidem : (t • x) * (t • x) = t • x)
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U)))
    {G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hG : t • BimCat.mat (OpenedCarrierData.cmpHom
      (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      x hx.1) = G)
    (hEG : CopyRangeFixed Y U G) :
    strandCopyOld Y Zw p U * ((1 : Matrix FYw[Zw] FYw[Zw] ℂ) ⊗ₖ G) =
      (G ⊗ₖ (1 : Matrix FYw[Zw] FYw[Zw] ℂ)) * strandCopyOld Y Zw p U :=
  copyRule_of_compress_range_of Y Pn hP hx t hidem hJU hG hEG (strandCopyOld Y Zw p U)
    (fun f hf => strandCopyOld_natural Y Zw p f (hnat f hf))

/-- **The old cable of the vacuum lift of the cell through a word of all the shores is natural for an idempotent
multiple of a member of the opened bank on the range of the realization of the word** (Section 15):
`copyRule_of_compress_range` with the rule `copyOld_wordNatural`. -/
theorem copyOld_rule_of_compress_range (lxfer : LocalToFine D period Y.M.X Y.hl Y.hr) (x₀ : Bool)
    {U : Detectors.Alpha.AWords (FObjY)} {x : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hx : x ∈ (FCmpY).mem ((FBaseY) U) ((FBaseY) U)) (t : ℂ) (hidem : (t • x) * (t • x) = t • x)
    (hJU : (FJCY) ((FExtY).wordObj ((FAlphY).rword U)))
    {G : Matrix (Fin Y.O.k × FYw[U]) (Fin Y.O.k × FYw[U]) ℂ}
    (hG : t • BimCat.mat (OpenedCarrierData.cmpHom
      (D₁ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      (D₂ := Fine.wordData Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (PcY) (passcY) ((FBaseY) U))
      x hx.1) = G)
    (hEG : CopyRangeFixed Y U G) :
    copyOld Y x₀ U * ((1 : Matrix FYw[FXl[x₀]] FYw[FXl[x₀]] ℂ) ⊗ₖ G) =
      (G ⊗ₖ (1 : Matrix FYw[FXl[x₀]] FYw[FXl[x₀]] ℂ)) * copyOld Y x₀ U :=
  copyRule_of_compress_range Y lxfer x₀ hx t hidem hJU hG hEG (copyOld Y x₀ U)
    (fun f hf => copyOld_wordNatural Y x₀ f hf)

open scoped Notation.K_Pab Notation.Wab

/-! ### The summands of the pairs -/

/-- **A summand of the pairs read on the coordinates of the base word of `U`.** -/
abbrev copySummandRead {U : Detectors.Alpha.AWords (FObjY)} {a b : Word (ShoreCharged ⊕ Bool)}
    (e : Wab ≃ Fine.wordTy (YB) ((FBaseY) U)) (J : Type) [Fintype J] [DecidableEq J] (eJ : J ≃ Fin (Fintype.card J))
    (X : Matrix ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b)
      ((S.outer.Tup (K′) × Fine.wordTy (YB) a) × Fine.wordTy (YB) b) ℂ) (cp : J → PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) (Fin Y.O.k × Fine.wordTy (YB) ((FBaseY) U)) ℂ :=
  Matrix.reindex ((Equiv.refl (Fin Y.O.k)).prodCongr e) ((Equiv.refl (Fin Y.O.k)).prodCongr e)
    (pairsSummand S.outer Y.O J eJ X cp)


end RNatCell

end SymPlGH.Evaluation.Odd.Record
