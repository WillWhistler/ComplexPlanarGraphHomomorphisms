module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjFix
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The conjugated anchors of a map of words at the cell (Section 15)

Lemma 15.16 (the anchor rule, the projection rule; every full chain passes the unit literally, and the anchor of
a product is the nonzero output of the two units), Section 13 (the slot action `α_g`).

* `openedTr_self`: every map of words has its transport as opened transport;
* `ConjNat`: a map of words of the cell whose conjugates by the conjugations of the frame readings are carried by maps
  natural for the lifts of the cell; closed under composites (`ConjNat.comp`), holding for a natural map with a
  transport fixed by the slot actions (`ConjNat.of_fixed`) and for an actual idempotent (`ConjNat.of_idem`, the
  projection rule);
* `conj_leftInverse`: a map with the conjugated transport of a state of Gram `c • 1`, `c ≠ 0`, has a left inverse;
* `conjAnc_of_conjNat`: the conjugated anchors of `conjLift_of_conjAnchor` from anchors with `ConjNat` and a target
  anchor with Gram `c • 1`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

section TransportGram

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] {K : Type} [Fintype K] [DecidableEq K]
  (ι : 𝒞 → Type) [∀ A, Fintype (ι A)] [∀ A, DecidableEq (ι A)]
  (τ : ∀ {A B : 𝒞}, (A ⟶ B) → Matrix (K × ι B) (K × ι A) ℂ) (adj : ∀ {A B : 𝒞}, (A ⟶ B) → (B ⟶ A))

include τ in
/-- **A map with the conjugated transport of a map of Gram `c • 1` has Gram `c • 1`**, for a faithful transport
taking composites to products and adjoints to adjoints, when the conjugation fixes the transport of `c • 1`. -/
theorem conj_gram (τinj : ∀ {A B : 𝒞} {f g : A ⟶ B}, τ f = τ g → f = g)
    (τcomp : ∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), τ (f ≫ g) = τ g * τ f)
    (τadj : ∀ {A B : 𝒞} (f : A ⟶ B), τ (adj f) = (τ f)ᴴ) {α : Matrix K K ℂ} (hu : αᴴ * α = 1) {E A : 𝒞}
    {c : ℂ} (hfix : kronConj α (τ (c • 𝟙 E)) = τ (c • 𝟙 E)) {g ψ : E ⟶ A} (hg : g ≫ adj g = c • 𝟙 E)
    (hψ : τ ψ = kronConj α (τ g)) : ψ ≫ adj ψ = c • 𝟙 E :=
  τinj (by rw [τcomp, τadj, hψ, kronConj_adjoint, ← kronConj_mul hu, ← τadj, ← τcomp, hg, hfix])

end TransportGram

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY

/-- **Every map of words has its transport as opened transport.** -/
theorem openedTr_self {U V : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ V) : OpenedTr Y g ((CTY) g) :=
  ⟨OpenedCarrierData.isBimMat_mat _, (OpenedCarrierData.cmpHom_mat _).symm⟩

/-- The opened transport of a map is every matrix equal to it. -/
theorem openedTr_of_eq {U V : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ V}
    {X X' : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y g X) (e : X = X') : OpenedTr Y g X' := e ▸ h

/-- **A map of words of the cell whose conjugates are carried by natural maps**: for every conjugation `α` of the
frame readings there is a map with the conjugated transport, natural for the word passages of the lifts. -/
def ConjNat {A B : (onePairRead Y).𝒜} (f : A ⟶ B) : Prop :=
  ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α → ∃ ψ : A ⟶ B,
    OpenedTr Y ψ.hom (kronConj α ((CTY) f.hom)) ∧
      ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)

variable {Y}

set_option maxHeartbeats 600000 in
/-- The maps whose conjugates are carried by natural maps are closed under composites. -/
theorem ConjNat.comp {A B E : (onePairRead Y).𝒜} {f : A ⟶ B} {g : B ⟶ E} (hf : ConjNat Y f)
    (hg : ConjNat Y g) : ConjNat Y (f ≫ g) := by
  intro α hα
  obtain ⟨ψf, tf, nf⟩ := hf α hα
  obtain ⟨ψg, tg, ng⟩ := hg α hα
  have e : kronConj α ((CTY) (f ≫ g).hom) = kronConj α ((CTY) g.hom) * kronConj α ((CTY) f.hom) :=
    (congrArg (kronConj α) ((CTcompY) f.hom g.hom)).trans (kronConj_mul hα.unitary _ _)
  refine ⟨ψf ≫ ψg, openedTr_of_eq Y (OpenedTr.comp Y tf tg) e.symm, fun y => ?_⟩
  have er : (AlphY).realize (ψf ≫ ψg).hom.hom = (AlphY).realize ψf.hom.hom ≫ (AlphY).realize ψg.hom.hom :=
    Detectors.Alpha.Realized.realize_comp (AlphY) _ _
  exact er ▸ (nf y).comp (ng y)

/-- A natural map with a transport fixed by the slot actions carries its own conjugates. -/
theorem ConjNat.of_fixed {A B : (onePairRead Y).𝒜} (f : A ⟶ B) (hfix : TFix Y ((CTY) f.hom))
    (hn : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize f.hom.hom)) :
    ConjNat Y f :=
  fun _ hα => ⟨f, openedTr_of_eq Y (openedTr_self Y f.hom) (hfix.conj_class hα).symm, hn⟩

set_option maxHeartbeats 330000 in
/-- **The conjugates of an actual idempotent are carried by natural maps** (the projection rule, Lemma 15.16). -/
theorem ConjNat.of_idem {A : (onePairRead Y).𝒜} {f : A ⟶ A} (hf : (onePairRead Y).act f) (hidem : f ≫ f = f) :
    ConjNat Y f := by
  intro α hα
  have hct : (CTY) f.hom = cmpFM Y f := cellTransport_of_openedTr Y (openedTr_of_act Y hf).1
  have hX := cmpFM_idem Y hf hidem
  have hmem : kronConj α (cmpFM Y f) ∈ (CompY).mem ((CBaseY) A.obj) ((CBaseY) A.obj) := by
    rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
    · exact (kronConj_by_one (cmpFM Y f)).symm ▸ (openedTr_of_act Y hf).2
    · exact cmpFM_conj_mem Y hf g
    · exact kronConj_kronConj (Y.O.res.α g₀) (Y.O.res.α g₁) (cmpFM Y f) ▸ cmpFM_conj₂_mem Y hf g₀ g₁
  obtain ⟨ψ, tψ, fψ, -⟩ := exists_openedTr_of_mem Y hmem
  exact ⟨ψ, openedTr_of_eq Y tψ (congrArg (kronConj α) hct.symm), fun y =>
    idem_natural Y (idem_of_openedTr_conj Y hX hα.unitary tψ) fψ y⟩

set_option maxHeartbeats 860000 in
variable (Y) in
/-- The transport of the identity of the empty word is `1`. -/
theorem cellTransport_id_nil : (CTY) (𝟙 ((onePairRead Y).wire []).obj) = 1 := by
  show cellTransportE Y ((AlphY).realize (𝟙 _)) = 1
  rw [Detectors.Alpha.Realized.realize_id, rproj_wire Y ((onePairRead Y).wire []).property]
  exact cellTransportE_id_of_coiso Y ((cell_wordObj_coisoY) _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
