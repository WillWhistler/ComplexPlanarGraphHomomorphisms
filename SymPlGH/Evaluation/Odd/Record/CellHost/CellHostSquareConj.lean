module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquareNat
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The square of a cut crossing with a host map from conjugated anchors (Section 15)

Lemma 15.17 (the relative crossing at two independent slot pairs), Section 15,
Lemma 15.16 (the anchor rule), Section 15 (every full chain passes the realized units at every cut,
by the genuine mates and the positions), Lemma 13.27 (the slot action `α_g`).

* `conj_anchor_eq₂`: a map whose transport is a unitary conjugate of that of `h` carries the conjugates of the anchors
  of `h`, for a faithful transport taking composites to products;
* `SlotConjClass`: the conjugations used by the frame readings, by the identity, one slot action or a product of two;
* `conjLift_of_conjAnchor`: the lifts of the cell carry the slot-conjugate class of an actual map, from conjugates of
  its anchors natural for the lifts with a left inverse of the conjugated target anchor;
* `conjLift_of_conjAnchor`: the lifts of the cell carry the slot-conjugate class of an actual map, from conjugates of
  its anchors natural for the lifts, with a left inverse of the conjugated target anchor;
* `kPair_cutCab_square_conjAnchored`: the square of a cut crossing with such a map of passive words at two slot pairs,
  from the bridge.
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

section TransportAnchor₂

variable {𝒞 : Type*} [Category 𝒞] {K : Type} [Fintype K] [DecidableEq K] (ι : 𝒞 → Type) [∀ A, Fintype (ι A)]
  [∀ A, DecidableEq (ι A)] (τ : ∀ {A B : 𝒞}, (A ⟶ B) → Matrix (K × ι B) (K × ι A) ℂ)

include τ in
/-- **A map whose transport is a unitary conjugate of that of `h` carries the conjugates of the anchors of `h`**: if
`g₀ h = h₀`, and `gα`, `hα` have the conjugated transports of `g₀`, `h₀`, then `gα ψ = hα`, for a faithful transport
taking composites to products. -/
theorem conj_anchor_eq₂ (τinj : ∀ {A B : 𝒞} {f g : A ⟶ B}, τ f = τ g → f = g)
    (τcomp : ∀ {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C), τ (f ≫ g) = τ g * τ f)
    {α : Matrix K K ℂ} (hu : αᴴ * α = 1) {E A B : 𝒞} {h ψ : A ⟶ B} {g₀ gα : E ⟶ A} {h₀ hα : E ⟶ B}
    (e : g₀ ≫ h = h₀) (hψ : τ ψ = kronConj α (τ h)) (hg : τ gα = kronConj α (τ g₀))
    (hh : τ hα = kronConj α (τ h₀)) : gα ≫ ψ = hα :=
  τinj (by rw [τcomp, hψ, hg, ← kronConj_mul hu, ← τcomp, e, hh])

end TransportAnchor₂

namespace RNatCell

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)









/-- **The conjugations of the frame readings**: by the identity, by one slot action or by a product of two. -/
def SlotConjClass (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) : Prop :=
  α = 1 ∨ (∃ g : SlotPerm (S.outer.slotCount Y.O.sort), α = Y.O.res.α g) ∨
    ∃ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), α = Y.O.res.α g₀ * Y.O.res.α g₁

/-- The conjugations of the frame readings are unitary. -/
theorem SlotConjClass.unitary {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α) : αᴴ * α = 1 := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · rw [Matrix.conjTranspose_one, Matrix.mul_one]
  · exact Fine.slotAct_adj_mul Y.O.res g
  · exact unitary_mul_unitary (Fine.slotAct_adj_mul Y.O.res g₀) (Fine.slotAct_adj_mul Y.O.res g₁)

/-- **A map whose opened transport is a conjugate of that of an actual map `h` is natural for every lift of the cell,
when the anchors of `h` have conjugates natural for the lifts, with a left inverse of the conjugated target anchor**
(Lemma 15.16, the anchor rule, Section 15). -/
theorem conjClass_natural_of_conjAnchor {A B : (onePairRead Y).𝒜} {h : A ⟶ B} (hh : (onePairRead Y).act h)
    {g₀ : (onePairRead Y).wire [] ⟶ A} {h₀ : (onePairRead Y).wire [] ⟶ B} (e : g₀ ≫ h = h₀)
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hu : αᴴ * α = 1)
    {gα : (onePairRead Y).wire [] ⟶ A} {hα : (onePairRead Y).wire [] ⟶ B}
    (tg : OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom))) (th : OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)))
    (ng : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom))
    (nh : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom))
    {ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _} (hρ : (AlphY).realize hα.hom.hom ≫ ρ = 𝟙 _) {ψ : A ⟶ B}
    (tψ : OpenedTr Y ψ.hom (kronConj α (cmpFM Y h))) (fψ : (AlphY).realize ψ.hom.hom ∈ (FullCY).actual)
    (y : Bool ⊕ Bool) : WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
  have hψ : (CTY) ψ.hom = kronConj α ((CTY) h.hom) :=
    (cellTransport_of_openedTr Y tψ).trans
      (congrArg (kronConj α) (cellTransport_of_openedTr Y (openedTr_of_act Y hh).1).symm)
  have e' : gα.hom ≫ ψ.hom = hα.hom :=
    conj_anchor_eq₂ (𝒞 := Detectors.Alpha.AWords (LObjY)) (fun A => Fine.wordTy (YB) ((CBaseY) A))
      (fun f => (CTY) f) (fun h => (CTinjY) h) (fun f g => (CTcompY) f g) hu (congrArg (fun φ => φ.hom) e) hψ
      (cellTransport_of_openedTr Y tg) (cellTransport_of_openedTr Y th)
  exact realized_natural_of_anchor (AlphY) (Y.codeLifts_anchorLawOn_full y)
    (congrArg InducedCategory.Hom.hom e') fψ (ng y) (nh y) hρ

/-- **The slot-conjugate class of an actual map is carried by the lifts of the cell, from conjugated anchors**
(Lemma 15.16, the anchor rule, Lemma 15.17): if `g₀ h = h₀` and, for every conjugation `α` of the class, there
are maps `gα`, `hα` with the conjugated transports of `g₀`, `h₀`, natural for the lifts, with a left inverse of `hα`,
then the realization of `h`, and of every map supported over the whole bank whose opened transport is a conjugate of
that of `h` by one or two slot permutations, is natural for the word passages of the lifts. -/
theorem conjLift_of_conjAnchor {A B : (onePairRead Y).𝒜} {h : A ⟶ B} (hh : (onePairRead Y).act h)
    (g₀ : (onePairRead Y).wire [] ⟶ A) (h₀ : (onePairRead Y).wire [] ⟶ B) (e : g₀ ≫ h = h₀)
    (anc : ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α →
      ∃ (gα : (onePairRead Y).wire [] ⟶ A) (hα : (onePairRead Y).wire [] ⟶ B)
        (ρ : (ExtCY).wordObj ((AlphY).rword B.obj) ⟶ 𝟙_ _),
        OpenedTr Y gα.hom (kronConj α ((CTY) g₀.hom)) ∧ OpenedTr Y hα.hom (kronConj α ((CTY) h₀.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize gα.hom.hom)) ∧
        (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize hα.hom.hom)) ∧
        (AlphY).realize hα.hom.hom ≫ ρ = 𝟙 _) :
    (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize h.hom.hom)) ∧
    (∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : A ⟶ B,
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) → (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) ∧
    ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort), ∀ ψ : A ⟶ B,
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
          ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
  have key : ∀ (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ), SlotConjClass Y α → ∀ (ψ : A ⟶ B) (Xψ : Matrix
      (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) B.obj)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) A.obj)) ℂ),
      Xψ = kronConj α (cmpFM Y h) → OpenedTr Y ψ.hom Xψ → (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
    intro α hα ψ Xψ hX tψ fψ
    subst hX
    obtain ⟨gα, hα', ρ, tg, th, ng, nh, hρ⟩ := anc α hα
    exact conjClass_natural_of_conjAnchor Y hh e hα.unitary tg th ng nh hρ tψ fψ
  exact ⟨key 1 (Or.inl rfl) h _ (kronConj_by_one _).symm (openedTr_of_act Y hh).1 (realize_wholeBank_of_act Y hh),
    fun g₁ ψ tψ fψ => key _ (Or.inr (Or.inl ⟨g₁, rfl⟩)) ψ _ rfl tψ fψ,
    fun g₀' g₁ ψ tψ fψ => key _ (Or.inr (Or.inr ⟨g₀', g₁, rfl⟩)) ψ _ (kronConj_kronConj _ _ _) tψ fψ⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
