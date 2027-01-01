module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjVector
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCabRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeAnchorFull
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The square of a cut crossing with a host map from naturality on its slot-conjugate class (Lemmas 15.17 and 15.16)

Lemma 15.17 (the relative crossing at two independent slot pairs), Section 15,
Lemma 15.16 (the projection rule), Lemma 15.17, Lemma 13.27 (the slot action `α_g`).

* `kPair_cutCab_square_of_lifts`: the square of a cut crossing with a map of passive words at two slot pairs, from a
  bridge giving the square with every map whose realization is natural for the word passages of the lifts of the cell,
  and that naturality for the map and for its slot-conjugate class;
* `eq_of_openedTr_conj_idem`, `conjIdem_natural`: a map whose opened transport is a slot conjugate of the compression
  of the full member of an idempotent actual map is idempotent, so its realization is natural for every lift of the cell
  when it is supported over the whole bank (the projection rule);
* `kPair_cutCab_square_idem`: the square for an idempotent actual map of passive words, from the bridge alone.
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

/-- Composites conjugated by transports along equations of objects. -/
theorem comp_conj_eqToHom {𝒞 : Type*} [Category 𝒞] {A A' B B' E E' : 𝒞} (h1 : A = A') (h2 : B = B') (h3 : E = E')
    (f : A' ⟶ B') (g : B' ⟶ E') :
    eqToHom h1 ≫ (f ≫ g) ≫ eqToHom h3.symm =
      (eqToHom h1 ≫ f ≫ eqToHom h2.symm) ≫ (eqToHom h2 ≫ g ≫ eqToHom h3.symm) := by
  subst h1 h2 h3
  simp

section ConjAnchor

variable {X : Type} [Fintype X] [DecidableEq X] {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]

/-- The conjugation by a product is the composite of the conjugations. -/
theorem kronConj_kronConj (a b : Matrix X X ℂ) (G : Matrix (X × Yb) (X × Ya) ℂ) :
    kronConj a (kronConj b G) = kronConj (a * b) G := by
  unfold kronConj
  have e1 : ((a * b) ⊗ₖ (1 : Matrix Yb Yb ℂ)) = (a ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (b ⊗ₖ (1 : Matrix Yb Yb ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((a * b) ⊗ₖ (1 : Matrix Ya Ya ℂ)) = (a ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (b ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [e1, e2, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The conjugation by the identity is the identity. -/
theorem kronConj_by_one (G : Matrix (X × Yb) (X × Ya) ℂ) : kronConj (1 : Matrix X X ℂ) G = G := by
  unfold kronConj
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A product of unitaries is unitary. -/
theorem unitary_mul_unitary {a b : Matrix X X ℂ} (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) : (a * b)ᴴ * (a * b) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ, ha, Matrix.one_mul, hb]

end ConjAnchor

section TransportAnchor

variable {𝒞 : Type*} [Category 𝒞] {K : Type} [Fintype K] [DecidableEq K] (ι : 𝒞 → Type) [∀ A, Fintype (ι A)]
  [∀ A, DecidableEq (ι A)] (τ : ∀ {A B : 𝒞}, (A ⟶ B) → Matrix (K × ι B) (K × ι A) ℂ)

end TransportAnchor

/-- **The anchor rule through a realized alphabet**: a map of words carrying a natural anchor of the unit word to a
natural anchor with a left inverse is natural, when its realization lies in the class of the rule. -/
theorem realized_natural_of_anchor {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
    [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}
    {D : ChainData d act} {L : Type} (A : Detectors.Alpha.Realized D L) {X : 𝒞}
    {r : ∀ T, Passage d X (D.wordObj T)} {S' : ∀ {T T' : List Bool}, (D.wordObj T ⟶ D.wordObj T') → Prop}
    (law : Detectors.Alpha.AnchorLawOn S' r) {V W : FreeMonoidalCategory L}
    {g₀ : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj V}
    {ψ : Detectors.Alpha.aread A.obj V ⟶ Detectors.Alpha.aread A.obj W}
    {h₀ : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj W}
    (e : g₀ ≫ ψ = h₀) (hf : S' (A.realize ψ)) (hg : WordNatural r (A.realize g₀))
    (hh : WordNatural r (A.realize h₀)) {ρ : D.wordObj (A.rword W) ⟶ 𝟙_ 𝒞} (hρ : A.realize h₀ ≫ ρ = 𝟙 _) :
    WordNatural r (A.realize ψ) :=
  law.of_retraction hf ((Detectors.Alpha.Realized.realize_comp A g₀ ψ).symm.trans (congrArg A.realize e)) hg hh hρ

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


/-- **Two maps with the same opened transport are equal.** -/
theorem eq_of_openedTr {U V : Detectors.Alpha.AWords (LObjY)} {g g' : U ⟶ V}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) V)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (h : OpenedTr Y g X) (h' : OpenedTr Y g' X) : g = g' :=
  (CTinjY) ((cellTransport_of_openedTr Y h).trans (cellTransport_of_openedTr Y h').symm)

/-- **A map whose opened transport is a unitary conjugate of an idempotent matrix is idempotent.** -/
theorem idem_of_openedTr_conj {U : Detectors.Alpha.AWords (LObjY)} {ψ : U ⟶ U}
    {X : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (hX : X * X = X) {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hu : αᴴ * α = 1) (tψ : OpenedTr Y ψ (kronConj α X)) :
    ψ ≫ ψ = ψ := by
  have t2 := OpenedTr.comp Y tψ tψ
  rw [← kronConj_mul hu, hX] at t2
  exact eq_of_openedTr Y t2 tψ

/-- **The realization of an idempotent map supported over the whole bank is natural for every lift of the cell**
(the projection rule, Lemmas 15.16 and 15.17). -/
theorem idem_natural {U : Detectors.Alpha.AWords (LObjY)} {ψ : U ⟶ U} (hidem : ψ ≫ ψ = ψ)
    (fψ : (AlphY).realize ψ.hom ∈ (FullCY).actual) (y : Bool ⊕ Bool) :
    WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom) := by
  have e : (AlphY).realize ψ.hom ≫ (AlphY).realize ψ.hom = (AlphY).realize ψ.hom :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) ψ.hom ψ.hom).symm.trans
      (congrArg (fun φ : U ⟶ U => (AlphY).realize φ.hom) hidem)
  exact Y.codeLifts_projRule_full y _ _ fψ e

/-- **The square of a cut crossing with a map of passive words at two slot pairs from the naturality of the map and of
its slot-conjugate class for the lifts of the cell** (Lemma 15.17), given a bridge from that naturality
to the square with the cut crossing. -/
theorem kPair_cutCab_square_of_lifts {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) (T T' : PassiveWord S)
    {h : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree} (hh : (onePairRead Y).act h)
    (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (L' : Matrix (T'.W × openedIdx S Os.word) (openedIdx S Os.word × T'.W) ℂ)
    (hL : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T.carrier) (T.carrier.tensor (oldCarrier S Os.word))
      L)
    (hL' : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T'.carrier)
      (T'.carrier.tensor (oldCarrier S Os.word)) L')
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ))
    (hT' : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T'.tree =
      L'.submatrix (Prod.map T'.ξ id) (Prod.map id T'.ξ))
    (bridge : ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree,
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        ((onePairRead Y).wire Xs.l ◁ ψ) ≫ Xs.cutCab T'.tree = Xs.cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire Xs.l))
    (nat : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize h.hom.hom))
    (nat₂ : ∀ g₀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort),
      ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree,
        OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (kronConj (Y.O.res.α g₁) (cmpFM Y h))) →
          (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
            ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom))
    (nat₁ : ∀ g₁ : SlotPerm (S.outer.slotCount Y.O.sort),
      ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T'.tree,
        OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₁) (cmpFM Y h)) →
          (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
            ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) h ≫ (kPairRead Y).place (Xs.cutCab T'.tree) =
      (kPairRead Y).place (Xs.cutCab T.tree) ≫ (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) h :=
  kPair_cutCab_square_of_conj Y Xs T T' hh L L' hL hL' hT hT' (bridge h nat)
    (fun g₀ g₁ ψ tψ fψ => bridge ψ (nat₂ g₀ g₁ ψ tψ fψ)) (fun g₁ ψ tψ fψ => bridge ψ (nat₁ g₁ ψ tψ fψ))

/-- **The square of a cut crossing with an idempotent actual map of a passive word at two slot
pairs** (Lemmas 15.17 and 15.16): the map and its slot conjugates are idempotent and supported over
the whole bank, so the projection rule makes
them natural for the lifts of the cell, and the bridge gives the squares. -/
theorem kPair_cutCab_square_idem {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os) (T : PassiveWord S)
    {h : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T.tree} (hh : (onePairRead Y).act h)
    (hidem : h ≫ h = h) (fh : (AlphY).realize h.hom.hom ∈ (FullCY).actual)
    (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hL : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T.carrier) (T.carrier.tensor (oldCarrier S Os.word))
      L)
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ))
    (bridge : ∀ ψ : (onePairRead Y).evalTree T.tree ⟶ (onePairRead Y).evalTree T.tree,
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        ((onePairRead Y).wire Xs.l ◁ ψ) ≫ Xs.cutCab T.tree = Xs.cutCab T.tree ≫ (ψ ▷ (onePairRead Y).wire Xs.l)) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) h ≫ (kPairRead Y).place (Xs.cutCab T.tree) =
      (kPairRead Y).place (Xs.cutCab T.tree) ≫ (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) h := by
  have hX := cmpFM_idem Y hh hidem
  have hidem' : h.hom ≫ h.hom = h.hom := congrArg (fun φ => φ.hom) hidem
  refine kPair_cutCab_square_of_lifts Y Xs T T hh L L hL hL hT hT bridge (idem_natural Y hidem' fh) ?_ ?_
  · intro g₀ g₁ ψ tψ fψ
    have hX₁ := Fine.kronConj_idem (R := Y.O.res) g₁ hX
    exact idem_natural Y (idem_of_openedTr_conj Y hX₁ (Fine.slotAct_adj_mul Y.O.res g₀) tψ) fψ
  · intro g₁ ψ tψ fψ
    exact idem_natural Y (idem_of_openedTr_conj Y hX (Fine.slotAct_adj_mul Y.O.res g₁) tψ) fψ

/-- **The realization of maps of words as maps of the reading at the pair takes composites to composites.** -/
theorem realizeWire_comp {U V W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ V) (g' : V ⟶ W) :
    Y.realizeWire (g ≫ g') = Y.realizeWire g ≫ Y.realizeWire g' :=
  ObjectProperty.hom_ext _ (InducedCategory.hom_ext
    ((congrArg (fun φ => eqToHom (Y.wire_aread _) ≫ φ ≫ eqToHom (Y.wire_aread _).symm)
      (Detectors.Alpha.Realized.realize_comp (AlphY) g.hom g'.hom)).trans
      (comp_conj_eqToHom (Y.wire_aread ((AlphY).rword U)) (Y.wire_aread ((AlphY).rword V))
        (Y.wire_aread ((AlphY).rword W)) _ _)))

/-- **The realization of an idempotent map of words is idempotent as a map of the reading at the pair.** -/
theorem realizeWire_idem {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} (hidem : e ≫ e = e) :
    Y.realizeWire e ≫ Y.realizeWire e = Y.realizeWire e :=
  (realizeWire_comp Y e e).symm.trans (congrArg Y.realizeWire hidem)

/-- **An actual map of the reading at the pair has its realization supported over the whole bank.** -/
theorem realize_wholeBank_of_act {U V : (onePairRead Y).𝒜} {ψ : U ⟶ V} (hψ : (onePairRead Y).act ψ) :
    (AlphY).realize ψ.hom.hom ∈ (FullCY).actual :=
  Chains.rangeLetterAct_mono (fun h => Fine.pairOpenedAct_le _ h) _ _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hψ)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
