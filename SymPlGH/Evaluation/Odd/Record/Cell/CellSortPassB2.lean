module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the passages of a code of the cell realized on the word of its realization list (Section 15)

See Section 15.

At the cell of a support pair:

* `liftE`: a map of the realization words of two objects of the reading at the pair as a map of the reading; its
  realization is the map (`realize_liftE`);
* `conjLift_transfer`: the slot-conjugate class carried by the lifts passes between maps of the reading whose
  realizations agree up to the comparisons of equal words;
* `conjLift_wordPassOf`: B2 at the passages of the word of a code whose unit carries its conjugates (anchors
  `u ⊗ σ → σ ⊗ u`);
* `conjLift_sortPass`, `conjLift_sortPass_of_cut`: **B2 at the passages of a code of the cell realized on the word of
  its realization list** (`sortRealized`), the form `hpass` of the codes of the cell.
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

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞}

/-- Identifications of objects are actual. -/
theorem eqToHom_mem_act (act : ActualClass d) {X X' : 𝒞} (e : X = X') : eqToHom e ∈ act.actual := by
  subst e
  exact act.id_mem _

/-- The unit followed by a passage flipping the unit, fed with a state of the letter. -/
theorem pass_anchor_id {A L : 𝒞} {u : 𝟙_ 𝒞 ⟶ A} {p : A ⊗ L ⟶ L ⊗ A}
    (hp : (u ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ u)) (σ : 𝟙_ 𝒞 ⟶ L) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ σ)) ≫ p = (λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u) := by
  have h := RNatCell.pass_anchor (e := 𝟙 A) (Category.comp_id u) hp σ
  rwa [MonoidalCategory.id_whiskerRight, Category.id_comp] at h

end Generic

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
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y



variable {Y}

/-! ### Maps of the realization words as maps of the reading at the pair -/

/-- **A map of the realization words of two objects of the reading at the pair as a map of the reading.** -/
def liftE {A B : (RY).𝒜} (X : (ExtCY).wordObj ((AlphY).rword A.obj) ⟶ (ExtCY).wordObj ((AlphY).rword B.obj)) :
    A ⟶ B :=
  ObjectProperty.homMk (InducedCategory.homMk ((AlphY).rincl A.obj ≫ X ≫ (EDagY).adjoint ((AlphY).rincl B.obj)))

set_option maxHeartbeats 650000 in
/-- The realization of a lifted map is the map. -/
theorem realize_liftE {A B : (RY).𝒜}
    (X : (ExtCY).wordObj ((AlphY).rword A.obj) ⟶ (ExtCY).wordObj ((AlphY).rword B.obj)) :
    (AlphY).realize (liftE (Y := Y) X).hom.hom = X := by
  have hA := rproj_wire Y A.property
  have hB := rproj_wire Y B.property
  change (EDagY).adjoint ((AlphY).rincl A.obj) ≫ ((AlphY).rincl A.obj ≫ X ≫
    (EDagY).adjoint ((AlphY).rincl B.obj)) ≫ (AlphY).rincl B.obj = X
  calc _ = (AlphY).rproj A.obj ≫ X ≫ (AlphY).rproj B.obj := by simp only [Category.assoc]
    _ = X := by rw [hA, hB, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 2750000 in
/-- **The slot-conjugate class carried by the lifts passes between maps of the reading at the pair whose
realizations agree up to the comparisons of equal words.** -/
theorem conjLift_transfer {A B A' B' : (RY).𝒜} {h : A ⟶ B} {h' : A' ⟶ B'} (hh : (RY).act h)
    (hh' : (RY).act h') (hA : (AlphY).rword A'.obj = (AlphY).rword A.obj)
    (hB : (AlphY).rword B'.obj = (AlphY).rword B.obj)
    (e : (AlphY).realize h'.hom.hom = eqToHom (congrArg (ExtCY).wordObj hA) ≫ (AlphY).realize h.hom.hom ≫
      eqToHom (congrArg (ExtCY).wordObj hB.symm))
    (hC : ConjLiftForm (Y := Y) h) : ConjLiftForm (Y := Y) h' := by
  have ct : ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, ∀ ψ' : A' ⟶ B',
      OpenedTr Y ψ'.hom (kronConj α (cmpFM Y h')) → (AlphY).realize ψ'.hom.hom ∈ (FullCY).actual →
        ∃ ψ : A ⟶ B, OpenedTr Y ψ.hom (kronConj α (cmpFM Y h)) ∧ (AlphY).realize ψ.hom.hom ∈ (FullCY).actual ∧
          (AlphY).realize ψ.hom.hom = eqToHom (congrArg (ExtCY).wordObj hA.symm) ≫ (AlphY).realize ψ'.hom.hom ≫
            eqToHom (congrArg (ExtCY).wordObj hB) := by
    intro α ψ' tψ' fψ'
    refine ⟨liftE (Y := Y) (eqToHom (congrArg (ExtCY).wordObj hA.symm) ≫ (AlphY).realize ψ'.hom.hom ≫
      eqToHom (congrArg (ExtCY).wordObj hB)), openedTr_of_eq Y (openedTr_self Y _) ?_, ?_, realize_liftE _⟩
    · have t' := cellTransport_of_openedTr Y tψ'
      rw [← cellTransport_of_openedTr Y (openedTr_of_act Y hh').1] at t'
      change (TEY) ((AlphY).realize ψ'.hom.hom) = kronConj α ((TEY) ((AlphY).realize h'.hom.hom)) at t'
      rw [e] at t'
      rw [← cellTransport_of_openedTr Y (openedTr_of_act Y hh).1]
      change (TEY) ((AlphY).realize (liftE (Y := Y) _).hom.hom) = kronConj α ((TEY) ((AlphY).realize h.hom.hom))
      rw [realize_liftE]
      exact te_conj_eqToHom_inv hA hB t'
    · rw [realize_liftE]
      exact (FullCY).comp_mem (eqToHom_mem_act (FullCY) _) ((FullCY).comp_mem fψ' (eqToHom_mem_act (FullCY) _))
  have back : ∀ ψ : A ⟶ B, ∀ ψ' : A' ⟶ B',
      (AlphY).realize ψ.hom.hom = eqToHom (congrArg (ExtCY).wordObj hA.symm) ≫ (AlphY).realize ψ'.hom.hom ≫
        eqToHom (congrArg (ExtCY).wordObj hB) →
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ'.hom.hom) := by
    intro ψ ψ' eψ nψ y
    have n := wordNatural_eqToHom_conj hA hB.symm (congrArg (ExtCY).wordObj hA)
      (congrArg (ExtCY).wordObj hB.symm) (nψ y)
    rw [eψ] at n
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.comp_id] using n
  refine ⟨fun y => ?_, fun g₁ ψ' tψ' fψ' => ?_, fun g₀ g₁ ψ' tψ' fψ' => ?_⟩
  · rw [e]
    exact wordNatural_eqToHom_conj hA hB.symm _ _ (hC.1 y)
  · obtain ⟨ψ, tψ, fψ, eψ⟩ := ct _ ψ' tψ' fψ'
    exact back ψ ψ' eψ (hC.2.1 g₁ ψ tψ fψ)
  · rw [kronConj_kronConj] at tψ'
    obtain ⟨ψ, tψ, fψ, eψ⟩ := ct _ ψ' tψ' fψ'
    rw [← kronConj_kronConj] at tψ
    exact back ψ ψ' eψ (hC.2.2 g₀ g₁ ψ tψ fψ)

/-! ### B2 at the passages of the word of a code -/

section WordPassOf

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  (K : CellWordCode Y U e mu u) (hu : ConjNat Y (Y.realizeWire u)) {r : U ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))}
  (hr : r.hom ∈ (EActY).actual) {c : ℂ} (hc : c ≠ 0) (hback : u.hom ≫ r.hom = c • 𝟙 _)
  {Pi : Detectors.Alpha.aread (LObjY) U ⟶ Detectors.Alpha.aread (LObjY) U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

include K hu hr hc hback

/-- **B2 at the passages of the word of a code whose unit carries its conjugates**: the anchors `u ⊗ σ → σ ⊗ u`. -/
theorem conjLift_wordPassOf (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (wordPass Y Pp b)) := by
  have hanc : ((λ_ _).inv ≫ (u ⊗ₘ wireLetterState (Y := Y) b)) ≫ wordPass Y Pp b =
      (λ_ _).inv ≫ (wireLetterState (Y := Y) b ⊗ₘ u) :=
    InducedCategory.hom_ext (pass_anchor_id (A := Detectors.Alpha.aread (LObjY) U) (u := u.hom)
      (p := (Pp.pass b).map) (Pp.natUnit b) (wireState (ExtCY) b))
  have hback' : ((λ_ _).inv ≫ (wireLetterState (Y := Y) b ⊗ₘ u)) ≫
      ((wireLetterRetr (Y := Y) b ⊗ₘ r) ≫ (λ_ _).hom) = c • 𝟙 _ :=
    InducedCategory.hom_ext (tensor_states_back (wireState_retr b) hback)
  have hract : (RY).act (Y.realizeWire ((wireLetterRetr (Y := Y) b ⊗ₘ r) ≫ (λ_ _).hom)) :=
    realizeWire_act' ((EActY).comp_mem (actual_tensorHom_mem (EActY) (wireLetterRetr_actual b) hr)
      ((EActY).leftUnitor_mem _))
  exact conjLift_of_conjAnchor Y (realizeWire_act' (g := wordPass Y Pp b) (Pp.pass_actual b)) _ _
    ((realizeWire_comp Y _ _).symm.trans (congrArg Y.realizeWire hanc))
    (conjAnc_of_retract (conjNat_tensorStates hu (cutState_wireLetter b).conj_nat)
      (conjNat_tensorStates (cutState_wireLetter b).conj_nat hu) hract hc (realizeWire_back hback'))

end WordPassOf

/-! ### B2 at the passages of a code realized on the word of its realization list -/

/-- The realization of the passage of a code on the word of its realization list is the realization at the pair of
the passage of its word, between the comparisons of equal words. -/
theorem realize_sortPass_wire (cs : Y.CellSortCode) (b : Bool) :
    (AlphY).realize (Y.sortPass cs b).hom.hom =
      eqToHom (congrArg (ExtCY).wordObj ((congrArg (· ++ [b]) (Y.sortList_rword cs)).trans
        (rword_pairWire Y ((AlphY).rword (cs.U ⊗ FreeMonoidalCategory.of (Sum.inl b)))).symm)) ≫
      (AlphY).realize (Y.realizeWire (wordPass Y cs.Pw b)).hom.hom ≫
      eqToHom (congrArg (ExtCY).wordObj ((congrArg (fun T₀ => [b] ++ T₀) (Y.sortList_rword cs)).trans
        (rword_pairWire Y ((AlphY).rword (FreeMonoidalCategory.of (Sum.inl b) ⊗ cs.U))).symm).symm) := by
  have e₂ : (AlphY).realize (Y.realizeWire (wordPass Y cs.Pw b)).hom.hom =
      eqToHom (congrArg (ExtCY).wordObj
        (rword_pairWire Y ((AlphY).rword (cs.U ⊗ FreeMonoidalCategory.of (Sum.inl b))))) ≫
        (AlphY).realize (wordPass Y cs.Pw b).hom ≫ eqToHom (congrArg (ExtCY).wordObj
          (rword_pairWire Y ((AlphY).rword (FreeMonoidalCategory.of (Sum.inl b) ⊗ cs.U))).symm) :=
    realize_wireOf _
  refine (Y.realize_sortPass cs b).trans (Eq.trans ?_ (congrArg (fun X => eqToHom _ ≫ X ≫ eqToHom _) e₂.symm))
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  rfl

/-- **B2 at the passages of a code of the cell realized on the word of its realization list** (for
Lemma 15.17): from a unit carrying its slot conjugates with an actual map back of composite `c • 1`. -/
theorem conjLift_sortPass (cs : Y.CellSortCode) (hper : 2 < period) (hu : ConjNat Y (Y.realizeWire cs.u))
    {r : cs.U ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))} (hr : r.hom ∈ (EActY).actual) {c : ℂ} (hc : c ≠ 0)
    (hback : cs.u.hom ≫ r.hom = c • 𝟙 _) (b : Bool) :
    ConjLiftForm (Y := Y) ((Y.sortRealized cs hper).pass b) :=
  conjLift_transfer (realizeWire_act' (g := wordPass Y cs.Pw b) (cs.Pw.pass_actual b))
    ((Y.sortRealized cs hper).pass_act b)
    ((congrArg (· ++ [b]) (Y.sortList_rword cs)).trans
      (rword_pairWire Y ((AlphY).rword (cs.U ⊗ FreeMonoidalCategory.of (Sum.inl b)))).symm)
    ((congrArg (fun T₀ => [b] ++ T₀) (Y.sortList_rword cs)).trans
      (rword_pairWire Y ((AlphY).rword (FreeMonoidalCategory.of (Sum.inl b) ⊗ cs.U))).symm)
    (realize_sortPass_wire cs b)
    (conjLift_wordPassOf cs.K hu hr hc hback cs.Pw b)

/-- **B2 at the passages of a realized code whose unit factors with Gram `c • 1`** (the code of the centre, with the
unscaled unit of the host, and the comparison codes). -/
theorem conjLift_sortPass_of_cut (cs : Y.CellSortCode) (hper : 2 < period) (hcut : CutState (Y := Y) cs.u) {c : ℂ}
    (hc : c ≠ 0) (hgram : cs.u.hom ≫ (EDagY).adjoint cs.u.hom = c • 𝟙 _) (b : Bool) :
    ConjLiftForm (Y := Y) ((Y.sortRealized cs hper).pass b) :=
  conjLift_sortPass cs hper hcut.conj_nat (r := (AWY).adjoint cs.u) ((EActY).adjoint_mem cs.K.hu) hc hgram b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
