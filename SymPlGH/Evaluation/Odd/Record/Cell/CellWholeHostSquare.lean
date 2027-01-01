module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostConjSquare
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of the whole host of the cell is bridged to the lifts (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the passage of the host is the cable of the strands),
Lemma 15.16 (the square of the rules of a lift on words), Section 15.

The host cable of the whole host through a tree of letters is the passage of the host detector through the word of
the tree (`treeHostCab_eq_detector`, the projection being the identity), the cable of the passages of the strands of
the two vacuum lifts. A map of words whose realization the word passages of the lifts carry is natural for each strand
(`strand_natural_of_wordNatural`), hence for their cable (`DetectorPassage.cablePass_natural`): the host cable of the
whole host forms a square with it (`wholeHostCab_bridge`). With the slot conjugates of the realized maps
(`exists_conj_treeSquare`, `exists_conj_treeSquare_idem`, for any passages of a word with such a bridge) these are the
squares of the base naturality of the whole host for the slot twists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Spaces.Pair.DetectorPassage

open CategoryTheory MonoidalCategory

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞}

/-- **The cable of two detectors passes a map passed by both.** -/
theorem cablePass_natural (X Y : DetectorPassage d) {T T' : 𝒞} (f : T ⟶ T')
    (hX : (X.obj ◁ f) ≫ X.pass T' = X.pass T ≫ (f ▷ X.obj))
    (hY : (Y.obj ◁ f) ≫ Y.pass T' = Y.pass T ≫ (f ▷ Y.obj)) :
    ((X.obj ⊗ Y.obj) ◁ f) ≫ cablePass X Y T' = cablePass X Y T ≫ (f ▷ (X.obj ⊗ Y.obj)) := by
  unfold cablePass
  calc ((X.obj ⊗ Y.obj) ◁ f) ≫ (α_ _ _ _).hom ≫ X.obj ◁ Y.pass T' ≫ (α_ _ _ _).inv ≫ X.pass T' ▷ Y.obj ≫
        (α_ _ _ _).hom
      = (α_ _ _ _).hom ≫ X.obj ◁ ((Y.obj ◁ f) ≫ Y.pass T') ≫ (α_ _ _ _).inv ≫ X.pass T' ▷ Y.obj ≫
          (α_ _ _ _).hom := by monoidal
    _ = (α_ _ _ _).hom ≫ X.obj ◁ Y.pass T ≫ (α_ _ _ _).inv ≫ ((X.obj ◁ f) ≫ X.pass T') ▷ Y.obj ≫
          (α_ _ _ _).hom := by rw [hY]; monoidal
    _ = _ := by rw [hX]; monoidal

end SymPlGH.Decision.Spaces.Pair.DetectorPassage

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.EDagY Notation.AWY Notation.RY Notation.BraidedY Notation.HostY
  Notation.EActY Notation.CTY Notation.FullCY

section Detector

variable (Dp : Decision.Spaces.Pair.DetectorPassage (AWY)) {e : Dp.obj ⟶ Dp.obj}
  {mu : Dp.obj ⊗ Dp.obj ⟶ Dp.obj} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Dp.obj}
  {Pi : Detectors.Alpha.aread (AlphY).obj Dp.obj ⟶ Detectors.Alpha.aread (AlphY).obj Dp.obj}
  (Pp : LetterPasses (AlphY) Dp.obj e.hom Pi mu.hom u.hom)

/-- **A host cable given by a detector forms a square with every map the detector passes.** -/
theorem treeHostCab_square_of_detector (he : e ≫ e = e)
    (hP : ∀ b, (Pp.pass b).map = (Dp.pass (FreeMonoidalCategory.of (Sum.inl b))).hom) (x x' : WireTree)
    (f : ((RY).evalTree x).obj ⟶ ((RY).evalTree x').obj)
    (hf : (Dp.obj ◁ f) ≫ Dp.pass ((RY).evalTree x').obj = Dp.pass ((RY).evalTree x).obj ≫ (f ▷ Dp.obj)) :
    (Dp.obj ◁ f) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (f ▷ Dp.obj) :=
  (congrArg ((Dp.obj ◁ f) ≫ ·) (treeHostCab_eq_detector Y Dp Pp he hP x')).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Dp.pass ((RY).evalTree x').obj) (whisker_exchange e f)).trans
      ((Category.assoc _ _ _).trans ((congrArg ((e ▷ ((RY).evalTree x).obj) ≫ ·) hf).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ (f ▷ Dp.obj)) (treeHostCab_eq_detector Y Dp Pp he hP x).symm))))))

end Detector

/-- **The host cable of the whole host is bridged to the lifts** (Lemmas 15.16 and 15.17): it forms a square with
every map of the words of two trees of letters whose realization the word passages of the lifts carry. -/
theorem wholeHostCab_bridge (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (h : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ((HostY).obj ◁ ψ.hom) ≫ treeHostCab Y (hostLetterPassesWhole Y) x' =
      treeHostCab Y (hostLetterPassesWhole Y) x ≫ (ψ.hom ▷ (HostY).obj) :=
  treeHostCab_square_of_detector Y (BraidedY).hostDetector (hostLetterPassesWhole Y) (Category.id_comp _)
    (hostLetterPassesWhole_map Y) x x' ψ.hom
    (Decision.Spaces.Pair.DetectorPassage.cablePass_natural (StrandY true) (StrandY false) ψ.hom
      (strand_natural_of_wordNatural Y true ψ.hom (h (.inl true)))
      (strand_natural_of_wordNatural Y false ψ.hom (h (.inl false))))

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

set_option maxHeartbeats 800000 in
/-- **The slot conjugate of the realization of an actual map forms a square with a cable bridged to the lifts**
(Section 15), for any cable of a word through the words of trees of letters that is bridged, when the lifts
carry the maps with the slot-conjugated opened transport supported over the whole bank. -/
theorem exists_conj_cabSquare (cab : ∀ x : WireTree, U ⊗ ((RY).evalTree x).obj ⟶ ((RY).evalTree x).obj ⊗ U)
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ cab x' = cab x ≫ (ψ.hom ▷ U))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hn : ∀ ψ : (RY).wire ((AlphY).rword V) ⟶ (RY).wire ((AlphY).rword W),
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (cmpFM Y (Y.realizeWire g))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
          ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W),
      (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
      (U ◁ ψ) ≫ cab (WireTree.ofList ((AlphY).rword W)) =
        cab (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ U) := by
  obtain ⟨ψ, tψ, fψ⟩ := Y.exists_openedTr_of_mem₂ (cmpFM_conj_mem Y (realizeWire_act_cell Y hg) g₀)
  have hs : (U ◁ ψ.hom) ≫ cab (WireTree.ofList ((AlphY).rword W)) =
      cab (WireTree.ofList ((AlphY).rword V)) ≫ (ψ.hom ▷ U) :=
    hbr (WireTree.ofList ((AlphY).rword V)) (WireTree.ofList ((AlphY).rword W)) ψ (hn ψ tψ fψ)
  exact ⟨ψ.hom, cellTransport_of_openedTr_conj Y hg g₀ tψ, hs⟩

/-- **The slot conjugate of the realization of an actual map forms a square with a host cable bridged to the lifts**
(Section 15), for any passages of a word whose host cable is bridged, when the lifts carry the maps with
the slot-conjugated opened transport supported over the whole bank. -/
theorem exists_conj_treeSquare
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hn : ∀ ψ : (RY).wire ((AlphY).rword V) ⟶ (RY).wire ((AlphY).rword W),
      OpenedTr Y ψ.hom (kronConj (Y.O.res.α g₀) (cmpFM Y (Y.realizeWire g))) →
        (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
          ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W),
      (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
      (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword W)) =
        treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ U) :=
  Y.exists_conj_cabSquare (treeHostCab Y Pp) hbr hg g₀ hn

/-- **The slot conjugate of the realization of an actual idempotent forms a square with a host cable bridged to the
lifts** (Lemma 15.16, the projection rule; Lemma 15.17). -/
theorem exists_conj_treeSquare_idem
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword V),
      (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y V).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
      (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) =
        treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ U) :=
  Y.exists_conj_treeSquare Pp hbr hg g₀ fun _ tψ fψ y =>
    idem_natural Y (idem_of_openedTr_conj Y (cmpFM_idem Y (realizeWire_act_cell Y hg) (realizeWire_idem Y hidem))
      (Fine.slotAct_adj_mul Y.O.res g₀) tψ) fψ y

end RNatCell

end SymPlGH.Evaluation.Odd.Record
