module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableRead
public import SymPlGH.Evaluation.Odd.Record.PtReadCableCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The host cable of a code read at the pairs of outer points, in the coordinates of its opened word (Lemma 15.17)

Lemma 15.17 (the passage of a code through a word is the cable of its half-passages, the
passage of the code being the restriction of the passage of its realisation), Section 15 (by (R5), the half-passage at
a letter of charge `±1` is the passage of the pins through the letter after the reading of the passage of the code).

* `RNatCell.pairReadAll_comp_leftUnitor_inv`, `RNatCell.pairReadAll_rightUnitor_hom_comp`: the unitors of any word
  are absorbed into an adjacent actual map (the range projections of the realization are absorbed);
* `RNatCell.hostLetter_opened`: the cut passage of a code through a letter, read at the pair with the point moved
  forward across the letter, is the half-passage `letterPassA` of (R5) cut by the reading of the projection;
* `RNatCell.hostCable_opened_cut`: **the reading of the host cable of a code through the word of a list, with the
  point moved forward across the word, is the cable of the half-passages through the tree of the list cut by the
  reading of the projection at its input**, in the coordinates of the tree and of the opened word of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp


/-- **The inverse left unitor after a map into a word reads as the map**, for any word: the realization of the map
absorbs the range projection of the realization of the unitor. -/
theorem pairReadAll_comp_leftUnitor_inv {V Z : Detectors.Alpha.AWords (LObjY)} (g : Z ⟶ V) :
    pairReadAll Y (g ≫ (λ_ V).inv) = pairReadAll Y g := by
  have e : (AlphY).realize (g ≫ (λ_ V).inv).hom = (AlphY).realize g.hom :=
    ((Detectors.Alpha.Realized.realize_comp (AlphY) g.hom (λ_ V).inv.hom).trans
      (congrArg ((AlphY).realize g.hom ≫ ·) ((AlphY).realize_leftUnitor_inv V))).trans
      (realize_comp_rproj (AlphY) g.hom)
  unfold pairReadAll
  exact congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _))
    (congrArg (fun φ => (CRc) φ) e)

/-- **The right unitor before a map out of a word reads as the reindexing of the coordinates before the reading of
the map**, for any word: the first coordinate of a pair with the empty word. -/
theorem pairReadAll_rightUnitor_hom_comp {V Z : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ Z}
    (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y ((ρ_ V).hom ≫ g) = pairReadAll Y g *
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) V))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) V)) ℂ).submatrix
        id (Prod.map id fun x => (cellAppendEquiv Y V (𝟙_ _) x).1) := by
  have hc := (EActY).comp_mem ((ExtCY).appendIso_hom_actual ((AlphY).rword V) [])
    ((EActY).rightUnitor_mem ((ExtCY).wordObj ((AlphY).rword V)))
  have hr := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg
  have e₀ : (AlphY).realize ((ρ_ V).hom ≫ g).hom =
      (((ExtCY).appendIso ((AlphY).rword V) []).hom ≫ (ρ_ ((ExtCY).wordObj ((AlphY).rword V))).hom) ≫
        (AlphY).realize g.hom :=
    (Detectors.Alpha.Realized.realize_comp (AlphY) (ρ_ V).hom.hom g.hom).trans
      ((congrArg (· ≫ (AlphY).realize g.hom) ((AlphY).realize_rightUnitor_hom V)).trans
        ((Category.assoc _ _ _).trans ((congrArg (((ExtCY).appendIso ((AlphY).rword V) []).hom ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg ((ρ_ ((ExtCY).wordObj ((AlphY).rword V))).hom ≫ ·)
            (rproj_comp_realize (AlphY) g.hom)))).trans (Category.assoc _ _ _).symm)))
  have e : (CRY) ((ρ_ V).hom ≫ g) = (CRc) ((((ExtCY).appendIso ((AlphY).rword V) []).hom ≫
      (ρ_ ((ExtCY).wordObj ((AlphY).rword V))).hom) ≫ (AlphY).realize g.hom) :=
    congrArg (fun φ => (CRc) φ) e₀
  have a := crComp hc hr
  have eg : (CRY) g = (CRc) ((AlphY).realize g.hom) := rfl
  have e3 := e.trans a
  unfold pairReadAll
  refine (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) e3).trans ?_
  refine (Matrix.submatrix_mul_equiv _ _ _ (cellPairEquivW Y _) _).symm.trans ?_
  refine congrArg₂ (· * ·)
    (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _)) eg.symm) ?_
  refine (congrArg (fun M => Matrix.submatrix M (cellPairEquivW Y _) (cellPairEquivW Y _))
    (cellRead_appendNil_rightUnitor Y ((AlphY).rword V))).trans ?_
  exact one_kronecker_rightUnitorMat_mul_ofEquiv_eq_submatrix (cellPairEquiv Y) (cellAppendEquiv Y V (𝟙_ _))

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The passage of the word of a code through a letter, read at the pair with the point moved forward across the
letter**, on the coordinates `Fin q` of the letter. -/
abbrev hostLetterOpened (b : Bool) :
    Matrix (Fin q × ((cellPtRead Y).Pt × (cellPtRead Y).ι U)) (((cellPtRead Y).Pt × (cellPtRead Y).ι U) × Fin q) ℂ :=
  (passInMat ((cellPtRead Y).pass (cellWireLetter Y b).obj) ((cellPtRead Y).ι U) *
    ptOpRd (cellPtRead Y) (V := U) (X := (cellWireLetter Y b).obj) (wordPass Y Pp b)).submatrix
      (Prod.map (cellWireLetterEquiv Y b).symm id) (Prod.map id (cellWireLetterEquiv Y b).symm)

set_option maxHeartbeats 240000 in
/-- **The reading of the host cable of a code through the word of a list, with the point moved forward across the
word, is the cable of the passages of the word of the code through the tree of the list, cut by the reading of the
projection at its input** (Lemma 15.17), in the coordinates of the tree. -/
theorem hostCable_opened_cut (K : CellWordCode Y U e mu u) (l : List Bool) :
    passInMat ((cellPtRead Y).pass (wireListWord Y l)) ((cellPtRead Y).ι U) *
        ptOpRd (cellPtRead Y) (hostCable Y Pp l) =
      (treeCable (hostLetterOpened Y Pp) (WireTree.ofList l) * ((cellPtRead Y).rd e ⊗ₖ
        (1 : Matrix ((WireTree.ofList l).Idx q) ((WireTree.ofList l).Idx q) ℂ))).submatrix
        (Prod.map (ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
          (cellWireUnitEquiv Y) l) (Equiv.refl _))
        (Prod.map (Equiv.refl _) (ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y)
          (cellWireLetterEquiv Y) (cellWireUnitEquiv Y) l)) := by
  have he : e.hom ∈ (EActY).actual := CellWordCode.he K
  have hE : (cellPtRead Y).rd e * (cellPtRead Y).rd e = (cellPtRead Y).rd e :=
    ((cellPtRead Y).rd_comp he he).symm.trans (congrArg (cellPtRead Y).rd K.e_idem)
  have hla : (λ_ U).inv.hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have hA₀ := ptOpRd_unit_cut (K := cellPtRead Y) (V := U) (g := e) he hla (cellWireUnitEquiv Y)
    (fun {Z h} hh r w => by
      have := congrFun (congrFun (pairReadAll_rightUnitor_hom_comp Y hh) r) w
      rw [mul_one_submatrix_id] at this
      exact this)
    (fun {Z} h r w => congrFun (congrFun (pairReadAll_comp_leftUnitor_inv Y h) r) w)
    (cellWire_pass_unit Y)
  have hf : ∀ b, MatrixPassNatural (hostLetterOpened Y Pp b) (hostLetterOpened Y Pp b) ((cellPtRead Y).rd e) :=
    fun b => passNatural_submatrix_carrier (cellWireLetterEquiv Y b).symm
      (ptOpRd_passNatural (K := cellPtRead Y) (V := U) (L := (cellWireLetter Y b).obj) rfl he
        (Pp.pass_actual b) (cellPairPassMat_unitary Y _) (InducedCategory.hom_ext (Pp.natE b)))
  have hA : ∀ b, passInMat ((cellPtRead Y).pass (cellWireLetter Y b).obj) ((cellPtRead Y).ι U) *
      ptOpRd (cellPtRead Y) (cellHostLetterPass Y Pp b) =
      (hostLetterOpened Y Pp b * ((cellPtRead Y).rd e ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))).submatrix
        (Prod.map (cellWireLetterEquiv Y b) (Equiv.refl _)) (Prod.map (Equiv.refl _) (cellWireLetterEquiv Y b)) := by
    intro b
    have g1 := ptOpRd_whiskerRight_comp (K := cellPtRead Y) (V := U) (L := (cellWireLetter Y b).obj) rfl
      (g := e) (p := wordPass Y Pp b) he (Pp.pass_actual b)
    have e1 : ptOpRd (cellPtRead Y) (cellHostLetterPass Y Pp b) =
        ptOpRd (cellPtRead Y) (V := U) (X := (cellWireLetter Y b).obj) ((e ▷ (cellWireLetter Y b).obj) ≫
          wordPass Y Pp b) := rfl
    refine ((congrArg (passInMat ((cellPtRead Y).pass (cellWireLetter Y b).obj) ((cellPtRead Y).ι U) * ·)
      (e1.trans g1)).trans (Matrix.mul_assoc _ _ _).symm).trans ?_
    exact mul_kron_one_carrier (cellWireLetterEquiv Y b) _ _
  have a := ptListCab_cut (K := cellPtRead Y) (P := cellWireWords Y) (letter := cellWireLetter Y)
    (cellWireLetterEquiv Y) (cellWireUnitEquiv Y) (Equiv.refl _) hE (hostLetterOpened Y Pp) hf hA₀ hA l
  exact (hostCable_opened Y Pp K l).trans a

/-- The reading `r̂ π` of the passage of the word of a code through a letter is its reading at the pair with the
coordinates of the letter split off, on the coordinates of the opened word. -/
theorem rhatPass_eq_ptOpRd (b : Bool) :
    rhatPass Y Pp b = (ptOpRd (cellPtRead Y) (V := U) (X := (cellWireLetter Y b).obj) (wordPass Y Pp b)).submatrix
      (Prod.map id (Prod.map (cellWireLetterEquiv Y b).symm (cellKeptEquiv Y U)))
      (Prod.map (Prod.map id (cellKeptEquiv Y U)) (cellWireLetterEquiv Y b).symm) := by
  ext ⟨p, y, w⟩ ⟨⟨p', w'⟩, y'⟩
  rfl

/-- **(R5) at the host cable: the passage of the word of a code through a letter, read with the point moved forward
across the letter, is the half-passage `letterPassA`** on the coordinates of the opened word of the code. -/
theorem hostLetterOpened_eq_letterPassA (b : Bool) :
    (hostLetterOpened Y Pp b).submatrix (Prod.map id ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)))
        (Prod.map ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) id) =
      letterPassA Y Pp b (wireDLetter period b) :=
  passInMat_mul_reindex (cellWireLetterEquiv Y b) (cellKeptEquiv Y U) (cellWire_pass_letter Y b)
    (rhatPass_eq_ptOpRd Y Pp b)

/-- **The reading of the host cable of a code through the word of a list, with the point moved forward across the
word, is the cable of the half-passages `letterPassA` of (R5) through the tree of the list, cut by the reading of the
projection at its input** (Lemma 15.17), in the coordinates of the tree and of the opened word of the code.
-/
theorem hostCable_opened_letterPassA (K : CellWordCode Y U e mu u) (l : List Bool) :
    passInMat ((cellPtRead Y).pass (wireListWord Y l)) ((cellPtRead Y).ι U) *
        ptOpRd (cellPtRead Y) (hostCable Y Pp l) =
      (treeCable (fun b => letterPassA Y Pp b (wireDLetter period b)) (WireTree.ofList l) *
        (((cellPtRead Y).rd e).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U))
          ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) ⊗ₖ
          (1 : Matrix ((WireTree.ofList l).Idx q) ((WireTree.ofList l).Idx q) ℂ))).submatrix
        (Prod.map (ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
          (cellWireUnitEquiv Y) l) ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)).symm)
        (Prod.map ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)).symm
          (ptListEquiv (cellPtRead Y) (cellWireWords Y) (cellWireLetter Y) (cellWireLetterEquiv Y)
            (cellWireUnitEquiv Y) l)) := by
  have hT : treeCable (fun b => letterPassA Y Pp b (wireDLetter period b)) (WireTree.ofList l) =
      (treeCable (hostLetterOpened Y Pp) (WireTree.ofList l)).submatrix
        (Prod.map id ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)))
        (Prod.map ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) id) :=
    (congrArg (fun f => treeCable f (WireTree.ofList l))
      (funext fun b => (hostLetterOpened_eq_letterPassA Y Pp b).symm)).trans
      (treeCable_reindexBase ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) _ _)
  exact (hostCable_opened_cut Y Pp K l).trans
    (cut_reindexBase_of_eq ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y U)) _ _ hT)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
