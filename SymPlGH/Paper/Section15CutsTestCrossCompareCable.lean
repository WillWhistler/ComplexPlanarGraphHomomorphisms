module

public import SymPlGH.Paper.Section15CutsTestCrossCompareHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCable

/-!
# The cell cable of a strand through the word of a code, beside the word of its realization list (Lemma 15.17)

Lemma 15.17, for a strand of the cell with word `A` and passages `g` through the words over the alphabet of the cell:

* `strandCabA`: **the adjoint passage of the strand through a word `U`, carried to the word of the realization list
  of `A` in the wire** by the inclusion of `A` and its adjoint;
* `strandCabA_natural`, `strandCabA_carry`: it is natural for every map whose adjoint the strand passes naturally,
  and its reading on the coordinates of codes beside `A` commutes with the slot conjugates of such maps;
* `tr_strandCabA`, `strandCab_read`: **its transport through a word in the wire is the transported adjoint passage of
  the strand**, read through the casts of the coordinates of `A` and of the word of its realization list; on the
  coordinates of a code beside `A` it is the transported adjoint passage through the word in the wire of the
  realization list of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.WuC Notation.ALc Notation.ARc Notation.WTl
  Notation.CTadjY

variable (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)

set_option hygiene false in
local notation "TA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

set_option hygiene false in
local notation "BA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "RLA" => (AlphY).rword A

set_option hygiene false in
local notation "RHA" c:max => (Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c A)

set_option hygiene false in
local notation "CCA" c:max => Y.strandCCc c A

/-- **The adjoint passage of a strand through a word, carried to the word of the realization list of the word of the
strand in the wire.** -/
def strandCabA (U : Detectors.Alpha.AWords (LObjY)) : U ⊗ TA ⟶ TA ⊗ U :=
  (U ◁ (AWY).adjoint (hostIncl Y A)) ≫ (AWY).adjoint (g U) ≫ (hostIncl Y A ▷ U)

/-- **The carried adjoint passage is natural** for every map whose adjoint the strand passes naturally. -/
theorem strandCabA_natural {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : (A ◁ (AWY).adjoint f) ≫ g U = g U' ≫ ((AWY).adjoint f ▷ A)) :
    (f ▷ TA) ≫ Y.strandCabA A g U' = Y.strandCabA A g U ≫ (TA ◁ f) := by
  have n : (f ▷ A) ≫ (AWY).adjoint (g U') = (AWY).adjoint (g U) ≫ (A ◁ f) := by
    have e := congrArg (AWY).adjoint hf
    simp only [Detectors.LiftDagger.adjoint_comp', Detectors.LiftDagger.adjoint_whiskerLeft',
      Detectors.LiftDagger.adjoint_whiskerRight', Detectors.LiftDagger.adjoint_adjoint'] at e
    exact e.symm
  exact cab_natural _ _ f _ _ n

/-- **The transported carried adjoint passage is natural** for every map whose adjoint the strand passes
naturally. -/
theorem strandCabA_transport_natural {U U' : Detectors.Alpha.AWords (LObjY)} (f : U ⟶ U')
    (hf : (A ◁ (AWY).adjoint f) ≫ g U = g U' ≫ ((AWY).adjoint f ▷ A)) :
    (CTY) (Y.strandCabA A g U') * (CTY) (f ▷ TA) = (CTY) (TA ◁ f) * (CTY) (Y.strandCabA A g U) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f ▷ TA) (Y.strandCabA A g U')
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Y.strandCabA A g U) (TA ◁ f)
  exact k1.symm.trans ((congrArg (CTY) (Y.strandCabA_natural A g f hf)).trans k2)

variable {c c' : Y.CellSortCode}

set_option maxHeartbeats 1600000 in
/-- **The read carried adjoint passage of the strand of `c'` after the `α`-conjugate of the read carried word
`w_o ▷ T` is the `α`-conjugate of `T ◁ w_o` after that of `c`**, when `w_o` has a slot conjugate whose adjoint the
strand passes naturally. -/
theorem strandCabA_carry (gs : SlotPerm (S.outer.slotCount Y.O.sort))
    (wo ψ : ((RY).wire (Y.sortList c)).obj ⟶ ((RY).wire (Y.sortList c')).obj) (hs : Y.SlotConj gs wo ψ)
    (hψ : (A ◁ (AWY).adjoint ψ) ≫ g ((RY).wire (Y.sortList c)).obj =
      g ((RY).wire (Y.sortList c')).obj ≫ ((AWY).adjoint ψ ▷ A)) :
    ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c')).obj)).submatrix (CCA c') (RHA c') *
        ((Y.O.res.α gs ⊗ₖ (1 : Matrix (WuC c' × BA) (WuC c' × BA) ℂ)) *
          ((CTY) (wo ▷ TA)).submatrix (RHA c') (RHA c) *
          ((Y.O.res.α gs)ᴴ ⊗ₖ (1 : Matrix (WuC c × BA) (WuC c × BA) ℂ))) =
      ((Y.O.res.α gs ⊗ₖ (1 : Matrix (BA × WuC c') (BA × WuC c') ℂ)) *
          ((CTY) (TA ◁ wo)).submatrix (CCA c') (CCA c) *
          ((Y.O.res.α gs)ᴴ ⊗ₖ (1 : Matrix (BA × WuC c) (BA × WuC c) ℂ))) *
        ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c)).obj)).submatrix (CCA c) (RHA c) := by
  have sr := SlotConj.whiskerRight (Z := TA) (wireListWord_wire Y _) hs
  have sl := SlotConj.whiskerLeft (Z := TA) (wireListWord_wire Y _) hs
  have n := Y.strandCabA_transport_natural A g ψ hψ
  have ir := kron_conj_submatrix (Y.O.res.α gs) ((CTY) (wo ▷ TA)) _ _ (RHA c') (RHA c)
    (fun _ => rfl) (fun _ => rfl)
  have il := kron_conj_submatrix (Y.O.res.α gs) ((CTY) (TA ◁ wo)) _ _ (CCA c') (CCA c)
    (fun _ => rfl) (fun _ => rfl)
  have m1 := Matrix.submatrix_mul_equiv ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c')).obj))
    ((CTY) (ψ ▷ TA)) (CCA c') (RHA c') (RHA c)
  have m2 := Matrix.submatrix_mul_equiv ((CTY) (TA ◁ ψ))
    ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c)).obj)) (CCA c') (CCA c) (RHA c)
  have a1 := congrArg (fun M => ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c')).obj)).submatrix (CCA c')
    (RHA c') * M) (ir.trans (congrArg (fun M => M.submatrix (RHA c') (RHA c)) sr.symm))
  have a2 := congrArg (fun M => M * ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c)).obj)).submatrix (CCA c)
    (RHA c)) (il.trans (congrArg (fun M => M.submatrix (CCA c') (CCA c)) sl.symm))
  have t1 := a1.trans m1
  have t2 := t1.trans (congrArg (fun M => M.submatrix (CCA c') (RHA c)) n)
  have t3 := t2.trans m2.symm
  exact t3.trans a2.symm

/-! ### The transport of the carried adjoint passage -/

set_option maxHeartbeats 1600000 in
/-- **The transported inclusion of `A` into its word in the wire, beside a word in the wire on its right**, is the
transported identity read through the cast of the coordinates. -/
theorem tr_hostIncl_whiskerRightA (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (hostIncl Y A ▷ U) = ((CTY) (𝟙 (A ⊗ U))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
        (Y.rword_wireListWord (RLA))))) (Equiv.refl _) := by
  have w1 := cellTransport_whiskerRight_reix Y (hostIncl Y A) U hU
  have h1 : (CTY) (hostIncl Y A) = reix (Equiv.refl _) (rwordCast Y A).symm ((CTY) (𝟙 A)) :=
    (congrArg (CTY) (Category.id_comp (hostIncl Y A)).symm).trans (cellTransport_comp_hostIncl Y (𝟙 _))
  have w2 := cellTransport_whiskerRight_reix Y (𝟙 A) U hU
  have e2 := congrArg (CTY) (MonoidalCategory.id_whiskerRight A U)
  have o := (openWhiskerRight_submatrix ((CTY) (𝟙 A)) (rwordCast Y A).symm
    (Equiv.refl _) (Equiv.refl (Fine.wordTy (YB) ((CBaseY) U)))).symm
  have l1 := (w1.trans (congrArg (fun f => reix ((WAY) (RLA) ((AlphY).rword U))
    ((WAY) ((AlphY).rword (TA)) ((AlphY).rword U)) (openWhiskerRight _ f)) h1)).trans
      ((congrArg (reix ((WAY) (RLA) ((AlphY).rword U)) ((WAY) ((AlphY).rword (TA)) ((AlphY).rword U))) o).trans
        (Matrix.submatrix_submatrix _ _ _ _ _))
  have r1 := (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U)) (Y.rword_wireListWord (RLA)))))
      (Equiv.refl _)) (e2.symm.trans w2)).trans (Matrix.submatrix_submatrix _ _ _ _ _)
  have fr : (Prod.map id (Prod.map ⇑(rwordCast Y A).symm
      ⇑(Equiv.refl (Fine.wordTy (YB) ((CBaseY) U))))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword (TA)) ((AlphY).rword U))) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (RLA) ((AlphY).rword U))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
          (Y.rword_wireListWord (RLA))))) :=
    funext fun p => Prod.ext rfl (wireAppend_cast_fst Y ((AlphY).rword U) (Y.rword_wireListWord (RLA)) p.2).symm
  exact l1.trans ((congrArg₂ (fun f g => Matrix.submatrix (openWhiskerRight _ ((CTY) (𝟙 A))) f g)
    fr rfl).trans r1.symm)

set_option maxHeartbeats 1600000 in
/-- **The transported adjoint inclusion of `A` into its word in the wire, beside a word in the wire on its left**,
is the transported identity read through the cast of the coordinates. -/
theorem tr_hostIncl_whiskerLeftA (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (U ◁ (AWY).adjoint (hostIncl Y A)) = ((CTY) (𝟙 (U ⊗ A))).submatrix (Equiv.refl _)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
        (Y.rword_wireListWord (RLA))))) := by
  have w1 := cellTransport_whiskerLeft_reix Y U ((AWY).adjoint (hostIncl Y A)) hU
  have h1 : (CTY) ((AWY).adjoint (hostIncl Y A)) = reix (rwordCast Y A).symm (Equiv.refl _)
      ((CTY) (𝟙 A)) :=
    (congrArg (CTY) (Category.comp_id ((AWY).adjoint (hostIncl Y A))).symm).trans
      (cellTransport_adjoint_hostIncl_comp Y (𝟙 _))
  have w2 := cellTransport_whiskerLeft_reix Y U (𝟙 A) hU
  have e2 := congrArg (CTY) (MonoidalCategory.whiskerLeft_id U A)
  have o := openWhiskerLeft_submatrix'
    (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
    ((CTY) (𝟙 A)) (Equiv.refl _) (rwordCast Y A).symm
  have l1 := (w1.trans (congrArg (fun f => reix ((WAY) ((AlphY).rword U) ((AlphY).rword (TA)))
    ((WAY) ((AlphY).rword U) (RLA)) (openWhiskerLeft _ f)) h1)).trans
      ((congrArg (reix ((WAY) ((AlphY).rword U) ((AlphY).rword (TA))) ((WAY) ((AlphY).rword U) (RLA))) o).trans
        (Matrix.submatrix_submatrix _ _ _ _ _))
  have r1 := (congrArg (fun M => M.submatrix (Equiv.refl _) ((Equiv.refl (Fin Y.O.k)).prodCongr
      (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r)) (Y.rword_wireListWord (RLA))))))
      (e2.symm.trans w2)).trans (Matrix.submatrix_submatrix _ _ _ _ _)
  have fc : (Prod.map id (Prod.map ⇑(Equiv.refl (Fine.wordTy (YB) ((CBaseY) U)))
      ⇑(rwordCast Y A).symm)) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword U) ((AlphY).rword (TA)))) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword U) (RLA))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
          (Y.rword_wireListWord (RLA))))) :=
    funext fun p => Prod.ext rfl (wireAppend_cast_snd Y ((AlphY).rword U) (Y.rword_wireListWord (RLA)) p.2).symm
  exact l1.trans ((congrArg₂ (fun f g => Matrix.submatrix (openWhiskerLeft
    (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
      ((CTY) (𝟙 A))) f g) rfl fc).trans r1.symm)

set_option hygiene false in
local notation "HRA" U:max => Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
  (Y.rword_wireListWord (RLA)))

set_option hygiene false in
local notation "HCA" U:max => Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
  (Y.rword_wireListWord (RLA)))

set_option maxHeartbeats 1600000 in
/-- **The transported carried adjoint passage of a strand through a word in the wire is the transported adjoint
passage** read through the casts of the coordinates of `A` and of its word in the wire. -/
theorem tr_strandCabA (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (Y.strandCabA A g U) = ((CTY) ((AWY).adjoint (g U))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (HRA U)) ((Equiv.refl (Fin Y.O.k)).prodCongr (HCA U)) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (U ◁ (AWY).adjoint (hostIncl Y A)) ((AWY).adjoint (g U) ≫ (hostIncl Y A ▷ U))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((AWY).adjoint (g U)) (hostIncl Y A ▷ U)
  have o := Y.tr_hostIncl_whiskerRightA A U hU
  have i := Y.tr_hostIncl_whiskerLeftA A U hU
  have a1 := (cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((AWY).adjoint (g U)) (𝟙 _)).symm.trans (congrArg (CTY) (Category.comp_id ((AWY).adjoint (g U))))
  have a2 := (cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (𝟙 _) ((AWY).adjoint (g U))).symm.trans (congrArg (CTY) (Category.id_comp ((AWY).adjoint (g U))))
  exact absorb_read _ _ _ _ _ _ _ _ _ k1 k2 o a1 i a2

set_option hygiene false in
local notation "WLc" c:max => wireListWord Y (Y.sortList c)

set_option hygiene false in
local notation "TAUc" c:max => Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)))
  (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c) (Y.rword_wireListWord (Y.sortList c)).symm))

set_option maxHeartbeats 1600000 in
/-- **The cable bridge**: the transported carried adjoint passage through the word in the wire of the realization list
of a code, read on the coordinates of the code beside `A`, is the transported adjoint passage of the strand through
that word, read on the pairs of coordinates and the cast of the coordinates of the code. -/
theorem strandCab_read (c : Y.CellSortCode) :
    ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c)).obj)).submatrix (CCA c) (RHA c) =
      (((CTY) ((AWY).adjoint (g (WLc c)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y A (WLc c)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (WLc c) A).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BA)).prodCongr (TAUc c)))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc c).prodCongr (Equiv.refl (BA)))) := by
  have t := Y.tr_strandCabA A g (WLc c) (cellTransport_id_wire Y (wireListWord_wire Y _))
  have e : (AlphY).rword (c).U = (AlphY).rword (WLc c) := (Y.rword_wireListWord (Y.sortList c)).symm
  have fr : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (HRA (WLc c))) ∘ ⇑(CCA c) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y A (WLc c)).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BA)).prodCongr (TAUc c))) :=
    rows_casts Y (RLA) e
      (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))
      (congrArg (fun r => WTl (r ++ (AlphY).rword (WLc c))) (Y.rword_wireListWord (RLA)))
  have fc : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (HCA (WLc c))) ∘ ⇑(RHA c) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (WLc c) A).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc c).prodCongr (Equiv.refl (BA)))) :=
    cols_casts Y (RLA) e
      (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))
      (congrArg (fun r => WTl ((AlphY).rword (WLc c) ++ r)) (Y.rword_wireListWord (RLA)))
  exact ((congrArg (fun M => M.submatrix (CCA c) (RHA c)) t).trans (Matrix.submatrix_submatrix _ _ _ _ _)).trans
    ((congrArg₂ (fun f h => ((CTY) ((AWY).adjoint (g (WLc c)))).submatrix f h) fr fc).trans
      (Matrix.submatrix_submatrix _ _ _ _ _).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
