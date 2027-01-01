module

public import SymPlGH.Paper.Section15CutsTestCrossCompareK
public import SymPlGH.Paper.Section15CutsTestCrossCompareCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJCutJ
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeK
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms

/-!
# The comparison at independent positions at the codes of the cell, at a strand (Lemma 15.17, Section 15)

Lemma 15.17, Section 15. For a strand of the cell with word `A` and passages `g`, carried to the pair of the cell as a
word `Z` (coordinates `eZ`, a cast) with passages `p` and a cut `e'` whose transport reads as the transport of a cut
`ec` of `A`, the passages `p` only depending on the realization words on the ranges, natural for the maps of words
with an actual idempotent realization and carrying `g` through the words of the wire:

* `cross_of_rangeK` (matrix algebra): `G A = H A`, `K (A_Q D) = H (A_Q D)`, `A_Q A = A`, `A D = D A`, `D D = D` give
  `G A D = K A D`;
* `strandCross_self`: **the comparison for a code from the host comparison of its lift data at the carried
  passage** (`StrandHostCableK`);
* `strandK_cab`: the carried passage `K` is the cell cable `C` on the ranges fixed by the right rule of the word of
  the code;
* `strandCross_carry`, `strandCross_jCut`: **the comparison for a code carried along an actual map of words from the
  host comparison of the first code**, and at the comparison code on the cut range from the grade code;
* `strandCross_at_pair`: the comparison at the conjugation by the slot exchange of the pair of the cell with `d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Algebra

/-- **The comparison on the range of the code from the host comparison at the carried passage**: `G A = H A`,
`K (A_Q D) = H (A_Q D)`, `A_Q A = A`, `A D = D A`, `D D = D` give `G A D = K A D`. -/
theorem cross_of_rangeK {M N : Type} [Fintype M] (G H K : Matrix N M ℂ) (A Dm AQ : Matrix M M ℂ)
    (hGA : G * A = H * A) (hP : K * (AQ * Dm) = H * (AQ * Dm)) (hQA : AQ * A = A) (hAD : A * Dm = Dm * A)
    (hd : Dm * Dm = Dm) : G * A * Dm = K * A * Dm := by
  have e : AQ * Dm * (A * Dm) = A * Dm := by
    calc AQ * Dm * (A * Dm) = AQ * (Dm * A) * Dm := by simp only [Matrix.mul_assoc]
      _ = AQ * (A * Dm) * Dm := by rw [hAD]
      _ = AQ * A * (Dm * Dm) := by simp only [Matrix.mul_assoc]
      _ = A * Dm := by rw [hQA, hd]
  calc G * A * Dm = H * A * Dm := by rw [hGA]
    _ = H * (AQ * Dm * (A * Dm)) := by rw [e, Matrix.mul_assoc]
    _ = H * (AQ * Dm) * (A * Dm) := (Matrix.mul_assoc _ _ _).symm
    _ = K * (AQ * Dm) * (A * Dm) := by rw [hP]
    _ = K * (AQ * Dm * (A * Dm)) := Matrix.mul_assoc _ _ _
    _ = K * A * Dm := by rw [e, Matrix.mul_assoc]

end Algebra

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
  Notation.CTadjY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY Notation.FAlphY Notation.FCTY
  Notation.AXd Notation.FullCY

variable (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
  {Z : Detectors.Alpha.AWords (FObjY)} (hZ : copyBase Y Z = (CBaseY) A)
  (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
  (heZ : eZ = Equiv.cast (congrArg (Fine.wordTy (YB)) hZ))
  (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
  (e' : Z ⟶ Z) (ec : A ⟶ A)
  (hcut : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) ec)
  (hi0 : copyTransport Y e' * copyTransport Y e' = copyTransport Y e')
  (hR : ∀ (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w'),
    (FAlphY).RangeIn w w' h → p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫ (rwordCmp Y w' w h.symm ▷ Z))
  (hN : StrandRuleNat Y Z p)
  (hcar : ∀ l : List Bool, strandGV Y A (wireListWord Y l) (g (wireListWord Y l)) =
    (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) (wireListWord Y l)))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm.prodCongr eZ.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y (cellPair₀ Y) (wireListWord Y l)).symm)))

set_option hygiene false in
local notation "TA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

set_option hygiene false in
local notation "TTA" => WireTree.ofList ((AlphY).rword A)

set_option hygiene false in
local notation "BA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "RHA" c:max => (Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c A)

set_option hygiene false in
local notation "CCA" c:max => Y.strandCCc c A

set_option hygiene false in
local notation "GAA" α:max c:max => (ALc α (BA × WuC c)) *
  (((CTY) (Y.strandSortG1 A c))ᴴ.submatrix (Y.strandRRc c A) (Y.strandCCc c A))ᴴ.submatrix id
    (Equiv.prodAssoc _ _ _).symm * (ARc α (WuC c × BA))

set_option hygiene false in
local notation "AAA" α:max c:max => (ALc α (WuC c × BA)) * openWhiskerRight (BA) ((CTY) (c).e) *
  (ARc α (WuC c × BA))

set_option hygiene false in
local notation "CBA" c:max => ((CTY) (Y.strandCabA A g ((RY).wire (Y.sortList c)).obj)).submatrix (CCA c) (RHA c)

set_option hygiene false in
local notation "RTA" c:max d:max => (Fine.rtensor (copyBase Y Z) (copyTransport Y (𝟙 (copyWordAt Y d (c).U)))).submatrix
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr eZ.symm))
  ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr eZ.symm))

variable {c c' : Y.CellSortCode}

/-- The host comparison of lift data at the carried passage, at a pair. -/
theorem strandHostCableK_at {c : Y.CellSortCode} {L : Y.CellLiftData c} {A' : Detectors.Alpha.AWords (LObjY)}
    {Z' : Detectors.Alpha.AWords (FObjY)} {eZ' : Fine.wordTy (YB) (copyBase Y Z') ≃ Fine.wordTy (YB) ((CBaseY) A')}
    {p' : ∀ U, Z' ⊗ U ⟶ U ⊗ Z'} {e'' : Z' ⟶ Z'} (hP : Y.StrandHostCableK c L Z' eZ' p' e'')
    (d : PositionPair S.outer Y.O) :
    Y.strandHostK c Z' eZ' p' d * (Y.strandHostAQ (AXd d) L A' * Y.strandHostTD c eZ' e'' d) =
      Y.strandHostHA (AXd d) L A' * (Y.strandHostAQ (AXd d) L A' * Y.strandHostTD c eZ' e'' d) := by
  kernel_exact kapp% @RNatCell.StrandHostCableK.h q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y c L A' Z' eZ' p' e'' hP d

include hZ heZ hcut hi0 in
set_option maxHeartbeats 3200000 in
/-- **The comparison for a code from the host comparison of its lift data at the carried passage** (Lemma 15.17):
`G A D = K A D` at a pair `d`. -/
theorem strandCross_self (d : PositionPair S.outer Y.O) {c : Y.CellSortCode} (L : Y.CellLiftData c)
    (hP : Y.StrandHostCableK c L Z eZ p e') :
    GAA (AXd d) c * AAA (AXd d) c * Y.strandHostTD c eZ e' d =
      Y.strandHostK c Z eZ p d * AAA (AXd d) c * Y.strandHostTD c eZ e' d := by
  have h1 := Y.strandHostAt_code_lift A L (AXd d) (Y.alphaX_unitary d)
  have h2 := kapp% @RNatCell.strandHostCableK_at q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y c L A Z eZ p e' hP d
  have h3 := Y.strandRangeAt_self A L (AXd d) (Y.alphaX_unitary d)
  have h4 := Y.strandCodeAt_tdw_comm A hZ eZ heZ e' ec hcut c d c.e
  have h5 := Y.strandTd_idem A hZ eZ heZ e' ec hcut hi0 c d
  kernel_exact kapp% @cross_of_rangeK (Fin Y.O.k × (WuC c × BA)) (Fin Y.O.k × (BA × WuC c)) inferInstance
    (GAA (AXd d) c) (Y.strandHostHA (AXd d) L A) (Y.strandHostK c Z eZ p d) (AAA (AXd d) c)
    (Y.strandHostTD c eZ e' d) (Y.strandHostAQ (AXd d) L A) h1 h2 h3 h4 h5

set_option maxHeartbeats 1600000 in
/-- The cell cable read on the coordinates of a code beside `A` is the adjoint of the transported passage of the
strand through the word in the wire of the realization list of the code, read through the cast. -/
theorem strandCab_gv (c : Y.CellSortCode) :
    CBA c = (strandGV Y A (wireListWord Y (Y.sortList c)) (g (wireListWord Y (Y.sortList c))))ᴴ.submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BA)).prodCongr (Equiv.cast (congrArg
          (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c)
            (Y.rword_wireListWord (Y.sortList c)).symm)))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg
          (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c)
            (Y.rword_wireListWord (Y.sortList c)).symm))).prodCongr (Equiv.refl (BA)))) := by
  have h1 := Y.strandCab_read A g c
  have h2 := congrArg (fun M => (M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y A (wireListWord Y (Y.sortList c))).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (wireListWord Y (Y.sortList c)) A).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BA)).prodCongr (Equiv.cast (congrArg
        (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c)
          (Y.rword_wireListWord (Y.sortList c)).symm)))))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg
        (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c)
          (Y.rword_wireListWord (Y.sortList c)).symm))).prodCongr (Equiv.refl (BA)))))
    ((CTadjY) (g (wireListWord Y (Y.sortList c))))
  kernel_exact ktrans% h1 h2

include hR hN hcar in
set_option maxHeartbeats 1600000 in
/-- **The carried passage is the cell cable on every matrix fixed by the right rule of the word of the code at
`d`** (Lemma 15.17). -/
theorem strandK_cab (d : PositionPair S.outer Y.O) (c : Y.CellSortCode) {N : Type}
    (X : Matrix (Fin Y.O.k × (WuC c × BA)) N ℂ) (hX : RTA c d * X = X) :
    Y.strandHostK c Z eZ p d * X = CBA c * X := by
  have h1 := Y.strandK_wire c d g Z eZ p hR hN (hcar (Y.sortList c)) X hX
  have h2 := congrArg (· * X) (Y.strandCab_gv A g c).symm
  kernel_exact ktrans% h1 h2

include hZ heZ hcut hi0 hR hN hcar in
set_option maxHeartbeats 6400000 in
/-- **The comparison for a code carried along an actual map of words from the host comparison of the first code**
(Lemma 15.17): lift data `L'` of `c'` with `Q' = w_a Q w`, `Q w w_a = Q` and passage `(w_a ▷) U (◁ w)`, `w` actual
with the adjoints of its slot conjugates passed naturally by the strand, the realization of the lift word of `c`
factoring through the realization of its word. -/
theorem strandCross_carry (d : PositionPair S.outer Y.O) {c c' : Y.CellSortCode} (Lg : Y.CellLiftData c)
    (LJ : Y.CellLiftData c') (w : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'))
    (wa : (RY).wire (Y.sortList c') ⟶ (RY).wire (Y.sortList c))
    (hQ : LJ.Q = wa ≫ Lg.Q ≫ w) (hQw : Lg.Q ≫ w ≫ wa = Lg.Q)
    (hU : LJ.U (TTA) = (wa ▷ (RY).evalTree (TTA)) ≫ Lg.U (TTA) ≫ ((RY).evalTree (TTA) ◁ w))
    (hnat : ∀ ψ : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c'), Y.SlotConj (cellExch Y d) w.hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        (A ◁ (AWY).adjoint ψ.hom) ≫ g ((RY).wire (Y.sortList c)).obj =
          g ((RY).wire (Y.sortList c')).obj ≫ ((AWY).adjoint ψ.hom ▷ A))
    (hact : (RY).act w) (j : Y.liftPairWord Lg.a Lg.b ⟶ Detectors.Alpha.aread (AlphY).obj c.U)
    (hKj : Lg.K = j ≫ (Y.sortIota c).hom) (hP : Y.StrandHostCableK c Lg Z eZ p e') :
    GAA (AXd d) c' * AAA (AXd d) c' * Y.strandHostTD c' eZ e' d =
      Y.strandHostK c' Z eZ p d * AAA (AXd d) c' * Y.strandHostTD c' eZ e' d := by
  obtain ⟨ψ, hψ⟩ := SlotConj.exists_act (cellExch Y d) hact
  have hα := Y.alphaX_unitary d
  have hC := Y.strandCabA_carry A g (cellExch Y d) w.hom ψ.hom hψ.1 (hnat ψ hψ.1 hψ.2)
  have hUh : (LJ.U (TTA)).hom = (wa.hom ▷ TA) ≫ (Lg.U (TTA)).hom ≫ (TA ◁ w.hom) :=
    (congrArg (fun f => f.hom) hU).trans rfl
  have hH := Y.strandHostAt_transport A Lg LJ w.hom wa.hom hUh (AXd d) hα
  have hVA := Y.strandCodeAt_carry A w.hom wa.hom (carry_proj Y Lg LJ w wa hQ hQw) (AXd d) hα
  have ha := Y.strandRangeAt_carry A wa.hom Lg.Q.hom (carry_range Y Lg LJ w wa hQ hQw) (AXd d) hα
  have hb := Y.strandWire_tdw_comm A hZ eZ heZ e' ec hcut (c := c) (c' := c') d wa.hom
  have hRW := range_carry _ _ _ _ _ ha hb (Y.strandCodeAt_tdw_comm A hZ eZ heZ e' ec hcut c' d c'.e)
    (Y.strandTd_idem A hZ eZ heZ e' ec hcut hi0 c' d)
  have hK' := Y.strandK_cab A g eZ p hR hN hcar d c' (AAA (AXd d) c' * Y.strandHostTD c' eZ e' d)
    (by rw [← Matrix.mul_assoc, Y.strandRtd_fix_conj A eZ c' d c'.e])
  have hQc := Y.liftQ_conj Lg j hKj
  have hAQ : Y.strandHostAQ (AXd d) Lg A = (ALc (AXd d) (WuC c × BA)) *
      openWhiskerRight (BA) ((CTY) (InducedCategory.homMk ((EDagY).adjoint j ≫ j) : c.U ⟶ c.U)) *
      (ARc (AXd d) (WuC c × BA)) := by
    have hq := congrArg (fun Q : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c) =>
      ((CTY) (Q.hom ▷ TA)).submatrix (RHA c) (RHA c)) hQc
    have hr := Y.strandSortConjT_read A c (InducedCategory.homMk ((EDagY).adjoint j ≫ j))
    exact congrArg (fun M => (ALc (AXd d) (WuC c × BA)) * M * (ARc (AXd d) (WuC c × BA))) (hq.trans hr)
  have hg : CBA c * (Y.strandHostAQ (AXd d) Lg A * Y.strandHostTD c eZ e' d) =
      Y.strandHostHA (AXd d) Lg A * (Y.strandHostAQ (AXd d) Lg A * Y.strandHostTD c eZ e' d) := by
    have hfix : (RTA c d) * (Y.strandHostAQ (AXd d) Lg A * Y.strandHostTD c eZ e' d) =
        Y.strandHostAQ (AXd d) Lg A * Y.strandHostTD c eZ e' d := by
      have f1 := Y.strandRtd_fix_conj A eZ c d (InducedCategory.homMk ((EDagY).adjoint j ≫ j) : c.U ⟶ c.U)
      have hRAQ : (RTA c d) * Y.strandHostAQ (AXd d) Lg A = Y.strandHostAQ (AXd d) Lg A := by
        rw [hAQ]
        kernel_exact f1
      rw [← Matrix.mul_assoc, hRAQ]
    have k1 := (Y.strandK_cab A g eZ p hR hN hcar d c
      (Y.strandHostAQ (AXd d) Lg A * Y.strandHostTD c eZ e' d) hfix).symm
    have k2 := kapp% @RNatCell.strandHostCableK_at q P R₀ D period inferInstance pair S C finite inferInstance
      inferInstance Y c Lg A Z eZ p e' hP d
    kernel_exact ktrans% k1 k2
  kernel_exact cross_of_transport' _ _ _ _ _ _ _ _ _ _ _ _ (Y.strandHostAt_code_lift A LJ (AXd d) hα) hH hK' hC hVA hg hRW

include hZ heZ hcut hi0 hR hN hcar in
set_option maxHeartbeats 3200000 in
/-- **The comparison for the comparison code on the cut range from the host comparison of the grade code**
(Lemma 15.17): the code is carried from the grade code along the realization of the inverse middle crossing. -/
theorem strandCross_jCut (d : PositionPair S.outer Y.O) (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm)
    (hnat : ∀ ψ : (RY).wire (Y.sortList (Y.gradeSortCode Hd)) ⟶ (RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE)),
      Y.SlotConj (cellExch Y d) (Y.jCutW Hd Dm n h hs hE).hom ψ.hom →
      (AlphY).realize ψ.hom.hom ∈ (FullCY).actual →
        (A ◁ (AWY).adjoint ψ.hom) ≫ g ((RY).wire (Y.sortList (Y.gradeSortCode Hd))).obj =
          g ((RY).wire (Y.sortList (Y.jCutSortCodeOld Dm n h hs hE))).obj ≫ ((AWY).adjoint ψ.hom ▷ A))
    (hP : Y.StrandHostCableK (Y.gradeSortCode Hd) (Y.gradeLiftData Hd) Z eZ p e') :
    GAA (AXd d) (Y.jCutSortCodeOld Dm n h hs hE) * AAA (AXd d) (Y.jCutSortCodeOld Dm n h hs hE) *
        Y.strandHostTD (Y.jCutSortCodeOld Dm n h hs hE) eZ e' d =
      Y.strandHostK (Y.jCutSortCodeOld Dm n h hs hE) Z eZ p d * AAA (AXd d) (Y.jCutSortCodeOld Dm n h hs hE) *
        Y.strandHostTD (Y.jCutSortCodeOld Dm n h hs hE) eZ e' d := by
  kernel_exact kappr% Y.strandCross_carry A g hZ eZ heZ p e' ec hcut hi0 hR hN hcar d (Y.gradeLiftData Hd)
    (Y.jCutLiftData Dm n h hs hE) (Y.jCutW Hd Dm n h hs hE) (Y.jCutWa Hd Dm n h hs hE)
    (Y.jCutLiftData_Q Hd Dm n h hs hE) (Y.gradeLiftData_Q_jCutW Hd Dm n h hs hE)
    (Y.jCutLiftData_U Hd Dm n h hs hE (TTA)) hnat (Y.jCutW_act Hd Dm n h hs hE) (Y.gradeLiftInclW Hd) rfl hP

set_option hygiene false in
local notation "ADd" d:max => Y.O.res.α (pairSwap Y (cellPair₀ Y) d)

set_option maxHeartbeats 1600000 in
/-- **The comparison at a pair at the slot exchange of the pair of the cell with it**, from that at `cellExch d`. -/
theorem strandCross_at_pair (d : PositionPair S.outer Y.O) (c : Y.CellSortCode)
    (h : GAA (AXd d) c * AAA (AXd d) c * Y.strandHostTD c eZ e' d =
      Y.strandHostK c Z eZ p d * AAA (AXd d) c * Y.strandHostTD c eZ e' d) :
    GAA (ADd d) c * AAA (ADd d) c * Y.strandHostTD c eZ e' d =
      Y.strandHostK c Z eZ p d * AAA (ADd d) c * Y.strandHostTD c eZ e' d := by
  have h2 := (congrArg (fun a => GAA (Y.O.res.α a) c * AAA (Y.O.res.α a) c * Y.strandHostTD c eZ e' d =
      Y.strandHostK c Z eZ p d * AAA (Y.O.res.α a) c * Y.strandHostTD c eZ e' d)
    (Y.cellExch_eq_pairSwap' d)).mp h
  kernel_exact h2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
