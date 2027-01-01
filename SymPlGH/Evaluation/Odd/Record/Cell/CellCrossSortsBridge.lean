module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsC
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cable bridge of the carried comparison: the carried adjoint strand passage read on the coordinates of a code
(Lemma 15.17)

See Lemma 15.17.

* `tr_hostIncl_whiskerRight`, `tr_hostIncl_whiskerLeft`: the transported inclusion of the lift into its word in the
  wire (and its adjoint) beside a word in the wire is the transported identity read through the cast of coordinates;
* `tr_strandCabT`: **the transported carried adjoint strand passage through a word in the wire is the transported
  adjoint strand passage** read through the casts of the coordinates (the identities are absorbed);
* `cab_read`: **the cable bridge**: the transported carried passage of a code read on the coordinates of the code
  beside the lift (the `C_c` of `strandCab_carry`) is the cable of `strandK_cable` (the transported adjoint strand
  passage through the word in the wire of the realization list, read on the pairs of coordinates and the cast).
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
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc
  Notation.HLx Notation.WTl


/-- A left whiskering through a passage of a map read through bijections of its coordinates. -/
theorem openWhiskerLeft_submatrix' {X T Z Y Z' Y' : Type} [Fintype T] [DecidableEq T] [Fintype X]
    [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype Z'] [DecidableEq Z']
    [Fintype Y'] [DecidableEq Y'] (c : Matrix (T × X) (X × T) ℂ) (g : Matrix (X × Z) (X × Y) ℂ) (ez : Z' ≃ Z)
    (ey : Y' ≃ Y) :
    openWhiskerLeft c (g.submatrix (Prod.map id ez) (Prod.map id ey)) =
      (openWhiskerLeft c g).submatrix (Prod.map id (Prod.map id ez)) (Prod.map id (Prod.map id ey)) := by
  ext ⟨r, t', z⟩ ⟨b, t, y⟩
  simp only [openWhiskerLeft_apply, Matrix.submatrix_apply, Prod.map_apply, id_eq]

/-- A matrix read on its rows, times a matrix. -/
theorem sub_rows_mul {m m' n p : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (r : m' → m) :
    A.submatrix r (Equiv.refl n) * B = (A * B).submatrix r id := by
  ext i j
  simp [Matrix.mul_apply]

/-- A matrix read on its rows times a matrix read on its columns. -/
theorem sub_mul_sub {m m' n p p' : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (r : m' → m)
    (c : p' → p) : A.submatrix r id * B.submatrix (Equiv.refl n) c = (A * B).submatrix r c := by
  ext i j
  simp [Matrix.mul_apply]

/-- **A passage between two read absorbed identities**: `X = (H P) I`, `H = I₁` read on rows, `I = I₂` read on
columns, `I₁ P = P = P I₂` give `X = P` read on rows and columns. -/
theorem absorb_read {a a' c c' : Type} [Fintype a] [Fintype c] [Fintype a'] [Fintype c']
    (X : Matrix a' c' ℂ) (Ym : Matrix a' c ℂ) (H : Matrix a' a ℂ) (P : Matrix a c ℂ) (I : Matrix c c' ℂ)
    (I₁ : Matrix a a ℂ) (I₂ : Matrix c c ℂ) (r : a' → a) (cc : c' → c)
    (k1 : X = Ym * I) (k2 : Ym = H * P) (o : H = I₁.submatrix r (Equiv.refl a)) (a1 : I₁ * P = P)
    (i : I = I₂.submatrix (Equiv.refl c) cc) (a2 : P * I₂ = P) : X = P.submatrix r cc := by
  subst k1 k2 o i
  rw [sub_rows_mul, a1, sub_mul_sub, a2]

/-- The coordinates of an appended list along an equality of the first list. -/
theorem wireAppend_cast_fst {a a' : List Bool} (b : List Bool) (e : a = a') (z : WTl (a ++ b)) :
    (WAY) a' b (cast (congrArg (fun r => WTl (r ++ b)) e) z) =
      (cast (congrArg (fun r => WTl r) e) ((WAY) a b z).1, ((WAY) a b z).2) := by
  subst e
  rfl

/-- The coordinates of an appended list along an equality of the second list. -/
theorem wireAppend_cast_snd (a : List Bool) {b b' : List Bool} (e : b = b') (z : WTl (a ++ b)) :
    (WAY) a b' (cast (congrArg (fun r => WTl (a ++ r)) e) z) =
      (((WAY) a b z).1, cast (congrArg (fun r => WTl r) e) ((WAY) a b z).2) := by
  subst e
  rfl

/-- The rows of the cable bridge: casts of an appended list changing the second list. -/
theorem rows_casts {K : Type} (a : List Bool) {b b' : List Bool} (e : b = b') {Z : Type} (p : WTl (a ++ b) = Z)
    (q : Z = WTl (a ++ b')) :
    ⇑((Equiv.refl K).prodCongr (Equiv.cast q)) ∘
        ⇑((Equiv.refl K).prodCongr ((Equiv.cast p).symm.trans ((WAY) a b)).symm) =
      ⇑((Equiv.refl K).prodCongr ((WAY) a b').symm) ∘
        ⇑((Equiv.refl K).prodCongr ((Equiv.refl (WTl a)).prodCongr (Equiv.cast (congrArg (fun r => WTl r) e)))) := by
  subst e p
  funext x
  simp

/-- The columns of the cable bridge: casts of an appended list changing the first list. -/
theorem cols_casts {K : Type} {a a' : List Bool} (b : List Bool) (e : a = a') {Z : Type} (p : WTl (a ++ b) = Z)
    (q : Z = WTl (a' ++ b)) :
    ⇑((Equiv.refl K).prodCongr (Equiv.cast q)) ∘
        ⇑((Equiv.prodAssoc K (WTl a) (WTl b)).symm.trans ((Equiv.prodAssoc K (WTl a) (WTl b)).trans
          ((Equiv.refl K).prodCongr ((Equiv.cast p).symm.trans ((WAY) a b)).symm))) =
      ⇑((Equiv.refl K).prodCongr ((WAY) a' b).symm) ∘
        ⇑((Equiv.refl K).prodCongr ((Equiv.cast (congrArg (fun r => WTl r) e)).prodCongr (Equiv.refl (WTl b)))) := by
  subst e p
  funext x
  simp

set_option hygiene false in
local notation "RLx" x:max => (AlphY).rword (cellLiftLetter Y x)

set_option maxHeartbeats 1600000 in
/-- **The transported inclusion of the lift into its word in the wire, beside a word in the wire on its right**, is
the transported identity read through the cast of the coordinates. -/
theorem tr_hostIncl_whiskerRight (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) ((HLx x) ▷ U) = ((CTY) (𝟙 (cellLiftLetter Y x ⊗ U))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
        (Y.rword_wireListWord (RLx x))))) (Equiv.refl _) := by
  have w1 := cellTransport_whiskerRight_reix Y (HLx x) U hU
  have h1 : (CTY) (HLx x) = reix (Equiv.refl _) (rwordCast Y (cellLiftLetter Y x)).symm
      ((CTY) (𝟙 (cellLiftLetter Y x))) :=
    (congrArg (CTY) (Category.id_comp (HLx x)).symm).trans (cellTransport_comp_hostIncl Y (𝟙 _))
  have w2 := cellTransport_whiskerRight_reix Y (𝟙 (cellLiftLetter Y x)) U hU
  have e2 := congrArg (CTY) (MonoidalCategory.id_whiskerRight (cellLiftLetter Y x) U)
  have o := (openWhiskerRight_submatrix ((CTY) (𝟙 (cellLiftLetter Y x))) (rwordCast Y (cellLiftLetter Y x)).symm
    (Equiv.refl _) (Equiv.refl (Fine.wordTy (YB) ((CBaseY) U)))).symm
  have l1 := (w1.trans (congrArg (fun f => reix ((WAY) (RLx x) ((AlphY).rword U))
    ((WAY) ((AlphY).rword (TxW x)) ((AlphY).rword U)) (openWhiskerRight _ f)) h1)).trans
      ((congrArg (reix ((WAY) (RLx x) ((AlphY).rword U)) ((WAY) ((AlphY).rword (TxW x)) ((AlphY).rword U))) o).trans
        (Matrix.submatrix_submatrix _ _ _ _ _))
  have r1 := (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U)) (Y.rword_wireListWord (RLx x)))))
      (Equiv.refl _)) (e2.symm.trans w2)).trans (Matrix.submatrix_submatrix _ _ _ _ _)
  have fr : (Prod.map id (Prod.map ⇑(rwordCast Y (cellLiftLetter Y x)).symm
      ⇑(Equiv.refl (Fine.wordTy (YB) ((CBaseY) U))))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword (TxW x)) ((AlphY).rword U))) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) (RLx x) ((AlphY).rword U))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
          (Y.rword_wireListWord (RLx x))))) :=
    funext fun p => Prod.ext rfl (wireAppend_cast_fst Y ((AlphY).rword U) (Y.rword_wireListWord (RLx x)) p.2).symm
  exact l1.trans ((congrArg₂ (fun f g => Matrix.submatrix (openWhiskerRight _ ((CTY) (𝟙 (cellLiftLetter Y x)))) f g)
    fr rfl).trans r1.symm)


set_option maxHeartbeats 1600000 in
/-- **The transported adjoint inclusion of the lift into its word in the wire, beside a word in the wire on its
left**, is the transported identity read through the cast of the coordinates. -/
theorem tr_hostIncl_whiskerLeft (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (U ◁ (AWY).adjoint (HLx x)) = ((CTY) (𝟙 (U ⊗ cellLiftLetter Y x))).submatrix (Equiv.refl _)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
        (Y.rword_wireListWord (RLx x))))) := by
  have w1 := cellTransport_whiskerLeft_reix Y U ((AWY).adjoint (HLx x)) hU
  have h1 : (CTY) ((AWY).adjoint (HLx x)) = reix (rwordCast Y (cellLiftLetter Y x)).symm (Equiv.refl _)
      ((CTY) (𝟙 (cellLiftLetter Y x))) :=
    (congrArg (CTY) (Category.comp_id ((AWY).adjoint (HLx x))).symm).trans
      (cellTransport_adjoint_hostIncl_comp Y (𝟙 _))
  have w2 := cellTransport_whiskerLeft_reix Y U (𝟙 (cellLiftLetter Y x)) hU
  have e2 := congrArg (CTY) (MonoidalCategory.whiskerLeft_id U (cellLiftLetter Y x))
  have o := openWhiskerLeft_submatrix'
    (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
    ((CTY) (𝟙 (cellLiftLetter Y x))) (Equiv.refl _) (rwordCast Y (cellLiftLetter Y x)).symm
  have l1 := (w1.trans (congrArg (fun f => reix ((WAY) ((AlphY).rword U) ((AlphY).rword (TxW x)))
    ((WAY) ((AlphY).rword U) (RLx x)) (openWhiskerLeft _ f)) h1)).trans
      ((congrArg (reix ((WAY) ((AlphY).rword U) ((AlphY).rword (TxW x))) ((WAY) ((AlphY).rword U) (RLx x))) o).trans
        (Matrix.submatrix_submatrix _ _ _ _ _))
  have r1 := (congrArg (fun M => M.submatrix (Equiv.refl _) ((Equiv.refl (Fin Y.O.k)).prodCongr
      (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r)) (Y.rword_wireListWord (RLx x))))))
      (e2.symm.trans w2)).trans (Matrix.submatrix_submatrix _ _ _ _ _)
  have fc : (Prod.map id (Prod.map ⇑(Equiv.refl (Fine.wordTy (YB) ((CBaseY) U)))
      ⇑(rwordCast Y (cellLiftLetter Y x)).symm)) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword U) ((AlphY).rword (TxW x)))) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword U) (RLx x))) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
          (Y.rword_wireListWord (RLx x))))) :=
    funext fun p => Prod.ext rfl (wireAppend_cast_snd Y ((AlphY).rword U) (Y.rword_wireListWord (RLx x)) p.2).symm
  exact l1.trans ((congrArg₂ (fun f g => Matrix.submatrix (openWhiskerLeft
    (S.outer.compPass (Fine.wordCar (PcY) (wireBase Y ((AlphY).rword U))) Y.O.sort Y.O.res.ι)
      ((CTY) (𝟙 (cellLiftLetter Y x)))) f g) rfl fc).trans r1.symm)


set_option hygiene false in
local notation "HRx" x:max U:max => Equiv.cast (congrArg (fun r => WTl (r ++ (AlphY).rword U))
  (Y.rword_wireListWord (RLx x)))

set_option hygiene false in
local notation "HCx" x:max U:max => Equiv.cast (congrArg (fun r => WTl ((AlphY).rword U ++ r))
  (Y.rword_wireListWord (RLx x)))

set_option maxHeartbeats 1600000 in
/-- **The transported carried adjoint strand passage through a word in the wire is the transported adjoint strand
passage** read through the casts of the coordinates of the lift and of its word in the wire. -/
theorem tr_strandCabT (x : Bool) (U : Detectors.Alpha.AWords (LObjY)) (hU : (CTY) (𝟙 U) = 1) :
    (CTY) (strandCabT Y x U) = ((CTY) (detectorPassAdj (StrandY x) U)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (HRx x U)) ((Equiv.refl (Fin Y.O.k)).prodCongr (HCx x U)) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (U ◁ (AWY).adjoint (HLx x)) (detectorPassAdj (StrandY x) U ≫ ((HLx x) ▷ U))
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (detectorPassAdj (StrandY x) U) ((HLx x) ▷ U)
  have o := tr_hostIncl_whiskerRight Y x U hU
  have i := tr_hostIncl_whiskerLeft Y x U hU
  have a1 := (cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (detectorPassAdj (StrandY x) U) (𝟙 _)).symm.trans
      (congrArg (CTY) (Category.comp_id (detectorPassAdj (StrandY x) U)))
  have a2 := (cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (𝟙 _) (detectorPassAdj (StrandY x) U)).symm.trans
      (congrArg (CTY) (Category.id_comp (detectorPassAdj (StrandY x) U)))
  exact absorb_read _ _ _ _ _ _ _ _ _ k1 k2 o a1 i a2

variable {c c' : Y.CellSortCode}

open scoped Notation.RHc

set_option hygiene false in
local notation "WLc" c:max => wireListWord Y (Y.sortList c)

set_option hygiene false in
local notation "TAUc" c:max => Equiv.cast (congrArg (fun T => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)))
  (Eq.trans (rfl : (AlphY).rword (c).U = Y.sortList c) (Y.rword_wireListWord (Y.sortList c)).symm))

set_option maxHeartbeats 1600000 in
/-- **The cable bridge of the carried-code comparison**: the transported carried adjoint strand passage of the code
`c`, read on the coordinates of the code beside the lift, is the transported adjoint strand passage through the word
in the wire of its realization list, read on the pairs of coordinates and the cast of the coordinates of the code. -/
theorem cab_read (x : Bool) (c : Y.CellSortCode) :
    ((CTY) (strandCabT Y x ((RY).wire (Y.sortList c)).obj)).submatrix (CCc c x) (RHc c x) =
      (((CTY) (detectorPassAdj (StrandY x) (WLc c))).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) (WLc c)).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (WLc c) (cellLiftLetter Y x)).symm)).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BXc x)).prodCongr (TAUc c)))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc c).prodCongr (Equiv.refl (BXc x)))) := by
  have t := tr_strandCabT Y x (WLc c) (cellTransport_id_wire Y (wireListWord_wire Y _))
  have e : (AlphY).rword (c).U = (AlphY).rword (WLc c) := (Y.rword_wireListWord (Y.sortList c)).symm
  have fr : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (HRx x (WLc c))) ∘ ⇑(CCc c x) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (cellLiftLetter Y x) (WLc c)).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.refl (BXc x)).prodCongr (TAUc c))) :=
    rows_casts Y (RLx x) e
      (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))
      (congrArg (fun r => WTl (r ++ (AlphY).rword (WLc c))) (Y.rword_wireListWord (RLx x)))
  have fc : ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (HCx x (WLc c))) ∘ ⇑(RHc c x) =
      ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y (WLc c) (cellLiftLetter Y x)).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((TAUc c).prodCongr (Equiv.refl (BXc x)))) :=
    cols_casts Y (RLx x) e
      (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.rword_sortL c x)))
      (congrArg (fun r => WTl ((AlphY).rword (WLc c) ++ r)) (Y.rword_wireListWord (RLx x)))
  exact ((congrArg (fun M => M.submatrix (CCc c x) (RHc c x)) t).trans (Matrix.submatrix_submatrix _ _ _ _ _)).trans
    ((congrArg₂ (fun f g => ((CTY) (detectorPassAdj (StrandY x) (WLc c))).submatrix f g) fr fc).trans
      (Matrix.submatrix_submatrix _ _ _ _ _).symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
