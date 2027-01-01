module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.KernelRefl

/-!
# The comparison inputs from the comparison of the host cable with the transported strand at independent positions

See Section 15.

* `splitAdj`: a passage `U ⊗ L ⟶ L ⊗ U` read through coordinate equivalences, adjoined;
  `rtensorMat_split_entry`: the entries of such a passage beside an identity;
* `RNatCell.splitAdj_gk`: the transported strand passage through the first cell word of a list is the `splitAdj` of
  the strand passage through that word, beside the identity of the later words;
* `RNatCell.CrossCompare`, `RNatCell.crossInputs_of_compare`: **the comparison inputs from `G A D = Lt A D` at every
  code and every position pair**, `Lt` the `splitAdj` of the strand passage through the cell word at the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Generic

/-- A passage `U ⊗ L ⟶ L ⊗ U` read through coordinate equivalences of `U` and `L`, adjoined. -/
def splitAdj {K U L Wu Xc : Type} (P : Matrix (K × (U × L)) (K × (L × U)) ℂ) (eU : U ≃ Wu) (lB : L ≃ Xc) :
    Matrix (K × (Xc × Wu)) (K × (Wu × Xc)) ℂ :=
  (P.submatrix ((Equiv.refl K).prodCongr (eU.symm.prodCongr lB.symm))
    ((Equiv.refl K).prodCongr (lB.symm.prodCongr eU.symm)))ᴴ

/-- **An entry of a passage beside an identity, read through split coordinates and adjoined**: it is the adjoint
of the passage read on the split coordinates, beside the identity. -/
theorem rtensorMat_split_entry {K U L V Wu Xc Wv : Type} [DecidableEq V] [DecidableEq Wv]
    (P : Matrix (K × (U × L)) (K × (L × U)) ℂ) (eU : U ≃ Wu) (lB : L ≃ Xc) (eV : V ≃ Wv)
    (a : K) (w : Wu) (xx : Xc) (wr : Wv) (a' : K) (w' : Wu) (xx' : Xc) (wr' : Wv) :
    ((((rtensorMat P V).submatrix ((Equiv.refl K).prodCongr (Equiv.prodAssoc U L V).symm)
          ((Equiv.refl K).prodCongr (Equiv.prodAssoc L U V).symm)).submatrix
        ((Equiv.refl K).prodCongr (eU.symm.prodCongr (lB.symm.prodCongr eV.symm)))
        ((Equiv.refl K).prodCongr (lB.symm.prodCongr (eU.symm.prodCongr eV.symm))))ᴴ)
      (a, (xx, (w, wr))) (a', (w', (xx', wr'))) =
    splitAdj P eU lB (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0 := by
  simp only [splitAdj, Matrix.conjTranspose_apply, Matrix.submatrix_apply, rtensorMat, Matrix.of_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    star_mul', EmbeddingLike.apply_eq_iff_eq]
  by_cases h : wr = wr'
  · subst h
    simp
  · simp [h, Ne.symm h]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY
  Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.XC Notation.WT_WR_etc Notation.UT_VR

section Hcode

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.PP Notation.GK Notation.SIG Notation.RHOD_TDW Notation.FObjY Notation.FYw
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  Notation.FBaseY Notation.FCTY


set_option hygiene false in
local notation "UD[" d "]" => cellWordAtPair Y.M Y.O d (Sw t)

set_option hygiene false in
local notation "RHOE[" d "]" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (Sw t)).symm.prodCongr
  (liftBaseEquiv Y x).symm)

set_option hygiene false in
local notation "TDE[" d "]" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (UD[d]))) Y.O.sort
  Y.O.res.ι) ((FCTY) (𝟙 (FXl[x])))).submatrix (RHOE[d]) (RHOE[d])

set_option hygiene false in
local notation "LTD[" d "]" => splitAdj (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
  (copyAppendEquiv Y) (copyStrandPassF Y x (UD[d]))) (copyBaseEquiv Y d (Sw t)) (liftBaseEquiv Y x)

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "SIGA" => (fun r : Fin Y.O.k × (WT × (XA × WR)) => ((r.1, (r.2.2.1, (r.2.1, r.2.2.2))) :
  Fin Y.O.k × (XA × WTT)))

set_option hygiene false in
local notation "GKA" => ((((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
    (copyAppendEquiv Y) (p UT)) FYw[VR]).submatrix
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
    (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

set_option hygiene false in
local notation "RHOEA[" d "]" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (Sw t)).symm.prodCongr
  eZ.symm)

set_option hygiene false in
local notation "TDEA[" d "]" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (UD[d]))) Y.O.sort
  Y.O.res.ι) ((FCTY) e')).submatrix (RHOEA[d]) (RHOEA[d])

set_option hygiene false in
local notation "LTDA[" d "]" => splitAdj (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
  (copyAppendEquiv Y) (p (UD[d]))) (copyBaseEquiv Y d (Sw t)) eZ

/-- **The transported passage `p` of a carried word through the first cell word of a list is the `splitAdj` of the
passage through that word, beside the identity of the later words.** -/
theorem strandSplitAdj_gk {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (a : Fin Y.O.k) (w : WT) (xx : XA) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XA) (wr' : WR) :
    (GKA).submatrix SIGA id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
      LTDA[cs 0] (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0 :=
  rtensorMat_split_entry (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p UT))
    (copyBaseEquiv Y (cs 0) (Sw t)) eZ (pairsEquiv Y N Sw ts (fun i => cs i.succ)) a w xx wr a' w' xx' wr'

/-- **The transported strand passage through the first cell word of a list is the `splitAdj` of the strand passage
through that word, beside the identity of the later words.** -/
theorem splitAdj_gk (x : Bool) (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (a : Fin Y.O.k) (w : WT) (xx : XC) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XC) (wr' : WR) :
    (GK).submatrix SIG id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
      LTD[cs 0] (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0 := by
  have e := rtensorMat_split_entry (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
      (copyStrandPassF Y x UT)) (copyBaseEquiv Y (cs 0) (Sw t)) (liftBaseEquiv Y x)
    (pairsEquiv Y N Sw ts (fun i => cs i.succ)) a w xx wr a' w' xx' wr'
  exact e

/-- **The comparison at independent positions** (Section 15), at a strand `A` with carried word `Z`: at every
code `t` and every position pair `d`, the host cable `Gd t d` and the transported passage `splitAdj` agree after the
code projection `Ad t d` on the transported cut `e'` moved past the cell word of `t` at `d`. -/
structure StrandCrossCompare {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (e' : Z ⟶ Z)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XA)) (Fin Y.O.k × (WT × XA)) ℂ) :
    Prop where
  intro ::
  h : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
    Gd t d * Ad t d * TDEA[d] = LTDA[d] * Ad t d * TDEA[d]

/-- **The comparison at independent positions** (Section 15): at every code `t` and every position pair
`d`, the host cable `Gd t d` and the transported strand passage `splitAdj` agree after the code projection `Ad t d` on
the transported identity of the lift moved past the cell word of `t` at `d`. -/
structure CrossCompare (x : Bool)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O →
      Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XC)) (Fin Y.O.k × (WT × XC)) ℂ) :
    Prop where
  intro ::
  h : ∀ (t : N.τ) (d : PositionPair S.outer Y.O),
    Gd t d * Ad t d * TDE[d] = LTD[d] * Ad t d * TDE[d]

/-- **The comparison inputs from the comparison at independent positions**, at a strand `A` with carried word `Z`,
with `Lt` the `splitAdj` of the passage `p` (`strandSplitAdj_gk`). -/
theorem strandCrossInputs_of_compare {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (e' : Z ⟶ Z)
    (Q : ∀ t, Matrix (XA × I t) (I t × XA) ℂ)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XA)) (Fin Y.O.k × (WT × XA)) ℂ)
    (hC : StrandCrossCompare Y N Sw Z eZ p e' Gd Ad) : StrandCrossInputs Y N Sw Z eZ p e' Q Gd Ad := by
  have hCh := StrandCrossCompare.h (Y := Y) (N := N) (Sw := Sw) (A := A) (Z := Z) (eZ := eZ) (p := p)
    (e' := e') (Gd := Gd) (Ad := Ad) hC
  kernel_exact StrandCrossInputs.intro (Y := Y) (N := N) (Sw := Sw) (I := I) (A := A) (Z := Z) (eZ := eZ) (p := p)
    (e' := e') (Q := Q) (Gd := Gd) (Ad := Ad) (fun t ts cs => ⟨LTDA[cs 0],
      by kernel_exact strandSplitAdj_gk Y N Sw Z eZ p t ts cs, by kernel_exact hCh t (cs 0)⟩)

/-- **The comparison inputs from the comparison at independent positions**, with `Lt` the `splitAdj` of the strand
passage (`splitAdj_gk`). -/
theorem crossInputs_of_compare (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (Gd : ∀ (t : N.τ), PositionPair S.outer Y.O →
      Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ)
    (Ad : ∀ (t : N.τ), PositionPair S.outer Y.O → Matrix (Fin Y.O.k × (WT × XC)) (Fin Y.O.k × (WT × XC)) ℂ)
    (hC : CrossCompare Y N Sw x Gd Ad) : CrossInputs Y N Sw x Q Gd Ad := by
  refine ⟨fun t ts cs => ?_⟩
  have g := splitAdj_gk Y N Sw x t ts cs
  have c := hC.h t (cs 0)
  exact ⟨_, g, c⟩

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
