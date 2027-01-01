module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortBridgeTest
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of lift data of a code through a strand (Lemma 15.17)

See Lemma 15.17.

At a position pair `d`, with `α = α_d`, on the coordinates of a code `c` beside a word `A` with carried word `Z`
(coordinates `eZ`), passages `p` and carried cut `e'`:

* `strandHostK`: `K`, the adjoint of the read passage `p` through the word of the code carried to `d`;
* `strandHostTD`: `D`, the transported cut `e'` moved past the word of the code at `d`;
* `strandHostAQ`: `A_Q`, the `α`-conjugate of the read range of the lift word beside `A`;
* `strandHostHA`: `H`, the `α`-conjugate of the read passage of the lift word through `A`;
* `StrandHostCableK`: **the host comparison of lift data of a code through a strand, at the carried passage**:
  `K (A_Q D) = H (A_Q D)` at every pair.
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
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc
  Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "TxA" => ((RY).evalTree (WireTree.ofList ((AlphY).rword A))).obj

/-- The coordinates of the word of a code beside a word `A`, read on the realization lists. -/
abbrev strandRRc (c : Y.CellSortCode) (A : Detectors.Alpha.AWords (LObjY)) :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast
    (congrArg (fun Z : EWY => WTY Z) (congrArg (ExtCY).wordObj (Y.strandRword_sortL A c)))).symm.trans
      (cellAppendEquiv Y c.U A)).symm)

/-- The coordinates of a word `A` beside the word of a code, read on the realization lists. -/
abbrev strandCCc (c : Y.CellSortCode) (A : Detectors.Alpha.AWords (LObjY)) :=
  (Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.strandRword_sortR A c)))).symm.trans (cellAppendEquiv Y A c.U)).symm

/-- `K`: the adjoint of the read passage `p` of a carried word through the word of a code carried to `d`. -/
abbrev strandHostK (c : Y.CellSortCode) {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ XA) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (d : PositionPair S.outer Y.O) :=
  ((pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p (copyWordAt Y d c.U))).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (eZ.symm.prodCongr (copyBaseEquiv Y d c.U).symm)))ᴴ

/-- `D`: the transported carried cut `e'` moved past the word of a code at `d`. -/
abbrev strandHostTD (c : Y.CellSortCode) {A : Detectors.Alpha.AWords (LObjY)} {Z : Detectors.Alpha.AWords (FObjY)}
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ XA) (e' : Z ⟶ Z) (d : PositionPair S.outer Y.O) :=
  (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) (copyBase Y (copyWordAt Y d c.U))) Y.O.sort Y.O.res.ι)
    (copyTransport Y e')).submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d c.U).symm.prodCongr eZ.symm))

/-- `A_Q`: the `α`-conjugate of the read range of the lift word of lift data beside a word `A`. -/
abbrev strandHostAQ (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) {c : Y.CellSortCode} (L : Y.CellLiftData c)
    (A : Detectors.Alpha.AWords (LObjY)) :=
  (ALc α (WuC c × XA)) * ((CTY) (L.Q.hom ▷ TxA)).submatrix
    ((Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c A)) ((Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c A)) *
    (ARc α (WuC c × XA))

/-- `H`: the `α`-conjugate of the read passage of the lift word of lift data through a word `A`. -/
abbrev strandHostHA (α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) {c : Y.CellSortCode} (L : Y.CellLiftData c)
    (A : Detectors.Alpha.AWords (LObjY)) :=
  (ALc α (XA × WuC c)) *
    (((CTY) ((L.U (WireTree.ofList ((AlphY).rword A))).hom))ᴴ.submatrix (Y.strandRRc c A)
      (Y.strandCCc c A))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
    (ARc α (WuC c × XA))

/-- **The host comparison of lift data of a code through a strand** (Lemma 15.17): at every position pair `d`, the
adjoint `K` of the read passage of the carried word through the word of the code carried to `d` and the
`α_d`-conjugate `H` of the read passage of the lift word through `A` agree on the `α_d`-conjugate of the read range
of the lift word beside `A`, times the transported carried cut moved past the word of the code at `d`. -/
structure StrandHostCableK (c : Y.CellSortCode) (L : Y.CellLiftData c) {A : Detectors.Alpha.AWords (LObjY)}
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ XA) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (e' : Z ⟶ Z) : Prop where
  intro ::
  h : ∀ d : PositionPair S.outer Y.O,
    Y.strandHostK c Z eZ p d * (Y.strandHostAQ (AXd d) L A * Y.strandHostTD c eZ e' d) =
      Y.strandHostHA (AXd d) L A * (Y.strandHostAQ (AXd d) L A * Y.strandHostTD c eZ e' d)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
