module

public import SymPlGH.Evaluation.Odd.Record.LineMixed
public import SymPlGH.Evaluation.Odd.Record.R.RNatRecord
public import SymPlGH.Evaluation.Odd.Record.NativeWords
public import SymPlGH.Evaluation.Odd.Record.NativeRegular
public import SymPlGH.Evaluation.Odd.Record.BankCyclotomic
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.R.Notation

/-!
# The tuple bound of the table of a support pair (Section 44)

Section 44 (the tuple bound from the joins with one reference and the insertion; the single joins and the
insertion have representatives over `ℚ(ζ_h)`) and Section 41 (the unnormalized tensors of the problem belong to `K`).

The tuple bound of the table on the twisted lines of the slot permutations, at the realized passages of objects of the
words through the words of the table, from the native reading of the words:

* `ReadWords.NativeReading.coords`: a native reading of the words as native coordinates of their realization;
* `bank_scaledIn`, `chart_inField_of_wire`: **the members of the bank of the local palette read through their charts
  are multiples of matrices over `ℚ(ζ_h)`**, and the range projection of a chart whose identity is a member is over
  `ℚ(ζ_h)` (`ScaledIn.inField_of_idem`);
* at the matrices of a support pair: `famCode_wire`, `famCode_cross`, `famCode_copy`, the wires, the crossings and the
  COPY products of the outer codes read over `ℚ(ζ_h)`; `famRegular_native`, **the regular projection of the slot
  resolution reads over `ℚ(ζ_h)`** (`fNat_regularProjectionOn`); `famPair_native`, `famExt_native`, **the actual maps
  of the base words, and the supported actual maps of the words of the table, are native over `ℚ(ζ_h)`**;
* `famRealMixed`: **the products of two expressions on one twisted line vanish or are realized actual maps up to
  scale** when the record matrices of the leaves are realized (`realMixed_of_realized`);
* `famLineTuples`: **the tuple bound `a · 2^k · (3^(b t²))^j` of the table**, `b` the degree of `ℚ(ζ_h)`, at passages
  of objects of the words through the words of the table which are actual, with an actual unit with a retraction
  passing every word, and the projection rule of Lemma 15.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords.NativeReading

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.GroupBound

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L₀ : Type} {read₀ : L₀ → BimCat F}

/-- **A native reading of the words as native coordinates of their realization.** -/
def coords (Nr : NativeReading read₀) : (ReadWords.functor read₀).NativeCoords where
  pins := Nr.pins
  N := Nr.N
  iso := Nr.iso

/-- The coordinates of a native reading are native. -/
theorem native_coords (Nr : NativeReading read₀) {T : IntermediateField ℚ ℂ}
    {act : Structure.ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))} (hN : Nr.Native T act) :
    Nr.coords.Native T act :=
  fun f hf => hN f hf

end SymPlGH.Evaluation.Odd.Chains.ReadWords.NativeReading

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Word
  SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.GroupBound
  SymPlGH.Decision.Arithmetic
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Palette

/-- A matrix read through equivalences of its rows and columns is a multiple of a matrix over a subfield only when the
matrix is. -/
theorem scaledIn_of_submatrix {T : IntermediateField ℚ ℂ} {m n m' n' : Type*} {M : Matrix m n ℂ} (e : m' ≃ m)
    (e' : n' ≃ n) (h : ScaledIn T (M.submatrix e e')) : ScaledIn T M := by
  have h' := h.submatrix e.symm e'.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h'

/-- Reindexing the rows of the left factor and the columns of the right factor of a triple product reindexes the
product. -/
theorem submatrix_id_mul_mul_submatrix_id {l m n o p q : Type*} [Fintype n] [Fintype o] (A : Matrix m n ℂ)
    (M : Matrix n o ℂ) (B : Matrix o p ℂ) (e : l → m) (e' : q → p) :
    A.submatrix e id * M * B.submatrix id e' = (A * M * B).submatrix e e' :=
  rfl

/-- Reindexing the columns of the right factor of a triple product reindexes the columns of the product. -/
theorem mul_mul_submatrix_id {l n o p : Type*} [Fintype n] [Fintype o] (A : Matrix l n ℂ) (M : Matrix n o ℂ)
    (B : Matrix o p ℂ) {q : Type*} (e' : q → p) : A * M * B.submatrix id e' = (A * M * B).submatrix id e' :=
  rfl

variable {k : ℕ} {P : Presentation k k} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
  (C : FramedCyclicPresentation D period)

/-- **A member of the bank of the local palette read through its charts is a multiple of a matrix over
`ℚ(ζ_h)`** (Sections 41 and 44). -/
theorem bank_scaledIn {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {p' : Fin b → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {A : Matrix (Fin a → Fin k ⊕ Fin k) I ℂ} {B : Matrix (Fin b → Fin k ⊕ Fin k) J ℂ} {M : Matrix J I ℂ}
    (hM : M ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u v p p' A B) :
    ScaledIn (cycField C.tagPeriod) (B * M * Aᴴ) := by
  obtain ⟨c, W, -, hW⟩ := bank_scaled_mem C hM
  exact scaledIn_iff_map.mpr ⟨W, c, hW⟩

/-- **The range projection of an isometric chart whose identity is a member of the bank is over `ℚ(ζ_h)`**: it is a
multiple of a matrix over `ℚ(ζ_h)` (`bank_scaledIn`) and idempotent. -/
theorem chart_inField_of_wire {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] {u : Fin a → Bool}
    {p : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {X : Matrix (Fin a → Fin k ⊕ Fin k) I ℂ} (hX : Xᴴ * X = 1)
    (hw : (1 : Matrix I I ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank u u p p X X) :
    InField (cycField C.tagPeriod) (X * Xᴴ) := by
  have h := bank_scaledIn C hw
  rw [Matrix.mul_one] at h
  refine h.inField_of_idem ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]

end Palette

section Pair

variable (L : ExactFieldPresentation) {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
  {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)

set_option hygiene false in
local notation "Dp" => baseFrameData (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
  xfer C positive conj keep roots

open scoped Notation.SN

/-- **The wires of the outer codes read over `ℚ(ζ_h)`**: the range projections of their class charts. -/
theorem famCode_wire (s : Bool) :
    InField (cycField C.tagPeriod) ((Dp).codeChart s * ((Dp).codeChart s)ᴴ) :=
  chart_inField_of_wire C ((Dp).codeIso s) ((Dp).codeWire s)

/-- **The crossings of the outer codes read over `ℚ(ζ_h)`**, up to scale, through the class charts. -/
theorem famCode_cross (s t : Bool) :
    ScaledIn (cycField C.tagPeriod) (((Dp).codeChart t ⊗ₖ (Dp).codeChart s) * S.outer.cross s t *
      ((Dp).codeChart s ⊗ₖ (Dp).codeChart t)ᴴ) := by
  have h := bank_scaledIn C (outerCode_cross xfer S.charts S.hL S.hR s t)
  change ScaledIn _ (((Dp).codeChart t ⊗ₖ (Dp).codeChart s).submatrix (Fin.appendEquiv _ _).symm id *
    S.outer.cross s t * (((Dp).codeChart s ⊗ₖ (Dp).codeChart t).submatrix (Fin.appendEquiv _ _).symm id)ᴴ) at h
  rw [Matrix.conjTranspose_submatrix, submatrix_id_mul_mul_submatrix_id] at h
  exact scaledIn_of_submatrix _ _ h

/-- **The COPY products of the outer codes read over `ℚ(ζ_h)`**, up to scale, through the class charts. -/
theorem famCode_copy (s : Bool) :
    ScaledIn (cycField C.tagPeriod) ((Dp).codeChart s * SlotPlacementData.copyMat (S.outer.X s) *
      ((Dp).codeChart s ⊗ₖ (Dp).codeChart s)ᴴ) := by
  have h := bank_scaledIn C (outerCode_mul xfer S.charts roots s)
  change ScaledIn _ ((Dp).codeChart s * SlotPlacementData.copyMat (S.outer.X s) *
    (((Dp).codeChart s ⊗ₖ (Dp).codeChart s).submatrix (Fin.appendEquiv _ _).symm id)ᴴ) at h
  rw [Matrix.conjTranspose_submatrix, mul_mul_submatrix_id] at h
  exact scaledIn_of_submatrix (Equiv.refl _) _ h

include L in
/-- **The regular projection of the slot resolution reads over `ℚ(ζ_h)`** in the chart of the frame
(`fNat_regularProjectionOn`): the wires, the crossings and the COPY products of the outer codes read over `ℚ(ζ_h)`. -/
theorem famRegular_native :
    InField (cycField C.tagPeriod) ((Dp).frameChart O.sort * (O.res.ι * O.res.ιᴴ) * ((Dp).frameChart O.sort)ᴴ) := by
  rw [O.res.range]
  exact (SN).fNat_regularProjectionOn (cycField_starClosed _) (famCode_wire M xfer positive conj keep roots)
    (famCode_cross M xfer positive conj keep roots) (famCode_copy M xfer positive conj keep roots) O.sort

set_option hygiene false in
local notation "CarB" => baseCar (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))

set_option hygiene false in
local notation "PassW" => Fine.passesCarrier_word O.res hV hp _
  (jointPass M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O pDL pAR pL1 pLv pAL pR1 pRv pDR)

set_option hygiene false in
local notation "NrB" => Fine.PaletteFrameData.natReading O.res hV hp (CarB) (PassW) (Dp)

open scoped Notation.ActN

include L in
/-- **The actual maps of the base words of a support pair are native over `ℚ(ζ_h)`** (Sections 41 and 44), at a
full corner: the members of the bank of the base letters read through the charts of the frame beside the words, the
regular projection (`famRegular_native`) and the range projections of the charts of the words. -/
theorem famPair_native (h_vv : V * Vᴴ = 1) : (NrB).Native (cycField C.tagPeriod) (ActN) :=
  Fine.PaletteFrameData.native_frameAct O.res hV hp (CarB) (PassW) (Dp)
    (baseFrameBank (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer)) xfer C positive
      conj keep roots finite O.sort) h_vv (famRegular_native L M xfer O positive conj keep roots)
    (fun u => chart_inField_of_wire C ((Dp).pal_iso u) ((Dp).pal_wire u)) (fun hM => bank_scaledIn C hM)

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

open scoped Notation.FmN Notation.rlN

set_option hygiene false in
local notation "ExtAct" => ReadWords.extAct (FmN).toShores.read (fun a => (rlN a).base) (fun a => (rlN a).j)
  (fun a => (rlN a).iso) (fun a => (rlN a).proj)

set_option hygiene false in
local notation "hjN" => ReadWords.jSum_iso (fun a => (rlN a).iso) ReadWords.projJ_iso

include L in
/-- **The supported actual maps of the words of the table of a support pair are native over `ℚ(ζ_h)`**: those of
the base words are (`famPair_native`), and the range projections of the isometries of the letters into their base
words are actual (`NativeReading.native_ext`). -/
theorem famExt_native (h_vv : V * Vᴴ = 1) : ((NrB).ext (hjN)).Native (cycField C.tagPeriod) (ExtAct) :=
  (NrB).native_ext (famPair_native L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots h_vv)
    (hjN) (ReadWords.jSum_proj (fun a => (rlN a).proj) ReadWords.projJ_proj)

variable (h_vv : V * Vᴴ = 1)

open scoped Notation.Tlf Notation.mN Notation.hN Notation.ExtN

/-- **The products of two expressions on the twisted lines of a support pair vanish or are realized actual maps up to
scale** (Section 44) when the record matrices of the leaves are realized: the record matrices of all the expressions are
then realized (`realized_recM`, the twisted cups being realized states by `famStateMem_twistedCupRec`). -/
theorem famRealMixed {mm : ℕ} {ll : Fin mm → SlotPerm (S.outer.slotCount O.sort)} {lw : Fin mm → List Bool}
    {lst : ∀ i, BimCat.lineObj (cornerRefFrobenius hV) ((Tlf).aut (ll i)) ⟶
      (ReadWords.functor (ReadWords.extRead (ActN) (FmN).toShores.read)).obj ((ExtN).wordObj (lw i))}
    (hleaf : ∀ i, (SN).Realized O.sort O.res (.prod .ref (.word [])) (.prod .ref (.word (recWord rnatRecLetter (lw i))))
      (recM (mN) (Tlf) rnatRecLetter (hN) (Pair.LineExpr.leaf (T := (Tlf).lineData mm ll lw lst) i))) :
    (Tlf).RealMixed (m := mm) (ll := ll) (lw := lw) (lst := lst) :=
  realMixed_of_realized (mN) (Tlf) rnatRecLetter (hN) h_vv (fun h => local_adjoint C conj keep h) fun _ e =>
    realized_recM (mN) (Tlf) rnatRecLetter (hN) (outerCode_mul xfer S.charts roots)
      (outerCode_cross xfer S.charts S.hL S.hR) (outerCode_unit xfer S.charts roots)
      (fun u => Fine.PaletteFrameData.toPlacement_passMem _ _ _ _ _ O.sort
        (baseFrameData_slotPasses (shoreCharged M (mirrorR1 M) (mirrorRv M)) (shoreFine M xfer (rightFine M xfer))
          xfer C positive conj keep roots) u)
      h_vv (fun h => local_adjoint C conj keep h) hleaf
      (famStateMem_twistedCupRec L M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ h_vv) e

end Pair

end SymPlGH.Evaluation.Odd.Record
