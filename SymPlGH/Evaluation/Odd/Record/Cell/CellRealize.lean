module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRealize
public import SymPlGH.Evaluation.Odd.Record.RecordChainRealize
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChainL
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realization at the record over the whole old reference at the cell (Lemmas 15.16 and 15.17)

Lemma 15.17 (in its proof, the base change: the realisation of a lift `X` at the first pair of slots of `K`
is `X^1 := F_B(U X)`; (d): `F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`, each
with its passage), Lemma 15.16 (every structural map lifts to the transported objects), Theorem 15.20 (the
entries of the datum lie in a number field), Lemma 13.19 (the opening of a carrier; the passage through a word
is the successive passage through its letters).

At the cell of a support pair (`RNatCell`) and the fused datum with the wire over the regular frame of a family of new
codes of Lemma 13.19 (`FrobNewCodes`), a list of the letters `W` and `Wᵛ` of the cell is read as the record word of its
letters (`X.cellWireLetter`), on the coordinates of its base word in the letters `V = W_1` and `Vᵛ = W_{N-1}`
(`wireBase`, `wireEquiv`): these are the base letters of the cell with a letter in the datum with the wire. A matrix
over the whole old reference between the openings of two such base words, over the field of the record, is realized
along the chain of the old reference into the regular frame (`FrameChain.frameChainOf`) as an opened map of the record
(`realMat`). The chain fills the places of the new codes with their regular unit, so the values at the unit carry the
unit of the new codes. The realization is multiplicative on the maps commuting with the left multiplications of the
reference, preserves their adjoints and the identity, and is faithful (`ocomp_realMat`, `oadj_realMat`, `realMat_one`,
`realMat_injective`); it is a map of bimodules over the reference of the record exactly when the realized matrix
commutes with the right actions through the passages of the target (`Fine.RefChain.Natural`,
`RecordDatum.recordWordRealizeAt`).

* `realBank`: the realization of the compression `(ιᴴ ⊗ 1) M (ι ⊗ 1)` of a member `M` of the bank of the cell to the
  whole old reference, which is over the field of the record (`cmp_overL`); the identity member realizes as the opened
  identity (`realBank_one`);
* `cellTransport`: the matrix of the transport of a map of words over the alphabet of the two vacuum lifts to the
  openings of its base words; it takes composites to products and adjoints to adjoints and is faithful
  (`cellTransport_comp`, `cellTransport_adjoint`, `cellTransport_injective`, through `Realized.realize_injective`); an
  actual map transports to the compression of a member opened by the slots before the last two, which reads at the last
  two slots as the reading at the cell (`exists_cellTransport_eq`, `exists_cellTransport_whole`);
* `realNat`: the realization of an actual map of words over the alphabet of the cell, between the record words
  `cellWord` of its words (`cellWordEquiv`); it is the realization `realBank` of every member it transports to
  (`realNat_eq_realBank`, `exists_realNat_eq_realBank`), and it is multiplicative, preserves adjoints and is faithful
  (`ocomp_realNat`, `oadj_realNat`, `realNat_injective`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Faithfulness of the realization of maps of words -/

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {D : ChainData d act} {L : Type} (A : Realized D L)

/-- **The realization of maps of words over a realized alphabet is faithful.** -/
theorem realize_injective {U V : FreeMonoidalCategory L} {g g' : aread A.obj U ⟶ aread A.obj V}
    (h : A.realize g = A.realize g') : g = g' := by
  have e := congrArg (fun x => A.rincl U ≫ x ≫ d.adjoint (A.rincl V)) h
  simp only [realize, Category.assoc, reassoc_of% (A.rincl_iso U), A.rincl_iso V, Category.comp_id] at e
  exact e

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-! ### The transport of the maps over the alphabet of the cell -/

section Transport


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.Rng

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.LObj

without_info_trees
open scoped RNatCell.Notation.Alph

without_info_trees
open scoped RNatCell.Notation.YB_3

without_info_trees
open scoped RNatCell.Notation.BB_3

without_info_trees
open scoped RNatCell.Notation.CBase

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The supported actual maps on the words with the projection letters of the cell.** -/
abbrev cellEAct := EActC

/-- **The dagger of the words with the projection letters of the cell.** -/
abbrev cellEDag := EDagC

/-- **The letters of the two vacuum lifts of the cell** in the words with the projection letters. -/
abbrev cellLObj := LObj

/-- **The base word of a list of the letters `W` and `Wᵛ` of the cell**: the base word of the word of the list in the
words with the projection letters (so `cellLastBase U` is this word at the realization word of `U`). -/
abbrev cellExtWireBase (l : List Bool) : Word (ShoreCharged ⊕ Bool) :=
  ReadWords.baseWord (Sum.elim (fun a => ((Rng) a).base) ReadWords.ProjLetter.base) ((ExtC).wordObj l)

/-- **The transport of a map of words over the alphabet of the cell to the openings of the base words** (Lemma 15.17,
proof of the base change): the matrix of its realization in the words in `W` and `Wᵛ`, transported to the base words,
between the openings of their carriers. -/
noncomputable def cellTransport {U W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ W) :
    Matrix (Fin r × Fine.wordTy (YB) ((CBase) W)) (Fin r × Fine.wordTy (YB) ((CBase) U)) ℂ :=
  BimCat.mat (Fine.wordTransport O.res hV hp _ _
    (ReadWords.extHom (fun a => ((Rng) a).j) ((Alph).realize g.hom)).hom)

/-- **An actual map transports to the compression of a member opened by the slots before the last two** (Lemma 15.17,
proof of the base change: `F_B(f)`): the member is regular, reads at the last two slots as the reading at the cell,
its compression commutes with the left multiplications of the reference, and the transport is that compression at
the corner. -/
theorem exists_cellTransport_eq {U W : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W} (hg : g.hom ∈ (EActC).actual) :
    ∃ Mb, Mb ∈ (BB).mem ((CBase) U) ((CBase) W) ∧ FrameBank.Regular (R := O.res) Mb ∧
      Fine.PairOpened O.sort Mb
        (cellLastRead M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g) ∧
      LeftLin (S.outer.compMulOf O.sort O.res.ι) (FrameBank.cmp (R := O.res) Mb) ∧
      cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g =
        (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBase) W)) (Fine.wordTy (YB) ((CBase) W)) ℂ))ᴴ *
          FrameBank.cmp (R := O.res) Mb * (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBase) U))
            (Fine.wordTy (YB) ((CBase) U)) ℂ)) := by
  have hφ := ReadWords.extHom_actual (fun a => ((Rng) a).iso) (fun a => ((Rng) a).proj) _
    (Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg)
  obtain ⟨Mb, hMb, hpo, rMb, g', hb, hgM, e⟩ := Fine.pairReads_pairRead hφ
  refine ⟨Mb, hMb, rMb, hpo, ?_, ?_⟩
  · intro a
    rw [← hgM]
    exact hb.1 _ (frobeniusLeftAction_intertwines _ _ O.res.specialDaggerFrobenius.assoc)
  · unfold cellTransport
    rw [e, ← hgM]
    rfl

/-- **The transport takes composites to products.** -/
theorem cellTransport_comp {U U' W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ U') (h : U' ⟶ W) :
    cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (g ≫ h) =
      cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h *
        cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g := by
  have e : (Alph).realize (g ≫ h).hom = (Alph).realize g.hom ≫ (Alph).realize h.hom :=
    Detectors.Alpha.Realized.realize_comp (Alph) g.hom h.hom
  unfold cellTransport
  rw [e, ReadWords.extHom_comp (fun a => ((Rng) a).iso)]
  exact (congrArg BimCat.mat (Fine.wordTransport_comp _ _)).trans (BimCat.mat_comp _ _)

/-- **The transport takes adjoints to adjoints.** -/
theorem cellTransport_adjoint {U W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ W) :
    cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        ((Detectors.Alpha.AWords.dagger (EDagC) (LObj)).adjoint g) =
      (cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        g)ᴴ := by
  have e : (Alph).realize ((Detectors.Alpha.AWords.dagger (EDagC) (LObj)).adjoint g).hom =
      (EDagC).adjoint ((Alph).realize g.hom) :=
    (Detectors.Alpha.Realized.realize_adjoint (Alph) g.hom).symm
  unfold cellTransport
  rw [e, ← ReadWords.extHom_adjoint]
  exact (congrArg BimCat.mat (Fine.wordTransport_adj _)).trans (BimCat.mat_adj _)

/-- **The transport is faithful.** -/
theorem cellTransport_injective {U W : Detectors.Alpha.AWords (LObj)} {g g' : U ⟶ W}
    (h : cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g =
      cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw g') :
    g = g' := by
  have h1 := Fine.wordTransportMat_injective _ _ h
  have h2 : (Alph).realize g.hom = (Alph).realize g'.hom := by
    have e := congrArg (fun x => ReadWords.extJ (fun a => ((Rng) a).j) _ ≫ x.hom ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (ReadWords.extJ (fun a => ((Rng) a).j) _)) h1
    simp only [ReadWords.extHom, InducedCategory.homMk_hom, Category.assoc,
      reassoc_of% (ReadWords.extJ_iso (fun a => ((Rng) a).iso) _), ReadWords.extJ_iso (fun a => ((Rng) a).iso),
      Category.comp_id] at e
    exact InducedCategory.hom_ext e
  exact InducedCategory.hom_ext (Detectors.Alpha.Realized.realize_injective (Alph) h2)

end Transport

/-! ### The realization at the record over the whole old reference -/

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CRY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The base word of a list of the letters `W` and `Wᵛ` of the cell**, a word in the letters `V = W_1` and
`Vᵛ = W_{N-1}` (so `cellLastBase U = wireBase (rword U)`). -/
abbrev wireBase (l : List Bool) : Word (ShoreCharged ⊕ Bool) :=
  cellExtWireBase Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw l

/-- The base word of a list of the letters of the cell, letter by letter. -/
def wireWord : List Bool → Word (ShoreCharged ⊕ Bool)
  | [] => .empty
  | false :: l => .tensor (.letter (Sum.inl ShoreCharged.V)) (wireWord l)
  | true :: l => .tensor (.letter (Sum.inl ShoreCharged.Vd)) (wireWord l)

/-- The base word of a list of the letters of the cell is its word letter by letter. -/
theorem wireBase_eq (l : List Bool) : wireBase Y l = wireWord l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · exact congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.V))) ih
    · exact congrArg (Word.tensor (.letter (Sum.inl ShoreCharged.Vd))) ih

/-- The coordinates of the record word of a list of the letters of the cell, letter by letter. -/
def wireWordEquiv : ∀ l : List Bool, WordIdx (Rn).letterDim (l.map (cw)) ≃ Fine.wordTy (YB) (wireWord l)
  | [] => Equiv.refl Unit
  | false :: l => (X.cellWireCoord R' E false).prodCongr (wireWordEquiv l)
  | true :: l => (X.cellWireCoord R' E true).prodCongr (wireWordEquiv l)

/-- **The coordinates of the record word of a list of the letters of the cell** as those of its base word. -/
def wireEquiv (l : List Bool) : WordIdx (Rn).letterDim (l.map (cw)) ≃ Fine.wordTy (YB) (wireBase Y l) :=
  (wireWordEquiv Y N R' X E l).trans (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y l).symm))

/-- **The record word of a word over the alphabet of the cell**: the record word of its realization word in the
letters `W` and `Wᵛ`. -/
abbrev cellWord (U : Detectors.Alpha.AWords (LObjY)) : List (Fin (Rn).letters) := ((AlphY).rword U).map (cw)

/-- **The coordinates of the record word of a word over the alphabet of the cell** as those of its base word. -/
abbrev cellWordEquiv (U : Detectors.Alpha.AWords (LObjY)) :
    WordIdx (Rn).letterDim (cellWord Y N R' X E U) ≃ Fine.wordTy (YB) ((CBaseY) U) :=
  wireEquiv Y N R' X E ((AlphY).rword U)

/-- **The product of the record read in `ℂ` is the product of the regular frame** in the coordinates of the
resolution. -/
theorem realize_hm (i a b : Fin (Rn).rdim) :
    X.L.complexEmbedding ((Rn).mul i (a, b)) = Cd.compMul R'.ι i (a, b) :=
  X.emb_mul_eq i a b

include hO in
/-- The unit column of the old reference is over the field of the record. -/
theorem oldUnitCol_overL : MatOverL X.L Y.O.res.unitCol :=
  SlotResolution.unitCol_overL Y.O.res X.conj X.hconj hO

/-- **The realization over the whole old reference** (Lemma 15.17 of the base change; Lemma 15.17): a matrix
between the openings of the base words of two lists of the letters of the cell, over the field of the record, realized
along the chain of the old reference into the regular frame as an opened map between their record words. -/
def realMat {l l' : List Bool}
    (f : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ)
    (hf : MatOverL X.L f) : (Rn).OMap (l.map (cw)) (l'.map (cw)) :=
  RecordDatum.recordWordRealizeAtL (RLaws) (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R')
    (realize_hm N R' X E) (wireEquiv Y N R' X E l) (wireEquiv Y N R' X E l') hK (oldUnitCol_overL Y N R' X hO) hf

/-- The realized matrix respects equality of matrices along equal words. -/
theorem realMat_congr {l l' : List Bool}
    {f f' : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    (h : f = f') (hf : MatOverL X.L f) (hf' : MatOverL X.L f') :
    realMat Y N R' X E hK hO f hf = realMat Y N R' X E hK hO f' hf' := by
  subst h
  rfl

/-- **The realization is multiplicative** on the maps commuting with the left multiplications of the reference. -/
theorem ocomp_realMat {l l' l'' : List Bool}
    {f : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    {g : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l'')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) ℂ}
    (hfl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) f) (hgl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) g)
    (hf : MatOverL X.L f) (hg : MatOverL X.L g) (hgf : MatOverL X.L (g * f)) :
    RecordDatum.ocomp (RLaws) (realMat Y N R' X E hK hO g hg) (realMat Y N R' X E hK hO f hf) =
      realMat Y N R' X E hK hO (g * f) hgf :=
  RecordDatum.ocomp_recordWordRealizeAtL (RLaws) _ _ _ _ _ _ _ hfl hgl hf hg hgf

/-- **The realization preserves adjoints** of the maps commuting with the left multiplications of the reference. -/
theorem oadj_realMat {l l' : List Bool}
    {f : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l')) (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ}
    (hfl : LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) f) (hf : MatOverL X.L f) (hfa : MatOverL X.L fᴴ) :
    RecordDatum.oadj (RLaws) (realMat Y N R' X E hK hO f hf) = realMat Y N R' X E hK hO fᴴ hfa :=
  RecordDatum.oadj_recordWordRealizeAtL (RLaws) _ _ _ _ _ _ hfl hf hfa

/-- **The realization of the identity is the opened identity.** -/
theorem realMat_one (l : List Bool) :
    realMat Y N R' X E hK hO (1 : Matrix (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l))
      (Fin Y.O.k × Fine.wordTy (YB) (wireBase Y l)) ℂ) MatOverL.one = RecordDatum.oid (RLaws) (l.map (cw)) := by
  refine (RecordDatum.recordWordRealizeAtL_eq (RLaws) _ _ _ _ _ _ _ 1 ?_).trans
    (RecordDatum.oid_eq_leftExtend (RLaws) _).symm
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact (RecordDatum.recordWordRealizeMatAt_one _ _).symm

include hO in
/-- **The compression of a member of the bank of the cell to the old reference is over the field of the record**:
the members are over the field of the presentation, which the record field contains, and the coordinates of the old
reference are over the record field. -/
theorem cmp_overL {u v : Word (ShoreCharged ⊕ Bool)}
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) v) (S.outer.Tup Y.O.sort × Fine.wordTy (YB) u) ℂ}
    (hMb : Mb ∈ (BBY).mem u v) : MatOverL X.L (FrameBank.cmp (R := Y.O.res) Mb) :=
  (((hO.conjTranspose X.conj X.hconj).kron MatOverL.one).mul (bank_overL Y X.ι X.hι u v Mb hMb)).mul
    (hO.kron MatOverL.one)

/-- **The realization of a member of the bank of the cell over the whole old reference** (Lemma 15.17): its
compression to the old reference, realized at the record. -/
def realBank {l l' : List Bool}
    (Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l'))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) (wireBase Y l)) ℂ)
    (hMb : Mb ∈ (BBY).mem (wireBase Y l) (wireBase Y l')) : (Rn).OMap (l.map (cw)) (l'.map (cw)) :=
  realMat Y N R' X E hK hO (FrameBank.cmp (R := Y.O.res) Mb) (cmp_overL Y N R' X hO hMb)

/-- **An actual map over the alphabet of the cell transports to the compression of a member** of the bank opened by
the slots before the last two, at the whole old reference. -/
theorem exists_cellTransport_whole {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) :
    ∃ Mb, Mb ∈ (BBY).mem ((CBaseY) U) ((CBaseY) W) ∧ FrameBank.Regular (R := Y.O.res) Mb ∧
      Fine.PairOpened Y.O.sort Mb ((CRY) g) ∧
      LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) (FrameBank.cmp (R := Y.O.res) Mb) ∧
      (CTY) g = FrameBank.cmp (R := Y.O.res) Mb := by
  obtain ⟨Mb, hMb, rMb, hpo, hl, e⟩ := exists_cellTransport_eq Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw hg
  refine ⟨Mb, hMb, rMb, hpo, hl, ?_⟩
  rw [e, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

include hO in
/-- The transport of an actual map over the alphabet of the cell is over the field of the record. -/
theorem realNat_overL {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    MatOverL X.L ((CTY) g) := by
  obtain ⟨Mb, hMb, -, -, -, e⟩ := exists_cellTransport_whole Y hg
  rw [e]
  exact cmp_overL Y N R' X hO hMb

/-- The transport of an actual map over the alphabet of the cell commutes with the left multiplications of the
reference. -/
theorem realNat_leftLin {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    LeftLin (S.outer.compMulOf Y.O.sort Y.O.res.ι) ((CTY) g) := by
  obtain ⟨Mb, -, -, -, hl, e⟩ := exists_cellTransport_whole Y hg
  rw [e]
  exact hl

/-- **The realization at the record of an actual map over the alphabet of the cell** (the base change in the proof
of Lemma 15.17; Lemma 15.16): its transport to the openings of the base words, realized over the whole old reference,
between the record words of its words. -/
def realNat {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) (hg : g.hom ∈ (EActY).actual) :
    (Rn).OMap (cellWord Y N R' X E U) (cellWord Y N R' X E W) :=
  realMat Y N R' X E hK hO (l := (AlphY).rword U) (l' := (AlphY).rword W) ((CTY) g)
    (realNat_overL Y N R' X hO hg)

/-- **The realization of an actual map is the realization of every member it transports to.** -/
theorem realNat_eq_realBank {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {Mb : Matrix (S.outer.Tup Y.O.sort × Fine.wordTy (YB) ((CBaseY) W))
      (S.outer.Tup Y.O.sort × Fine.wordTy (YB) ((CBaseY) U)) ℂ}
    (hMb : Mb ∈ (BBY).mem ((CBaseY) U) ((CBaseY) W)) (h : (CTY) g = FrameBank.cmp (R := Y.O.res) Mb) :
    realNat Y N R' X E hK hO g hg = realBank Y N R' X E hK hO (l := (AlphY).rword U) (l' := (AlphY).rword W) Mb hMb :=
  realMat_congr Y N R' X E hK hO h _ _

/-- **The realization of actual maps over the alphabet of the cell is multiplicative.** -/
theorem ocomp_realNat {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U'} {h : U' ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (realNat Y N R' X E hK hO h hh) (realNat Y N R' X E hK hO g hg) =
      realNat Y N R' X E hK hO (g ≫ h) ((EActY).comp_mem hg hh) := by
  have e := cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw g h
  unfold realNat
  rw [ocomp_realMat Y N R' X E hK hO (realNat_leftLin Y hg) (realNat_leftLin Y hh) _ _
    (by rw [← e]; exact realNat_overL Y N R' X hO ((EActY).comp_mem hg hh))]
  exact realMat_congr Y N R' X E hK hO e.symm _ _

/-- **The realization of actual maps over the alphabet of the cell preserves adjoints.** -/
theorem oadj_realNat {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hga : ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint g).hom ∈ (EActY).actual) :
    RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO g hg) =
      realNat Y N R' X E hK hO ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint g) hga := by
  have e := cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw g
  have hfa : MatOverL X.L ((CTY) g)ᴴ := by
    rw [← e]
    exact realNat_overL Y N R' X hO hga
  exact (oadj_realMat Y N R' X E hK hO (l := (AlphY).rword U) (l' := (AlphY).rword W) (realNat_leftLin Y hg)
    (realNat_overL Y N R' X hO hg) hfa).trans (realMat_congr Y N R' X E hK hO e.symm _ _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
