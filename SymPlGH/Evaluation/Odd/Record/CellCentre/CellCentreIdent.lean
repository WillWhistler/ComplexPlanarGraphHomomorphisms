module

public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysRealize
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopy
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.R.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The opened word of the centre of the cell inside the old word and the record words of the host

Lemma 15.17 (one slot of each sort, `A := O_L ⊗ O_R`; the realisation of a lift `X`
at the first pair of slots of `K` is `X^1 := F_B(U X)`), Section 15 (a supported actual map is the
restriction of an actual map to the ranges of actual orthogonal projections), Section 13 (the old codes beside
the new ones; the units of the codes), Lemma 13.19 (the opening of a carrier on its pins), Lemma 17.24 (one physical
boundary at the palette).

The code of the centre of the cell lives on the range of its projection in the opened word `O_L ⊗ O_R ⊗ T` of the
letters of charge `±1` of its word (`openedKeptChart * embR`). This range is identified with the old word of the
outer codes beside the record word of the host, by a member of the palette:

* the last two slots of the old word carry the one-slot algebra: the units of the outer codes at the slots before
  the last two, beside the identity of the last two (`CopyFrame.lastTwoIns`, a diagram of the extended family), is a
  member between the old word of the last two slots and the old word (`CodeRanges.diagMem_lastTwoIns`); its matrix
  on tuples is the indicator of the labels at the last two slots (`CopyFrame.mat_lastTwoIns`);
* the word `O_L ⊗ O_R` of the one-slot algebra is the old word of the two sorts `false`, `true`, its chart that of
  the old word read on the pairs of outer points (`FrobNewCodes.Placement.oneSlotOld_mem`); so the one-slot algebra
  sits at the last two slots of the old word by a member (`RNatCell.oneSlotIns_mem`);
* the typed word of the letters of charge `±1` of a list of the letters `W`, `Wᵛ` of the cell is the word of the list
  at the member frame placement of the datum with the wire, its pin chart the chart of the record word read on the
  coordinates of the letters (`RNatCell.keptWire_mem`);
* so the coordinates of the range, read as the range vectors at the labels of the last two slots and the
  coordinates of the host word (`RNatCell.centreXfull`), are a member from the chart of the code of the centre at its
  opened word to the old word beside the record word of the host (`RNatCell.centreXfull_mem`), and from the range
  chart of the sort of the centre when that sort is placed at the opened word of the code (`RNatCell.centreRange_mem`),
  as it is at the placement of the cell when the code of the centre is the code given at the left letters
  (`RNatCell.cell_centre_amb`, `RNatCell.cell_centre_codeChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The units of the slots before the last two -/

namespace SymPlGH.Evaluation.Odd.Codes.CopyFrame

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames FrobCodeFamily

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- **The last two slots inside the old word** (Section 13): the units of the outer codes at the slots before the last
two, beside the identity of the old word of the last two slots. -/
def lastTwoIns : ∀ {n : ℕ} (sort : Fin (n + 2) → σ),
    (⟨oldWord τ (Fine.lastTwo sort)⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ sort⟩
  | 0, _ => 𝟙 _
  | n + 1, sort => (F.toFrob.sum G M).unitFront (Sum.inl (sort 0)) (lastTwoIns (n := n) fun i => sort i.succ)

/-- **The matrix of the last two slots inside the old word on tuples** is the indicator of the labels at the last two
slots. -/
theorem mat_lastTwoIns : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (x : F.Tup sort) (t : F.Tup (Fine.lastTwo sort)),
    mat (lastTwoIns F G M sort) ((tupWord F G M sort).symm x) ((tupWord F G M (Fine.lastTwo sort)).symm t) =
      if Fine.cellTup F sort x = t then 1 else 0
  | 0, sort, x, t => by
    show (F.toFrob.sum G M).wordProj (oldWord τ sort) ((tupWord F G M sort).symm x)
      ((tupWord F G M sort).symm t) = _
    rw [wordProj_oldWord, Matrix.one_apply]
    exact if_congr (Equiv.apply_eq_iff_eq _) rfl rfl
  | n + 1, sort, x, t => by
    show mat ((F.toFrob.sum G M).unitFront (Sum.inl (sort 0)) (lastTwoIns F G M (n := n) fun i => sort i.succ))
      (cpt F G M (sort 0) (oldWord τ fun i => sort i.succ) (x 0)
        ((tupWord F G M fun i => sort i.succ).symm (Fin.tail x)))
      ((tupWord F G M (Fine.lastTwo (n := n) fun i => sort i.succ)).symm t) = _
    rw [mat_unitFront]
    exact mat_lastTwoIns (n := n) (fun i => sort i.succ) (Fin.tail x) t

end SymPlGH.Evaluation.Odd.Codes.CopyFrame

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart frameCableWord frameCableChart)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)

/-- **The last two slots inside the old word are a member** (Section 13): units and identities of
the extended family. -/
theorem diagMem_lastTwoIns (ew : EmptyWire D period) :
    ∀ {n : ℕ} (sort : Fin (n + 2) → Bool), Cr.DiagMem (CopyFrame.lastTwoIns F G M sort)
  | 0, _ => Cr.diagMem_id ew _
  | n + 1, sort => (Cr.diagMem_unit _).tensor (diagMem_lastTwoIns ew (n := n) fun i => sort i.succ)

end CodeRanges

/-! ### The one-slot algebra as the old word of the sorts `false`, `true` -/

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lpal

namespace FrobNewCodes

namespace Placement

variable {N : FrobNewCodes S} (Np : N.Placement)
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

open scoped Notation.Cr

/-- **The pairs of outer points as the points of the old word of the sorts `false`, `true`.** -/
def oneSlotOldMat (t : Fin 2 → Bool) (ht : t = ![false, true]) :
    Matrix (N.family.word (CopyFrame.oldWord N.τ t)) (oneSlotPt S) ℂ :=
  Matrix.of fun y p => if CopyFrame.tupWord S.outer N.G N.mixed t y = pairTupEquivAt ht p then 1 else 0

/-- **The word of the one-slot algebra is the old word of the sorts `false`, `true`** (Lemma 15.17: `A = O_L ⊗ O_R` with
one slot of each sort): the pairs of outer points as the points of the old word are a member from the chart of the
one-slot algebra to the chart of the old word. -/
theorem oneSlotOld_mem (t : Fin 2 → Bool) (ht : t = ![false, true]) :
    oneSlotOldMat (N := N) t ht ∈ (Lpal).currentCodeMapBank (shores (oneSlotWord D period))
      (shores ((Cr).wordAmb (CopyFrame.oldWord N.τ t))) (currents (oneSlotWord D period))
      (currents ((Cr).wordAmb (CopyFrame.oldWord N.τ t))) (oneSlotChart S)
      ((Cr).wordChart (CopyFrame.oldWord N.τ t)) := by
  subst ht
  have h := (Lpal).currentCodeMapBank_recastCuts (u' := shores (oneSlotWord D period))
    (v' := shores ((Cr).wordAmb (CopyFrame.oldWord N.τ ![false, true]))) (p' := currents (oneSlotWord D period))
    (q' := currents ((Cr).wordAmb (CopyFrame.oldWord N.τ ![false, true]))) (A' := oneSlotChart S)
    (B' := (Cr).wordChart (CopyFrame.oldWord N.τ ![false, true])) (oneSlot_wire S xfer) rfl
    (Np.len_wordAmb_oldWord xfer roots C conj keep ![false, true]) rfl
    (Np.shores_wordAmb_oldWord xfer roots C conj keep ![false, true]) rfl
    (Np.currents_wordAmb_oldWord xfer roots C conj keep ![false, true]) (Equiv.refl _)
    ((CopyFrame.tupWord S.outer N.G N.mixed ![false, true]).trans (pairTupEquiv S)) rfl
    (by
      rw [← Np.wordChart_oldWord xfer roots C conj keep ![false, true]]
      ext pins y
      rfl)
  convert h using 1
  ext y p
  simp only [oneSlotOldMat, pairTupEquivAt, Matrix.of_apply, Matrix.submatrix_apply, Equiv.trans_apply,
    Equiv.refl_apply, Matrix.one_apply, Equiv.cast_refl]
  exact if_congr (Equiv.eq_symm_apply _) rfl rfl

end Placement

end FrobNewCodes

/-! ### The code of the centre at the old word and the record words of the host -/

namespace RNatCell

open CategoryTheory MonoidalCategory
open SymPlGH.Even.Record CopyFrame FrameChain FrobCodeFamily
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open PlanarCounting.Statement (ExactFieldPresentation)

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Np : N.Placement)
  {Xp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xp.palette.rightOrder}
  (xfer : FineToLocal D period Xp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

open scoped Notation.Cr Notation.fullC_ewC SymPlGH.Evaluation.Odd.Record.Notation.WFP_r Notation.YB Notation.cl
  Notation.oldW_tupO Notation.WI_cellCentre Notation.LObjY Notation.AlphY Notation.BFD

/-- **The typed word of the letters of charge `±1` of a list of the letters of the cell is its word at the member
frame placement of the datum with the wire** (Section 15): the coordinates of the letters as those of the
record word are a member from the pin chart of the typed word to the chart of the record word. -/
theorem keptWire_mem (l : List Bool) :
    ofEquiv ((wireCoordEquiv Y l).trans (wireEquiv Y N R' X E l).symm) ∈ (Lpal).currentCodeMapBank
      (shores (keptPalWord D period (wireKept period l))) (shores ((WFP).wordW (l.map (cl))))
      (currents (keptPalWord D period (wireKept period l))) (currents ((WFP).wordW (l.map (cl))))
      (chargedWordChart D period (wireKept period l)) ((WFP).wordCh (l.map (cl))) := by
  have hlw := len_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l
  have input : len ((BFD).palWord (wireBase Y l)) = len ((WFP).wordW (l.map (cl))) :=
    ((BFD).len_palWord (wireBase Y l)).trans hlw.symm
  have h1 := (Lpal).currentCodeMapBank_recastCuts (u' := shores ((BFD).palWord (wireBase Y l)))
    (v' := shores ((WFP).wordW (l.map (cl)))) (p' := currents ((BFD).palWord (wireBase Y l)))
    (q' := currents ((WFP).wordW (l.map (cl)))) (A' := (BFD).palWordChart (wireBase Y l))
    (B' := (WFP).wordCh (l.map (cl))) ((WFP).wordCh_wire (l.map (cl))) input rfl
    (by
      rw [← palShores_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l, ← (BFD).shores_palWord]
      rfl) rfl
    (by
      rw [← palCurrents_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l, ← (BFD).currents_palWord]
      rfl) rfl
    (wireEquiv Y N R' X E l).symm (Equiv.refl _)
    (by
      rw [← palChart_wireLetters Y N R' X E (Cr) (fullC) (ewC) positive l]
      ext pins x
      simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
      rfl)
    (by ext pins x; rfl)
  have hw := shoreCharged_wire_words Y.M (mirrorR1 Y.M) (mirrorRv Y.M) l
  have hpal : (BFD).palWord (wireBase Y l) = keptPalWord D period (wireKept period l) :=
    (congrArg (BFD).palWord (wireBase_eq_chargedList Y l)).trans
      (palWord_chargedListWord _ _ (shoreDLetter period) Y.xfer C Y.positive Y.conj Y.keep Y.roots _ hw)
  have key : ∀ (w : Word (ShoreCharged ⊕ Bool)) (hw' : w = chargedListWord Bool (l.map Record.wireLetter))
      (hh : len ((BFD).palWord w) = len (keptPalWord D period (wireKept period l))),
      ((BFD).palWordChart w).submatrix (fun pins => pins ∘ Fin.cast hh)
          ((chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period)
            (l.map Record.wireLetter)).trans (Equiv.cast (congrArg (Fine.wordTy (YB)) hw'.symm))) =
        chargedWordChart D period (wireKept period l) := by
    intro w hw' hh
    subst hw'
    rw [← palWordChart_chargedList _ _ (shoreDLetter period) Y.xfer C Y.positive Y.conj Y.keep Y.roots _ hw]
    ext pins x
    rfl
  have h2 := bank_recastWords (χ₁' := chargedWordChart D period (wireKept period l))
    (χ₂' := (WFP).wordCh (l.map (cl))) hpal rfl (wireCoordEquiv Y l) (Equiv.refl _)
    (key _ (wireBase_eq_chargedList Y l) _) (by ext pins x; rfl) h1
  convert h2 using 1
  funext w v
  simp only [ofEquiv, Matrix.of_apply, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.refl_apply,
    Matrix.one_apply]
  exact if_congr Iff.rfl rfl rfl

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The coordinates of the range of the code of the centre in the old word and the record word of the host**
(Lemma 15.17): at a point of the old word and a coordinate of the record word of the host, the range vector at the
labels of the last two slots and the coordinate of the host word. -/
def centreXfull : Matrix (N.family.word (oldW) × (WI) (((AlphY).rword U).map (cl))) K.codeR.H ℂ :=
  Matrix.of fun yw a =>
    K.rangeIso (Fine.cellTup S.outer Y.O.sort (tupO yw.1), wireEquiv Y N R' X E ((AlphY).rword U) yw.2) a

/-- **The one-slot algebra at the last two slots of the old word**: the units of the outer codes at the slots before,
the pairs of outer points at the last two. -/
def oneSlotIns : Matrix (N.family.word (oldW)) (oneSlotPt S) ℂ :=
  mat (lastTwoIns S.outer N.G N.mixed Y.O.sort) *
    FrobNewCodes.Placement.oneSlotOldMat (N := N) (Fine.lastTwo Y.O.sort)
      (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)

/-- The insertion of one slot at `y` is `1` at the point of the cell tuple of `y` and `0`
    elsewhere. -/
theorem oneSlotIns_apply (y : N.family.word (oldW)) (p : oneSlotPt S) :
    oneSlotIns Y N y p = if p = (pairTupEquivAt
      (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).symm
        (Fine.cellTup S.outer Y.O.sort (tupO y)) then 1 else 0 := by
  rw [oneSlotIns, Matrix.mul_apply, CopyFrame.sum_tup S.outer N.G N.mixed (Fine.lastTwo Y.O.sort)]
  obtain ⟨x, rfl⟩ := (tupO).symm.surjective y
  simp only [mat_lastTwoIns, Equiv.apply_symm_apply, FrobNewCodes.Placement.oneSlotOldMat, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact if_congr (by rw [Equiv.eq_symm_apply, eq_comm]) rfl rfl

/-- **The one-slot algebra at the last two slots of the old word is a member** from the chart of the one-slot algebra
to the chart of the old word. -/
theorem oneSlotIns_mem : oneSlotIns Y N ∈ (Lpal).currentCodeMapBank (shores (oneSlotWord D period))
    (shores ((Cr).wordAmb (oldW))) (currents (oneSlotWord D period)) (currents ((Cr).wordAmb (oldW)))
    (oneSlotChart S) ((Cr).wordChart (oldW)) :=
  (Lpal).currentCodeMapBank_series (by convert (Cr).wordChart_iso (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
    (Np.oneSlotOld_mem xfer roots C conj keep _ _)
    (CodeRanges.WordMem.mem_wordChart (Cr) ((Cr).diagMem_lastTwoIns (ewC) Y.O.sort))

/-- The opened coordinates of a word of the letters of the cell after the one-slot algebra at the last two slots and
the coordinates of the record word, on a matrix of the tuples of the last two slots and the base word. -/
theorem oneSlotIns_kron_apply (l : List Bool) {H : Type} [Fintype H]
    (ρ : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y l)) H ℂ)
    (y : N.family.word (oldW)) (w : (WI) (l.map (cl))) (a : H) :
    ((oneSlotIns Y N ⊗ₖ ofEquiv ((wireCoordEquiv Y l).trans (wireEquiv Y N R' X E l).symm)) *
        ((ofEquiv ((pairTupEquivAt
          (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).prodCongr
          (wireCoordEquiv Y l)).symm : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            (wireKept period l)) (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) (wireBase Y l)) ℂ) *
          ρ)) (y, w) a =
      ρ (Fine.cellTup S.outer Y.O.sort (tupO y), wireEquiv Y N R' X E l w) a := by
  rw [← Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_eq_single
    (Fine.cellTup S.outer Y.O.sort (tupO y), wireEquiv Y N R' X E l w)]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single ((pairTupEquivAt
      (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).symm
        (Fine.cellTup S.outer Y.O.sort (tupO y)), (wireCoordEquiv Y l).symm (wireEquiv Y N R' X E l w))]
    · simp [Matrix.kroneckerMap_apply, oneSlotIns_apply]
    · rintro ⟨p, v⟩ hpv
      rw [Matrix.kroneckerMap_apply, oneSlotIns_apply, ofEquiv_apply]
      by_cases hp : p = (pairTupEquivAt
          (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).symm
            (Fine.cellTup S.outer Y.O.sort (tupO y))
      · have hv : ¬ w = ((wireCoordEquiv Y l).trans (wireEquiv Y N R' X E l).symm) v := fun h =>
          hpv (Prod.ext hp (by simp [h]))
        rw [ite_eq_right hv, mul_zero, zero_mul]
      · rw [ite_eq_right hp, zero_mul, zero_mul]
  · intro c hc
    rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
    rintro ⟨p, v⟩ -
    rw [Matrix.kroneckerMap_apply, oneSlotIns_apply, ofEquiv_apply, ofEquiv_apply]
    by_cases hp : p = (pairTupEquivAt
        (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).symm
          (Fine.cellTup S.outer Y.O.sort (tupO y))
    · by_cases hv : w = ((wireCoordEquiv Y l).trans (wireEquiv Y N R' X E l).symm) v
      · have hc' : ¬ (p, v) = (((pairTupEquivAt
            (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)).prodCongr
            (wireCoordEquiv Y l)).symm c) := fun h => hc (by
          rw [Equiv.eq_symm_apply] at h
          rw [← h, hp, hv]
          simp)
        rw [ite_eq_right hc', mul_zero]
      · rw [ite_eq_right hv, mul_zero, zero_mul]
    · rw [ite_eq_right hp, zero_mul, zero_mul]

/-- The full matrix of the centre is the slot insertion tensored with the wire identification,
    followed by the embedding `K.embR`. -/
theorem centreXfull_eq : centreXfull Y N R' X E K =
    (oneSlotIns Y N ⊗ₖ ofEquiv ((wireCoordEquiv Y ((AlphY).rword U)).trans
      (wireEquiv Y N R' X E ((AlphY).rword U)).symm)) * K.embR := by
  refine Matrix.ext fun yw a => ?_
  exact (oneSlotIns_kron_apply Y N R' X E ((AlphY).rword U) K.rangeIso yw.1 yw.2 a).symm

/-- **The coordinates of the range of the code of the centre are a member from its chart at its opened word to the
old word beside the record word of the host** (Lemmas 13.19, 15.17 and 17.24). -/
theorem centreXfull_mem : centreXfull Y N R' X E K ∈ (Lpal).currentCodeMapBank
    (shores (openedKeptWord D period (keptWord Y U)))
    (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (((AlphY).rword U).map (cl)))))
    (currents (openedKeptWord D period (keptWord Y U)))
    (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (((AlphY).rword U).map (cl)))))
    (openedKeptChart S (keptWord Y U) * K.embR)
    (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (((AlphY).rword U).map (cl)))) := by
  have hAB : (oneSlotIns Y N ⊗ₖ ofEquiv ((wireCoordEquiv Y ((AlphY).rword U)).trans
      (wireEquiv Y N R' X E ((AlphY).rword U)).symm)) ∈ (Lpal).currentCodeMapBank
      (shores (openedKeptWord D period (keptWord Y U)))
      (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (((AlphY).rword U).map (cl)))))
      (currents (openedKeptWord D period (keptWord Y U)))
      (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (((AlphY).rword U).map (cl)))))
      (openedKeptChart S (keptWord Y U))
      (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (((AlphY).rword U).map (cl)))) := by
    have h := (Lpal).currentCodeMapBank_parallel (oneSlotIns_mem Y N Np xfer roots conj keep)
      (keptWire_mem Y N R' X E Np xfer roots conj keep positive ((AlphY).rword U))
    exact (Lpal).currentCodeMapBank_recastCuts h rfl rfl (shores_tensor _ _).symm rfl (currents_tensor _ _).symm rfl
      (Equiv.refl _) (Equiv.refl _) rfl rfl
  rw [centreXfull_eq]
  exact (Lpal).currentCodeMapBank_rangeIn (by convert openedKeptChart_iso S (keptWord Y U)) K.full_r hAB

/-- **A member at a source word and chart equal to others is a member there**, the coordinates of the source cast
along the equality of their types. -/
theorem bank_sourceCast {w w₀ : Word (Letter (Lpal))} {H H₀ J : Type} [iH : Fintype H] [iH₀ : Fintype H₀]
    [Fintype J] {b : ℕ}
    {v : Fin b → Bool} {qv : Fin b → (Lpal).PortCurrent} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
    {χ : Matrix (Fin (len w) → Fin q ⊕ Fin q) H ℂ} {χ₀ : Matrix (Fin (len w₀) → Fin q ⊕ Fin q) H₀ ℂ}
    (hw : w = w₀) (hH : H = H₀) (hχ : HEq χ χ₀) {M₀ : Matrix J H₀ ℂ}
    (h : M₀ ∈ (Lpal).currentCodeMapBank (shores w₀) v (currents w₀) qv χ₀ B) :
    (Matrix.of fun j a => M₀ j (cast hH a)) ∈ (Lpal).currentCodeMapBank (shores w) v (currents w) qv χ B := by
  subst hw hH
  obtain rfl := eq_of_heq hχ
  obtain rfl : iH = iH₀ := Subsingleton.elim _ _
  exact h

/-- **The range vectors of the code of the centre are a member at the range chart of the sort of the centre** and the
old word beside the record word of the host, when the sort of the centre is placed at the opened word of the code by
the coordinates of its range (Lemma 15.17). -/
theorem centreRange_mem (zs : N.τ) (hZ : N.G.code zs = K.codeR)
    (hw : (Cr).amb (Sum.inr zs) = openedKeptWord D period (keptWord Y U))
    (hχ : HEq ((Cr).codeChart (Sum.inr zs)) (openedKeptChart S (keptWord Y U) * K.embR)) :
    (Matrix.of fun (p : N.family.word (oldW) × (WI) (((AlphY).rword U).map (cl))) a =>
        K.rangeIso (Fine.cellTup S.outer Y.O.sort (tupO p.1), wireEquiv Y N R' X E ((AlphY).rword U) p.2)
          (cast (centreH_eq Y N K zs hZ) a)) ∈ (Lpal).currentCodeMapBank (shores ((Cr).amb (Sum.inr zs)))
      (Fin.append (shores ((Cr).wordAmb (oldW))) (shores ((WFP).wordW (((AlphY).rword U).map (cl)))))
      (currents ((Cr).amb (Sum.inr zs)))
      (Fin.append (currents ((Cr).wordAmb (oldW))) (currents ((WFP).wordW (((AlphY).rword U).map (cl)))))
      ((Cr).codeChart (Sum.inr zs))
      (orderedProductChart ((Cr).wordChart (oldW)) ((WFP).wordCh (((AlphY).rword U).map (cl)))) :=
  bank_sourceCast hw (centreH_eq Y N K zs hZ) hχ (centreXfull_mem Y N R' X E Np xfer roots conj keep positive K)

end RNatCell

/-! ### The sort of the centre at the placement of the cell -/

namespace RNatCell

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))
  {Xp : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xp.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xp.palette.rightOrder}
  (xfer : FineToLocal D period Xp hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

set_option hygiene false in
local notation "Crc" => (cellPlacement Y (cellCodes Y Lc) L).familyRanges xfer roots C conj keep

/-- **The word of a sort at the placement of the cell is the opened word of its code.** -/
theorem cell_amb (t : RNatSort) : (Crc).amb (Sum.inr t) = openedKeptWord D period (Lc t).word := rfl

open scoped Notation.LObjY Notation.AlphY

open CategoryTheory MonoidalCategory

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The sort of the centre at the placement of the cell sits at the opened word of the code of the centre**, when its
code is the code of the cell given at the left letters. -/
theorem cell_centre_amb {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
    {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {hper : 2 < period} {Hd : CellLetterData Y K Pw}
    (hLc : Lc RNatSort.centre = cellLeftOpenedCode Y K Pw hper Hd) :
    (Crc).amb (Sum.inr RNatSort.centre) = openedKeptWord D period (keptWord Y U) := by
  rw [cell_amb, hLc]
  rfl

/-- **The chart of the sort of the centre at the placement of the cell is the opened chart of the code of the centre
on its range**, when its code is the code of the cell given at the left letters. -/
theorem cell_centre_codeChart {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
    {Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom} {hper : 2 < period} {Hd : CellLetterData Y K Pw}
    (hLc : Lc RNatSort.centre = cellLeftOpenedCode Y K Pw hper Hd) :
    HEq ((Crc).codeChart (Sum.inr RNatSort.centre)) (openedKeptChart S (keptWord Y U) * K.embR) := by
  show HEq (openedKeptChart S (Lc RNatSort.centre).word * (Lc RNatSort.centre).emb) _
  rw [hLc]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
