module

public import SymPlGH.Paper.Section15CutsGeneratorsPlaces
public import SymPlGH.Paper.Section15CutsNumberingAlgebra
public import SymPlGH.Paper.Section15PairsOfLoopsSideTwo
public import SymPlGH.Paper.Section15GradeZeroEmbedding
public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Record.Support.SupportProjections
public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot
public import SymPlGH.Evaluation.Odd.Record.LegsX.LegReaderAction
public import SymPlGH.Evaluation.Odd.Record.PinPositionSelect

/-!
# Lemma 15.72(iii): the lift at a place, its own-place part, and the part of grade zero of two letters

At a place `c = (𝔩, 𝔯)` the twist to `c` of the realization of an actual map `g`, read at the unit, is
`X^♮_c = Σ_t F_c(t) ⊗ P_t(g)`, with `F_c(t) = R(γ_𝔩(e_{t_L})) R(γ_𝔯(e_{t_R}))` over the pairs `t` of classes
(`unitValC_mapAt_realNat_pinned`). The place projection of the print is `p_c = γ_𝔩(e_{r_sup}) γ_𝔯(e_{c_sup})`
(Theorem 15.11, *Places*), the element "the distinguished classes have the numbers of `c`"
(`FrobNewCodes.copiedPointPattern`), and the distinguished pair of classes is `o = (r_sup, c_sup)` (`cellPairPt`).

* `ocut_eq_rcut_ocut`: **the agreement of the two actions passes to the part cut by a central element**: if the two
  cuts of `z` agree on a bimodule map `T`, they agree on `p T` for every central `p`.
* `leftMulC_place`: for a central element `p` of the bend datum read as `p_c`, its left multiplication is
  `F_c(o) = R(γ_𝔩(e_{r_sup})) R(γ_𝔯(e_{c_sup}))`.
* `unitValC_ocut_mapAt_realNat_place`: **the part at its own place of the lift at a place**: `p_c X^♮_c`, read at the
  unit, is `F_c(o) ⊗ P_o(g)`; `unitValC_ocut_twoLetterTests_place`, the same for the tests of the two-letter parts;
  `ocut_eq_rcut_twoLetterTests_place`: **the agreement on the test at `c` gives the agreement on `p_c X^♮_c`**.
* `sum_place_kron`: over the places, the parts `F_c(o) ⊗ P_o(g)` sum to `1 ⊗ P_o(g)` (`𝒩 ⊗ X` is the sum of the
  `p_c X^♮_c`, (L3)).
* `cellFrameSlotEquiv`, `cellFramePlaceEquiv`: **the slots of the opening of one side are the numbers of that side**,
  and the pairs of slots are the places.
* `gradeZeroProj_twoLetter_eq_totalZeroPair`: **the part of grade zero of the two-letter string `F_b F_b`**
  (Lemma 15.29) on pairs is the total-zero pair `P_DD = Σ_y P_yᵀ ⊗ P_y` of the side.

Paper: Theorem 15.11 (places); paragraph after Lemma 15.67 (the lift at a place); Lemma 15.72(iii);
step 15.p.9.cuts; Lemmas 15.16, 15.17, 15.29, 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The agreement passes to the part cut by a central element -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The agreement of the two actions passes to the part cut by a central element** (Lemma 15.72(iii)): if the two
cuts of `z` agree on `T`, they agree on `p T` for every central `p`. -/
theorem ocut_eq_rcut_ocut {u v : List (Fin R.letters)} {z p : R.Reg → L.K} (hp : R.IsCentral p) {T : R.OMap u v}
    (hT : ocut R z T = rcut laws z T) : ocut R z (ocut R p T) = rcut laws z (ocut R p T) := by
  rw [rcut_ocut laws hp, ← hT]
  exact (ocut_ocut_comm laws hp T).symm

end RecordDatum

/-! ### The part of grade zero of the two-letter string of a side -/

section TwoLetter

open SymPlGH.Paper.Section15Steps

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The part of grade zero of the two-letter string `F_b F_b` is the total-zero pair** (Lemmas 15.29, 15.66 and
15.16): on pairs of labels, `P_{F_b F_b} = Σ_y P_yᵀ ⊗ P_y = P_DD`. -/
theorem gradeZeroProj_twoLetter_eq_totalZeroPair (b : Bool) :
    (gradeZeroProj d [(b, false), (b, false)]).submatrix (labelPairEquiv d b).symm (labelPairEquiv d b).symm =
      d.totalZeroPair b := by
  rw [gradeZeroProj_eq_side d b _ (by simp)]
  exact sideTwoProj_eq_atoms b

/-- The same, with the pairs of labels as the coordinates of the string. -/
theorem totalZeroPair_eq_gradeZeroProj_twoLetter (b : Bool) :
    (d.totalZeroPair b).submatrix (labelPairEquiv d b) (labelPairEquiv d b) = gradeZeroProj d [(b, false), (b, false)] := by
  rw [← gradeZeroProj_twoLetter_eq_totalZeroPair d b, Matrix.submatrix_submatrix]
  simp

end TwoLetter

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### The places are the pairs of slots -/

section Slots

variable (N : FrobNewCodes S) (Cd : N.family.Coords)

/-- The frame slot of a slot of the opening is injective. -/
theorem cellFrameSlot_injective (b : Bool) : Function.Injective (cellFrameSlot Y N Cd b) := by
  intro j j' h
  unfold cellFrameSlot at h
  have h1 := (Fintype.equivOfCardEq (FrameChain.card_old S.outer N.G N.mixed Cd Y.O b)).symm.injective
    ((Fintype.equivFin (Cd.X (Sum.inl b))).injective h)
  exact Y.M.outerFamily.slotAt_injective b (congrArg Subtype.val h1)

/-- **The slots of the opening of one side are the numbers of that side** (Theorem 15.11, *Places*). -/
def cellFrameSlotEquiv (b : Bool) :
    Fin (Y.M.outerFamily.slotCount Y.O.sort b) ≃ Fin (Fintype.card (Cd.X (Sum.inl b))) :=
  Equiv.ofBijective (cellFrameSlot Y N Cd b) ⟨cellFrameSlot_injective Y N Cd b, cellFrameSlot_surjective Y N Cd b⟩

theorem cellFrameSlotEquiv_apply (b : Bool) (j : Fin (Y.M.outerFamily.slotCount Y.O.sort b)) :
    cellFrameSlotEquiv Y N Cd b j = cellFrameSlot Y N Cd b j := rfl

/-- **The pairs of slots of the opening are the places** (Theorem 15.11, *Places*). -/
def cellFramePlaceEquiv :
    Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true) ≃
      Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))) :=
  (cellFrameSlotEquiv Y N Cd false).prodCongr (cellFrameSlotEquiv Y N Cd true)

end Slots

/-! ### The part at its own place of the lift at a place -/

section Lift

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY

/-- **The projection `F_c(t)`** at the place `c` and the pair of classes `t`: the right multiplication by the element
"the two classes of `t` have the numbers of `c`". -/
abbrev placeFactor (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
    (t : oneSlotPt S) : Matrix (Fin k') (Fin k') ℂ :=
  rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) c.1 t.1) *
    rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) c.2 t.2)

/-- The right multiplications by the images of the points of the two old sorts commute. -/
theorem rightMulM_copyImage_comm_outer (i : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (j : Fin (Fintype.card (Cd.X (Sum.inl true)))) (h : (N.family.code (Sum.inl false)).H)
    (h' : (N.family.code (Sum.inl true)).H) :
    rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) i h) *
        rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) j h') =
      rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) j h') *
        rightMulM R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) i h) :=
  R'.rightMulM_copyImage_comm_of_literal (fun g x x' => N.family_T_outer x x' g) i j h h'

/-- **The projections `F_c(t)` at one place are orthogonal idempotents summing to `1`.** -/
theorem placeFactor_mul (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))))
    (t u : oneSlotPt S) :
    placeFactor N R' c t * placeFactor N R' c u = if t = u then placeFactor N R' c t else 0 :=
  headProjR_orth R' (FrobCodeFamily.sum_code_inl_isCopy _ _ _ false)
    (FrobCodeFamily.sum_code_inl_isCopy _ _ _ true) c.1 c.2
    (fun p q => (rightMulM_copyImage_comm_outer N R' c.1 c.2 p q).symm) t u

theorem sum_placeFactor (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    ∑ t : oneSlotPt S, placeFactor N R' c t = 1 :=
  headProjR_sum R' (FrobCodeFamily.sum_code_inl_isCopy _ _ _ false)
    (FrobCodeFamily.sum_code_inl_isCopy _ _ _ true) c.1 c.2

/-- **The right multiplication by `p_c` is `F_c(o)`**: `R(γ_𝔩(e_{r_sup}) γ_𝔯(e_{c_sup})) = R(γ_𝔩(e_{r_sup}))
R(γ_𝔯(e_{c_sup}))`, the right multiplications by the images of the two old sorts commuting. -/
theorem rightMulM_place (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    rightMulM R'.toSlotFrame.mul (N.copiedPointPattern R' c.1 c.2) = placeFactor N R' c (cellPairPt S) := by
  rw [placeFactor, rightMulM_copyImage_comm_outer N R' c.1 c.2,
    rightMulM_mul_rightMulM _ R'.toSlotFrame.mul_assoc]
  rfl

variable {N R' X E} in
/-- **The left multiplication by a central element read as `p_c` is `F_c(o)`** (Theorem 15.11, *Places*):
`p_c` is central, so its left multiplication is its right multiplication. -/
theorem leftMulC_place
    {c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))}
    {p : (X.bendWireDatum E false).Reg → X.L.K} (hp : (X.bendWireDatum E false).IsCentral p)
    (hv : ∀ i, X.L.complexEmbedding (p i) = N.copiedPointPattern R' c.1 c.2 i) :
    ((X.bendWireDatum E false).leftMulC p : Matrix (Fin k') (Fin k') ℂ) = placeFactor N R' c (cellPairPt S) := by
  have h1 : (X.bendWireDatum E false).leftMulC p =
      rightMulR ((X.bendWireDatum E false).regC (X.bendWireDatum_laws E false)) ((X.bendWireDatum E false).vecC p) := by
    rw [SymPlGH.Paper.Section15Steps.rightMulR_regC_vecC, RecordDatum.leftMulC, hp]
  have h2 : (X.bendWireDatum E false).vecC p = N.copiedPointPattern R' c.1 c.2 := funext hv
  rw [h1, h2, SymPlGH.Paper.Section15Steps.bendWire_regC, ← rightMulM_place N R' c]
  rfl

variable {N R' X E} in
/-- **The part at its own place of the lift at a place** (Theorem 15.11, *Places*; paragraph after
Lemma 15.67; Lemma 15.72(iii)): for an actual map `g`, a place `c` and a central element `p` read as `p_c`, the part
`p_c X^♮_c` of the twist to `c` of the realization of `g`, read at the unit, is `F_c(o) ⊗ P_o(g)`, the summand of the
distinguished pair of classes `o = (r_sup, c_sup)`. -/
theorem unitValC_ocut_mapAt_realNat_place {U : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U}
    (hg : g.hom ∈ (EActY).actual)
    {c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))}
    {p : (X.bendWireDatum E false).Reg → X.L.K} (hp : (X.bendWireDatum E false).IsCentral p)
    (hv : ∀ i, X.L.complexEmbedding (p i) = N.copiedPointPattern R' c.1 c.2 i) :
    (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
        (RecordDatum.ocut (X.bendWireDatum E false) p
          (RecordDatum.SlotOrbit.mapAt (X.bendWireDatum_laws E false) (bentCellOrbit Y N R' X E)
            (realNat Y N R' X E hK hO g hg) c)) =
      (placeFactor N R' c (cellPairPt S) : Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y g (cellPairPt S, z) (cellPairPt S, y)).submatrix
          (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E U) := by
  rw [RecordDatum.unitValC_ocut, unitValC_mapAt_realNat_pinned Y N R' X E hK hO hg c, leftMulC_place hp hv,
    Matrix.mul_sum]
  have e : ∀ t : oneSlotPt S,
      ((placeFactor N R' c (cellPairPt S) : Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) ⊗ₖ
          (1 : Matrix _ _ ℂ)) *
        ((placeFactor N R' c t : Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) ⊗ₖ
          (Matrix.of fun z y => pairReadAll Y g (t, z) (t, y)).submatrix (cellWordEquiv Y N R' X E U)
            (cellWordEquiv Y N R' X E U)) =
        if cellPairPt S = t then
          (placeFactor N R' c (cellPairPt S) : Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) ⊗ₖ
            (Matrix.of fun z y => pairReadAll Y g (t, z) (t, y)).submatrix (cellWordEquiv Y N R' X E U)
              (cellWordEquiv Y N R' X E U)
        else 0 := by
    intro t
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    erw [placeFactor_mul N R' c (cellPairPt S) t]
    split_ifs with h
    · rfl
    · exact Matrix.zero_kronecker _
  simp only [placeFactor] at e ⊢
  rw [Finset.sum_congr rfl fun t _ => e t, Finset.sum_ite_eq]
  simp

variable {N R' X E} in
/-- **Over the places, the parts at their own places sum to `1 ⊗ P_o(g)`** ((L3): `𝒩 ⊗ X` is the sum over the
places of the parts `p_c X^♮_c`). -/
theorem sum_place_kron {W : Type} [Fintype W] [DecidableEq W] (Pg : Matrix W W ℂ) :
    ∑ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
      (placeFactor N R' c (cellPairPt S) : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ Pg =
        (1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ Pg := by
  have hs : ∀ (A : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))) →
      Matrix (Fin k') (Fin k') ℂ), ∑ c, A c ⊗ₖ Pg = (∑ c, A c) ⊗ₖ Pg := fun A => by
    ext ⟨a, w⟩ ⟨a', w'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hs]
  congr 1
  simp only [← rightMulM_place N R']
  rw [← rightMulM_sum, N.sum_copiedPointPattern R']
  exact rightMulM_unit _ _ fun i a => by
    rw [← R'.toSlotFrame.mul_unit i a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {N R' X E} in
/-- **Every place has a central element read as `p_c`** (Theorem 15.11, *Places*; Lemma 15.17): when the field
holds the coordinates of the resolution and the entries of the slot embeddings, and the copied points cross the new
codes literally, `p_c = γ_𝔩(e_{r_sup}) γ_𝔯(e_{c_sup})` is the complex reading of a central element of the bend datum. -/
theorem exists_place_central (hR : MatOverL X.L R'.ι)
    (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (hmixL : ∀ t, N.mixed.mix false t * (Matrix.single (id (oneSlotRefPt S).1 : (S.outer.toFrob.code false).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).1 :
        (S.outer.toFrob.code false).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _))
    (hmixR : ∀ t, N.mixed.mix true t * (Matrix.single (id (oneSlotRefPt S).2 : (S.outer.toFrob.code true).H) ()
        (1 : ℂ) ⊗ₖ (N.G.code t).P) = ((N.G.code t).P ⊗ₖ Matrix.single (id (oneSlotRefPt S).2 :
        (S.outer.toFrob.code true).H) () (1 : ℂ)).submatrix id (Equiv.prodComm _ _))
    (c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    ∃ p : (X.bendWireDatum E false).Reg → X.L.K, (X.bendWireDatum E false).IsCentral p ∧
      ∀ i, X.L.complexEmbedding (p i) = N.copiedPointPattern R' c.1 c.2 i := by
  obtain ⟨p, hv⟩ := cellBent_twistedCopiedPin_overL Y N R' X E hR hE c
  refine ⟨p, ?_, hv⟩
  rw [SymPlGH.Paper.Section15Steps.isCentral_iff_regAlgCentral (X.bendWireDatum_laws E false),
    SymPlGH.Paper.Section15Steps.RegAlgCentral, SymPlGH.Paper.Section15Steps.bendWire_regC]
  have h2 : (X.bendWireDatum E false).vecC p = N.copiedPointPattern R' c.1 c.2 := funext hv
  rw [h2]
  exact FrobNewCodes.Placement.copiedPointPattern_central_of_mix (N := N) C finite Y.conj Y.keep Y.roots R' c.1 c.2
    hmixL hmixR

end Lift

/-! ### The tests of the two-letter parts at their own places -/

section Tests

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι) (hbr : ∀ t, RealizedBridge Y (Xr t))

/-- **The test of the two-letter part at its own place** (step 15.p.9.cuts; Theorem 15.11, *Places*;
Lemma 15.72(iii)): the part `p_c X^♮_c` of the test of the side `b` at the place `c`, read at the unit, is
`F_c(o) ⊗ P_o`, with `P_o` the reading at the distinguished pair of classes of the projection of `(F_b F_b)₀`. -/
theorem unitValC_ocut_twoLetterTests_place
    {c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))} (b : Bool)
    {p : (X.bendWireDatum E false).Reg → X.L.K} (hp : (X.bendWireDatum E false).IsCentral p)
    (hv : ∀ i, X.L.complexEmbedding (p i) = (openedNewCodes Dt L).copiedPointPattern R' c.1 c.2 i) :
    (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
        (RecordDatum.ocut (X.bendWireDatum E false) p
          ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b))) =
      (placeFactor (openedNewCodes Dt L) R' c (cellPairPt S) :
          Matrix (X.bendWireDatum E false).Reg (X.bendWireDatum E false).Reg ℂ) ⊗ₖ
        (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)).submatrix
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b))
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b)) :=
  unitValC_ocut_mapAt_realNat_place Y hK hO (Y.twoLetterPartHom_actual b) hp hv

/-- **The agreement on the test at a place gives the agreement on its part at its own place** (step 15.p.9.cuts;
Lemma 15.72(iii)): if the two cuts of `z` agree on the test of the side `b` at the place `c`, then for a central
element `p` read as `p_c`, `l(z)` and `r(z)` agree on `p_c X^♮_c`, whose value at the unit is `F_c(o) ⊗ P_o`
(`unitValC_ocut_twoLetterTests_place`). -/
theorem actsAlike_twoLetterTests_place
    {c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true)))} (b : Bool)
    {p : (X.bendWireDatum E false).Reg → X.L.K} (hp : (X.bendWireDatum E false).IsCentral p)
    {z : (X.bendWireDatum E false).Reg → X.L.K} (hz : (X.bendWireDatum E false).IsCentral z)
    (hT : RecordDatum.ocut (X.bendWireDatum E false) z
        ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b)) =
      RecordDatum.rcut (X.bendWireDatum_laws E false) z
        ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b))) :
    ((X.bendWireDatum E false).leftMulC z ⊗ₖ (1 : Matrix _ _ ℂ)) *
        (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
          (RecordDatum.ocut (X.bendWireDatum E false) p
            ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b))) =
      (X.bendWireDatum E false).openedRight (X.bendWireDatum_laws E false)
          ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).word (c, b))
          ((X.bendWireDatum E false).leftMulC z) *
        (X.bendWireDatum E false).unitValC (X.bendWireDatum_laws E false)
          (RecordDatum.ocut (X.bendWireDatum E false) p
            ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).proj (c, b))) :=
  (SymPlGH.Paper.Section15Steps.ocut_eq_rcut_iff_unitValC (X.bendWireDatum_laws E false) hz
    (RecordDatum.obimod_ocut hp
      ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr (bentCellOrbit Y (openedNewCodes Dt L) R' X E)).obimod (c, b)))).1
    (RecordDatum.ocut_eq_rcut_ocut (X.bendWireDatum_laws E false) hp hT)

end Tests

end RNatCell

end SymPlGH.Evaluation.Odd.Record
