module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwistProgram
public import SymPlGH.Evaluation.Odd.Record.OverlapTokensProgram
public import SymPlGH.Evaluation.Odd.Record.OverlapClosedAt
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsRead
public import SymPlGH.Evaluation.Odd.Record.PhaseSpinorsAt
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# The tests of the cap test as programs

See Section 15.

The parts of the cap test in the fibre (`KeepFibre`) after the codes of its labels:

* the root label and the labels of the node of the cap are `1` (`nodeTopProgram`, `nodeTopProgram_iff`);
* the cap does not vanish on the pieces of its inputs: a finite table at the coupon of the cap, its own label and the
  pieces at its positions (`capKeyOf`, `capVertexNZ_iff_key`), read from the caps of the cap system printed by
  `CapFold.capVerticesProgram` (`exists_capNZProgram`);
* the partial overlap of the tree state against the first caps is not zero: the zero test of Lemma 15.23 at the phase
  spinors of a member, behind the validity test of the full pair, whose prefix of caps then fits the word, on pairs
  whose blocks lie in a set of diagram blocks of a diagram system at the member (`PhaseComp.exists_zeroTestProgram`;
  Theorem 15.20: the blocks read as marginals of nonzero densities), and at the member of a verification datum with its
  diagrams (`VerificationData.exists_zeroTestProgram`); the partial overlap depends only on the coordinates of the
  blocks of the pair (`blockPartialOverlapC_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators
open RecordDatum

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding

/-! ### Windows of a list -/

/-- A predicate holds on a window of a list iff it holds at each position of the window. -/
theorem all_take_drop_iff {α : Type} (l : List α) (s n : ℕ) (x : α) (hlen : s + n ≤ l.length) (p : α → Bool) :
    ((l.drop s).take n).all p = true ↔ ∀ i < n, p (l.getD (s + i) x) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hi' : i < ((l.drop s).take n).length := by simp; omega
    have hm := h _ (List.getElem_mem hi')
    rw [List.getElem_take, List.getElem_drop] at hm
    rwa [List.getD_eq_getElem _ _ (by omega)]
  · intro h y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hi' : i < n := by simp at hi; omega
    rw [List.getElem_take, List.getElem_drop]
    have := h i hi'
    rwa [List.getD_eq_getElem _ _ (by omega)] at this

/-! ### The root label and the node of the cap -/

section NodeTop

variable {d : ℕ}

local notation "FD" => finBitEncoding d
local notation "RowD" => listBitEncoding (finBitEncoding d)

/-- **The root label and the labels of the node of a cap are `1`**, on the length `P` of the prefix and the codes:
the first code and the seven codes before the end of the prefix are `code 1`. -/
def nodeTopProgram (one : Fin d) : Program (ℕ × List (Fin d)) Bool (prodBitEncoding NB RowD) BB :=
  let I := prodBitEncoding NB RowD
  let cs := projectSecond NB RowD
  let isOne := ofFiniteDomain FD BB fun c => decide (c = one)
  let top := isOne.comp ((selectFramedListGetD FD one).comp ((constant I NB 0).fanout cs))
  let start := subtract.comp ((projectFirst NB RowD).fanout (constant I NB 7))
  let node := allBoolFramedListProgram.comp ((mapFramedList isOne).comp ((takeFramedList FD).comp
    ((constant I NB 7).fanout ((dropVariableFramedList FD).comp (start.fanout cs)))))
  andBoolProgram.comp (top.fanout node)

/-- The node-top program tests the top label of a node. -/
theorem nodeTopProgram_run (one : Fin d) (P : ℕ) (cs : List (Fin d)) :
    (nodeTopProgram one).run (P, cs) =
      (decide (cs[0]?.getD one = one) && ((cs.drop (P - 7)).take 7).all fun c => decide (c = one)) := by
  have h : (nodeTopProgram one).run (P, cs) = (decide (cs[0]?.getD one = one) &&
      allBoolFramedListProgram.run (((cs.drop (P - 7)).take 7).map fun c => decide (c = one))) := rfl
  rw [h, ProductValues.allBool_map]

end NodeTop

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, R.readerCount a ≤ d)

/-- **The root label and the labels of the node of the cap after the test are `1`** exactly when the first code and
the seven codes before the end of the prefix of the next depth are `code 1`. -/
theorem nodeTopProgram_iff {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) {j : ℕ} (hj : j < R.capCount c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp m c)) :
    (nodeTopProgram (code 1)).run (R.capPre (Expr.comp m c) (j + 1), Expr.encode code hr (Expr.comp m c) ℓ) = true ↔
      R.topLabel (Expr.comp m c) ℓ = 1 ∧ R.nodeOnes code hr (Expr.comp m c) ℓ (j + 1) := by
  have hP := VerificationData.capPre_le_arity m hc (show j + 1 ≤ R.capCount c by omega)
  have hpre : R.capPre (Expr.comp m c) (j + 1) = 1 + Expr.arity m + R.spineOffset c j + 7 := by
    show 1 + Expr.arity m + R.spineOffset c (j + 1) + 1 = _
    rw [R.spineOffset_capSystem hc (j + 1) (by omega), R.spineOffset_capSystem hc j (by omega)]
    ring
  have hlen : (Expr.encode code hr (Expr.comp m c) ℓ).length = Expr.arity (Expr.comp m c) := Expr.length_encode _ _ _ _
  rw [nodeTopProgram_run, Bool.and_eq_true, decide_eq_true_eq,
    all_take_drop_iff _ _ _ (code 1) (by rw [hlen]; omega)]
  have htop : (Expr.encode code hr (Expr.comp m c) ℓ)[0]?.getD (code 1) = code ℓ.1 := rfl
  rw [htop, show R.topLabel (Expr.comp m c) ℓ = ℓ.1 from rfl, code.injective.eq_iff]
  refine and_congr Iff.rfl ?_
  show _ ↔ R.nodeOnes code hr c ℓ.2.2 j
  rw [R.nodeOnes_iff code hr hc j hj ℓ.2.2]
  refine forall₂_congr fun i _ => ?_
  rw [decide_eq_true_eq, show R.capPre (Expr.comp m c) (j + 1) - 7 + i = 1 + Expr.arity m + (R.spineOffset c j + i)
    by omega, R.encode_comp_getD_shift code hr m c ℓ]

end RecordDatum

/-! ### The zero test behind the validity test -/

/-- **The pair with the first `n` blocks of its second block list.** -/
def truncPair {S : SiteAlphabet} {m : ℕ} (raw : RawProductPair S m) (n : ℕ) : RawProductPair S m :=
  (raw.1, (raw.2.1, raw.2.2.take n))

/-- Blocks fitting a word still fit after truncation. -/
theorem blocksFit_take {L' : ExactFieldPresentation} {S : SiteAlphabet} (spinors : SpinorList L' S)
    {word : List (Fin S.types)} {blocks : List (Block spinors.size)} (h : BlocksFit spinors word blocks) (n : ℕ) :
    BlocksFit spinors word (blocks.take n) :=
  ⟨h.1.sublist ((List.take_sublist n blocks).flatMap Prod.snd), fun b hb => h.2 b (List.mem_of_mem_take hb)⟩

/-- The truncation of a pair as a program. -/
def truncProgram (S : SiteAlphabet) (m : ℕ) :
    Program (RawProductPair S m × ℕ) (RawProductPair S m) (prodBitEncoding (rawProductPairBits S m) NB)
      (rawProductPairBits S m) :=
  let WB := listBitEncoding (finBitEncoding S.types)
  let BlB := listBitEncoding (prodBitEncoding (finBitEncoding m) NL)
  let raw := projectFirst (rawProductPairBits S m) NB
  let blocks := (projectSecond WB (prodBitEncoding BlB BlB)).comp raw
  let caps := (takeFramedList (prodBitEncoding (finBitEncoding m) NL)).comp
    ((projectSecond (rawProductPairBits S m) NB).fanout ((projectSecond BlB BlB).comp blocks))
  ((projectFirst WB (prodBitEncoding BlB BlB)).comp raw).fanout (((projectFirst BlB BlB).comp blocks).fanout caps)

/-- The truncation program computes the truncated pair. -/
theorem truncProgram_run (S : SiteAlphabet) (m : ℕ) (raw : RawProductPair S m) (n : ℕ) :
    (truncProgram S m).run (raw, n) = truncPair raw n := rfl

/-- **A product state reads only the coordinates of its blocks.** -/
theorem productValueC_congr {S : SiteAlphabet} {m : ℕ} {coeff coeff' : Fin m → List ℕ → ℂ}
    {word : List (Fin S.types)} {blocks : List (Block m)} (h : ∀ b ∈ blocks, coeff b.1 = coeff' b.1)
    (x : Overlap.Assignment word) : productValueC coeff blocks x = productValueC coeff' blocks x := by
  unfold productValueC
  congr 2
  exact List.map_congr_left fun b hb => by rw [h b hb]

/-- **The partial overlap reads only the coordinates of the blocks of the pair.** -/
theorem blockPartialOverlapC_congr {S : SiteAlphabet} {m : ℕ} {coeff coeff' : Fin m → List ℕ → ℂ}
    {raw : RawProductPair S m} (h : ∀ b ∈ raw.2.1 ++ raw.2.2, coeff b.1 = coeff' b.1)
    (w : Overlap.Assignment raw.1) : blockPartialOverlapC coeff raw w = blockPartialOverlapC coeff' raw w := by
  classical
  unfold blockPartialOverlapC
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [productValueC_congr (fun b hb => h b (List.mem_append_right _ hb)),
    productValueC_congr (fun b hb => h b (List.mem_append_left _ hb))]

namespace PhaseComp

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {S : VerShared R laws} {A : PhaseAction S}
  (C : PhaseComp A)

/-! ### The assignments of the live alphabet on a live word -/

/-- **The assignments of a live word in the live alphabet are those in the alphabet of the pieces**: the two spin
dimensions agree on a live piece. -/
def liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word) :
    Overlap.Assignment (S := C.liveAlphabet) word ≃ Overlap.Assignment (S := S.pieceAlphabet) word :=
  Equiv.piCongrRight fun i => finCongr (PhaseComp.liveSpin_of_live (hw _ (List.getElem_mem i.isLt)))

/-- The live assignment of `x` has the same values as `x`. -/
theorem liveAssign_val {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (x : Overlap.Assignment (S := C.liveAlphabet) word) (i : Fin word.length) :
    (C.liveAssign hw x i).val = (x i).val := rfl

/-- The live assignment of `x` has the same letters as `x`. -/
theorem letterAt_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (x : Overlap.Assignment (S := C.liveAlphabet) word) : letterAt (C.liveAssign hw x) = letterAt x := by
  funext p
  unfold letterAt
  split_ifs <;> rfl

/-- The live assignment of `x` has the same parities as `x`. -/
theorem parityAt_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (x : Overlap.Assignment (S := C.liveAlphabet) word) : parityAt (C.liveAssign hw x) = parityAt x := by
  funext p
  unfold parityAt
  split_ifs <;> rfl

/-- The live assignment of `x` has the same Koszul exponent as `x`, for every order. -/
theorem koszulExponent_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (x : Overlap.Assignment (S := C.liveAlphabet) word) (order : List ℕ) :
    koszulExponent (C.liveAssign hw x) order = koszulExponent x order := by
  simp only [koszulExponent, parityAt_liveAssign]

/-- The live assignment of `x` has the same cross exponent as `x`. -/
theorem crossExponent_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (x : Overlap.Assignment (S := C.liveAlphabet) word) (covered : List ℕ) :
    crossExponent (C.liveAssign hw x) covered = crossExponent x covered := by
  simp only [crossExponent, parityAt_liveAssign]

/-- The live assignments of `x` and `w` agree off the covered positions iff `x` and `w` do. -/
theorem agreeOff_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    (covered : List ℕ) (x w : Overlap.Assignment (S := C.liveAlphabet) word) :
    AgreeOff covered (C.liveAssign hw x) (C.liveAssign hw w) ↔ AgreeOff covered x w :=
  forall_congr' fun i => imp_congr_right fun _ => by simp only [Fin.ext_iff, liveAssign_val]

/-- The live assignment of `x` has the same complex product value as `x`. -/
theorem productValueC_liveAssign {word : List (Fin S.pieces)} (hw : C.LiveWord word)
    {m : ℕ} (coeff : Fin m → List ℕ → ℂ) (blocks : List (Block m))
    (x : Overlap.Assignment (S := C.liveAlphabet) word) :
    productValueC coeff blocks (C.liveAssign hw x) = productValueC coeff blocks x := by
  simp only [productValueC, koszulExponent_liveAssign, letterAt_liveAssign]

/-- **The partial overlap on a live word read in the live alphabet**: the two alphabets give the same partial
overlaps at corresponding assignments. -/
theorem blockPartialOverlapC_liveAssign {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw : RawProductPair S.pieceAlphabet m) (hw : C.LiveWord raw.1)
    (w : Overlap.Assignment (S := C.liveAlphabet) raw.1) :
    blockPartialOverlapC coeff raw (C.liveAssign hw w) = blockPartialOverlapC (S := C.liveAlphabet) coeff raw w := by
  classical
  unfold blockPartialOverlapC
  refine (Fintype.sum_equiv (C.liveAssign hw) _ _ fun x => ?_).symm
  simp only [agreeOff_liveAssign, crossExponent_liveAssign, productValueC_liveAssign]

/-- On a live word, some partial block overlap is nonzero iff some partial block overlap over the
    live alphabet is nonzero. -/
theorem exists_blockPartialOverlapC_ne_zero_live {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw : RawProductPair S.pieceAlphabet m) (hw : C.LiveWord raw.1) :
    (∃ w, blockPartialOverlapC coeff raw w ≠ 0) ↔ ∃ w, blockPartialOverlapC (S := C.liveAlphabet) coeff raw w ≠ 0 :=
  ⟨fun ⟨w, h⟩ => ⟨(C.liveAssign hw).symm w, by
      rwa [← C.blockPartialOverlapC_liveAssign coeff raw hw, Equiv.apply_symm_apply]⟩,
    fun ⟨w, h⟩ => ⟨C.liveAssign hw w, by rwa [C.blockPartialOverlapC_liveAssign coeff raw hw]⟩⟩

/-- On live words, the complex kernel pair of the live assignments of `w` and `w'` equals the
    kernel pair of `w` and `w'` over the live alphabet. -/
theorem kernelPairC_liveAssign {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw raw' : RawProductPair S.pieceAlphabet m) (Y : List ℕ) (hw : C.LiveWord raw.1) (hw' : C.LiveWord raw'.1)
    (w : Overlap.Assignment (S := C.liveAlphabet) raw.1) (w' : Overlap.Assignment (S := C.liveAlphabet) raw'.1) :
    kernelPairC coeff raw raw' Y (C.liveAssign hw w) (C.liveAssign hw' w') =
      kernelPairC (S := C.liveAlphabet) coeff raw raw' Y w w' := by
  classical
  unfold kernelPairC
  refine (Fintype.sum_equiv (C.liveAssign hw) _ _ fun x => ?_).symm
  refine Fintype.sum_equiv (C.liveAssign hw') _ _ fun x' => ?_
  simp only [agreeOff_liveAssign, letterAt_liveAssign, C.blockPartialOverlapC_liveAssign coeff raw hw,
    C.blockPartialOverlapC_liveAssign coeff raw' hw']

/-- **The kernel of two fibre states on live words read in the live alphabet.** -/
theorem fibreKernelC_liveAssign {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw raw' : RawProductPair S.pieceAlphabet m) (Y : List ℕ) (hw : C.LiveWord raw.1) (hw' : C.LiveWord raw'.1) :
    fibreKernelC coeff raw raw' Y = fibreKernelC (S := C.liveAlphabet) coeff raw raw' Y := by
  unfold fibreKernelC
  refine (Fintype.sum_equiv (C.liveAssign hw) _ _ fun w => ?_).symm
  refine Fintype.sum_equiv (C.liveAssign hw') _ _ fun w' => ?_
  rw [C.kernelPairC_liveAssign coeff raw raw' Y hw hw']

/-- **The zero test of Lemma 15.23 at the phase spinors of a member, behind the validity test**
(Section 15): for a diagram system at the member and a set `B` of diagram blocks, a program on a pair and a number
`n` of caps that, on a pair whose word is live at the member, whose two block lists cover its word and whose blocks
before the `n`-th cap lie in `B`, decides whether the partial overlap of the first block list against the first `n`
blocks of the second is not zero, with the block coefficients in `ℂ`. The phase spinors run on the live alphabet,
whose assignments on a live word are those of the pieces (`exists_blockPartialOverlapC_ne_zero_live`). -/
theorem exists_zeroTestProgram (D : C.DiagramSystem) (ha : S.BlockCoeffAlgebraic)
    (B : Fin S.blockCount → Prop) (hB : ∀ k, B k → C.DiagramBlock D k) :
    ∃ zt : Program (RawProductPair S.pieceAlphabet S.blockCount × ℕ) Bool
        (prodBitEncoding (rawProductPairBits S.pieceAlphabet S.blockCount) NB) BB,
      ∀ (raw : RawProductPair S.pieceAlphabet S.blockCount) (n : ℕ),
        (∀ {L' : ExactFieldPresentation} (coeff : Fin S.blockCount → List ℕ → L'.K),
          OverlapValid (S.blockSpinors coeff) raw) →
        C.LiveWord raw.1 → (∀ b ∈ raw.2.1 ++ raw.2.2.take n, B b.1) →
        (zt.run (raw, n) = true ↔ ∃ w, blockPartialOverlapC S.blockCoeff (truncPair raw n) w ≠ 0) := by
  classical
  obtain ⟨L', -, conj', coeff, collection, hact, j, hinj, -, hconj, -, hj⟩ := C.exists_phaseSpinors_on D ha B hB
  obtain ⟨-, ⟨zt⟩⟩ := Overlap.overlapProgramsExist conj' collection (C.liveBlockSpinors coeff) hact
  let RB := rawProductPairBits S.pieceAlphabet S.blockCount
  let guard : Program (RawProductPair S.pieceAlphabet S.blockCount × ℕ) Bool (prodBitEncoding RB NB) BB :=
    (ProductValues.validProgram (C.liveBlockSpinors coeff)).comp (projectFirst RB NB)
  have sound : ∀ x, guard.run x = true → ZeroTestValid (C.liveBlockSpinors coeff) (truncPair x.1 x.2) := by
    intro x hx
    have hv := (ProductValues.validProgram_run (C.liveBlockSpinors coeff) x.1).mp hx
    exact ⟨hv.1, blocksFit_take _ hv.2.1 x.2⟩
  let client : Program {x : RawProductPair S.pieceAlphabet S.blockCount × ℕ //
      ZeroTestValid (C.liveBlockSpinors coeff) (truncPair x.1 x.2)} Bool
      ((prodBitEncoding RB NB).restrict fun x => ZeroTestValid (C.liveBlockSpinors coeff) (truncPair x.1 x.2)) BB :=
    zt.program.comp (((truncProgram S.pieceAlphabet S.blockCount).restrictInput).certifyOutput
        (predicate := ZeroTestValid (C.liveBlockSpinors coeff)) fun x => x.2)
  have hclient : ∀ x, client.run x = true ↔
      ∀ w, blockPartialOverlap (C.liveBlockSpinors coeff) conj' (truncPair x.val.1 x.val.2) w = 0 :=
    fun x => zt.correct ⟨truncPair x.val.1 x.val.2, x.2⟩
  obtain ⟨work, -, hwork⟩ := Program.exists_guardedCertifiedProgram guard sound
    (fun x b => (b = true ↔ ∀ w, blockPartialOverlap (C.liveBlockSpinors coeff) conj' (truncPair x.1 x.2) w = 0))
    (fun _ => ⟨client, hclient⟩)
  refine ⟨(ofFiniteDomain (optionBitEncoding BB) BB fun o => !(o.getD true)).comp work, fun raw n hv hlw hread => ?_⟩
  have hg : guard.run (raw, n) = true := by
    simp only [guard]
    exact (ProductValues.validProgram_run (C.liveBlockSpinors coeff) raw).mpr (hv coeff)
  obtain ⟨b, hb, hbr⟩ := hwork (raw, n) hg
  have hrun : ((ofFiniteDomain (optionBitEncoding BB) BB fun o => !(o.getD true)).comp work).run (raw, n) = !b := by
    rw [Program.comp_run, hb]
    rfl
  have hcoeff : (∃ w, blockPartialOverlapC S.blockCoeff (truncPair raw n) w ≠ 0) ↔
      ∃ w, blockPartialOverlap (C.liveBlockSpinors coeff) conj' (truncPair raw n) w ≠ 0 := by
    refine (C.exists_blockPartialOverlapC_ne_zero_live S.blockCoeff (truncPair raw n) hlw).trans ?_
    refine Iff.trans ?_ (exists_blockPartialOverlap_ne_zero_iff (C.liveBlockSpinors coeff) conj' j hinj hconj
      (truncPair raw n)).symm
    exact exists_congr fun w => Iff.of_eq (congrArg (fun z => z ≠ 0)
      (blockPartialOverlapC_congr (coeff := fun k l => j ((C.liveBlockSpinors coeff).coeff k l))
        (coeff' := S.blockCoeff) (fun b hb => funext fun l => hj b.1 (hread b hb) l) w).symm)
  rw [hrun, hcoeff]
  cases b
  · simp only [Bool.not_false, true_iff]
    by_contra hall
    push Not at hall
    exact Bool.false_ne_true (hbr.mpr hall)
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_not]
    exact hbr.mp rfl

end PhaseComp

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### The assignments of the live alphabet on a live word, at the member of the verification data -/

/-- **The assignments of a live word in the live alphabet are those in the alphabet of the pieces**: the two spin
dimensions agree on a live piece. -/
abbrev liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word) :
    Overlap.Assignment (S := V.liveAlphabet) word ≃ Overlap.Assignment (S := V.pieceAlphabet) word :=
  V.phaseComp.liveAssign hw

/-- The values of the live assignment of the verification data. -/
theorem liveAssign_val (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (x : Overlap.Assignment (S := V.liveAlphabet) word) (i : Fin word.length) :
    (V.liveAssign hw x i).val = (x i).val := rfl

/-- The letters of the live assignment of the verification data. -/
theorem letterAt_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (x : Overlap.Assignment (S := V.liveAlphabet) word) : letterAt (V.liveAssign hw x) = letterAt x :=
  V.phaseComp.letterAt_liveAssign hw x

/-- The parities of the live assignment of the verification data. -/
theorem parityAt_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (x : Overlap.Assignment (S := V.liveAlphabet) word) : parityAt (V.liveAssign hw x) = parityAt x :=
  V.phaseComp.parityAt_liveAssign hw x

/-- The Koszul exponent of the live assignment of the verification data. -/
theorem koszulExponent_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (x : Overlap.Assignment (S := V.liveAlphabet) word) (order : List ℕ) :
    koszulExponent (V.liveAssign hw x) order = koszulExponent x order :=
  V.phaseComp.koszulExponent_liveAssign hw x order

/-- The cross exponent of the live assignment of the verification data. -/
theorem crossExponent_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (x : Overlap.Assignment (S := V.liveAlphabet) word) (covered : List ℕ) :
    crossExponent (V.liveAssign hw x) covered = crossExponent x covered :=
  V.phaseComp.crossExponent_liveAssign hw x covered

/-- Agreement off the covered positions for the live assignment of the verification data. -/
theorem agreeOff_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    (covered : List ℕ) (x w : Overlap.Assignment (S := V.liveAlphabet) word) :
    AgreeOff covered (V.liveAssign hw x) (V.liveAssign hw w) ↔ AgreeOff covered x w :=
  V.phaseComp.agreeOff_liveAssign hw covered x w

/-- The complex product value of the live assignment of the verification data. -/
theorem productValueC_liveAssign (V : VerificationData R laws) {word : List (Fin V.pieces)} (hw : V.LiveWord word)
    {m : ℕ} (coeff : Fin m → List ℕ → ℂ) (blocks : List (Block m))
    (x : Overlap.Assignment (S := V.liveAlphabet) word) :
    productValueC coeff blocks (V.liveAssign hw x) = productValueC coeff blocks x :=
  V.phaseComp.productValueC_liveAssign hw coeff blocks x

/-- **The partial overlap on a live word read in the live alphabet**: the two alphabets give the same partial
overlaps at corresponding assignments. -/
theorem blockPartialOverlapC_liveAssign (V : VerificationData R laws) {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw : RawProductPair V.pieceAlphabet m) (hw : V.LiveWord raw.1)
    (w : Overlap.Assignment (S := V.liveAlphabet) raw.1) :
    blockPartialOverlapC coeff raw (V.liveAssign hw w) = blockPartialOverlapC (S := V.liveAlphabet) coeff raw w :=
  V.phaseComp.blockPartialOverlapC_liveAssign coeff raw hw w

/-- A nonzero partial block overlap on a live word, for the verification data. -/
theorem exists_blockPartialOverlapC_ne_zero_live (V : VerificationData R laws) {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw : RawProductPair V.pieceAlphabet m) (hw : V.LiveWord raw.1) :
    (∃ w, blockPartialOverlapC coeff raw w ≠ 0) ↔ ∃ w, blockPartialOverlapC (S := V.liveAlphabet) coeff raw w ≠ 0 :=
  V.phaseComp.exists_blockPartialOverlapC_ne_zero_live coeff raw hw

/-- The complex kernel pair of the live assignment of the verification data. -/
theorem kernelPairC_liveAssign (V : VerificationData R laws) {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw raw' : RawProductPair V.pieceAlphabet m) (Y : List ℕ) (hw : V.LiveWord raw.1) (hw' : V.LiveWord raw'.1)
    (w : Overlap.Assignment (S := V.liveAlphabet) raw.1) (w' : Overlap.Assignment (S := V.liveAlphabet) raw'.1) :
    kernelPairC coeff raw raw' Y (V.liveAssign hw w) (V.liveAssign hw' w') =
      kernelPairC (S := V.liveAlphabet) coeff raw raw' Y w w' :=
  V.phaseComp.kernelPairC_liveAssign coeff raw raw' Y hw hw' w w'

/-- **The kernel of two fibre states on live words read in the live alphabet.** -/
theorem fibreKernelC_liveAssign (V : VerificationData R laws) {m : ℕ} (coeff : Fin m → List ℕ → ℂ)
    (raw raw' : RawProductPair V.pieceAlphabet m) (Y : List ℕ) (hw : V.LiveWord raw.1) (hw' : V.LiveWord raw'.1) :
    fibreKernelC coeff raw raw' Y = fibreKernelC (S := V.liveAlphabet) coeff raw raw' Y :=
  V.phaseComp.fibreKernelC_liveAssign coeff raw raw' Y hw hw'

/-- **The zero test of Lemma 15.23 at the phase spinors of a member, behind the validity test**
(Section 15): for a set `A` of diagram blocks, a program on a pair and a number `n` of caps that, on a pair whose
word is live at the member, whose two block lists cover its word and whose blocks before the `n`-th cap lie in `A`,
decides whether the partial overlap of the first block list against the first `n` blocks of the second is not zero,
with the block coefficients in `ℂ`: the zero test at the diagram system of the member of the verification data. -/
theorem exists_zeroTestProgram (V : VerificationData R laws) (ha : V.BlockCoeffAlgebraic)
    (A : Fin V.blockCount → Prop) (hA : ∀ k, A k → V.DiagramBlock k) :
    ∃ zt : Program (RawProductPair V.pieceAlphabet V.blockCount × ℕ) Bool
        (prodBitEncoding (rawProductPairBits V.pieceAlphabet V.blockCount) NB) BB,
      ∀ (raw : RawProductPair V.pieceAlphabet V.blockCount) (n : ℕ),
        (∀ {L' : ExactFieldPresentation} (coeff : Fin V.blockCount → List ℕ → L'.K),
          OverlapValid (V.blockSpinors coeff) raw) →
        V.LiveWord raw.1 → (∀ b ∈ raw.2.1 ++ raw.2.2.take n, A b.1) →
        (zt.run (raw, n) = true ↔ ∃ w, blockPartialOverlapC V.blockCoeff (truncPair raw n) w ≠ 0) :=
  V.phaseComp.exists_zeroTestProgram V.diagramSystem ha A fun k hk => hA k hk

end VerificationData

/-! ### The cap does not vanish on its pieces -/

section CapKeys

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The caps of a cap step through a cast cap coupon, with the six labels of the step. -/
theorem capVertices_cap_six {l r v w' : List (Fin n)} (k : Fin S.coupons) (hk : S.output k = v)
    (rest : Expr S ((l ++ v) ++ r) w')
    (ℓ : Expr.Labels G readers (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
      (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest)) (orig : List ℕ) :
    ∃ labels : List G, labels.length = 6 ∧ capVertices (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
        (hk ▸ Expr.coupon k : Expr S (S.input k) v)) (Expr.id r)) rest) ℓ orig =
      ⟨k, labels, (orig.drop l.length).take (S.input k).length⟩ ::
        capVertices rest ℓ.2.2 (orig.take l.length ++ orig.drop (l.length + (S.input k).length)) := by
  subst hk
  exact ⟨_, rfl, rfl⟩

end CapKeys

/-- **The caps of a cap system** are one per cap. -/
theorem RecordDatum.length_capVertices_capSystem {L : ExactFieldPresentation} (R : RecordDatum L)
    {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (orig : List ℕ), (capVertices c ℓ orig).length = R.capCount c := by
  induction hc with
  | done => intro ℓ orig; rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ orig
    obtain ⟨labels, -, he⟩ := capVertices_cap_six k hk rest ℓ orig
    rw [he, List.length_cons, ih ℓ.2.2]
    rfl

local notation "TLP" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (listBitEncoding natBitEncoding)
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "KEB" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding (optionBitEncoding natBitEncoding)))

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  {d : ℕ} (code : R.Perms ↪ Fin d)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
