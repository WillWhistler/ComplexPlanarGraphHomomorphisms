module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.LabelledEasy
public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductReadEvaluator
public import SymPlGH.Problem.Odd.OddCyclicQuadraticNetworkProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# The evaluation of products of labelled spinors

Lemma 10.8 and
the proof of Theorem 15.22, with Section 12 for the coset quadratic sum.

On inputs whose blocks lie on labelled sites, the overlap is the sum over the coordinate assignments
`(ZMod M)^{|u| R}` of the integrand read at their words (`sum_readValue_eq_overlap`). The source
prints the affine rows of the block supports (`labSourceProgram`); they cut out exactly the support
of the integrand (`labSystem_solution_iff`, `readValue_ne_zero_iff`), which is an easy mark
(`lab_easy`). The fixed-product read evaluator `exists_fixedProductReadEvaluator` then computes the
sum. Hence `labelledEvaluation : LabelledEvaluation`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Core
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open PlanarCounting.Statement (ExactFieldPresentation)
open Doubling (blockBits)
open scoped BigOperators

abbrev NB_labelledEvaluation := natBitEncoding
abbrev NL_labelledEvaluation := listBitEncoding natBitEncoding

/-- The presentation of `ZMod M` by one cyclic factor. -/
def cyclicPresentation (M : ℕ) (hM : 0 < M) : FixedAffineProductPresentation (ZMod M) where
  factorCount := 1
  order _ := M
  orderPositive _ := hM
  coordinates := (AddEquiv.funUnique (Fin 1) (ZMod M)).symm
  commonModulus := M
  commonPositive := hM
  sourceScale _ := 1
  sourceFactor _ := (Nat.mul_one M).symm

/-- The state row of the cyclic presentation is the value of the residue. -/
theorem cyclicPresentation_stateRow (M : ℕ) (hM : 0 < M) (x : ZMod M) :
    (cyclicPresentation M hM).stateRow x = [x.val] := by
  simp [FixedAffineProductPresentation.stateRow, FixedAffineProductPresentation.encodedCoordinate,
    cyclicPresentation]
  rfl

/-- The label word encoding in the cyclic presentation is the list of values. -/
theorem encodeLabelWord_cyclic (M : ℕ) (hM : 0 < M) [NeZero M] {n : ℕ} (a : Fin n → ZMod M) :
    (cyclicPresentation M hM).encodeLabelWord (ZMod.finEquiv M).toEquiv
        (List.ofFn fun i => ((ZMod.finEquiv M).toEquiv.symm (a i)).val) =
      List.ofFn fun i => (a i).val := by
  unfold FixedAffineProductPresentation.encodeLabelWord
  rw [List.map_ofFn]
  have : ∀ i, ((cyclicPresentation M hM).labelRowAt (ZMod.finEquiv M).toEquiv ∘
      fun i => ((ZMod.finEquiv M).toEquiv.symm (a i)).val) i = [(a i).val] := by
    intro i
    show (cyclicPresentation M hM).labelRowAt (ZMod.finEquiv M).toEquiv
      ((ZMod.finEquiv M).toEquiv.symm (a i)).val = _
    rw [FixedAffineProductPresentation.labelRowAt_typed, Equiv.apply_symm_apply,
      cyclicPresentation_stateRow]
  rw [show ((cyclicPresentation M hM).labelRowAt (ZMod.finEquiv M).toEquiv ∘
      fun i => ((ZMod.finEquiv M).toEquiv.symm (a i)).val) = fun i => [(a i).val] from funext this]
  clear this
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons]
    simp only [List.singleton_append, List.cons.injEq, true_and]
    exact ih fun i => a i.succ

section Source

variable {S : SiteAlphabet} {m : ℕ}

abbrev UnresolvedLabelledEvaluation.BB (m : ℕ) := blockBits m
open UnresolvedLabelledEvaluation
abbrev BL_labelledEvaluation (m : ℕ) := listBitEncoding (blockBits m)
abbrev UnresolvedLabelledEvaluation.Tab := listBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation)) NB_labelledEvaluation)
abbrev Row_labelledEvaluation := prodBitEncoding (listBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation)) NB_labelledEvaluation

/-- One term of a local row placed at the positions of a block. -/
def placeTermProgram (R : ℕ) : Program (((ℕ × ℕ) × ℕ) × List ℕ) (ℕ × ℕ)
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation) NL_labelledEvaluation) (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) :=
  let T := prodBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation
  let I := prodBitEncoding T NL_labelledEvaluation
  let t := projectFirst T NL_labelledEvaluation
  let ps := projectSecond T NL_labelledEvaluation
  let j := (projectFirst NB_labelledEvaluation NB_labelledEvaluation).comp ((projectFirst (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation).comp t)
  let i := (projectSecond NB_labelledEvaluation NB_labelledEvaluation).comp ((projectFirst (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation).comp t)
  let c := (projectSecond (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation).comp t
  let pos := (selectFramedListGetD NB_labelledEvaluation 0).comp (j.fanout ps)
  (add.comp ((multiplication.comp (pos.fanout (constant I NB_labelledEvaluation R))).fanout i)).fanout c

/-- One local row placed at the positions of a block. -/
def placeRowProgram (R : ℕ) : Program ((List ((ℕ × ℕ) × ℕ) × ℕ) × List ℕ) NumericRow
    (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation)) NB_labelledEvaluation) NL_labelledEvaluation)
    Row_labelledEvaluation :=
  let T := prodBitEncoding (prodBitEncoding NB_labelledEvaluation NB_labelledEvaluation) NB_labelledEvaluation
  let RT := prodBitEncoding (listBitEncoding T) NB_labelledEvaluation
  let row := projectFirst RT NL_labelledEvaluation
  let ps := projectSecond RT NL_labelledEvaluation
  ((mapFramedList (placeTermProgram R)).comp ((attachRetainedToFramedList T NL_labelledEvaluation).comp
    (((projectFirst (listBitEncoding T) NB_labelledEvaluation).comp row).fanout ps))).fanout
    ((projectSecond (listBitEncoding T) NB_labelledEvaluation).comp row)

/-- The program placing a row computes the placed row. -/
theorem placeRowProgram_run (R : ℕ) (row : List ((ℕ × ℕ) × ℕ) × ℕ) (ps : List ℕ) :
    (placeRowProgram R).run (row, ps) = placeRow R ps row := by
  simp only [placeRowProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, List.map_map, placeRow]
  congr 1

/-- **The rows of all blocks.** -/
def systemRowsProgram (rowTab : Fin m → List (List ((ℕ × ℕ) × ℕ) × ℕ)) (R : ℕ) :
    Program (List (Block m) × List (Block m)) (List NumericRow) (prodBitEncoding (BL_labelledEvaluation m) (BL_labelledEvaluation m))
      (listBitEncoding Row_labelledEvaluation) :=
  let blockRows : Program (Block m) (List NumericRow) (BB m) (listBitEncoding Row_labelledEvaluation) :=
    (mapFramedList (placeRowProgram R)).comp ((attachRetainedToFramedList _ NL_labelledEvaluation).comp
      (((ofFiniteDomain (finBitEncoding m) Tab rowTab).comp (projectFirst (finBitEncoding m) NL_labelledEvaluation)).fanout
        (projectSecond (finBitEncoding m) NL_labelledEvaluation)))
  (flattenFramedList Row_labelledEvaluation).comp ((mapFramedList blockRows).comp (appendFramedList (BB m)))

/-- The system rows program computes the labelled system rows. -/
theorem systemRowsProgram_run (rowTab : Fin m → List (List ((ℕ × ℕ) × ℕ) × ℕ)) (R : ℕ)
    (A B : List (Block m)) :
    (systemRowsProgram rowTab R).run (A, B) = labSystemRows rowTab R A B := by
  simp only [systemRowsProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
    appendFramedList_run, labSystemRows, List.flatMap]
  congr 1
  apply List.map_congr_left
  intro β _
  simp only [Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, ofFiniteDomain_run, List.map_map]
  apply List.map_congr_left
  intro row _
  exact placeRowProgram_run R row β.2

end Source

section Assembly

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {spinors : SpinorList L S}
  (nf : TerminalForm spinors) (conj : L.K →+* L.K)

abbrev UnresolvedLabelledEvaluation.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)
open UnresolvedLabelledEvaluation
abbrev BL2 (m : ℕ) := listBitEncoding (blockBits m)

/-- A list of length `|u| R`. -/
def countListProgram (R : ℕ) : Program (List (Fin S.types)) (List ℕ) (WB S) NL_labelledEvaluation :=
  (flattenFramedList NB_labelledEvaluation).comp (mapFramedList (constant (finBitEncoding S.types) NL_labelledEvaluation (List.replicate R 0)))

/-- The count list program returns `R` entries per letter. -/
theorem length_countList (R : ℕ) (u : List (Fin S.types)) :
    ((countListProgram R).run u).length = u.length * R := by
  simp only [countListProgram, Program.comp_run, flattenFramedList_run, mapFramedList_run,
    List.length_flatten, List.map_map]
  simp [Function.comp_def, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- **The source of the labelled sum**: the number of coordinate variables and the affine rows of
the block supports. -/
def labSourceProgram (P : SymPlGH.Statement.Presentation (nf.modulus)) :
    Program (RawProductPair S spinors.size) (FixedProductQuadraticNetworkWord P)
      (rawProductPairBits S spinors.size) (fixedProductQuadraticNetworkEncoding P) :=
  let m := spinors.size
  let PP := prodBitEncoding (BL2 m) (BL2 m)
  let n := (framedListLengthUnary NB_labelledEvaluation).comp ((countListProgram (labWidth nf)).comp (projectFirst (WB S) PP))
  let rows := (systemRowsProgram (labRowTab nf) (labWidth nf)).comp (projectSecond (WB S) PP)
  let fields := constant (rawProductPairBits S m)
    (prodBitEncoding P.bitEncoding (prodBitEncoding (listBitEncoding P.bitEncoding)
      (listBitEncoding (listBitEncoding P.bitEncoding)))) ((1 : P.K), ([] : List P.K), ([] : List (List P.K)))
  n.fanout ((n.fanout rows).fanout fields)

/-- The labelled source program has `|u| · width` variables. -/
theorem labSourceProgram_fst (P : SymPlGH.Statement.Presentation (nf.modulus)) (raw : RawProductPair S spinors.size) :
    ((labSourceProgram nf P).run raw).1 = raw.1.length * labWidth nf := by
  change ((countListProgram (labWidth nf)).run raw.1).length = _
  exact length_countList _ _

/-- The system of the labelled source program consists of the labelled system rows. -/
theorem labSourceProgram_system (P : SymPlGH.Statement.Presentation (nf.modulus))
    (raw : RawProductPair S spinors.size) :
    ((labSourceProgram nf P).run raw).2.1 =
      (((labSourceProgram nf P).run raw).1, labSystemRows (labRowTab nf) (labWidth nf) raw.2.1 raw.2.2) := by
  change (_, (systemRowsProgram (labRowTab nf) (labWidth nf)).run (raw.2.1, raw.2.2)) = _
  rw [systemRowsProgram_run]
  rfl

/-- A coordinate vector satisfies the labelled system exactly when the read value is nonzero. -/
theorem labLive_N {u : List (Fin S.types)} {A B : List (Block spinors.size)}
    (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (N : ℕ) (hN : N = u.length * labWidth nf) (a : Fin N → ZMod nf.modulus) :
    SystemSolution nf.modulus (N, labSystemRows (labRowTab nf) (labWidth nf) A B) (labWord nf a) ↔
      readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
        (labCVals spinors conj) (u, A, B) (labWord nf a) ≠ 0 := by
  subst hN
  rw [labSystem_solution_iff nf hv hl, readValue_ne_zero_iff nf conj hv hl]

/-- The labelled integrand is a quadratic phase on its support. -/
theorem labEasy_N (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
    {u : List (Fin S.types)} {A B : List (Block spinors.size)}
    (hv : OverlapValid spinors (u, A, B)) (hl : LabelledBlocks nf (u, A, B))
    (N : ℕ) (hN : N = u.length * labWidth nf) :
    GroupCopyEasyMark (fun a : Fin N → ZMod nf.modulus =>
      L.complexEmbedding (readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors)
        (labVals spinors) (labCVals spinors conj) (u, A, B) (labWord nf a))) := by
  subst hN
  exact lab_easy nf conj hconj hv hl

/-- The sum of the read values over all coordinate vectors is the overlap value. -/
theorem labSum_N {u : List (Fin S.types)} {A B : List (Block spinors.size)}
    (hv : OverlapValid spinors (u, A, B)) (hu : AllLabelled nf u)
    (N : ℕ) (hN : N = u.length * labWidth nf) :
    ∑ a : Fin N → ZMod nf.modulus,
        readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
          (labCVals spinors conj) (u, A, B) (labWord nf a) =
      overlapValue spinors conj (u, A, B) := by
  subst hN
  exact sum_readValue_eq_overlap nf conj hv hu

end Assembly

set_option backward.isDefEq.respectTransparency false in
/-- **The evaluation of products of labelled spinors** (Lemma 10.8, the remaining list). -/
theorem labelledEvaluation : LabelledEvaluation := by
  intro L S conj spinors hconj nf
  classical
  have : NeZero nf.modulus := ⟨nf.modulus_pos.ne'⟩
  let C := cyclicPresentation nf.modulus nf.modulus_pos
  let P := L.cyclicNetworkCodecPresentation nf.modulus
  let basis : Fin nf.modulus ≃ ZMod nf.modulus := (ZMod.finEquiv nf.modulus).toEquiv
  let pred := fun raw : RawProductPair S spinors.size => OverlapValid spinors raw ∧ LabelledBlocks nf raw
  let bits := (rawProductPairBits S spinors.size).restrict pred
  let source : Program {raw // pred raw} (FixedProductQuadraticNetworkWord P) bits
      (fixedProductQuadraticNetworkEncoding P) :=
    (labSourceProgram nf P).restrictInput
  let read : Program ({raw // pred raw} × List ℕ) P.K (prodBitEncoding bits (listBitEncoding natBitEncoding))
      P.bitEncoding :=
    (readProgram L (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
      (labCVals spinors conj)).restrictFirstInput
  have hN : ∀ x : {raw // pred raw}, (source.run x).1 = x.val.1.length * labWidth nf :=
    fun x => labSourceProgram_fst nf P x.val
  have hsys : ∀ x : {raw // pred raw}, (source.run x).2.1 =
      ((source.run x).1, labSystemRows (labRowTab nf) (labWidth nf) x.val.2.1 x.val.2.2) :=
    fun x => labSourceProgram_system nf P x.val
  have hread : ∀ (x : {raw // pred raw}) (w : List ℕ), read.run (x, w) =
      readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
        (labCVals spinors conj) x.val w := fun x w => by
    change (readProgram L _ _ _ _ _ _).run (x.val, w) = _
    rw [readProgram_run]
  have width : ∀ x, (source.run x).2.1.1 = (source.run x).1 * C.factorCount := by
    intro x; rw [hsys]; simp [C, cyclicPresentation]
  have live : ∀ x (a : Fin (source.run x).1 → ZMod nf.modulus),
      let word := C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)
      SystemSolution C.commonModulus (source.run x).2.1 word ↔ read.run (x, word) ≠ 0 := by
    intro x a
    simp only
    rw [encodeLabelWord_cyclic, hsys, hread]
    obtain ⟨⟨u, A, B⟩, hv, hl⟩ := x
    exact labLive_N nf conj hv hl _ (hN _) a
  have easy : ∀ x, GroupCopyEasyMark (fun a : Fin (source.run x).1 → ZMod nf.modulus =>
      qbarComplexEmbedding (P.intoQbar
        (read.run (x, C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val))))) := by
    intro x
    have e : (fun a : Fin (source.run x).1 → ZMod nf.modulus => qbarComplexEmbedding (P.intoQbar
        (read.run (x, C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val))))) =
        fun a => L.complexEmbedding (readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors)
          (labVals spinors) (labCVals spinors conj) x.val (labWord nf a)) := by
      funext a
      rw [encodeLabelWord_cyclic, hread]
      rfl
    rw [e]
    obtain ⟨⟨u, A, B⟩, hv, hl⟩ := x
    exact labEasy_N nf conj hconj hv hl _ (hN _)
  obtain ⟨program, hprog⟩ := C.exists_fixedProductReadEvaluator P basis bits source read width live easy
  refine ⟨⟨program, fun inst => ?_⟩⟩
  rw [hprog inst]
  have hs : ∀ a : Fin (source.run inst).1 → ZMod nf.modulus,
      read.run (inst, C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)) =
        readValue (labWidth nf) (labKeys nf) (labBits S) (labCKeys spinors) (labVals spinors)
          (labCVals spinors conj) inst.val (labWord nf a) := by
    intro a; rw [encodeLabelWord_cyclic, hread]; rfl
  simp only [hs]
  obtain ⟨⟨u, A, B⟩, hv, hl⟩ := inst
  exact labSum_N nf conj hv (allLabelled_of nf hv hl) _ (hN _)

end SymPlGH.Evaluation.Odd.Overlap
