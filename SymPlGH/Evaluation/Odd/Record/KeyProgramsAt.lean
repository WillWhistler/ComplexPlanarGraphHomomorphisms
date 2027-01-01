module

public import SymPlGH.Evaluation.Odd.Record.KeyListsAt
public import SymPlGH.Evaluation.Odd.Record.KeyPrograms

/-!
# The schemes of a join at the members of a family as programs, and the key extension of the fold

Lemma 15.24 and Theorem 15.20 (polynomially many keys, each scheme printed from the lengths of the halves).

The schemes of a join depend only on the lengths `nl`, `nr` of its halves and on the window bound of the action
(`PhaseAction.schOf`), its test codes on the pieces and class codes of its positions (`VerShared.testCodesOf`).
Both are printed from the extra components of the two children of the fold, the lists `e₁`, `e₂` of
`(piece, class code)` of their positions (`PhaseAction.schP`, `VerShared.testsProgram`): the positions run over
`range (nl + nr + 1)`, the other digits of each block over a fixed list, and every term is arithmetic on the digits.
The key extension of the fold (`PhaseAction.keyExtAt`) carries these lists; a join has no derived tables and the
concatenated positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinProg KeyProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseAction

open VerificationData (Sel3 selD lineR gramTerms lineTermsD termBits tinBits keyEBits keyMBits kCanon kCanon_run
  blockP blockP_run lensP lensP_run listsProgram listsProgram_run)

variable {V : VerShared R laws} (A : PhaseAction V)

section Idx

variable {I : Type} {IE : BitEncoding I}

/-- **The number of a carried three-cycle state** at a node of `n` positions, its selection given by the list of
selected positions. -/
def kIdxTL (n : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (o a m : Program I ℕ IE NB) :
    Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let h := kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul
    (kDigit Ls 0) q) (kDigit Ls 1)) q) (kDigit Ls 2)) (kConst 4)) ((lengthFramedList NB).comp Ls)) (kConst 2)) o)
    (kConst V.pieces)) a) (kConst A.winBound)) m
  kAdd (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))
    (kAdd (kMul (kMul q (kMul q q)) (kConst (2 * V.pieces))) h)

/-- **The number of a routing** at a node of `n` positions, its selection given by the list of selected positions. -/
def kIdxRM (n g b : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (w a mi mo : Program I ℕ IE NB) :
    Program I ℕ IE NB :=
  let q := kAdd n (kConst 1)
  let h := kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul (kAdd (kMul
    (kAdd (kMul (kDigit Ls 0) q) (kDigit Ls 1)) q) (kDigit Ls 2))
    (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))) g) (kConst 2)) b) (kConst 4))
    ((lengthFramedList NB).comp Ls)) (kConst 4)) w) (kConst V.pieces)) a) (kConst A.winBound)) mi)
    (kConst A.winBound)) mo
  kAdd (kConst (1 + Fintype.card R.Reg * Fintype.card R.Reg))
    (kAdd (kMul (kMul q (kMul q q)) (kConst (2 * V.pieces)))
      (kAdd (kMul (kMul q (kMul q q)) (kConst (4 * (2 * (V.pieces * A.winBound))))) h))

/-- The tail index program computes the tail index of its inputs. -/
theorem kIdxTL_run (n : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (o a m : Program I ℕ IE NB) (v : I) :
    (A.kIdxTL n Ls o a m).run v =
      A.idxTL (n.run v) (Sel3.ofList (Ls.run v)) (o.run v) (a.run v) (m.run v) := by
  simp only [kIdxTL, kAdd_run, kMul_run, kDigit_run, Program.comp_run, lengthFramedList_run, constant_run]
  simp only [idxTL, Sel3.ofList, lineR, VerShared.testR, boxIdx, List.prod_cons, List.prod_nil,
    List.headD_cons, List.tail_cons]
  ring

/-- The removal index program computes the removal index of its inputs. -/
theorem kIdxRM_run (n g b : Program I ℕ IE NB) (Ls : Program I (List ℕ) IE NL) (w a mi mo : Program I ℕ IE NB)
    (v : I) :
    (A.kIdxRM n g b Ls w a mi mo).run v =
      A.idxRM (n.run v) (g.run v) (b.run v) (Sel3.ofList (Ls.run v)) (w.run v) (a.run v) (mi.run v) (mo.run v) := by
  simp only [kIdxRM, kAdd_run, kMul_run, kDigit_run, Program.comp_run, lengthFramedList_run, constant_run]
  simp only [idxRM, Sel3.ofList, lineR, VerShared.testR, tlR, boxIdx, List.prod_cons, List.prod_nil,
    List.headD_cons, List.tail_cons]
  ring

end Idx

/-- **The scheme of a three-cycle test as a program**, from its digits and the lengths of the halves. -/
def testTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2)
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let m0 := kDigit ms 0
  let W : Program _ ℕ IB NB := kConst A.winBound
  let i₁ := A.kIdxTL (nl.comp x0) LL (kDigit (xs.comp x0) 3) (kDigit (xs.comp x0) 4) (kMod m0 W)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := A.kIdxRM (nr.comp x0) g (kConst 0) LR (kConst 0) (kDigit (xs.comp x0) 4) (kMod m0 W)
    (kAdd (kMul (kDiv m0 W) (kConst (Fintype.card R.Reg))) (kDiv m0 W))
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [Fintype.card R.Reg * A.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  let valid := kAnd (kLt (kDigit xs 0) (kDigit xs 1)) (kAnd (kLt (kDigit xs 1) (kDigit xs 2))
    (kLt (kDigit xs 2) (kAdd nl nr)))
  kIf _ valid terms (constant _ _ [])

/-- The test terms program computes the test terms `testTermsD`. -/
theorem testTermsP_run (xs : List ℕ) (nl nr : ℕ) : (A.testTermsP).run (xs, (nl, nr)) = A.testTermsD nl nr xs := by
  simp only [testTermsP, kIf_run, kAnd_run, kLt_run, kDigit_run, kAdd_run, projectFirst_run, projectSecond_run,
    Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run, kFilterLt_run,
    kFilterGeSub_run, kList3_run, kIdxTL_run, kIdxRM_run, kMod_run, kDiv_run, kMul_run, filter_blt, filter_not_blt]
  unfold testTermsD
  rw [rangeTerms_eq_map]
  simp only [Bool.and_eq_true, Nat.blt_eq]
  by_cases hv : xs.getD 0 0 < xs.getD 1 0 ∧ xs.getD 1 0 < xs.getD 2 0 ∧ xs.getD 2 0 < nl + nr
  · rw [ite_eq_left hv, ite_eq_left hv]
    rfl
  · rw [ite_eq_right hv, ite_eq_right hv]

/-- **The scheme of a carried three-cycle state as a program**, from its digits and the lengths of the halves. -/
def tlTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kTake (kDigit xs 3) (kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2))
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let d := fun i => kDigit (xs.comp x0) i
  let i₁ := A.kIdxTL (nl.comp x0) LL (d 4) (d 5) (kDigit ms 0)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := A.kIdxRM (nr.comp x0) g (kConst 1) LR (kSub (kConst 3) (d 3)) (d 5) (kDigit ms 0) (d 6)
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [A.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  kIf _ (kCanon (kDigit xs 3) (kDigit xs 0) (kDigit xs 1) (kDigit xs 2) (kAdd nl nr)) terms (constant _ _ [])

/-- The tail terms program computes the tail terms `tlTermsD`. -/
theorem tlTermsP_run (xs : List ℕ) (nl nr : ℕ) : (A.tlTermsP).run (xs, (nl, nr)) = A.tlTermsD nl nr xs := by
  have hc := kCanon_run (I := List ℕ × (ℕ × ℕ)) (IE := tinBits) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 3)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 0) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 1)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 2)
    (kAdd ((projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))
      ((projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))) (xs, (nl, nr))
  simp only [kDigit_run, kAdd_run, projectFirst_run, projectSecond_run, Program.comp_run] at hc
  simp only [tlTermsP, kIf_run, kDigit_run, kAdd_run, projectFirst_run, projectSecond_run,
    Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run, kFilterLt_run,
    kFilterGeSub_run, kList3_run, kTake_run, kIdxTL_run, kIdxRM_run, kSub_run, kMul_run, filter_blt, filter_not_blt]
  unfold tlTermsD
  rw [rangeTerms_eq_map]
  by_cases hv : (selD xs 3).Canon (nl + nr)
  · rw [ite_eq_left (hc.mpr hv), ite_eq_left hv]
    rfl
  · rw [ite_eq_right (fun h => hv (hc.mp h)), ite_eq_right hv]

/-- **The scheme of a routing as a program**, from its digits and the lengths of the halves. -/
def rmTermsP : Program (List ℕ × (ℕ × ℕ)) (List Term) tinBits (listBitEncoding termBits) :=
  let xs : Program _ (List ℕ) tinBits NL := projectFirst NL (prodBitEncoding NB NB)
  let nl : Program _ ℕ tinBits NB := (projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let nr : Program _ ℕ tinBits NB := (projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB))
  let ps := kTake (kDigit xs 5) (kList3 (kDigit xs 0) (kDigit xs 1) (kDigit xs 2))
  let CB := prodBitEncoding tinBits (prodBitEncoding NL NL)
  let ctx : Program _ _ tinBits CB := (Program.identity tinBits).fanout ((kFilterLt ps nl).fanout (kFilterGeSub ps nl))
  let IB := prodBitEncoding NL CB
  let ms : Program _ (List ℕ) IB NL := projectFirst NL CB
  let x0 : Program _ _ IB tinBits := (projectFirst tinBits _).comp (projectSecond NL CB)
  let LL : Program _ (List ℕ) IB NL := (projectFirst NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let LR : Program _ (List ℕ) IB NL := (projectSecond NL NL).comp ((projectSecond tinBits _).comp (projectSecond NL CB))
  let d := fun i => kDigit (xs.comp x0) i
  let i₁ := A.kIdxRM (nl.comp x0) (d 3) (kConst 1) LL (kAdd (kLength LR) (d 6)) (d 7) (d 8) (kDigit ms 0)
  let g := kAdd (kAdd (kConst 1) (kMul (kDigit ms 1) (kConst (Fintype.card R.Reg)))) (kDigit ms 2)
  let i₂ := A.kIdxRM (nr.comp x0) g (d 4) LR (d 6) (d 7) (kDigit ms 0) (d 9)
  let inner : Program _ Term IB termBits := i₁.fanout ((kDigit ms 1).fanout ((kDigit ms 2).fanout i₂))
  let terms := (mapOver (constant CB (listBitEncoding NL)
    (boxList [A.winBound, Fintype.card R.Reg, Fintype.card R.Reg] id)) inner).comp ctx
  let valid := kAnd (kCanon (kDigit xs 5) (kDigit xs 0) (kDigit xs 1) (kDigit xs 2) (kAdd nl nr))
    (kAnd (kLt (kAdd (kDigit xs 5) (kDigit xs 6)) (kConst 4)) (kOr (kLt (kConst 0) (kDigit xs 4))
      (kEq (kDigit xs 6) (kConst 0))))
  kIf _ valid terms (constant _ _ [])

/-- The removal terms program computes the removal terms `rmTermsD`. -/
theorem rmTermsP_run (xs : List ℕ) (nl nr : ℕ) : (A.rmTermsP).run (xs, (nl, nr)) = A.rmTermsD nl nr xs := by
  have hc := kCanon_run (I := List ℕ × (ℕ × ℕ)) (IE := tinBits) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 5)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 0) (kDigit (projectFirst NL (prodBitEncoding NB NB)) 1)
    (kDigit (projectFirst NL (prodBitEncoding NB NB)) 2)
    (kAdd ((projectFirst NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))
      ((projectSecond NB NB).comp (projectSecond NL (prodBitEncoding NB NB)))) (xs, (nl, nr))
  simp only [kDigit_run, kAdd_run, projectFirst_run, projectSecond_run, Program.comp_run] at hc
  simp only [rmTermsP, kIf_run, kAnd_run, kOr_run, kLt_run, kEq_run, kDigit_run, kAdd_run, projectFirst_run,
    projectSecond_run, Program.comp_run, Program.fanout_run, mapOver_run, constant_run, Program.identity_run,
    kFilterLt_run, kFilterGeSub_run, kList3_run, kTake_run, kLength_run, kIdxRM_run, kMul_run, filter_blt,
    filter_not_blt]
  unfold rmTermsD
  rw [rangeTerms_eq_map]
  by_cases hv : (selD xs 5).Canon (nl + nr) ∧ (selD xs 5).k + xs.getD 6 0 ≤ 3 ∧ (xs.getD 4 0 = 0 → xs.getD 6 0 = 0)
  · have hk : (selD xs 5).k = xs.getD 5 0 := rfl
    rw [ite_eq_left hv, ite_eq_left (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      refine ⟨hc.mpr hv.1, by omega, ?_⟩
      by_cases hb : xs.getD 4 0 = 0
      · exact Or.inr (hv.2.2 hb)
      · exact Or.inl (Nat.pos_of_ne_zero hb))]
    rfl
  · rw [ite_eq_right hv, ite_eq_right (by
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]
      rintro ⟨h1, h2, h3⟩
      have hk : (selD xs 5).k = xs.getD 5 0 := rfl
      refine hv ⟨hc.mp h1, by omega, fun hb => ?_⟩
      rcases h3 with h3 | h3
      · omega
      · exact h3)]

/-- **The schemes of a join as a program** from the extra components of its children. -/
def schP : Program (List (ℕ × ℕ) × List (ℕ × ℕ)) (List (List Term)) (prodBitEncoding keyEBits keyEBits)
    (listBitEncoding (listBitEncoding termBits)) :=
  let XB := prodBitEncoding keyEBits keyEBits
  let TLL := listBitEncoding termBits
  let head := constant XB (listBitEncoding TLL) ([gramTerms R] ++ boxList (lineR R) (lineTermsD R))
  let T := blockP [2, V.pieces] ((A.testTermsP).comp lensP)
  let TL := blockP [4, 2, V.pieces, A.winBound] ((A.tlTermsP).comp lensP)
  let RM := blockP [1 + Fintype.card R.Reg * Fintype.card R.Reg, 2, 4, 4, V.pieces, A.winBound, A.winBound]
    ((A.rmTermsP).comp lensP)
  (appendFramedList TLL).comp (((appendFramedList TLL).comp (((appendFramedList TLL).comp (head.fanout T)).fanout
    TL)).fanout RM)

/-- **The schemes of a join are printed from the extra components of its children.** -/
theorem schP_run (e₁ e₂ : List (ℕ × ℕ)) : (A.schP).run (e₁, e₂) = A.schOf e₁.length e₂.length := by
  simp only [schP, Program.comp_run, Program.fanout_run, appendFramedList_run, constant_run, blockP_run,
    lensP_run, testTermsP_run, tlTermsP_run, rmTermsP_run]
  rfl

/-- **The key system as an extension of the fold** (Section 15): the extra component of a node is the
code of its member and the list of `(piece, class code)` of its positions; the schemes of a join are printed from the
lengths of the halves (`schP_run`), its test codes from the pieces and class codes of its positions
(`VerShared.testsProgram_run`); a join has no derived tables, the member of its left child and the concatenated
positions. -/
def keyExtAt : FoldExt (recPres L) where
  E := ℕ × List (ℕ × ℕ)
  bits := keyMBits
  dflt := (0, [])
  schP := (A.schP).comp listsProgram
  testsProgram := (V.testsProgram).comp listsProgram
  postP := (constant _ _ []).fanout
    (((projectFirst NB keyEBits).comp ((projectFirst keyMBits keyMBits).comp ((projectFirst _ NB).comp
      (projectFirst _ _)))).fanout ((appendFramedList (prodBitEncoding NB NB)).comp
        (listsProgram.comp ((projectFirst _ NB).comp (projectFirst _ _)))))

/-- The post-processing of the key extension at members returns no output and the first member index with the
concatenated leaf lists. -/
theorem keyExtAt_postP (m₁ m₂ : ℕ) (l₁ l₂ : List (ℕ × ℕ)) (k : ℕ) (T : Tab (recPres L).K) :
    (A.keyExtAt).postP.run ((((m₁, l₁), (m₂, l₂)), k), T) = ([], (m₁, l₁ ++ l₂)) := by
  simp [keyExtAt]

end PhaseAction

end SymPlGH.Evaluation.Odd.Record
