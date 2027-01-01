module

public import SymPlGH.Paper.OddMomentSharp.E.Assembly
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.Paper.OddMomentSharp.E.Numbers
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertSound

/-!
# Theorem 43.9: shapes of the certificates of a nonzero moment at an odd degree

The certificates of the branch of a nonzero moment at an odd degree are the shapes of the ordinary rows at the least
period `T = powPeriod c` of a choice with unit diagonal (`ordinaryRowsPow`): their palette, literal sizes and native
reads are those of the synchronised power at `T`, of order `m = powOrder c` (`m'^{n_cop}` with `n_cop = 4`, or `6`
when `3 ∣ T`). With the size bound `ordSizePow c`, the norm of the shapes of the counted pair theorem at the integers
of the theorem (`paperPrm c`: one generator of dimension `m`, no numbering, the prescribed length
`l_pre = 3 · 5 · 2 ^ n_rep`, `n_rep = 3 ^ (φ(T) m⁴)`), the branch is sound and complete
(`oddMoment_branchSoundB`, `oddMoment_branchCompleteB`; together `oddMoment_soundComplete`).

The shape given at a code has the numbers of the proof of Theorem 43.9 (`oddMoment_shapes_numbers`): at most four
remainders, the unit among them; at most `ϱ ≤ (4 m n_Z)²` listed maps besides the identities; comparisons of at most
two standard strings of at most `n_cmp = 3` exchangeable wires. The integers of the shapes are within the function of
the theorem `oddMomentShapeBound T m βpaper` (`oddMoment_integers`): the representatives `n_rep` and their length
`l_rep = 5 · 2 ^ n_rep`, the prescribed length `l_pre`, the exchangeable letters within `1 + n_Z + n_Z²`, the four
remainders of dimension at most `m n_Z`, `ϱ`, the stable length `len_(ϱ+β)` and `n_cmp = 3`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Algorithm.Language
open SymPlGH.Paper.OddMomentBounds
open SymPlGH.Assembly (EdgeProblem)

/-- **The ordinary rows at the least period**: the specification of the shapes of a nonzero moment at an odd degree,
with the palette, literal sizes and native reads of the synchronised power at the least period `powPeriod c`. -/
def ordinaryRowsPow : BranchSpec :=
  rowsSpec (OrdPal.ordDataAt OrdPal.PeriodFn.least (OrdPal.ordMoreAt OrdPal.PeriodFn.least) (OrdPal.ordMore_computableAt OrdPal.PeriodFn.least))

/-- **The integers of Theorem 43.9** at the least period `T = powPeriod c` and the order `m = powOrder c`. -/
abbrev powParams (c : SheetCode) : PairInts := paperPrmAt OrdPal.PeriodFn.least c

/-- The period of the palette at the least period is `powPeriod c`. -/
theorem powPal_ordL (c : SheetCode) : OrdPal.ordLAt OrdPal.PeriodFn.least c = powPeriod c := OrdPal.PeriodFn.least_per c

/-- The literal size of the palette at the least period is the order `powOrder c` of the power. -/
theorem powPal_qOf (c : SheetCode) : OrdPal.qOfAt OrdPal.PeriodFn.least c = powOrder c := by
  rw [OrdPal.qOfAt, OrdPal.ordDegAt, powPal_ordL]; rfl

/-- The integers are `(1, m, 1, l_pre, cnt, litN, extraN)` at `T = powPeriod c` and `m = powOrder c`. -/
theorem powParams_eq (c : SheetCode) : powParams c = paperInts (powPeriod c) (powOrder c)
    (paperCntAt OrdPal.PeriodFn.least c) (OrdPal.ordLitNAt OrdPal.PeriodFn.least c) (paperExtraNAt OrdPal.PeriodFn.least c) := by
  rw [powParams, paperPrmAt, powPal_ordL, powPal_qOf]

/-- **The size bound of Theorem 43.9**: the norm of the shapes of the counted pair theorem at the integers of the
theorem, the stable index bounded by `ϱ + β`. -/
def ordSizePow (c : SheetCode) : ℕ := pairNormAtIdx paperIdx (powParams c)

/-- **The size bound is computable.** -/
theorem ordSizePow_computable : Computable ordSizePow := pairNormAtIdx_paperPrm_computableAt OrdPal.PeriodFn.least

/-- **The bounded specification of the branch of a nonzero moment at an odd degree**: the ordinary rows at the least
period with the size bound of Theorem 43.9. -/
def oddMomentSpec : BoundedSpec := ofBranchSpec ordinaryRowsPow ordSizePow ordSizePow_computable

/-- **Soundness** (Theorem 43.4 for these certificates): a valid shape with a true sentence gives FRT. -/
theorem oddMoment_branchSoundB : BranchSoundB (fun _ => oddMomentSpec) .ordinaryOdd :=
  branchSoundB_of rfl (OrdPal.ordOdd_branchSound_moreAt OrdPal.PeriodFn.least (fun _ => ordinaryRowsPow) rfl)

/-- **Completeness at the size bound of Theorem 43.9**: at every code of the branch denoting a sheet at FRT, some
valid shape of size at most `ordSizePow c` has, completed, a true sentence. -/
theorem oddMoment_branchCompleteB : BranchCompleteB (fun _ => oddMomentSpec) .ordinaryOdd :=
  ordinaryOdd_branchCompleteB_paperPrmAt OrdPal.PeriodFn.least (sps := fun _ => ordinaryRowsPow) rfl rfl

/-- **Theorem 43.9** (with Theorem 43.4): the certificates of a nonzero moment at an odd degree, at the least period,
are sound, and complete at the computable size bound `ordSizePow`. -/
theorem oddMoment_soundComplete :
    BranchSoundB (fun _ => oddMomentSpec) .ordinaryOdd ∧ BranchCompleteB (fun _ => oddMomentSpec) .ordinaryOdd :=
  ⟨oddMoment_branchSoundB, oddMoment_branchCompleteB⟩

/-- **The shape of Theorem 43.9 has the printed numbers**: at every code of the branch denoting a sheet at FRT, a
valid shape of size at most `ordSizePow c` whose completion has a true sentence, with at most four remainders (the
unit among them), at most `(4 m n_Z)²` listed maps, `m = powOrder c`, and comparisons whose rows of blocks end at at
most two remainders with at most `n_cmp = 3` letters. -/
theorem oddMoment_shapes_numbers (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd)
    (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ ordSizePow c ∧ ordinaryRowsPow.valid c s.fillUniv = true ∧
      (s.fillUniv.compileV (ordinaryRowsPow.tests c s.fillUniv)).Holds (envOf L) ∧
      ShapeNumbers s remCount (rhoBound (powOrder c)) cmpWires := by
  obtain ⟨s, hn, hv, hh, hnum⟩ := detector_shapesPrinted.{1, 0} (sps := fun _ => ordinaryRowsPow) .ordinaryOdd
    (pairNormAtIdx paperIdx) (pairBndAtIdx paperIdx) powParams pairShapeDataPrinted_paperIdx
    (ordinaryOdd_detectorSupply_paperPrmAt OrdPal.PeriodFn.least rfl) c S L hb hd hS hF hL
  have hm : 1 ≤ powOrder c := le_trans (by norm_num) (two_le_powOrder hb hd hS)
  have e : powParams c = (1, powOrder c, 1, _) := (powParams_eq c).trans rfl
  rw [e] at hnum
  refine ⟨s, hn, hv, hh, hnum.mono (le_of_eq (by simp [remCount])) ?_⟩
  simpa only [remCount, show 2 * 2 ^ 1 = 4 from rfl] using
    listedBound_le_rhoBound (p := powOrder c) (k := 1) le_rfl hm

/-- **The integers of the shapes of Theorem 43.9 are within the function of the theorem**: at `T = powPeriod c` and
`m = powOrder c ≥ 1`, the representatives `n_rep`, their length `l_rep`, the prescribed length `l_pre`, the exchangeable
letters (within `1 + n_Z + n_Z²`), the four remainders and their dimension bound (within `m n_Z`), the stable index
`ϱ + β`, `ϱ`, the stable length `len_(ϱ+β)` and `n_cmp = 3` are at most `oddMomentShapeBound T m β`, `β` the depth of
the tree of Lemma 43.8, and so at most its value at the first empty level `βpaper = β + 1`. -/
theorem oddMoment_integers (c : SheetCode) (hm : 1 ≤ powOrder c) :
    let x := squareDims (powParams c)
    let A := paperIdx (powParams c).skel
    let B := oddMomentShapeBound (powPeriod c) (powOrder c) (oddMomentβ (powPeriod c) (powOrder c))
    (repCount (powPeriod c) (powOrder c) ≤ B ∧ repLen (powPeriod c) (powOrder c) ≤ B ∧ x.2.2.2.2.1 ≤ B ∧
      dDl x.1 x.2.2.1 ≤ exwDim (powOrder c) ∧ exwDim (powOrder c) ≤ B ∧
      2 ^ x.1 * 2 = remCount ∧ remCount ≤ B ∧
      dRm x.1 x.2.1 x.2.2.1 x.2.2.2.1 ≤ remDim (powOrder c) ∧ remDim (powOrder c) ≤ B ∧
      A = rhoBound (powOrder c) + oddMomentβ (powPeriod c) (powOrder c) ∧ rhoBound (powOrder c) ≤ B ∧
      dM x.1 x.2.2.2.2.1 A = oddMomentLen (preLen (powPeriod c) (powOrder c))
        (rhoBound (powOrder c) + oddMomentβ (powPeriod c) (powOrder c)) ∧ dM x.1 x.2.2.2.2.1 A ≤ B ∧
      cmpLen x.1 = cmpWires ∧ cmpWires ≤ B) ∧
    B ≤ oddMomentShapeBound (powPeriod c) (powOrder c) (βpaper (powPeriod c) (powOrder c)) := by
  intro x A B
  have h := le_oddMomentShapeBound_paper (T := powPeriod c) hm (paperCntAt OrdPal.PeriodFn.least c) (OrdPal.ordLitNAt OrdPal.PeriodFn.least c)
    (paperExtraNAt OrdPal.PeriodFn.least c)
  rw [← powParams_eq c] at h
  exact ⟨h, le_oddMomentShapeBound_βpaper _ _⟩

end SymPlGH.Paper.OddMomentSharp
