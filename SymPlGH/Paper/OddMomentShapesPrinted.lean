module

public import SymPlGH.Paper.OddMomentShapesDetectorQ
public import SymPlGH.Paper.OddMomentShapesPointSupply
public import SymPlGH.Paper.OddMomentSharp.E.Assembly
public import SymPlGH.Paper.OddMomentSharp.E.Theorem

/-!
# Theorem 43.9 (shapes) at the period of Section 43.1

The period `ℓ = ordL c = 2 n_tor(b)` is computed from the code, and `m' = qOf c` is the order of the Hadamard factor
of the power at it. With `n_rep = 3^(φ(ℓ) m'⁴)`, `ℓ_rep = 5 · 2^n_rep`, `ℓ_pre = 3 ℓ_rep`, `n_Z = 2 m'²`,
`n_rk' = (4 m' n_Z)²` (the display before Theorem 43.9), `G(λ) = 4 (λ + 4) + 3 ℓ_pre + 2 λ`, the lengths `len_j` for `G` of the
stable-interval lemma and `β'` the height of its tree formed with `n_rk'` and `n'_var = 2 (1 + n_Z + n_Z²)²`, the branch of a
nonzero moment at an odd degree has, at every code denoting a sheet of finite type, a valid shape of size at most the
computable bound `pairNormAtIdx paperIdx (paperPrm c)` whose completion has a true sentence, and the shape has the
printed numbers.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Algorithm.Language SymPlGH.Paper.OddMomentBounds
open SymPlGH.Assembly (EdgeProblem)

/-- **The shapes at the period of Section 43.1 with their dimensions and strings**: at every code of the branch of
a nonzero moment at an odd degree denoting a sheet of finite type, a valid shape of size at most
`pairNormAtIdx paperIdx (paperPrm c)` whose completion has a true sentence, with a numbering of dimension at most
one, at most four remainders, the exchangeable letters of dimension at most `1 + n_Z + n_Z²`, the remainders of
dimension at most `m' n_Z`, comparisons of at most two standard strings of at most three exchangeable wires, at most
`n_rk'` listed maps, and the strings of the listed maps and of the cups and further tensors of length at most
`len_{n_rk' + β'}`. -/
theorem oddMoment_shapes_dimsAt (c : SheetCode) (S : EdgeProblem) (L : List ℝ) (hb : branchOf c = .ordinaryOdd)
    (hd : Denotes c S) (hS : S.IsSheet) (hF : S.FRT) (hL : Described c S L) :
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx paperIdx (paperPrmAt pf c) ∧
      (rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))).tests c s.fillUniv)).Holds (envOf L) ∧
      s.kdim ≤ 1 ∧ s.nrem + 1 ≤ remCount ∧
      (∀ g < 2, s.dim g ≤ exwDim (qOfAt pf c)) ∧ (∀ g, 2 ≤ g → s.dim g ≤ remDim (qOfAt pf c)) ∧
      CmpRows s cmpWires ∧ s.bmaps.length ≤ rhoBound (qOfAt pf c) ∧
      (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤
        oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c))) ∧
      (∀ x ∈ s.symGens,
        tokLen x.1 ≤ oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c)) ∧
        tokLen x.2.1 ≤ oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c))) := by
  obtain ⟨s, hn, hv, hh, hnum, hdims⟩ := detector_shapesWords.{1, 0}
    (sps := fun _ => rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) .ordinaryOdd paperIdx (paperPrmAt pf)
    pairShapeDataWords_paperIdx (ordinaryOdd_detectorSupply_paperPrmAt pf rfl) c S L hb hd hS hF hL
  have hm : 1 ≤ qOfAt pf c := by
    have h2 := two_le_powOrder hb hd hS
    have hn : nCls c ≠ 0 := fun h0 => by simp [powOrder, h0] at h2
    exact Nat.one_le_iff_ne_zero.2 (by unfold qOfAt; exact pow_ne_zero _ hn)
  have hm2 : 1 ≤ qOfAt pf c * qOfAt pf c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hidx : paperIdx (paperPrmAt pf c).skel = rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c) :=
    paperIdx_paperInts hm _ _ _
  obtain ⟨hkd, h0, h2, hbw, hsw⟩ := hdims
  obtain ⟨hr, hbm, hcm⟩ := hnum
  have e1 : (paperPrmAt pf c).1 = 1 := rfl
  have e2 : (paperPrmAt pf c).2.1 = qOfAt pf c := rfl
  have e3 : (paperPrmAt pf c).2.2.1 = 1 := rfl
  have e4 : (paperPrmAt pf c).2.2.2.1 = preLen (ordLAt pf c) (qOfAt pf c) := rfl
  simp only [e1, e2, e3] at hbm hcm hkd
  rw [hidx] at hbw hsw
  simp only [e1, e4, dM_one] at hbw hsw
  simp only [e1, e2, max_eq_right hm2] at h0
  simp only [e1, e2, e3, max_eq_right hm, max_eq_right hm2] at h2
  refine ⟨s, hn, hv, hh, hkd, hr.trans (le_of_eq (by rw [e1]; rfl)), fun g hg =>
    (h0 g hg).trans (dDl_one_le_exwDim _), fun g hg => (h2 g hg).trans (dRm_one_le_remDim hm), hcm,
    hbm.trans ?_, hbw, hsw⟩
  simpa only [remCount, show 2 * 2 ^ 1 = 4 from rfl] using
    listedBound_le_rhoBound (p := qOfAt pf c) (k := 1) le_rfl hm

/-- **Theorem 43.9 (shapes)**, at the period `ℓ = ordLAt pf c` of a period function `pf` and the order
`m' = qOfAt pf c` of the Hadamard factor of the power. The size bound `c ↦ pairNormAtIdx paperIdx (paperPrmAt pf c)` is a
computable function of the code. At every code of a nonbipartite twinned Hadamard matrix whose Hadamard factor has order at least two, with a
nonzero moment at an odd degree (the branch `ordinaryOdd`), denoting a sheet of finite type, some valid shape of a
certificate of this case of size at most the value of the function has, completed, a true sentence; and the shape can
be taken with no numbering (`s.kdim = 1`); with at most `n_rep` representatives, on strings of length at most
`ℓ_rep` (the leaves of its layout); with an exchangeable wire of dimension at most `1 + n_Z + n_Z²`; with at most four
remainders, each of dimension at most `m' n_Z`; with comparisons into at most two standard strings of at most three
exchangeable wires each; and with at most `n_rk'` listed maps besides the identities, the strings of the listed maps
and of the further tensors having length at most `len_{n_rk' + β'}`. -/
theorem theorem_43_9At :
    Computable (fun c => pairNormAtIdx paperIdx (paperPrmAt pf c)) ∧
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .ordinaryOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L →
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx paperIdx (paperPrmAt pf c) ∧
      (rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))).tests c s.fillUniv)).Holds (envOf L) ∧
      s.kdim = 1 ∧
      LeafBound (repCount (ordLAt pf c) (qOfAt pf c)) (repLen (ordLAt pf c) (qOfAt pf c)) s ∧
      (∀ g < 2, s.dim g ≤ exwDim (qOfAt pf c)) ∧
      s.nrem + 1 ≤ remCount ∧ (∀ g, 2 ≤ g → s.dim g ≤ remDim (qOfAt pf c)) ∧
      CmpRows s cmpWires ∧ s.bmaps.length ≤ rhoBound (qOfAt pf c) ∧
      (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤
        oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c))) ∧
      (∀ x ∈ s.symGens,
        tokLen x.1 ≤ oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c)) ∧
        tokLen x.2.1 ≤ oddMomentLen (preLen (ordLAt pf c) (qOfAt pf c)) (rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c))) := by
  refine ⟨pairNormAtIdx_paperPrm_computableAt pf, fun c S L hb hd hS hF hL => ?_⟩
  obtain ⟨s, hn, hv, hh, hnum, hdims, hkpos, hQ⟩ := detector_shapesWordsQ.{1, 0}
    (sps := fun _ => rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) .ordinaryOdd paperIdx (paperPrmAt pf)
    (fun c => LeafBound (paperDAt pf c) (2 ^ paperDAt pf c * 5))
    pairShapeDataWords_paperIdx (ordinaryOdd_detectorSupply_paperPrmQAt pf rfl) c S L hb hd hS hF hL
  have hm : 1 ≤ qOfAt pf c := by
    have h2 := two_le_powOrder hb hd hS
    have hn : nCls c ≠ 0 := fun h0 => by simp [powOrder, h0] at h2
    exact Nat.one_le_iff_ne_zero.2 (by unfold qOfAt; exact pow_ne_zero _ hn)
  have hm2 : 1 ≤ qOfAt pf c * qOfAt pf c := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hidx : paperIdx (paperPrmAt pf c).skel = rhoBound (qOfAt pf c) + oddMomentβ (ordLAt pf c) (qOfAt pf c) :=
    paperIdx_paperInts hm _ _ _
  obtain ⟨hkd, h0, h2, hbw, hsw⟩ := hdims
  obtain ⟨hr, hbm, hcm⟩ := hnum
  have e1 : (paperPrmAt pf c).1 = 1 := rfl
  have e2 : (paperPrmAt pf c).2.1 = qOfAt pf c := rfl
  have e3 : (paperPrmAt pf c).2.2.1 = 1 := rfl
  have e4 : (paperPrmAt pf c).2.2.2.1 = preLen (ordLAt pf c) (qOfAt pf c) := rfl
  simp only [e1, e2, e3] at hbm hcm hkd
  rw [hidx] at hbw hsw
  simp only [e1, e4, dM_one] at hbw hsw
  simp only [e1, e2, max_eq_right hm2] at h0
  simp only [e1, e2, e3, max_eq_right hm, max_eq_right hm2] at h2
  have hrep : 2 ^ paperDAt pf c * 5 = repLen (ordLAt pf c) (qOfAt pf c) := by
    unfold repLen givenLen paperDAt; ring
  refine ⟨s, hn, hv, hh, le_antisymm hkd hkpos, hrep ▸ hQ, fun g hg => (h0 g hg).trans (dDl_one_le_exwDim _),
    hr.trans (le_of_eq (by rw [e1]; rfl)), fun g hg => (h2 g hg).trans (dRm_one_le_remDim hm), hcm,
    hbm.trans ?_, hbw, hsw⟩
  simpa only [remCount, show 2 * 2 ^ 1 = 4 from rfl] using
    listedBound_le_rhoBound (p := qOfAt pf c) (k := 1) le_rfl hm

/-- **Theorem 43.9 (shapes)** at the period `ℓ = ordL c = 2 n_tor(b)` of the procedure (`theorem_43_9At` at
`codePeriod`). -/
theorem theorem_43_9_core :
    Computable (fun c => pairNormAtIdx paperIdx (paperPrm c)) ∧
    ∀ (c : SheetCode) (S : EdgeProblem) (L : List ℝ), branchOf c = .ordinaryOdd → Denotes c S → S.IsSheet →
      S.FRT → Described c S L →
    ∃ s : Shape, tyNorm Prog.shapeT s ≤ pairNormAtIdx paperIdx (paperPrm c) ∧
      (rowsSpec (ordData ordMore ordMore_computable)).valid c s.fillUniv = true ∧
      (s.fillUniv.compileV ((rowsSpec (ordData ordMore ordMore_computable)).tests c s.fillUniv)).Holds (envOf L) ∧
      s.kdim = 1 ∧
      LeafBound (repCount (ordL c) (qOf c)) (repLen (ordL c) (qOf c)) s ∧
      (∀ g < 2, s.dim g ≤ exwDim (qOf c)) ∧
      s.nrem + 1 ≤ remCount ∧ (∀ g, 2 ≤ g → s.dim g ≤ remDim (qOf c)) ∧
      CmpRows s cmpWires ∧ s.bmaps.length ≤ rhoBound (qOf c) ∧
      (∀ x ∈ s.bmaps, tokLen x.2.2.1 ≤
        oddMomentLen (preLen (ordL c) (qOf c)) (rhoBound (qOf c) + oddMomentβ (ordL c) (qOf c))) ∧
      (∀ x ∈ s.symGens,
        tokLen x.1 ≤ oddMomentLen (preLen (ordL c) (qOf c)) (rhoBound (qOf c) + oddMomentβ (ordL c) (qOf c)) ∧
        tokLen x.2.1 ≤ oddMomentLen (preLen (ordL c) (qOf c)) (rhoBound (qOf c) + oddMomentβ (ordL c) (qOf c))) :=
  theorem_43_9At SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

end SymPlGH.Paper.OddMomentSharp
