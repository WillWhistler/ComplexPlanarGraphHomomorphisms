module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumAsm
public import SymPlGH.Paper.Section44RepresentativeDepth
public import SymPlGH.Paper.Section44PrintedRows

/-!
# The cutoff of the grading of Theorem 44.4 at the printed value (Table 45.bounds, row 19)

The relations of Step 4 of the proof of Theorem 44.4 are taken up to the cutoff
`ℓ_cut = max{4, (ℓ_pre + 2)(2ν_num − 1)}` (row 19). The original generators of the decoding are
words of the codes of a column and of a row of the column table; with representatives and leaves of
at most `U ≥ 2` letters their cut paths have at most `U` letters at the source and `2U + 2` at the
target, so `3U + 2` in all (`cutGens_len_of`), and the vanishing across distinct reduced strings
needs only `(3U + 2)(2m − 1) ≤ ℓ`, `m` the number of simple units.

* `cutGens_len_of`, `cutGens_len_printed`: the words of the original generators have at most
  `3U + 2` letters in all, and `3u + 2` at the representative bound `u = 2^N w` of the integers;
* `hvan_cutTab_of`, `hlenA_cutTab_of`, `leaves_decMaps_cutTab_of`, `skelSupply_cutTab_of`: the
  hypotheses of the completion at the cut table, and its listed data, at a cutoff `ℓ ≥ (3U + 2)(2m − 1)`;
* `skelSupply_cutTab_printed`: the same at `U = u`;
* `skelSupply_cutTab_half`: the same at `U = 2^N w'` when the leaf bound is `2w'` and the
  representatives have depth `< N` (Section44RepresentativeDepth);
* `printedCutoff`, `le_printedCutoff`: the cutoff `max{4, (3u + 2)(2k − 1)}` satisfies the premise for
  `m ≤ k`;
* `oddTableN_candidate`, `three_oddTableU_candidate`, `printedCutoff_candidate`: at `n′ = n⁴`, period
  `2δ` and leaf bound `3δ`, the tuple bound is `n_rep`, `3u = ℓ_pre`, and the cutoff is the printed
  `ℓ_cut` of row 19.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### The printed cutoff -/

/-- **The cutoff of row 19** at the representative bound `u` and the number `k` of components:
`max{4, (3u + 2)(2k − 1)}`. -/
def printedCutoff (u k : ℕ) : ℕ := max 4 ((3 * u + 2) * (2 * k - 1))

theorem four_le_printedCutoff (u k : ℕ) : 4 ≤ printedCutoff u k := le_max_left _ _

/-- **The printed cutoff satisfies the premise of the vanishing** at `m ≤ k` simple units. -/
theorem le_printedCutoff {u m k : ℕ} (hmk : m ≤ k) : (3 * u + 2) * (2 * m - 1) ≤ printedCutoff u k :=
  le_max_of_le_right (Nat.mul_le_mul (le_refl _) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hmk) 1))

/-- **The tuple bound at the candidate is `n_rep`** (Table 45.bounds, row 17): at `n′ = n⁴` and the
period `2δ`, `(n′!)² 2^{ν_num} 3^{4n′φ(2δ)n_mat²}`. -/
theorem oddTableN_candidate (n δ : ℕ) :
    oddTableN (oddTableQ n (2 * δ)) (2 * δ) = SymPlGH.Paper.PrintedRows.nRep n δ := by
  simp only [oddTableN, SymPlGH.Paper.PrintedRows.nRep, factF_eq, phiC_eq]
  rfl

/-- **The prescribed length at the candidate** (Table 45.bounds, row 19): `3 · 2^{n_rep} (3δ) = ℓ_pre`. -/
theorem three_oddTableU_candidate (n δ : ℕ) :
    3 * oddTableU (oddTableQ n (2 * δ)) (2 * δ) (3 * δ) = SymPlGH.Paper.PrintedRows.lPre n δ := by
  rw [oddTableU, oddTableN_candidate, SymPlGH.Paper.PrintedRows.lPre]
  ring

/-- **The cutoff at the candidate is the printed `ℓ_cut`** (Table 45.bounds, row 19): at `n′ = n⁴`, the
period `2δ`, the leaf bound `3δ` and `k = ν_num` components, `max{4, (3u + 2)(2k − 1)} = ℓ_cut`. -/
theorem printedCutoff_candidate (n δ : ℕ) :
    printedCutoff (oddTableU (oddTableQ n (2 * δ)) (2 * δ) (3 * δ)) (oddTableK (oddTableQ n (2 * δ))) =
      SymPlGH.Paper.PrintedRows.lCut n δ := by
  rw [printedCutoff, three_oddTableU_candidate]
  rfl

/-! ### The words of the original generators at a bound `U` -/

section Len

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)

local notation "LL" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "UU" => oddTableU (oddTableQ (Prod.fst x) (Prod.fst (Prod.snd x))) (Prod.fst (Prod.snd x))
  (Prod.fst (Prod.snd (Prod.snd x)))

/-- **The codes of a column have at most `U` letters** when the words of the representatives do. -/
theorem length_colsOf_getD_of {U : ℕ} (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (q : ℕ) :
    (((LL).colsOf RT).getD q ([], 0)).1.length ≤ U := by
  by_cases hq : q < ((LL).colsOf RT).length
  · rw [List.getD_eq_getElem _ _ hq]
    rcases CarrierLetters.col_mem RT _ (List.getElem_mem hq) with h | ⟨r, hr, h⟩
    · rw [h]
      exact Nat.zero_le _
    · rw [h, CarrierLetters.codes_eq, List.length_map]
      exact hrep r hr
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

/-- **The codes of a column of the table have at most `U` letters** when the words of the
representatives do. -/
theorem length_of_mem_colsOf_of {U : ℕ} (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) {a : List ℕ × FM}
    (ha : a ∈ (LL).colsOf RT) : a.1.length ≤ U := by
  rcases CarrierLetters.col_mem RT _ ha with h | ⟨r, hr, h⟩
  · rw [h]
    exact Nat.zero_le _
  · rw [h, CarrierLetters.codes_eq, List.length_map]
    exact hrep r hr

/-- **The cut paths of the column words of a layout of the table** have at most `U + 1` letters. -/
theorem length_flatW_of_mem_layColsC_of {U : ℕ} (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) {N k : ℕ}
    {y : ℕ × List ℕ} (hy : y ∈ layColsC N k ((LL).colsOf RT)) :
    (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length ≤ U + 1 := by
  obtain ⟨j, hj, rfl⟩ := exists_of_mem_layColsC hy
  dsimp only
  have h1 := length_of_mem_colsOf_of Od G₀ e R D z Gs gc inp I UB hz hO2 RT hrep (List.getElem_mem hj)
  have h2 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).colsOf RT)[j].1
  omega

/-- **The codes of a row have at most `2U + 2` letters** when the words of the representatives and
the leaves have at most `U`. -/
theorem length_rowCodes_of {U : ℕ} (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U)
    (dd : RowD) : (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd).length ≤ 2 * U + 2 := by
  have hcol := length_colsOf_getD_of Od G₀ e R D z Gs gc inp I UB hz hO2 RT hrep
  rcases dd with _ | ⟨a, b⟩ | ⟨y, a⟩ | l
  · simp [rowCodes]
  · simp only [rowCodes, List.length_append]
    have h1 := hcol a
    have h2 := hcol b
    omega
  · simp only [rowCodes, List.length_cons, List.length_append, List.length_nil]
    have h1 := hcol a
    omega
  · simp only [rowCodes, List.length_map]
    have h1 := I.leaf_len (some (leafRowOf I.cc l))
    omega

/-- **The words of the original generators of the decoding have at most `3U + 2` letters in all**
(Theorem 44.4, Step 4; Table 45.bounds, row 19): at most `U` at the source and `2U + 2` at the
target, when `U ≥ 2` bounds the words of the representatives and the leaves; the cups have `1` and
`2` letters. -/
theorem cutGens_len_of {U : ℕ} (hU2 : 2 ≤ U) (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U)
    (hk : 0 < F.k) : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT,
    max 1 (Cut.flatW (rnest og.lx)).length + max 1 (Cut.flatW (rnest og.ly)).length ≤ 3 * U + 2 := by
  have hcol := length_colsOf_getD_of Od G₀ e R D z Gs gc inp I UB hz hO2 RT hrep
  have hrow := length_rowCodes_of Od G₀ e R D z Gs gc inp I UB hz hO2 RT hrep hwU
  intro og hog
  rcases List.mem_append.1 hog with hog | hog
  · obtain ⟨dd, -, hog⟩ := List.mem_flatMap.1 hog
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hog
    obtain ⟨hlx, hly, -⟩ := ogAt_spec Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk dd j
    have h1 := (congrArg (fun t => max 1 (Cut.flatW (rnest t)).length) hlx).le.trans
      (max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z _)
    have h2 := (congrArg (fun t => max 1 (Cut.flatW (rnest t)).length) hly).le.trans
      (max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z _)
    have h3 := hcol ((((LL).flatTab RT hk).rowT dd j).2)
    have h4 := hrow dd
    have h5 : max 1 (((LL).colsOf RT).getD (((LL).flatTab RT hk).rowT dd j).2 ([], 0)).1.length ≤ U :=
      max_le (by omega) h3
    have h6 : max 1 (rowCodes I.cc (LL).cL ((LL).colsOf RT) dd).length ≤ 2 * U + 2 := by omega
    omega
  · have hcup : ∀ b, max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx)).length +
        max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly)).length ≤ 3 * U + 2 := by
      intro b
      have h1 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).codes [])
      have h2 := max_flatW_carrierWord_le (tcSymReal Od G₀ e) R D z ((LL).codes [b, !b])
      simp only [CarrierLetters.codes_eq, List.map_nil, List.map_cons, List.length_nil, List.length_cons] at h1 h2
      have h1' : max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).lx)).length ≤ 1 := h1
      have h2' : max 1 (Cut.flatW (rnest (ogCup Od G₀ e R D z Gs gc inp I UB hz hO2 b).ly)).length ≤ 2 := h2
      omega
    rcases List.mem_cons.1 hog with rfl | hog
    · exact hcup false
    · rw [List.mem_singleton.1 hog]
      exact hcup true

/-- **The words of the original generators have at most `3u + 2` letters in all** at the
representative bound `u = 2^N w` of the integers (Table 45.bounds, row 19). -/
theorem cutGens_len_printed (hk : 0 < F.k) : ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT,
    max 1 (Cut.flatW (rnest og.lx)).length + max 1 (Cut.flatW (rnest og.ly)).length ≤ 3 * UU + 2 :=
  cutGens_len_of Od G₀ e R D z Gs gc inp I UB hz hO2 RT (I.two_le.trans (le_oddTableU (x := x)))
    (fun _ hr => wd_length_rep Od G₀ I RT hr) (le_oddTableU (x := x)) hk

end Len

/-! ### The listed data at the cut table at a cutoff `(3U + 2)(2m − 1)` -/

section Asm


variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (Us : UnitSplit (naturalDagger Od.Xs))
  (τ : (naturalDagger Od.Xs).toComplexDagger.RowState (𝟙_ (NaturalCat Od.Xs)))
  (org : Fin Us.m → Fin Us.m) (horg : ∀ a, (fullGraph I.W.toLetterData Us).Reachable a (org a))
  (hfix : ∀ a, org (org a) = org a)
  [DecidablePred fun t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix) =>
    NZc I.W.toLetterData Us τ org horg hfix t]
  (eJ : inp.ι ≃ {t // NZc I.W.toLetterData Us τ org horg hfix t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) (eJ y).1 ≅
    natLetter Od G₀ e R D z (natCarrier I) (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org
      horg hfix))) (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc I.W.toLetterData Us τ org horg hfix t → 𝟙 (LcN Od G₀ e R D z Gs gc inp (natCarrier I)
    (allBridges I.W.toLetterData Us τ org horg hfix) t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
      (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)) (natCarrierIso I) (natCarrierIso_unitary I)) .inl
      (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp (fun b => I.Gw.obj (I.D.letter b))
        (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix))) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))

local notation "TT" => cutTab Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
  (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I)
  (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG
local notation "HC" => cutTabCutIns Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
  (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I)
  (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG
local notation "UBa" => allBridges I.W.toLetterData Us τ org horg hfix
local notation "UU" => oddTableU (oddTableQ (Prod.fst x) (Prod.fst (Prod.snd x))) (Prod.fst (Prod.snd x))
  (Prod.fst (Prod.snd (Prod.snd x)))


variable (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
    (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))).length)
  (RT : I.RealTable)

/-- **The blocks of the original generators of the decoding vanish across distinct reduced strings**
(Theorem 44.4, Step 4): the original generators are realized maps of words of at most `3U + 2` letters in
all, within the cutoff `ℓ`, for any bound `U ≥ 2` of the words of the representatives and of the leaves. -/
theorem hvan_cutTab_of (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    {U : ℕ} (hU2 : 2 ≤ U) (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U)
    (hk : 0 < F.k) (hℓ : (3 * U + 2) * (2 * Us.m - 1) ≤ ℓ) :
    ∀ og ∈ cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT, ∀ (i k : (TT).br.I) (p q : List (TT).br.I),
      p.length = (Cut.flatW (rnest og.lx)).length - 1 → q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest og.lx)) i k p).map (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 ≠
      (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest og.ly)) i k q).map (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 →
      GradRd.tildeI (TT).br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
        (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od (UBa)))))) og.φ) = 0 :=
  cutTab_hvan Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hcomp ℓ aι haι cJ Tr Gr hGr0
    hGradd hgrade hcJ (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT)
    (cutGens_nat Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT)
    fun og hog => (Nat.mul_le_mul_right _
      (cutGens_len_of Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hU2 hrep hwU hk og hog)).trans hℓ

/-- **The answer summands at the words of the layout have bounded leaves** (Theorem 44.4, Step 4): the
column words have at most `U` letters and the tested word `2 · 2^(t+1)`, within `d + 4`, and the presented
objects of the carried graded data have summands of at most `W` leaves and its input letters strings of at
most `S` letters. -/
theorem hlenA_cutTab_of (hk : 0 < F.k) {U : ℕ} (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) {W S dA : ℕ}
    (hW1 : 1 ≤ W) (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) (hdU : U + 1 ≤ dA + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ dA + 4) (N₀ : ℕ) {prm : PairInts}
    (hans : (dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2) ≤
      prm.2.2.2.1) :
    ∀ s₀ : Shape, ∀ y ∈ (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).2.1,
      ∀ (i k : (TT).br.I) (p q : List (TT).br.I),
      p.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
        (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))) i k p).map
          (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 =
        (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
          ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
            (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).toRows.2.2.1))) i k q).map
              (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2,
      (∀ u, wleaves (((TT).ansSrc ((TT).ansPaths h)).P u) ≤ prm.2.2.2.1) ∧
        ∀ v, wleaves (((TT).ansTgt ((TT).ansPaths h)).P v) ≤ prm.2.2.2.1 := by
  intro s₀ y hy i k p q _ _ h
  have hx : (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length ≤ U + 1 :=
    length_flatW_of_mem_layColsC_of Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hrep hy
  have hyw : (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
      (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).toRows.2.2.1))).length ≤
      max 1 (2 * 2 ^ (I.cc.1 + 1)) :=
    length_flatW_toRows Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk _ _ _
  have hle := cutTab_leaves Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I) (natCarrierIso_unitary I)
    (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG hW1 hU hL hB hA hv
  have hans' := (TT).wleaves_ans_cut (HC) hW1 hle.1 hle.2.1 hle.2.2.1 hle.2.2.2.1 hle.2.2.2.2 (hx.trans hdU)
    (hyw.trans (max_le (by omega) hdh)) i k p q h
  exact ⟨fun u => (hans'.1 u).trans hans, fun v => (hans'.2 v).trans hans⟩

/-- **The memberships of the answer tests of the decoding have bounded leaves** (Theorem 44.4, Step 4): the cut paths
of the words of the original generators have at most `3U + 2` letters, within `d + 4`. -/
theorem leaves_decMaps_cutTab_of (hk : 0 < F.k) {U : ℕ} (hU2 : 2 ≤ U)
    (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U) {W S dA : ℕ} (hW1 : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe W (gc.Rs.B r h)) (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hdG : 3 * U + 2 ≤ dA + 4) :
    ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤
      2 * ((dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2)) := by
  obtain ⟨hU', hL', hB', hA', hv'⟩ := cutTab_leaves Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I) (natCarrierIso_unitary I)
    (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG hW1 hU hL hB hA hv
  refine (TT).leaves_decMaps (HC) hW1 hU' hL' hB' hA' hv' _ fun og hog => ?_
  have h := cutGens_len_of Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hU2 hrep hwU hk og hog
  constructor <;> omega

local notation "LM" => GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
  (cutGens Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT)

/-- **The listed data of the odd column at the cut table, at a cutoff `ℓ ≥ (3U + 2)(2m − 1)`**
(Theorem 44.4, Steps 3 and 4; Table 45.bounds, row 19): the completion of every skeleton by the
column part, the decoding slots and the slots of the cut table carries the data of the branch, for
any bound `U ≥ 2` of the words of the representatives of the table and of the leaves, under the
hypotheses of the completion at the cut table. -/
theorem skelSupply_cutTab_of (hk : 0 < F.k)
    {U : ℕ} (hU2 : 2 ≤ U) (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U)
    (n N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (L₀ : List ℝ)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hT : (TT).Fits)
    (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    (hℓ : (3 * U + 2) * (2 * Us.m - 1) ≤ ℓ)
    (hgen : ∀ μ ∈ LM, GenN (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
        (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od (UBa))))))
      (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))) Gs)) n μ.2.2)
    {W S dA : ℕ} (hW1 : 1 ≤ W) (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) (hdU : U + 1 ≤ dA + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ dA + 4)
    (hans : (dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2) ≤
      prm.2.2.2.1)
    (hN : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF).length ≤ N₀)
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀
          hF).map DSlot.entry) +
        tyNorm (.list Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF) ≤
        prm.2.2.2.2.2.2)
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop)
    (hCov : Cov prm.2.2.2.1 Gs) (dM : ℕ)
    (hLlv : ∀ μ ∈ LM, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM) :
    SkelSupplyT (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) &&
        gpOK s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])))
      (fun s => fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) (ZetaEnv (tOf c w) L₀) Cov :=
  skelSupply_completion Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) n (LM) hk N₀ L₀ hGs hcnt hW hT
    (hv0_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG ℓ aι cJ Tr Gr hGr0 hgrade)
    (hvan_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hcomp ℓ aι haι
      cJ Tr Gr hGr0 hGradd hgrade hcJ hU2 hrep hwU hk hℓ)
    (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_left _ h) hgen
    (hlenA_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hrep hW1 hU
      hL hB hA hv hdU hdh N₀ hans)
    hN (fun s₀ _ hy => hnat_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2
      RT hk N₀ s₀ hy) hnorm Cov hCov dM hLlv

/-- **The listed data of the odd column at the cut table, at the cutoff `ℓ ≥ (3u + 2)(2m − 1)`**
(Theorem 44.4, Step 4; Table 45.bounds, row 19), `u = 2^N w` the representative bound of the
integers. -/
theorem skelSupply_cutTab_printed (hk : 0 < F.k) (n N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (L₀ : List ℝ)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hT : (TT).Fits)
    (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    (hℓ : (3 * UU + 2) * (2 * Us.m - 1) ≤ ℓ)
    (hgen : ∀ μ ∈ LM, GenN (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
        (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od (UBa))))))
      (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))) Gs)) n μ.2.2)
    {W S dA : ℕ} (hW1 : 1 ≤ W) (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) (hdU : UU + 1 ≤ dA + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ dA + 4)
    (hans : (dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2) ≤
      prm.2.2.2.1)
    (hN : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF).length ≤ N₀)
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀
          hF).map DSlot.entry) +
        tyNorm (.list Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF) ≤
        prm.2.2.2.2.2.2)
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop)
    (hCov : Cov prm.2.2.2.1 Gs) (dM : ℕ)
    (hLlv : ∀ μ ∈ LM, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM) :
    SkelSupplyT (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) &&
        gpOK s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])))
      (fun s => fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) (ZetaEnv (tOf c w) L₀) Cov :=
  skelSupply_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk
    (I.two_le.trans (le_oddTableU (x := x))) (fun _ hr => wd_length_rep Od G₀ I RT hr) (le_oddTableU (x := x))
    n N₀ L₀ hGs hcnt hW hT hcomp ℓ aι haι cJ Tr Gr hGr0 hGradd hgrade hcJ hℓ hgen hW1 hU hL hB hA hv hdU hdh hans
    hN hnorm Cov hCov dM hLlv

/-- **The listed data of the odd column at the cut table at half the leaf bound** (Theorem 44.4,
Steps 3 and 4; Table 45.bounds, rows 17 and 19): when the leaf bound is `2 w'` and the
representatives of the table have depth `< N`, the cutoff `ℓ ≥ (3u' + 2)(2m − 1)` suffices, with
`u' = 2^N w'`. At the leaf bound `6δ` of the construction, `u' = 2^N (3δ)` and `3u' = ℓ_pre`. -/
theorem skelSupply_cutTab_half (hk : 0 < F.k)
    {w' : ℕ} (hw2 : x.2.2.1 = 2 * w') (hdep : ∀ r ∈ RT.reps, r.2.depth < I.tabN)
    (n N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (L₀ : List ℝ)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ prm.2.2.2.1)
    (hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1) (hT : (TT).Fits)
    (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    (hℓ : (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' + 2) * (2 * Us.m - 1) ≤ ℓ)
    (hgen : ∀ μ ∈ LM, GenN (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
        (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od (UBa))))))
      (extR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (extD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))))
      (listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
        (gOb Od e R D Gs gc inp (brObs Od (UBa)))) Gs)) n μ.2.2)
    {W S dA : ℕ} (hW1 : 1 ≤ W) (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hdU : oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' + 1 ≤ dA + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ dA + 4)
    (hans : (dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2) ≤
      prm.2.2.2.1)
    (hN : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF).length ≤ N₀)
    (hnorm : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀
          hF).map DSlot.entry) +
        tyNorm (.list Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF) ≤
        prm.2.2.2.2.2.2)
    (Cov : ℕ → List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y) → Prop)
    (hCov : Cov prm.2.2.2.1 Gs) (dM : ℕ)
    (hLlv : ∀ μ ∈ LM, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM) :
    SkelSupplyT (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) &&
        gpOK s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])))
      (fun s => fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) (ZetaEnv (tOf c w) L₀) Cov :=
  skelSupply_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk
    (I.two_le_half hw2) (fun r hr => I.wd_length_le_half hw2 r.2 (hdep r hr)) (OddColumnInputs.leaf_le_half hw2)
    n N₀ L₀ hGs hcnt hW hT hcomp ℓ aι haι cJ Tr Gr hGr0 hGradd hgrade hcJ hℓ hgen hW1 hU hL hB hA hv hdU hdh hans
    hN hnorm Cov hCov dM hLlv

end Asm

end SymPlGH.Decision.Compile.Bal.OddCol
