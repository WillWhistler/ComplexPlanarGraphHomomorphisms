module

public import SymPlGH.Paper.PlainLengths.SumCall
public import SymPlGH.Paper.PlainLengths.Supply
public import SymPlGH.Paper.PlainLengths.MemLeaves2
public import SymPlGH.Paper.PlainLengths.PaperInstance
public import SymPlGH.Decision.Compile.Bal.OddCol.SumTop

/-!
# The listed data of the sorted odd branch from the column inputs, at any admissible lengths

The construction of the library (`oddListData_of_inputs`, `liftListedData_of_inputs`) with the lengths of the loop
calculus as a parameter `Λ : OddLengths`, for valid lengths:

* `length_lhs_le_sideP`: the left side of a step has at most `s` letters when `2 ≤ s` and the orders are at most `s`;
* `sizes_cutTabP`, `hN_cutTabP`, `tl_cutTabP`, `norm_cutTabP`: the cut table within the size parameters `oTabP Λ x N`
  and the hypotheses of its completion;
* `oddListData_of_inputsP`: **the organizers of the components carry the listed data of the branch** within the
  integers of a code that fits the supply (`OddFitsP Λ`), with a grading part within `oddGBP Λ x`;
* `liftListedData_of_inputsP`: the hypothesis `LiftListedDataP Λ` of `oddSupplyAt_of_liftP` at the lift detectors.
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
open SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Detectors

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **The left side of a step has at most `s` letters** when `s` is at least two and at least the orders of the
factors. -/
theorem length_lhs_le_sideP {Φ : Factors} {B s : ℕ} (h2 : 2 ≤ s) (hBs : B ≤ s) (hB : ∀ f ∈ FactorsC.fac Φ, f ≤ B)
    (r : Rule Φ.n) : (r.lhs Φ).length ≤ s := by
  cases r with
  | exch a b => simp only [Rule.lhs, List.length_cons, List.length_nil]; omega
  | cancel i t => simp only [Rule.lhs, List.length_cons, List.length_nil]; omega
  | del i =>
    have h := hB (Φ.ord i) (by simp [FactorsC.fac, List.mem_ofFn])
    simp only [Rule.lhs, List.length_replicate]
    omega

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

section CutSizes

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
local notation "UU" => oddTableU (oddTableQ (Prod.fst x) (Prod.fst (Prod.snd x))) (Prod.fst (Prod.snd x))
  (Prod.fst (Prod.snd (Prod.snd x)))

variable (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
    (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))).length)
  (RT : I.RealTable)

local notation "UBa" => allBridges I.W.toLetterData Us τ org horg hfix

/-- **The cut table is within the size parameters `oTabP Λ x N`** when the carried graded
data have at most `N` summands of at most `W` leaves and strings of at most `S` letters, the letters of the table are
realized within `oDmP Λ x`, and the factors and the simple units are within the integers of `x`. -/
theorem sizes_cutTabP {N W S : ℕ} (hUs : Us.m ≤ oK x) (hκ : 2 + Fintype.card κ ≤ 2 + 2 ^ (2 * oQ x + 1))
    (hdimL : ∀ c ∈ bimDims (tcSymReal Od G₀ e) R D z, c ≤ oDmP Λ x)
    (hdimO : ∀ M ∈ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (UBa)))), Fintype.card M.bim.ι ≤ oDmP Λ x)
    (hkD : F.k ≤ oDmP Λ x) (hnF : (FactorsC.fac gc.Φ).length ≤ oNF x) (hfB : ∀ f ∈ FactorsC.fac gc.Φ, f ≤ oFB x)
    (hinp : Fintype.card inp.ι ≤ N) (hW : W ≤ oddWP Λ.toOddLengths (oK x) (oL x) (oAP x)) (hS : S ≤ Λ.word (oK x) (oL
        x))
    (hwU : ∀ a, Fintype.card (gc.ltr a).W.unit.obj.ι ≤ N ∧ ∀ i, wleaves ((gc.ltr a).W.unit.obj.P i) ≤ W)
    (hwL : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).obj.ι ≤ N ∧
      ∀ i, wleaves (((gc.ltr a).W.letter l).obj.P i) ≤ W)
    (hB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤ N ∧ ∀ i, wleaves ((gc.Rs.B r h).P i) ≤ W)
    (hA : ∀ y, Fintype.card (inp.A y).ι ≤ N ∧ ∀ i, wleaves ((inp.A y).P i) ≤ W)
    (hv : ∀ y, (inp.v y).length ≤ S) : GradTab.Sizes (TT) (oTabP Λ x N) := by
  have hK : 0 < oK x := oddTableK_pos _
  have hI : @Fintype.card (UBa).I (UBa).fin ≤ oK x :=
    (card_allBridges_I Od I.W.toLetterData Us τ org horg hfix).le.trans hUs
  have hnF' : gc.Φ.n ≤ oNF x := (FactorsC.length_fac gc.Φ).symm.le.trans hnF
  have hR : (allRules (FactorsC.fac gc.Φ)).length ≤ rulesB (oNF x) :=
    (length_allRules_le _).trans (rulesB_mono hnF)
  have hCL := card_CLu_le Od (UBa) hI
  have hnO : 2 + ((objList gc inp).length + 2 * @Fintype.card (UBa).I (UBa).fin) ≤ (oTabP Λ x N).nO := by
    rw [length_objList]
    show _ ≤ 2 + (4 * oNF x + rulesB (oNF x) + 2 * (N + 3 * oK x ^ 2 + oK x)) + 2 * oK x
    omega
  exact cutTab_sizes Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa)
    (natCarrierIso I) (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
    hvG (P := oTabP Λ x N) hκ hdimL hnO hdimO hkD hnF hfB
    (by show _ ≤ N + 3 * oK x ^ 2 + oK x; omega) (by show _ ≤ N + 3 * oK x ^ 2 + oK x; omega)
    (by show N ≤ N + 3 * oK x ^ 2 + oK x; omega) (by show 1 ≤ N + 3 * oK x ^ 2 + oK x; omega)
    (hW.trans (le_max_right _ _)) (le_max_left _ _) (hS.trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hwU hwL hB hA hv

/-- **Hypothesis (S1) of the completion at the cut table**: the
skeleton, the column part and the decoding slots fit below `oN0P Λ x (bnd prm.skel) N` when the cut table is within
`oTabP Λ x N` and the certificate has normalized moments with at most `x.1` labels. -/
theorem hN_cutTabP (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N : ℕ}
    (hH : GradTab.Sizes (TT) (oTabP Λ x N)) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x)
    (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x) (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF).length ≤ oN0P Λ x (bnd prm.skel) N :=
  hN_of_sizes Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0P Λ x (bnd prm.skel) N) hkk hm
    (length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm)
    ((card_allBridges_I Od I.W.toLetterData Us τ org horg hfix).le.trans hUs)
    (fun s₀ y hy => (length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy).trans hdU)
    (fun s₀ => (length_flatW_toRows Od G₀ e R D z Gs gc inp I _ hz hO2 RT hk _ _ _).trans
      (max_le (by omega) hdh))
    (hA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hdU hdh
      le_rfl (oN0P Λ x (bnd prm.skel) N)) le_rfl

/-- **The entries of the appended slots at the cut table are within `oTLP Λ x (bnd prm.skel) N`**: the declared
slots within `dd` and `LL`, the cut table within `oTabP Λ x N`, and the certificate with normalized moments and at most `x.1` labels. -/
theorem tl_cutTabP (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N dd LL : ℕ}
    (hH : GradTab.Sizes (TT) (oTabP Λ x N)) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x)
    (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x) (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Bal.Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
        (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF).map DSlot.entry) ≤ oTLP Λ x (bnd prm.skel) N := by
  intro s₀ A₀ hF
  have hq : litQ I.cc ≤ oQ x := by
    rw [← I.hq, I.q₀_eq]
    exact Nat.pow_le_pow_left hwn _
  refine (tlNorm_le_oTLP Λ) Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0P Λ x (bnd prm.skel) N) s₀
      A₀ hF
    hW le_rfl hH hq (fun a ha => length_of_mem_colsOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT ha)
    (fun dd' => length_rowCodes Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT dd')
    (fun y hy i k p => (length_cutLsI_le (TT).br _ i k p).trans (max_le (by omega)
      ((length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy).trans hdU)))
    (fun y hy i k p q hp hq' h => ?_)
    ((hN_cutTabP hΛ hMem) Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH
        hmom
        hwn
      hm hkk hUs hdU hdh s₀ A₀ hF) le_rfl
  have H := hA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hdU hdh
    le_rfl (oN0P Λ x (bnd prm.skel) N) s₀ y hy i k p q hp hq' h
  exact ⟨H.2.2.1, H.2.2.2⟩

/-- **Hypothesis (S2) of the completion at the cut table, up to the extension bound**: the entries of the appended
slots and the further identities of a completion are within the enumeration bound `oddExtB` at the skeleton bound, the
literal bound `LL` of the declared slots and a size `nD` of the data of the extension within `oExtNP Λ x (bnd prm.skel) N`. -/
theorem norm_cutTabP (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N dd LL : ℕ}
    (hH : GradTab.Sizes (TT) (oTabP Λ x N)) (hT : (TT).Fits) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x)
    (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4)
    (hκ : 2 + Fintype.card κ ≤ 2 + 2 ^ (2 * oQ x + 1)) (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
        tyNorm (.list Bal.Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF).map DSlot.entry) +
        tyNorm (.list Bal.Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF) ≤ oddExtB (bnd prm.skel) LL (oExtNP Λ x (bnd prm.skel) N) := by
  intro s₀ A₀ hF
  have hc := tyNorm_cycOf_le hmom hcexp hwn I.cc_eq I.period_eq.symm
  refine (extNorm_le_oddExtB Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
    (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF hW
    ((tl_cutTabP hΛ hMem) Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH
        hmom
        hwn
      hm hkk hUs hdU hdh hW s₀ A₀ hF)
    (GradTab.tyNorm_gpart_le (T := TT) hz hH hT _)
    ((cd_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix hz hO2 RT hk hmom hwn hm hκ).trans
      (Nat.le_add_right _ (oddCycN x.1 x.2.1 - tyNorm OddPal.Prog.cycT I.cc)))
    ((hN_cutTabP hΛ hMem) Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH
        hmom
        hwn
      hm hkk hUs hdU hdh s₀ A₀ hF)).trans (le_of_eq (congrArg (oddExtB (bnd prm.skel) LL) ?_))
  unfold oExtNP oGPP
  omega

/-- **The memberships of the graded table and of the answer tests at the cut table** within `d₀`: the membership maps
of the graded table at wraps of at most `Mw` plain wires and objects of the steps and of the carried wires of at most
`Mr` (`gTab_memList_leaves2`, at most `memD0P Mw Mr nr S mg`), and those of the answer tests of the decoding at
`l_pre = 3u` (`leaves_decMaps_cutTab_ansLenPaper`, at most `ansLenPaper l_pre S W₀` for `Mw, Mr ≤ W₀`). -/
theorem hLd_cutTabP (hk : 0 < F.k) {Mw Mr W₀ S nr mg d₀ : ℕ} (hM1 : 1 ≤ Mw) (hMw : Mw ≤ W₀) (hMr : Mr ≤ W₀)
    (hU : ∀ a, LeavesLe Mw (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe Mr (gc.Rs.B r h)) (hA : ∀ y, LeavesLe Mr (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGl : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) (hd1 : Loops.Cut.memD0P Mw Mr nr S mg ≤ d₀)
    (hd2 : ansLenPaper (3 * UU) S W₀ ≤ d₀) :
    ∀ μ ∈ GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
      (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤ d₀ := by
  let _ : Fintype {t : CLu Od (UBa) // ¬ NZc I.W.toLetterData Us τ org horg hfix t} :=
    @Subtype.fintype _ _ (fun _ => instDecidableNot) _
  have h1 : Mw ≤ W₀ + 1 := by omega
  have h2 : Mr ≤ W₀ + 1 := by omega
  exact List.forall_mem_append.2 ⟨fun μ h => (gTab_memList_leaves2 Od G₀ e R D z Gs gc inp _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ hM1 hU hL hB hA hv hnr hGl μ h).trans hd1,
    fun μ h => (leaves_decMaps_cutTab_ansLenPaper Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade
      hvG hz hO2 RT hk (fun a => (hU a).mono h1) (fun a l => (hL a l).mono h1) (fun r h' => (hB r h').mono h2)
      (fun y => (hA y).mono h2) hv μ h).trans hd2⟩

end CutSizes

section Core

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

set_option maxHeartbeats 400000 in
/-- **The listed data of the sorted odd branch from the column inputs**: the organizers of the components of the
simple units of the natural category give a separated family of at most `k = oddTableK q` simple units of `T_c`, one
corner in each component, and when the chain words compressed by each of them are within `p^ℓ k`, a grading part
within `oddGBP Λ x` carries the listed data of the branch at the realization of `T_c` given by `G`. -/
theorem oddListData_of_inputsP (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (I : OddColumnInputs x c w Od G) (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F.k)
    (hΓ : Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFitsP Λ x) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ (J : Type) (_ : Fintype J)
      (o : J → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
      (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ)))
      (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ)) (hsep : CornerSep o),
      Fintype.card J ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
      ((∀ κ (w' : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj
          (cmpRange (o κ) (listObj (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w'))).bim.ι ≤
            oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1)) →
        ∃ g : GPart, tyNorm gPartT g ≤ oddGBP Λ x ∧
          OddListDataP Λ x (reqLenP Λ x) c w L rows fin Od sums Q o hs hsep (tcRealization Od G) g) := by
  have : ∀ j, Fact (UnitProj (naturalDagger Od.Xs) ((oddUs (Od := Od) rows fin).o j)) :=
    fun j => ⟨((oddUs (Od := Od) rows fin).simple j).proj⟩
  have hmF : (oddUs (Od := Od) rows fin).m ≤ F.k := unitSplit_m_le (G.toNatural Od.Xs) _
  refine ⟨{i // oddOrg rows fin I.W i = i}, inferInstance,
    fun c => tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1),
    fun c => ⟨(simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1)).proj⟩,
    fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1),
    cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W),
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hmF.trans hk), fun hw => ?_⟩
  -- the integers of the code
  have hJk : Fintype.card {i // oddOrg rows fin I.W i = i} ≤ oddTableK (oddTableQ x.1 x.2.1) :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hmF.trans hk)
  have hkp : oddTableK (oddTableQ x.1 x.2.1) ≤ oddDimP (oddTableQ x.1 x.2.1) := le_max_left _ _
  -- the listed generators at the sum of the corners
  obtain ⟨Gs, E₀, d₀, mg, hall, hGl, hdm, hdF, hGsN, hmg, hd₀, hE₀, hcov⟩ :=
    (exists_detGenAllP Λ) Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) hMem G
      (n := 2 * oddTableQ x.1 x.2.1) (p := oddDimP (oddTableQ x.1 x.2.1)) (k := oddTableK (oddTableQ x.1 x.2.1))
      hΓ hk hJk hkp hw (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) *
        (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) (2 * oddTableQ x.1 x.2.1 + 2)
      (ansRowP Λ x)
  have hd := (hMem.le_mem (le_trans (by norm_num) (le_max_left _ _))).trans hdm
  have hq1 : 1 ≤ oddTableQ x.1 x.2.1 := by
    have h0 : I.cc.2.2.1 ≠ 0 := I.nz.out
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    have h1 : I.cc.2.2.1 ≤ x.1 := by
      rw [Nat.pow_left_injective (by norm_num) h4]
      exact hwn
    show 1 ≤ x.1 ^ 4
    exact Nat.one_le_pow _ _ (by omega)
  -- the graded realization at the sum of the corners, with the nonzero cut letters as input letters
  have hG : ∀ X Y, ∀ f ∈ listedGens Gs X Y, wleaves X + wleaves Y ≤ mg := by
    intro X Y f hf
    obtain ⟨i, hi, he⟩ := hf
    have h := hGl Gs[i] (List.getElem_mem hi)
    rw [he] at h
    exact h
  let hdecN : DecidablePred fun t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t := Classical.decPred _
  let hfinZ : Fintype {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
      ¬ NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t} :=
    @Subtype.fintype _ _ (fun a => @instDecidableNot _ (hdecN a)) _
  let hfinJ : Fintype {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
      (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t} := Subtype.fintype _
  obtain ⟨fac, hfac, hfacB, GR, hbrg, hU0, hL0, hB0, hA0, eJ, hZv, Tr, Gr, hGr0, hGradd, hvG, hWU, hWL, hWB, hWA⟩ :=
    (exists_detGRP hΛ hMem) Od rows fin Q sums I.W (oddUs rows fin)
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W))
      (hmF.trans hk) (unitSplit_m_pos hne _) (le_max_left _ _) (a' := 2 * oddTableQ x.1 x.2.1 + 2) (q := oddTableQ x.1
          x.2.1) hq1 hΓ (by omega)
      (listedGens Gs) hall hG hd
      (J := {t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) //
          NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
            (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t}) le_rfl
      (fun t => cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t.1)
      (fun t => toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t.1)
      (toksOf_fits_actual I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (oddOrg_comp rows fin I.W) _)
      (fun t => toksOf_length_le I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (hmF.trans hk) t.1)
      (G.toNatural Od.Xs) (p := oddDimP (oddTableQ x.1 x.2.1)) (kr := oddTableK (oddTableQ x.1 x.2.1))
      (fun u => by
        change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
        rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
        exact I.card_letter (!u)) (fun q => I.card_chain q) hk
      (card_detGl_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw)
  -- the graded table at the cut letters
  let _ : Fintype GR.inp.ι := GR.inp_fin
  have : Fact (UnitProj (tcDagger Od.Xs Od.gens) (oSum fun c : {i // oddOrg rows fin I.W i = i} =>
      tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1))) :=
    ⟨unitProj_oSum (fun c => (simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1)).proj) fun _ _ hne =>
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)).orth hne⟩
  obtain ⟨RT⟩ := I.exists_realTable
  have hO2 : 2 ≤ (natOuter Od G (fun b => I.Gw.obj (I.D.letter b)) (gOb Od
      (oSum fun c : {i // oddOrg rows fin I.W i = i} => tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1))
      (detR Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)))
      (detD Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)))
      Gs GR.gc GR.inp (brObs Od (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
          (oddOrg_fix rows fin I.W))))).length := by
    simp
  -- the inputs of the graded table at the cut letters
  have hZ : ∀ y, widen (GR.inp.Z y) = natUnit Od (((I.W.toLetterData.setting (oddUs rows fin)
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) *
        (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))).inCorner
        _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
        (toksOf_fits_actual I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (oddOrg_comp rows fin I.W)
          _ (eJ y))).obj) :=
    fun y => (congrArg widen (hZv y).1).trans rfl
  -- the word length of the branch
  have hMgQ := (detMg_le_oddQLenP Λ) x
  have hAnsQ : Loops.Cut.ansD0P Λ.toOddLengths (oK x) (oL x) (oAP x) (oDA x) ≤ (oddParamsP Λ x).2.2.2.1 :=
    ((ansD0_le_oddQLen₀P Λ) x).trans ((oddQLen₀_le_oddQLenP Λ) x)
  have hdA : ansRowP Λ x ≤ d₀ := hdF
  have hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ (oddParamsP Λ x).2.2.2.1 := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans (hmg.trans hMgQ)
  have hmg₀ : mg ≤ d₀ :=
    (Nat.le_mul_of_pos_left mg (Loops.Cut.one_le_wrapLenP _ _ _ _)).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans hd)
  have hCovT := SumSharpCov.mono (hcov hmg₀) (hmg.trans hMgQ)
  have hdM : d₀ ≤ reqLenP Λ x := hd₀
  -- the declared slots and the count of the generators
  have hncc : I.cc.2.2.1 ≤ x.1 := by
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    rw [Nat.pow_left_injective (by norm_num) h4]
    exact hwn
  have hCntQ : oddCntXP Λ x ≤ (oddParamsP Λ x).2.2.2.2.1 := ((le_oddCntNP Λ) x).trans hx.cnt_le
  have hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ (oddParamsP Λ x).2.2.2.2.1 := by
    have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
    rw [length_oddDecl, ← I.period_eq]
    exact (Nat.add_le_add (Nat.add_le_add_right hg _) hGsN).trans hCntQ
  have hDecQ : oDeclX x ≤ (oddParamsP Λ x).2.2.2.1 := (declDim_le_oddQLenP Λ) x
  have hLitN : ∀ g ∈ oddGens I.cc, tyNorm (.list (.list Prog.numT)) (oddPalState I.cc g).2.2 ≤
      oddLitN x.1 x.2.1 x.2.2.1 := fun g hg =>
    (tyNorm_oddPalState_le_oddLitX I.cc hncc I.period_eq.symm g hg).trans (le_oddLitN x)
  have hWd : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParamsP Λ x).2.2.2.1 (oddParamsP Λ x).2.2.2.2.2.1 :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ
      fun g hg => (hLitN g hg).trans hx.litN_le
  have hWN : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParamsP Λ x).2.2.2.1 (oddLitN x.1 x.2.1 x.2.2.1) :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ hLitN
  -- the realized sizes of the letters of the cut table
  have hk1 : 0 < oK x := oddTableK_pos _
  have hDS : max 1 (oP x) ^ (2 * oK x + 1) * oK x ≤ oDmP Λ x := ((le_oddDmSP Λ) hk1).trans (le_max_right _ _)
  have hPB := le_inBound (p := oP x) hk1
  have hpt : ∀ u, Fintype.card ((G.toNatural Od.Xs).obj (I.W.U u)).bim.ι ≤ oP x := fun u => by
    change Fintype.card (G.obj (I.W.U u).obj).bim.ι ≤ _
    rw [I.letter_eq u, card_eq_of_iso (I.ψ _)]
    exact I.card_letter (!u)
  have hDZ : ∀ y, Fintype.card ((natReal Od G).obj (widen (GR.inp.Z y))).bim.ι ≤
      max 1 (oP x) ^ (2 * oK x + 1) * oK x := by
    intro y
    rw [(hZv y).1]
    refine (card_natReal_flat_le G Od _ _ _ _).trans ((card_inCorner_le (G.toNatural Od.Xs) _ _ (fun t => by
      rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
      exacts [hpt u, I.card_chain s]) hk _ _).trans ?_)
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
        (toksOf_length_le I.W (oddUs rows fin) _ _ _ _ (hmF.trans hk) _)))
  have hdimL : ∀ c ∈ bimDims (tcSymReal Od G _) _ _ (zeroRangeOf _), c ≤ oDmP Λ x :=
    bimDims_le_of_gl (tcSymReal Od G _) _ _ (zeroRangeOf _) id_zeroRangeOf (fun l =>
      (card_detGlT_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw l).trans (le_max_left _ _))
  have hdimO := card_natOuter_le Od G _ _ _ Gs GR.gc GR.inp (fun b => I.Gw.obj (I.D.letter b))
    (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
      (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) (Dm := oDmP Λ x)
    (fun b => (I.card_letter b).trans (hPB.1.trans hDS))
    (fun o ho => (card_objV_le Od G _ _ _ Gs GR hDZ o ho).trans (max_le (le_max_right _ _) hDS))
    (fun i => by
      have h := card_allBridges_le G Od I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
        (oddOrg_fix rows fin I.W) (fun t => by
          rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
          exacts [hpt u, I.card_chain s]) hk (hmF.trans hk) i
      exact ⟨h.1.trans (hPB.2.2.trans hDS), h.2.trans (hPB.2.2.trans hDS)⟩)
  have hkD : F.k ≤ oDmP Λ x := hk.trans (hPB.2.1.trans hDS)
  -- the factors and the simple units within the integers of the code
  have hm1 : (oddUs (Od := Od) rows fin).m ≤ oK x := hmF.trans hk
  have hnF : (FactorsC.fac GR.gc.Φ).length ≤ oNF x := by
    rw [GR.fac_eq]
    exact (length_sumFac_le hfac).trans (Nat.mul_le_mul_right _ hJk)
  have hfB : ∀ f ∈ FactorsC.fac GR.gc.Φ, f ≤ oFB x := by
    rw [GR.fac_eq]
    exact le_of_mem_sumFac hfacB
  have hNS := (le_oddNSXP Λ) x ((Fintype.card_subtype_le (fun t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W)
        (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t)).trans
    (card_CLu_le Od _ ((card_allBridges_I Od I.W.toLetterData (oddUs rows fin) _ _ _ _).le.trans hm1))) hΓ
  have hGd : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤
      detMgP Λ (2 * oQ x) (oP x) (oK x) (oL x) (oAP x) (ansRowP Λ x) := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans hmg
  -- the bounds of the carried graded data
  have hW1 : 1 ≤ Loops.Cut.oddWP Λ.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (max 4 ((oddWordLen (oddTableQ x.1
      x.2.1) x.2.1
      x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) (2 * oddTableQ x.1 x.2.1 + 2) :=
    le_max_of_le_right (le_max_of_le_right (by omega))
  have hnr : ∀ r : Rule GR.gc.Φ.n, r.Legal GR.gc.Φ → (r.lhs GR.gc.Φ).length ≤ Λ.side
      (oddTableK (oddTableQ x.1 x.2.1)) (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) *
        (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) := fun r _ =>
    length_lhs_le_sideP (hΛ.two_le_side _ _) (hΛ.facBound_le_side (le_trans (by norm_num) (le_max_left _ _)))
      (fun f hf => by
        rw [GR.fac_eq] at hf
        obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
        exact hfacB _ f hj) r
  have hsup := skelSupply_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ
    (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
    (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W)
      eJ hZ)
    (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
    (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I))
    (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
      ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
        (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
          (eJ y).1)))) hvG id_zeroRangeOf hO2 RT hk0 (detE0P Λ (2 * oQ x) (oP x) (oK x) (oL x) (oAP x) (ansRowP Λ
              x)) _
          (prm := oddParamsP Λ x) (bnd := pairBndST (reqLenP Λ x)) L hGs hcnt hWd
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _))
    (oddOrg_comp rows fin I.W) _ (fun c => c.1) Subtype.val_injective _ Tr Gr hGr0 hGradd (fun _ => rfl)
    (fun _ => rfl) (le_max_of_le_right (Nat.mul_le_mul (by unfold oddWordLen; omega)
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hmF.trans hk)) 1)))
    (fun μ hμ => GenN.mono (cutTab_hgen Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I)
      (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG (genAll_symMove _ hall) _ _
      (cutGens_nat Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I _ id_zeroRangeOf hO2 RT)
      (hLd_cutTabP hΛ hMem Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf hO2 RT hk0 (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
        (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
        (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
        hnr hGl hd hdA) μ hμ) hE₀)
    (W := Loops.Cut.oddWP Λ.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (2 * oddTableQ x.1 x.2.1 + 2))
    (S := Λ.word (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))))
    (dA := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) hW1 (fun a i => (GR.wrap_len a).1.2 i)
    (fun a l i => ((GR.wrap_len a).2 l).2 i) (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i)
    (fun y => (hZv y).2) (by unfold oddWordLen; omega) (by rw [← I.period_eq]; omega) hAnsQ
    ((hN_cutTabP hΛ hMem) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf
      hO2 RT hk0
      ((sizes_cutTabP hΛ hMem) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) le_rfl le_rfl
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      hmom hwn hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega))
    (fun s₀ A₀ hF => ((norm_cutTabP hΛ hMem) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ
        _ _ _
        _ _
      hvG id_zeroRangeOf hO2 RT hk0
      ((sizes_cutTabP hΛ hMem) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) le_rfl le_rfl
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
        (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
        (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _))
      hmom hwn hcexp hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega)
      (card_shape_le hΓ) hWN s₀ A₀ hF).trans
        (((le_oddExtraNP Λ) x).trans hx.extraN_le))
    (SumSharpCov (tcDagger Od.Xs Od.gens)
      (fun c : {i // oddOrg rows fin I.W i = i} =>
        tcUnit (gens := Od.gens) ((oddUs (Od := Od) rows fin).o c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W)
        (oddOrg_comp rows fin I.W))
      (tc_finiteDimensional fin) (tc_hasOrthSums sums)
      (detU Od rows fin Q (oddUs rows fin)
        (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1)))
      id (tcChain Od) (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
      (oddTableK (oddTableQ x.1 x.2.1)))
    hCovT (reqLenP Λ x)
    (fun μ hμ => by
      have h := (hLd_cutTabP hΛ hMem Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _
        hvG id_zeroRangeOf hO2 RT hk0 (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
        (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
        (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
        hnr hGl hd hdA μ hμ).trans hdM
      exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩)
  refine ⟨_, ?_, fun _ => hsup⟩
  -- the size of the grading part
  refine (GradTab.tyNorm_gpart_le (T := _) id_zeroRangeOf
    ((sizes_cutTabP hΛ hMem) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG hm1
      (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) le_rfl le_rfl
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _)) _).trans ?_
  exact (le_oddGBP Λ) x

end Core

section Lift

open SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine SymPlGH.Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {Dc : ChainData d act} {Pk : Type} {S : Pk → Dc.ProbeSide} [Dc.FamilyLaws S] (B : FamBridge Dc S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (Dc.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)
  (gram : Gram X hn)

/-- **The listed data of the sorted odd branch at the lift detectors from the column inputs**: the hypothesis
`LiftListedDataP Λ` of `oddSupplyAt_of_liftP`, from column inputs at the detector data of the total-zero lifts and the
realization of the ambient given by `G₀`. -/
theorem liftListedData_of_inputsP (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (mate : SelfMate (d := d) X)
    (I : OddColumnInputs x c w (liftDetectorData B ru X hru fix hut law symm hn gram)
      (aAmbientRealization G₀ (lobj X)))
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F₀.k)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFitsP Λ x) :
    LiftListedDataP Λ B ru X hru fix hut law symm hn gram x (reqLenP Λ x) (oddGBP Λ x) c w L G₀ rows fin mate :=
    fun hne =>
  (oddListData_of_inputsP hΛ hMem) x c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin)
    (liftDetectorData B ru X hru fix hut law symm hn gram) (liftAmbient_sums B.real ru X hru fix hut law)
    (liftCentralDuals B.real ru X hru fix hut law symm mate) (aAmbientRealization G₀ (lobj X)) I hk hk0 hΞ hmom hwn
    hcexp hm hx (aAmbient_unit_ne_zero (lobj X) hne)

end Lift

end SymPlGH.Decision.Compile.Bal.OddCol
