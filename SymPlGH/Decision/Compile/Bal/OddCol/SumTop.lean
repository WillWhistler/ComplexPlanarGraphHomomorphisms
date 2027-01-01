module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumAsm
public import SymPlGH.Decision.Compile.Bal.OddCol.CutDims
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeTT
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeDecl
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeMems
public import SymPlGH.Decision.Compile.Bal.OddCol.OddFit
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeCut
public import SymPlGH.Decision.Compile.Bal.OddCol.CutHgen
public import SymPlGH.Decision.Compile.Bal.OddCol.DetGenAll
public import SymPlGH.Decision.Compile.Bal.OddCol.OddBridges
public import SymPlGH.Decision.Compile.Bal.Graded.OddSupplyLift
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeReq

/-!
# The listed data of the sorted odd branch from the column inputs (Section 44)

Theorem 45.2 with Sections 43 and 44, Lemma 43.8 and
Theorem 44.4: from the column inputs of a code, a separated family of simple units of `T_c`, one in
each component (Section 44), and the data the branch lists at the realization of `T_c` given by the
realization of the category.

* `unitSplit_m_pos`, `oddOrg_comp`: the unit splits into at least one simple unit, and units of one component have one
  organizer;
* `hA_cutTab`, `sizes_cutTab`, `hN_cutTab`, `tl_cutTab`, `cd_cutTab`, `norm_cutTab`, `hLd_cutTab`: the cut table
  within the size parameters `oTab x N`, the hypotheses `hN` and `hnorm` of the completion, the entries of the
  appended slots, the codes of the column table and the leaves of the listed membership maps;
* `oddListData_of_inputs`: the organizers of the components carry the listed data of the branch, through the
  generators at the sum of the corners (`exists_detGenAll`), the graded realization with the nonzero cut letters as
  input letters (`exists_detGR`), the graded table at the cut letters and its completion (`skelSupply_cutTab`), within
  the integers of a code that fits the odd column supply (`OddFits`);
* `liftListedData_of_inputs`: the hypothesis `LiftListedData` of `oddSupplyAt_of_lift` at the lift detectors.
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

section Top

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A unit split of a nonzero unit has a simple unit. -/
theorem unitSplit_m_pos {Ξ : Type} {Xs : Ξ → DetectorPassage d} (hne : 𝟙 (𝟙_ C) ≠ 0)
    (Us : UnitSplit (naturalDagger Xs)) : 0 < Us.m := by
  by_contra h0
  apply natural_unit_ne_zero (Xs := Xs) hne
  rw [← Us.sum]
  exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)

/-- **The organizers of the components are separated**: two units in one component have one organizer. -/
theorem oddOrg_comp (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    {Od : OddDetectorData d} {hL hR : ℕ} (W : OddW Od hL hR) :
    ∀ a b, (fullGraph W.toLetterData (oddUs rows fin)).Reachable a b → oddOrg rows fin W a = oddOrg rows fin W b :=
  fun _ _ hab => congrArg Quot.out (SimpleGraph.ConnectedComponent.eq.2 hab)

end Top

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

/-- **The summands of the answer tests at the words of the layout** are within the size parameters of the cut table
(for Theorem 44.4): at most `ansCardB` of them, of at most `Wa` leaves, when the cut table is within
the parameters `P`. -/
theorem hA_cutTab (hk : 0 < F.k) {P : TabSz} (hH : GradTab.Sizes (TT) P) {dA Wa : ℕ} (hdU : UU + 1 ≤ dA + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ dA + 4)
    (hWa : (dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (P.S + 2))) * (P.W + 2) ^ ((dA + 4) * (P.S + 2) + 2) ≤ Wa)
    (N₀ : ℕ) :
    ∀ s₀ : Shape, ∀ y ∈ (colLayOf Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2
        RT (TT) hk N₀ s₀).2.1,
      ∀ (i k : (TT).br.I) (p q : List (TT).br.I),
      p.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
        (colLayOf Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT (TT) hk N₀
          s₀).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))) i k p).map
          (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 =
        (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
          ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
            (colLayOf Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT (TT) hk
              N₀ s₀).toRows.2.2.1))) i k q).map (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2,
      Fintype.card ((TT).ansSrc ((TT).ansPaths h)).ι ≤ GradTab.ansCardB P.N P.W P.S dA ∧
        Fintype.card ((TT).ansTgt ((TT).ansPaths h)).ι ≤ GradTab.ansCardB P.N P.W P.S dA ∧
        (∀ u, wleaves (((TT).ansSrc ((TT).ansPaths h)).P u) ≤ Wa) ∧
        ∀ v, wleaves (((TT).ansTgt ((TT).ansPaths h)).P v) ≤ Wa := by
  intro s₀ y hy i k p q _ _ h
  have hx : (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length ≤ UU + 1 :=
    length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy
  have hyw : (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z
      (colLayOf Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT (TT) hk N₀
        s₀).toRows.2.2.1))).length ≤ max 1 (2 * 2 ^ (I.cc.1 + 1)) :=
    length_flatW_toRows Od G₀ e R D z Gs gc inp I _ hz hO2 RT hk _ _ _
  have hes := (length_cutLsI_le (TT).br _ i k p).trans (max_le (by omega) (hx.trans hdU))
  have hes' := (length_cutLsI_le (TT).br _ i k q).trans (max_le (by omega) (hyw.trans (max_le (by omega) hdh)))
  have hc := (TT).card_ans_le ((TT).ansPaths h) hH.N1 hH.W1 (fun a => (hH.wrap a).1.1)
    (fun a l => ((hH.wrap a).2 l).1) (fun r h => (hH.rule r h).1) (fun z => (hH.ans z).1)
    (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1) (fun r h => (hH.rule r h).2.1)
    (fun z => (hH.ans z).2.1) hH.strV (by rw [List.length_map]; exact hes)
    (by rw [List.length_map]; exact hes')
  have hl := (TT).wleaves_ans_cut (HC) hH.W1 (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1)
    (fun r h => (hH.rule r h).2.1) (fun z => (hH.ans z).2.1) hH.strV (hx.trans hdU)
    (hyw.trans (max_le (by omega) hdh)) i k p q h
  exact ⟨hc.1, hc.2, fun u => (hl.1 u).trans hWa, fun v => (hl.2 v).trans hWa⟩

/-- **The cut table is within the size parameters `oTab x N`** (for Theorem 44.4) when the carried graded
data have at most `N` summands of at most `W` leaves and strings of at most `S` letters, the letters of the table are
realized within `oDm x`, and the factors and the simple units are within the integers of `x`. -/
theorem sizes_cutTab {N W S : ℕ} (hUs : Us.m ≤ oK x) (hκ : 2 + Fintype.card κ ≤ 2 + 2 ^ (2 * oQ x + 1))
    (hdimL : ∀ c ∈ bimDims (tcSymReal Od G₀ e) R D z, c ≤ oDm x)
    (hdimO : ∀ M ∈ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (UBa)))), Fintype.card M.bim.ι ≤ oDm x)
    (hkD : F.k ≤ oDm x) (hnF : (FactorsC.fac gc.Φ).length ≤ oNF x) (hfB : ∀ f ∈ FactorsC.fac gc.Φ, f ≤ oFB x)
    (hinp : Fintype.card inp.ι ≤ N) (hW : W ≤ oddW (oK x) (oL x) (oA x)) (hS : S ≤ inStrLen (oK x) (oL x))
    (hwU : ∀ a, Fintype.card (gc.ltr a).W.unit.obj.ι ≤ N ∧ ∀ i, wleaves ((gc.ltr a).W.unit.obj.P i) ≤ W)
    (hwL : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).obj.ι ≤ N ∧
      ∀ i, wleaves (((gc.ltr a).W.letter l).obj.P i) ≤ W)
    (hB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤ N ∧ ∀ i, wleaves ((gc.Rs.B r h).P i) ≤ W)
    (hA : ∀ y, Fintype.card (inp.A y).ι ≤ N ∧ ∀ i, wleaves ((inp.A y).P i) ≤ W)
    (hv : ∀ y, (inp.v y).length ≤ S) : GradTab.Sizes (TT) (oTab x N) := by
  have hK : 0 < oK x := oddTableK_pos _
  have hI : @Fintype.card (UBa).I (UBa).fin ≤ oK x :=
    (card_allBridges_I Od I.W.toLetterData Us τ org horg hfix).le.trans hUs
  have hnF' : gc.Φ.n ≤ oNF x := (FactorsC.length_fac gc.Φ).symm.le.trans hnF
  have hR : (allRules (FactorsC.fac gc.Φ)).length ≤ rulesB (oNF x) :=
    (length_allRules_le _).trans (rulesB_mono hnF)
  have hCL := card_CLu_le Od (UBa) hI
  have hnO : 2 + ((objList gc inp).length + 2 * @Fintype.card (UBa).I (UBa).fin) ≤ (oTab x N).nO := by
    rw [length_objList]
    show _ ≤ 2 + (4 * oNF x + rulesB (oNF x) + 2 * (N + 3 * oK x ^ 2 + oK x)) + 2 * oK x
    omega
  exact cutTab_sizes Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa)
    (natCarrierIso I) (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
    hvG (P := oTab x N) hκ hdimL hnO hdimO hkD hnF hfB
    (by show _ ≤ N + 3 * oK x ^ 2 + oK x; omega) (by show _ ≤ N + 3 * oK x ^ 2 + oK x; omega)
    (by show N ≤ N + 3 * oK x ^ 2 + oK x; omega) (by show 1 ≤ N + 3 * oK x ^ 2 + oK x; omega)
    (hW.trans (le_max_right _ _)) (le_max_left _ _) (hS.trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hwU hwL hB hA hv

/-- **Hypothesis `hN` of the completion at the cut table** (Theorems 44.4 and 45.2): the
skeleton, the column part and the decoding slots fit below `oN0 x (bnd prm.skel) N` when the cut table is within
`oTab x N` and the certificate has normalized moments with at most `x.1` labels. -/
theorem hN_cutTab (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N : ℕ}
    (hH : GradTab.Sizes (TT) (oTab x N)) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x)
    (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x) (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      s₀.mats.length + (colPre Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ A₀ ++
        decPart Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0 x (bnd prm.skel) N) s₀ A₀ hF).length ≤ oN0 x (bnd prm.skel) N :=
  hN_of_sizes Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0 x (bnd prm.skel) N) hkk hm
    (length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm)
    ((card_allBridges_I Od I.W.toLetterData Us τ org horg hfix).le.trans hUs)
    (fun s₀ y hy => (length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy).trans hdU)
    (fun s₀ => (length_flatW_toRows Od G₀ e R D z Gs gc inp I _ hz hO2 RT hk _ _ _).trans
      (max_le (by omega) hdh))
    (hA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hdU hdh
      le_rfl (oN0 x (bnd prm.skel) N)) le_rfl

/-- **The entries of the appended slots at the cut table are within `oTL x (bnd prm.skel) N`**
(Theorems 44.4 and 45.2): the declared slots within `dd` and `LL`, the cut table within `oTab x N`, and the
certificate with normalized moments and at most `x.1` labels. -/
theorem tl_cutTab (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N dd LL : ℕ}
    (hH : GradTab.Sizes (TT) (oTab x N)) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x)
    (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x) (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      tyNorm (.list Bal.Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
        (oN0 x (bnd prm.skel) N) s₀ A₀ hF).map DSlot.entry) ≤ oTL x (bnd prm.skel) N := by
  intro s₀ A₀ hF
  have hq : litQ I.cc ≤ oQ x := by
    rw [← I.hq, I.q₀_eq]
    exact Nat.pow_le_pow_left hwn _
  refine tlNorm_le_oTL Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0 x (bnd prm.skel) N) s₀ A₀ hF
    hW le_rfl hH hq (fun a ha => length_of_mem_colsOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT ha)
    (fun dd' => length_rowCodes Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT dd')
    (fun y hy i k p => (length_cutLsI_le (TT).br _ i k p).trans (max_le (by omega)
      ((length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy).trans hdU)))
    (fun y hy i k p q hp hq' h => ?_)
    (hN_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hmom hwn
      hm hkk hUs hdU hdh s₀ A₀ hF) le_rfl
  have H := hA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hdU hdh
    le_rfl (oN0 x (bnd prm.skel) N) s₀ y hy i k p q hp hq' h
  exact ⟨H.2.2.1, H.2.2.2⟩

/-- **The codes of the column table at the cut letters are within `oCD x`**: the carrier codes of the letters of the
shape, the columns of the representatives, the leaves and the leaf rows of the column form. -/
theorem cd_cutTab (hk : 0 < F.k) (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x)
    (hκ : 2 + Fintype.card κ ≤ 2 + 2 ^ (2 * oQ x + 1)) :
    tyNorm colDataT (colDataOf (CarrierLetters.flatTab RT
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk)) ≤ oCD x := by
  have hnc : (CarrierLetters.flatTab RT
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk).cols.length ≤
      oTabN x + 1 := by
    rw [length_colsCT Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk]
    exact Nat.succ_le_succ RT.len_le
  have hnL : (oddLeafD I.cc).length ≤ 2 * oddGensN x.1 x.2.1 + 2 * x.2.1 := by
    have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
    rw [length_oddLeafD (cc := I.cc), ← I.period_eq]
    omega
  refine (tyNorm_colData_CT_le Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk hnc
    (fun a ha => length_of_mem_colsOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT ha) (Nat.succ_le_succ hm)
    hnL).trans ?_
  have hcl : (bimDims (tcSymReal Od G₀ e) R D z).length + 2 ≤ 2 + 2 ^ (2 * oQ x + 1) + 2 := by
    rw [length_bimDims']
    omega
  unfold oCD colDataB
  gcongr
  exact le_rfl

/-- **Hypothesis `hnorm` of the completion at the cut table, up to the extension bound**
(Theorems 44.4 and 45.2): the entries
of the appended slots and the further identities of a completion are within the
enumeration bound `oddExtB` at the skeleton bound, the literal bound `LL` of the declared slots and a size `nD` of the
data of the extension within `oExtN x (bnd prm.skel) N`. -/
theorem norm_cutTab (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N dd LL : ℕ}
    (hH : GradTab.Sizes (TT) (oTab x N)) (hT : (TT).Fits) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hkk : F.k ≤ oK x) (hUs : Us.m ≤ oK x)
    (hdU : UU + 1 ≤ oDA x + 4) (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4)
    (hκ : 2 + Fintype.card κ ≤ 2 + 2 ^ (2 * oQ x + 1)) (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
        tyNorm (.list Bal.Prog.slotT) ((tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0 x (bnd prm.skel) N) s₀ A₀ hF).map DSlot.entry) +
        tyNorm (.list Bal.Prog.extraT) (exOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
          (oN0 x (bnd prm.skel) N) s₀ A₀ hF) ≤ oddExtB (bnd prm.skel) LL (oExtN x (bnd prm.skel) N) := by
  intro s₀ A₀ hF
  have hc := tyNorm_cycOf_le hmom hcexp hwn I.cc_eq I.period_eq.symm
  refine (extNorm_le_oddExtB Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk
    (oN0 x (bnd prm.skel) N) s₀ A₀ hF hW
    (tl_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hmom hwn
      hm hkk hUs hdU hdh hW s₀ A₀ hF)
    (GradTab.tyNorm_gpart_le (T := TT) hz hH hT _)
    ((cd_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix hz hO2 RT hk hmom hwn hm hκ).trans
      (Nat.le_add_right _ (oddCycN x.1 x.2.1 - tyNorm OddPal.Prog.cycT I.cc)))
    (hN_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hmom hwn
      hm hkk hUs hdU hdh s₀ A₀ hF)).trans (le_of_eq (congrArg (oddExtB (bnd prm.skel) LL) ?_))
  unfold oExtN oGP
  omega

/-- **The listed membership maps of the cut table are maps between words of at most `d₀` leaves**
(for Theorem 44.4): the
memberships of the carried graded data within `memD0 W nr S mg`, the answer tests of the decoding within
twice the answer bound at the word length `dA + 4`. -/
theorem hLd_cutTab (hk : 0 < F.k) {W S dA nr mg d₀ : ℕ} (hW1 : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe W (gc.Rs.B r h)) (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGl : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) (hdG : 3 * UU + 3 ≤ dA + 4)
    (hd1 : memD0 W nr S mg ≤ d₀)
    (hd2 : 2 * ((dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2)) ≤ d₀) :
    ∀ μ ∈ GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
      (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤ d₀ := by
  let _ : Fintype {t : CLu Od (UBa) // ¬ NZc I.W.toLetterData Us τ org horg hfix t} :=
    @Subtype.fintype _ _ (fun _ => instDecidableNot) _
  exact List.forall_mem_append.2 ⟨fun μ h => (gTab_memList_leaves Od G₀ e R D z Gs gc inp _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ hW1 hU hL hB hA hv hnr hGl μ h).trans hd1,
    fun μ h => (leaves_decMaps_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2
      RT hk hW1 hU hL hB hA hv hdG μ h).trans hd2⟩

end CutSizes

section Core

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

set_option maxHeartbeats 1600000 in
/-- **The listed data of the sorted odd branch from the column inputs** (Theorems 44.4 and 45.2): the organizers of the
components of the simple units of the natural category give a
separated family of at most `k = oddTableK q` simple units of `T_c`, one corner in each component, and when the chain
words compressed by each of them are within `p^ℓ k`, a grading part within `oddGB x` carries the listed data of the
branch at the realization of `T_c` given by `G`. -/
theorem oddListData_of_inputs (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (I : OddColumnInputs x c w Od G) (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F.k)
    (hΓ : Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFits x) (hne : 𝟙 (𝟙_ C) ≠ 0) :
    ∃ (J : Type) (_ : Fintype J)
      (o : J → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
      (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ)))
      (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ)) (hsep : CornerSep o),
      Fintype.card J ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
      ((∀ κ (w' : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj
          (cmpRange (o κ) (listObj (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w'))).bim.ι ≤
            oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1)) →
        ∃ g : GPart, tyNorm gPartT g ≤ oddGB x ∧
          OddListData x (reqLenLib x) c w L rows fin Od sums Q o hs hsep (tcRealization Od G) g) := by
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
  obtain ⟨Gs, E₀, d₀, mg, hall, hGl, hd, hdW, hdF, hGsN, hmg, hd₀, hE₀, hcov⟩ :=
    exists_detGenAll Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
      (n := 2 * oddTableQ x.1 x.2.1) (p := oddDimP (oddTableQ x.1 x.2.1)) (k := oddTableK (oddTableQ x.1 x.2.1))
      hΓ hk hJk hkp hw (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) *
        (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) (4 * oddTableQ x.1 x.2.1 + 4)
      (2 * oddQLen₀ x)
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
  obtain ⟨fac, hfac, hfacB, GR, hbrg, hU0, hL0, hB0, hA0, eJ, hZv, Tr, Gr, hGr0, hGradd, hvG⟩ :=
    exists_detGR Od rows fin Q sums I.W (oddUs rows fin)
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W))
      (hmF.trans hk) (unitSplit_m_pos hne _) (le_max_left _ _) (a' := 4 * oddTableQ x.1 x.2.1 + 4) (by omega)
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
  have hMgQ := detMg_le_oddQLen x
  have hAnsQ : Loops.Cut.ansD0 (oK x) (oL x) (oA x) (oDA x) ≤ (oddParams x).2.2.2.1 :=
    (ansD0_le_oddQLen₀ x).trans (oddQLen₀_le_oddQLen x)
  have hdF' : 2 * Loops.Cut.ansD0 (oK x) (oL x) (oA x) (oDA x) ≤ d₀ :=
    (Nat.mul_le_mul_left 2 (ansD0_le_oddQLen₀ x)).trans hdF
  have hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ (oddParams x).2.2.2.1 := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans (hmg.trans hMgQ)
  have hCovT := SumSharpCov.mono hcov (hmg.trans hMgQ)
  -- the declared slots and the count of the generators
  have hncc : I.cc.2.2.1 ≤ x.1 := by
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    rw [Nat.pow_left_injective (by norm_num) h4]
    exact hwn
  have hCntQ : oddCntX x ≤ (oddParams x).2.2.2.2.1 := (le_oddCntN x).trans hx.cnt_le
  have hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ (oddParams x).2.2.2.2.1 := by
    have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
    rw [length_oddDecl, ← I.period_eq]
    exact (Nat.add_le_add (Nat.add_le_add_right hg _) hGsN).trans hCntQ
  have hDecQ : oDeclX x ≤ (oddParams x).2.2.2.1 := declDim_le_oddQLen x
  have hLitN : ∀ g ∈ oddGens I.cc, tyNorm (.list (.list Prog.numT)) (oddPalState I.cc g).2.2 ≤
      oddLitN x.1 x.2.1 x.2.2.1 := fun g hg =>
    (tyNorm_oddPalState_le_oddLitX I.cc hncc I.period_eq.symm g hg).trans (le_oddLitN x)
  have hWd : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParams x).2.2.2.1 (oddParams x).2.2.2.2.2.1 :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ
      fun g hg => (hLitN g hg).trans hx.litN_le
  have hWN : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParams x).2.2.2.1 (oddLitN x.1 x.2.1 x.2.2.1) :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ hLitN
  -- the realized sizes of the letters of the cut table
  have hk1 : 0 < oK x := oddTableK_pos _
  have hDS : max 1 (oP x) ^ (2 * oK x + 1) * oK x ≤ oDm x := (le_oddDmS hk1).trans (le_max_right _ _)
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
  have hdimL : ∀ c ∈ bimDims (tcSymReal Od G _) _ _ (zeroRangeOf _), c ≤ oDm x :=
    bimDims_le_of_gl (tcSymReal Od G _) _ _ (zeroRangeOf _) id_zeroRangeOf (fun l =>
      (card_detGlT_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw l).trans (le_max_left _ _))
  have hdimO := card_natOuter_le Od G _ _ _ Gs GR.gc GR.inp (fun b => I.Gw.obj (I.D.letter b))
    (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
      (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) (Dm := oDm x)
    (fun b => (I.card_letter b).trans (hPB.1.trans hDS))
    (fun o ho => (card_objV_le Od G _ _ _ Gs GR hDZ o ho).trans (max_le (le_max_right _ _) hDS))
    (fun i => by
      have h := card_allBridges_le G Od I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
        (oddOrg_fix rows fin I.W) (fun t => by
          rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
          exacts [hpt u, I.card_chain s]) hk (hmF.trans hk) i
      exact ⟨h.1.trans (hPB.2.2.trans hDS), h.2.trans (hPB.2.2.trans hDS)⟩)
  have hkD : F.k ≤ oDm x := hk.trans (hPB.2.1.trans hDS)
  -- the factors and the simple units within the integers of the code
  have hm1 : (oddUs (Od := Od) rows fin).m ≤ oK x := hmF.trans hk
  have hnF : (FactorsC.fac GR.gc.Φ).length ≤ oNF x := by
    rw [GR.fac_eq]
    exact (length_sumFac_le hfac).trans (Nat.mul_le_mul_right _ hJk)
  have hfB : ∀ f ∈ FactorsC.fac GR.gc.Φ, f ≤ oFB x := by
    rw [GR.fac_eq]
    exact le_of_mem_sumFac hfacB
  have hNS := le_oddNSX x ((Fintype.card_subtype_le (fun t : CLu Od (allBridges I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W)
        (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t)).trans
    (card_CLu_le Od _ ((card_allBridges_I Od I.W.toLetterData (oddUs rows fin) _ _ _ _).le.trans hm1))) hΓ
  have hGd : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤
      detMg (2 * oQ x) (oP x) (oK x) (oL x) (oA x) (2 * oddQLen₀ x) := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans hmg
  -- the bounds of the carried graded data
  have hW1 : 1 ≤ Loops.Cut.oddW (oddTableK (oddTableQ x.1 x.2.1)) (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1
      x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) (4 * oddTableQ x.1 x.2.1 + 4) :=
    le_max_of_le_right (le_max_of_le_right (by omega))
  have hnr : ∀ r : Rule GR.gc.Φ.n, r.Legal GR.gc.Φ → (r.lhs GR.gc.Φ).length ≤ Loops.Cut.ruleLen
      (oddTableK (oddTableQ x.1 x.2.1)) (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) *
        (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))) := fun r _ =>
    length_lhs_le_of_fac (fun f hf => by
      rw [GR.fac_eq] at hf
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
      exact hfacB _ f hj) r
  have hdM : d₀ ≤ reqLenLib x := hd₀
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
          (eJ y).1)))) hvG id_zeroRangeOf hO2 RT hk0 (detE0 (2 * oQ x) (oP x) (oK x) (oL x) (oA x) (2 * oddQLen₀ x)) _
          (prm := oddParams x) (bnd := pairBndST (reqLenLib x)) L hGs hcnt hWd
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
      (hLd_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf hO2 RT hk0 hW1 (fun a i => (GR.wrap_len a).1.2 i) (fun a l i => ((GR.wrap_len a).2 l).2 i)
        (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i) (fun y => (hZv y).2) hnr hGl
        (by unfold oDA oQ oddWordLen; omega) hdW hdF') μ hμ) hE₀)
    (W := Loops.Cut.oddW (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1)))
      (4 * oddTableQ x.1 x.2.1 + 4))
    (S := Loops.Cut.inStrLen (oddTableK (oddTableQ x.1 x.2.1))
      (max 4 ((oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2) * (2 * oddTableK (oddTableQ x.1 x.2.1) - 1))))
    (dA := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) hW1 (fun a i => (GR.wrap_len a).1.2 i)
    (fun a l i => ((GR.wrap_len a).2 l).2 i) (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i)
    (fun y => (hZv y).2) (by unfold oddWordLen; omega) (by rw [← I.period_eq]; omega) hAnsQ
    (hN_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG id_zeroRangeOf
      hO2 RT hk0
      (sizes_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) le_rfl le_rfl
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      hmom hwn hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega))
    (fun s₀ A₀ hF => (norm_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _
      hvG id_zeroRangeOf hO2 RT hk0
      (sizes_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG hm1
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
        ((le_oddExtraN x).trans hx.extraN_le))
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
    hCovT (reqLenLib x)
    (fun μ hμ => by
      have h := (hLd_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf hO2 RT hk0 hW1 (fun a i => (GR.wrap_len a).1.2 i) (fun a l i => ((GR.wrap_len a).2 l).2 i)
        (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i) (fun y => (hZv y).2) hnr hGl
        (by unfold oDA oQ oddWordLen; omega) hdW hdF' μ hμ).trans hdM
      exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩)
  refine ⟨_, ?_, fun _ => hsup⟩
  -- the size of the grading part
  refine (GradTab.tyNorm_gpart_le (T := _) id_zeroRangeOf
    (sizes_cutTab Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ _ _ _ _ _ hvG hm1
      (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) le_rfl le_rfl
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _)) _).trans ?_
  exact le_oddGB x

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

/-- **The listed data of the sorted odd branch at the lift detectors from the column inputs**
(Theorems 44.4 and 45.2): the
hypothesis `LiftListedData` of `oddSupplyAt_of_lift`, from column inputs at the detector data of
the total-zero lifts and the realization of the ambient given by `G₀`. -/
theorem liftListedData_of_inputs (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : StarSubalgebra ℂ (Matrix ι ι ℂ)} {F₀ : RefFrobenius A}
    (G₀ : BimFunctor d F₀) (rows : ∀ Y : C, d.toComplexDagger.RowState Y)
    (fin : ∀ Y Y' : C, FiniteDimensional ℂ (Y ⟶ Y')) (mate : SelfMate (d := d) X)
    (I : OddColumnInputs x c w (liftDetectorData B ru X hru fix hut law symm hn gram)
      (aAmbientRealization G₀ (lobj X)))
    (hk : F₀.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F₀.k)
    (hΞ : Fintype.card Ξ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFits x) :
    LiftListedData B ru X hru fix hut law symm hn gram x (reqLenLib x) (oddGB x) c w L G₀ rows fin mate := fun hne =>
  oddListData_of_inputs x c w L (aAmbient_rows (lobj X) rows) (aAmbient_finiteDimensional (lobj X) fin)
    (liftDetectorData B ru X hru fix hut law symm hn gram) (liftAmbient_sums B.real ru X hru fix hut law)
    (liftCentralDuals B.real ru X hru fix hut law symm mate) (aAmbientRealization G₀ (lobj X)) I hk hk0 hΞ hmom hwn
    hcexp hm hx (aAmbient_unit_ne_zero (lobj X) hne)

end Lift

end SymPlGH.Decision.Compile.Bal.OddCol
