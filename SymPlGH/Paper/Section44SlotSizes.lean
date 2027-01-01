module

public import SymPlGH.Paper.PlainLengths.SizeInts
public import SymPlGH.Paper.PlainLengths.SumTop

/-!
# The sizes of the appended slots of a completion (Section 41.4, (VB1))

At the lengths of a parameter `Λ`, every slot appended by the completion of a skeleton within `B` (the column part,
the decoding slots, the padding and the slots of the graded table) has at most `oSlotXP Λ x B N` rows and columns
(`tlSlots_le_oSlotXP`): the bounds of the norm of these slots (`tlNorm_le_oTLP`), slot by slot.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Algorithm
open SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable (Λ : PlainLengths)

section Completion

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
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀
local notation "CT" => CarrierLetters.flatTab RT
  (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z

/-- **The appended slots of a completion have at most `oSlotXP Λ x B N` rows and columns** for a skeleton within
`B`, a graded table within `oTabP Λ x N`, and the column table and the decoding within the integers of `x`. -/
theorem tlSlots_le_oSlotXP {dd LL B N : ℕ} (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) (hB : bnd prm.skel ≤ B)
    (hH : T.Sizes (oTabP Λ x N)) (hq : litQ I.cc ≤ oQ x) (hU : ∀ a ∈ (CT).cols, a.1.length ≤ oU x)
    (hrc : ∀ dd', (rowCodes I.cc (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl
      rfl).cL (CT).cols dd').length ≤ 2 * oU x + 2)
    (hE : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p : List T.br.I),
      (GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).length ≤ oDA x + 4)
    (hWa : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ oWaP Λ x N) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ oWaP Λ x N) :
    ∀ h ∈ TL, h.1 ≤ oSlotXP Λ x B N ∧ h.2.1 ≤ oSlotXP Λ x B N := by
  have hstrip : tyMax Bal.Prog.shapeT (Shape.strip s₀) ≤ B := (hF.within hW).1.trans hB
  have hkd : s₀.kdim ≤ B := (strip_bounds hstrip).2.1
  have hdm : ∀ c, (extData (tcSymReal Od G₀ e) R D hz
      (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB)))).dimU c ≤ oDmP Λ x :=
    T.dimU_le hz hH
  have hLt1 : s₀.kdim * (numC01 + 3) ≤ oSlotLtP Λ x B := Nat.mul_le_mul_right _ (by omega)
  have hLt2 : (oTabP Λ x N).Dm * (numC01 + 3) ≤ oSlotLtP Λ x B := Nat.mul_le_mul_right _ (by
    show oDmP Λ x ≤ B + oDmP Λ x
    omega)
  have hq2 : litQ I.cc * litQ I.cc ≤ oQ x * oQ x := Nat.mul_le_mul hq hq
  have hCP : ∀ h ∈ CP, SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h := fun h hh =>
    (slotLe_colTl (CT) hdm hq (le_of_eq I.period_eq.symm) hU hrc s₀.kdim (s₀.trL A₀) h hh).mono
      (by unfold oSlotXP; omega) hLt1
  have hDP : ∀ h ∈ DP, SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h := fun h hh =>
    (T.slotLe_decTl hz hci hF hk (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) hdm
      (cdim_le_of_strip hstrip) (Be := B + 1) (by omega)
      (fun e he => (eall_tok_le hstrip he).trans (Nat.le_succ B)) hH.strV (litQ I.cc * litQ I.cc) (CT).dec
      (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀) (LAY).2.1 (LAY).toRows.2.2.1 hE hWa h hh).mono
      (by unfold oSlotXP; simp only [show B + 1 + 1 = B + 2 from rfl]; omega) (Nat.zero_le _)
  have hGT : ∀ h ∈ GradTab.gtlOf T hz F.k [], SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h :=
    fun h hh => (T.slotLe_gtlOf hz hH [] h hh).mono
      (by unfold oSlotXP; simp only [show (oTabP Λ x N).Dm = oDmP Λ x from rfl]; omega) hLt2
  intro h hh
  unfold tlOf padSlots at hh
  rcases List.mem_append.1 hh with hh | hh
  · rcases List.mem_append.1 hh with hh | hh
    · rcases List.mem_append.1 hh with hh | hh
      · exact ⟨(hCP h hh).1, (hCP h hh).2.1⟩
      · exact ⟨(hDP h hh).1, (hDP h hh).2.1⟩
    · rw [List.eq_of_mem_replicate hh]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact ⟨(hGT h hh).1, (hGT h hh).2.1⟩

end Completion


section Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Tensor.Symmetry SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Fine SymPlGH.Assembly

variable {Λ : PlainLengths} (hΛ : Λ.Valid) (hMem : Λ.MemValid)
include hΛ hMem

section CutSizes2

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

/-- **The appended slots of a completion at the cut table have at most `oSlotXP Λ x (bnd prm.skel) N` rows and
columns** (Section 41.4, (VB1)), at the slot bound `oN0P Λ x (bnd prm.skel) N` of `tl_cutTabP`. -/
theorem slots_cutTabP (hk : 0 < F.k) {prm : PairInts} {bnd : SkelInts → ℕ} {N dd LL : ℕ}
    (hH : GradTab.Sizes (TT) (oTabP Λ x N)) (hwn : w.n ≤ x.1) (hdU : UU + 1 ≤ oDA x + 4)
    (hdh : 2 * 2 ^ (I.cc.1 + 1) ≤ oDA x + 4)
    (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) :
    ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0P Λ x (bnd prm.skel) N) s₀ A₀ hF,
        h.1 ≤ oSlotXP Λ x (bnd prm.skel) N ∧ h.2.1 ≤ oSlotXP Λ x (bnd prm.skel) N := by
  intro s₀ A₀ hF
  have hq : litQ I.cc ≤ oQ x := by
    rw [← I.hq, I.q₀_eq]
    exact Nat.pow_le_pow_left hwn _
  refine (tlSlots_le_oSlotXP Λ) Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk (oN0P Λ x (bnd prm.skel) N) s₀
      A₀ hF
    hW le_rfl hH hq (fun a ha => length_of_mem_colsOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT ha)
    (fun dd' => length_rowCodes Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT dd')
    (fun y hy i k p => (length_cutLsI_le (TT).br _ i k p).trans (max_le (by omega)
      ((length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I _ hz hO2 RT hy).trans hdU)))
    (fun y hy i k p q hp hq' h => ?_)
  have H := hA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hH hdU hdh
    le_rfl (oN0P Λ x (bnd prm.skel) N) s₀ y hy i k p q hp hq' h
  exact ⟨H.2.2.1, H.2.2.2⟩

end CutSizes2

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol
