module

public import SymPlGH.Paper.Section44CutTabLayout
public import SymPlGH.Paper.Section44PrintedListData
public import SymPlGH.Paper.Section44GradingPartRowsPrinted
public import SymPlGH.Paper.Section44SizeTransportCut
public import SymPlGH.Paper.Section44OuterLayout

/-!
# The printed rows on the grading part of the completed shapes of the cut table (Table 45.bounds)

The completed shapes of the cut table (`skelSupplyQ_cutTab_half`) carry the layout of the column part, the letters
of the table and the membership bounds `MemQ`. With bounds of the graded data at the printed integers, these give
row 17 and the printed rows on the grading part (`PrintedRowsG`) of every completed shape (`QPrinted`,
`qPrinted_cutTab`): the components and the factors (rows 13, 20), the conjugates, grade words, relations and carried
wires (rows 22–24a), the memberships (row 24b, through `memListFix_leaves`, `letMapsGen_leaves` and the answer row),
and (VB2) through the realized sizes of the carried presented objects (`cutTab_vb2_wrap`, `cutTab_vb2_rule`,
`cutTab_vb2_ans`).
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
open SymPlGH.Paper.PrintedRows

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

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


local notation "LM" => GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
  (cutGens Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT)


/-- Row 21, third quantity: the dimension `ν_num + n_P^{l_s}` of a grade wire and of its dual. -/
def dGradeP (n δ : ℕ) : ℕ := nuNum n + nP n ^ gradeWireLen (nuNum n) (lCut n δ)

/-- Row 24, third quantity: the dimension `ν_num n_P^k`, `k = max {2 l_ord l_s, 2ν_num + 1 + l_gw l_s}`, of the wire
`D` of a relation and of the wire `A_C` of a carried wire. -/
def dRelP (n δ : ℕ) : ℕ := nuNum n * nP n ^ max (2 * ordLen (nuNum n) (lCut n δ) * gradeWireLen (nuNum n) (lCut n δ))
  (2 * nuNum n + 1 + lGw n δ * gradeWireLen (nuNum n) (lCut n δ))

/-- **The printed dimensions of the outer letters of a grading part** (Theorem 44.4; Table 45.bounds, rows 18, 21
and 24; (PC2)): in the layout of the table (`OuterLayout`), the leg wires of dimension at most `ν_num n′`, the grade
wires and their duals at most `ν_num + n_P^{l_s}`, the wires `D` of the relations and `A_C` of the carried wires at
most `ν_num n_P^k`, the objects `car(X)` of the carried wires at most `n_P^{2ν_num − 1}` (Section 45: "≤ n_P^{2n_num−1},
by row 18") and the connecting wires at most `n_P^{ν_num − 1}`. -/
def OuterPrinted (n δ : ℕ) (g : GPart) : Prop :=
  OuterLayout (nuNum n * nPrime n) (dGradeP n δ) (dRelP n δ) (nP n ^ (2 * nuNum n - 1)) (dRelP n δ)
    (nP n ^ (nuNum n - 1)) g

/-- **The printed rows of a completed shape given by the listed data** (Table 45.bounds): row 17 on the layout of
its completion, the rows on the grading part `g` (`PrintedRowsG`) and the dimensions of its outer letters
(`OuterPrinted`). -/
def QPrinted (n δ : ℕ) (g : GPart) (s : Shape) : Prop :=
  (∃ lay : ColsLayout, s.fillUniv.layout ColsLayout = some lay ∧ lay.2.1.tail.length ≤ nRep n δ) ∧
    PrintedRowsG n δ s.fillUniv g ∧ OuterPrinted n δ g

theorem nI_cutTab : (TT).nI = Us.m := card_allBridges_I Od I.W.toLetterData Us τ org horg hfix

set_option maxHeartbeats 1600000 in
/-- **The completed shapes of the cut table are within the printed rows on the grading part** (Table 45.bounds,
rows 13, 17, 20, 22–24, (VB2)): from bounds of the graded data at the printed integers of `n` and `δ` — at most
`ν_num` simple units, the factors of row 20, wraps of at most `Mw ≤ l_cj` leaves, objects of the rules and of the
input letters of at most `Mr ≤ l_rel`, input strings of at most `S ≤ l_gw` letters, (VB2) at the realized
dimensions, at most `n_rep` representatives — and the membership rows `memD0P Mw Mr nr S 0 ≤ l_fix`,
`Mw mg ≤ l_cj (len_{n_rk+β} + 2n_cmp + 6)` and the answer row at `l_pre = 3U` within `l_fix`. -/
theorem qPrinted_cutTab (hk : 0 < F.k) {n δ : ℕ} (N₀ : ℕ) {U : ℕ} (hU2 : 2 ≤ U)
    (hrepU : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U) (hrep : RT.reps.length ≤ nRep n δ)
    (hm : Us.m ≤ nuNum n) (hfacN : (FactorsC.fac gc.Φ).length ≤ nuNum n ^ 2)
    (hfacB : ∀ o ∈ FactorsC.fac gc.Φ, o ≤ lCut n δ ^ (nuNum n ^ 2))
    {Mw Mr nr S mg W₀ : ℕ} (hM1 : 1 ≤ Mw) (hMw : Mw ≤ W₀) (hMr : Mr ≤ W₀)
    (hU : ∀ a, LeavesLe Mw (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe Mr (gc.Rs.B r h)) (hA : ∀ y, LeavesLe Mr (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg)
    (hMwC : Mw ≤ lCj n δ) (hMrR : Mr ≤ lRel n δ) (h1R : 1 ≤ lRel n δ) (hSG : S ≤ lGw n δ)
    (hfixB : memD0P Mw Mr nr S 0 ≤ lFix n δ) (hgen : Mw * mg ≤ lCj n δ * (lenListed n δ + 2 * nCmp n + 6))
    (hans : ansLenPaper (3 * U) S W₀ ≤ lFix n δ)
    (hcB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (gc.Rs.B r h).X)).bim.ι ^ 2))
    (hcA : ∀ y, Fintype.card (inp.A y).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (inp.A y).X)).bim.ι ^ 2))
    (hdL : ∀ b, Fintype.card (I.Gw.obj (I.D.letter b)).bim.ι ≤ nuNum n * nPrime n)
    (hdS : ∀ a, Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.s)).bim.ι ≤ dGradeP n δ ∧
      Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).g.sb)).bim.ι ≤ dGradeP n δ)
    (hdB : ∀ r (h : r.Legal gc.Φ), Fintype.card ((natReal Od G₀).obj (widen (gc.Rs.B r h).X)).bim.ι ≤ dRelP n δ)
    (hdZ : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.Z y))).bim.ι ≤ nP n ^ (2 * nuNum n - 1))
    (hdA : ∀ y, Fintype.card ((natReal Od G₀).obj (widen (inp.A y).X)).bim.ι ≤ dRelP n δ)
    (hdC : ∀ i, Fintype.card ((natReal Od G₀).obj (natUnit Od ((UBa).Db i))).bim.ι ≤ nP n ^ (nuNum n - 1) ∧
      Fintype.card ((natReal Od G₀).obj (natUnit Od ((UBa).Db' i))).bim.ι ≤ nP n ^ (nuNum n - 1)) :
    ∀ s : Shape, (∃ lay : Cols.ColsLayout, s.fillUniv.layout Cols.ColsLayout = some lay ∧
        lay.2.1.tail.length = RT.reps.length ∧ s.fillUniv.dims = bimDims (tcSymReal Od G₀ e) R D z ∧
        s.fillUniv.kdim = F.k ∧ (TT).MemQ hz (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT) F.k N₀
          [] s.fillUniv lay) →
      QPrinted n δ (GradTab.gpartOf (TT) hz F.k N₀ []) s := by
  rintro s ⟨lay, hlay, htail, hdims, hkdim, hmq⟩
  have hAc : ∀ i, (LeavesLe Mr ((TT).inp.A i) ∧ ((TT).inp.v i).length ≤ S) ∨
      (LeavesLe 1 ((TT).inp.A i) ∧ ((TT).inp.v i).length = 0) := by
    rintro (y | y)
    · exact Or.inl ⟨fun i => hA y i, hv y⟩
    · exact Or.inr ⟨leavesLe_ofWord_empty le_rfl, rfl⟩
  have hFixL : ∀ μ ∈ (TT).memListFix, wleaves μ.1 + wleaves μ.2.1 ≤ lFix n δ := fun μ hμ =>
    ((TT).memListFix_leaves hM1 (fun a i => hU a i) (fun a l i => hL a l i)
      (fun r h => leavesLe_ofGens_B hEq _ r h (fun i => hB r h i)) hAc hnr μ hμ).trans hfixB
  have hGenL : ∀ μ ∈ (TT).letMapsGen, wleaves μ.1 + wleaves μ.2.1 ≤
      lCj n δ * (lenListed n δ + 2 * nCmp n + 6) := fun μ hμ =>
    ((TT).letMapsGen_leaves (fun a i => hU a i) (fun a l i => hL a l i) hGs μ hμ).trans hgen
  have h1 : Mw ≤ W₀ + 1 := by omega
  have h2 : Mr ≤ W₀ + 1 := by omega
  have hDecL : ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT),
      wleaves μ.1 + wleaves μ.2.1 ≤ lFix n δ := fun μ hμ =>
    (leaves_decMaps_cutTab_ansLenPaper_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG
      hz hO2 RT hk hU2 hrepU hwU (fun a => (hU a).mono h1) (fun a l => (hL a l).mono h1)
      (fun r h' => (hB r h').mono h2) (fun y => (hA y).mono h2) hv μ hμ).trans hans
  have hOut : OuterPrinted n δ (GradTab.gpartOf (TT) hz F.k N₀ []) :=
    outerLayout_gpartOf Od G₀ e R D z Gs gc inp (fun b => I.Gw.obj (I.D.letter b)) (UBa) (TT) hz F.k N₀ _ rfl
      ((nI_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG).trans
        (card_allBridges_I Od I.W.toLetterData Us τ org horg hfix).symm)
      (by
        have h := Fintype.card_le_of_injective (fun y : inp.ι => (GradTab.eZ (TT)).symm (Sum.inl y))
          (fun a b hab => Sum.inl_injective ((GradTab.eZ (TT)).symm.injective hab))
        rwa [Fintype.card_fin] at h)
      hdL hdS hdB hdZ hdA hdC
  refine ⟨⟨lay, hlay, htail ▸ hrep⟩, ?_, hOut⟩
  refine (TT).printedRowsG_gpartOf hz F.k N₀ _ s.fillUniv ?_ hfacN hfacB
    (fun a i => (hU a i).trans hMwC) (fun a l i => (hL a l i).trans hMwC)
    (fun r h i => (leavesLe_ofGens_B hEq _ r h (fun i => hB r h i) i).trans hMrR) ?_ ?_ ?_
    (cutTab_vb2_rule Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa)
      (natCarrierIso I) (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
      hvG hcB)
    (cutTab_vb2_ans Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa)
      (natCarrierIso I) (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
      hvG hcA)
    (le_of_eq hkdim.symm) (congrArg List.length hdims) (fun i _ => by rw [Shape.dim, hdims]) ?_
  · rw [nI_cutTab]
    exact hm
  · rintro (y | y)
    · exact fun i => (hA y i).trans hMrR
    · exact (leavesLe_ofWord_empty le_rfl).mono h1R
  · rintro (y | y)
    · show (expsOf gc.Φ (grade y)).length ≤ (FactorsC.fac gc.Φ).length
      simp [expsOf, FactorsC.length_fac]
    · exact Nat.zero_le _
  · rintro (y | y)
    · exact (hv y).trans hSG
    · exact Nat.zero_le _
  · intro lay' hlay'
    have e : lay = lay' := Option.some_injective _ (hlay.symm.trans hlay')
    subst e
    exact hmq _ _ hFixL hGenL hDecL

end Asm

end SymPlGH.Decision.Compile.Bal.OddCol
