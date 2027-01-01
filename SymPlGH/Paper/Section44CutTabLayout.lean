module

public import SymPlGH.Paper.Section44PrintedCutoff
public import SymPlGH.Paper.Section44LayoutReps
public import SymPlGH.Paper.Section44SupplyAtLength
public import SymPlGH.Paper.Section44SizeTransportCut

/-!
# The listed data at the cut table with the layout of the completions (Table 45.bounds, rows 17, 19)

`skelSupply_cutTab_of` and `skelSupply_cutTab_half` (Section44PrintedCutoff) in the predicate form
`SkelSupplyTAt`: every completed shape reads a layout whose columns after the zero column are the
representatives of the column table (`skelSupplyQ_cutTab_of`, `skelSupplyQ_cutTab_half`).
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
open SymPlGH.Paper.PrintedRows (SkelSupplyTAt)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v


/-- The objects `B_r` of graded checks over an equal family of generators are the same objects. -/
theorem GradedChecks.ofGens_B_X {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
    {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} (h : G₁ = G₂)
    (gc : GradedChecks (d := d) G₁) (r : Rule gc.Φ.n) (hr : r.Legal gc.Φ) :
    ((gc.ofGens h).Rs.B r hr).X = (gc.Rs.B r hr).X := by
  subst h; rfl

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

/-- **The objects `B_r` of the rules of the cut table are single letters.** -/
theorem cutTab_ol_B (r : Rule (TT).gc.Φ.n) (hr : r.Legal (TT).gc.Φ) :
    ((extData (tcSymReal Od G₀ e) R D hz (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (UBa))))).flatCat.ol ((TT).gc.Rs.B r hr).X).length = 1 := by
  rw [show ((TT).gc.Rs.B r hr).X = _ from GradedChecks.ofGens_B_X hEq (gChecks Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (brObs Od (UBa)) (natCarrierIso I) (natCarrierIso_unitary I)) r hr]
  rfl

/-- **The objects `A_Z` of the input letters of the cut table have at most one letter**: one for a chosen cut
letter, none for the others. -/
theorem cutTab_ol_A (y : (TT).inp.ι) :
    ((extData (tcSymReal Od G₀ e) R D hz (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (UBa))))).flatCat.ol ((TT).inp.A y).X).length ≤ 1 := by
  rcases y with y | y
  · exact le_of_eq rfl
  · exact le_of_eq rfl

/-- The label exponents of the input letters of the cut table are at most the factors. -/
theorem cutTab_exps (y : (TT).inp.ι) : ((TT).exps y).length ≤ (TT).fac.length := by
  rcases y with y | y
  · show (expsOf gc.Φ (grade y)).length ≤ (FactorsC.fac gc.Φ).length
    simp [expsOf, FactorsC.length_fac]
  · exact Nat.zero_le _

/-- **The listed data of the odd column at the cut table with the layout of the completions, at a cutoff
`ℓ ≥ (3U + 2)(2m − 1)`**
(Theorem 44.4, Steps 3 and 4; Table 45.bounds, row 19): the completion of every skeleton by the
column part, the decoding slots and the slots of the cut table carries the data of the branch, for
any bound `U ≥ 2` of the words of the representatives of the table and of the leaves, under the
hypotheses of the completion at the cut table. -/
theorem skelSupplyQ_cutTab_of (hk : 0 < F.k)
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
        prm.2.2.2.2.2.2) (dM : ℕ)
    (hLlv : ∀ μ ∈ LM, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM)
    (Sz : ℕ) (lits : List (List (List NumC))) (hSz0 : bnd prm.skel ≤ Sz)
    (hSzT : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF, h.1 ≤ Sz ∧ h.2.1 ≤ Sz)
    (hlits : ∀ p ∈ oddPal I.cc, p.2.2 ∈ lits)
    (hrepL : ∀ r ∈ RT.reps, r.2.wd.length ≤ SymPlGH.Paper.PrintedRows.lRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hrepN : RT.reps.length ≤ SymPlGH.Paper.PrintedRows.nRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hcU : ∀ a, Fintype.card (gc.ltr a).W.unit.ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).W.unit.obj.X)).bim.ι ^ 2))
    (hc_l : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen ((gc.ltr a).W.letter l).obj.X)).bim.ι ^ 2)) :
    SkelSupplyTAt (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) &&
        gpOK s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])))
      (fun s => fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) (ZetaEnv (tOf c w) L₀)
      (fun s => ∃ lay : Cols.ColsLayout, s.fillUniv.layout Cols.ColsLayout = some lay ∧
        lay.2.1.tail.length = RT.reps.length ∧ s.fillUniv.dims = bimDims (tcSymReal Od G₀ e) R D z ∧
        s.fillUniv.kdim = F.k ∧ (TT).MemQ hz (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT) F.k N₀
          [] s.fillUniv lay ∧
        (SymPlGH.Paper.PrintedRows.CatSharp s →
          SymPlGH.Paper.PrintedRows.VB1Cut c w s (GradTab.gpartOf (TT) hz F.k N₀ []) lay N₀ Sz lits (I.m + 1)))
      (oddDecl I.cc I.iota) Gs :=
  skelSupplyQ_completion Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) n (LM) hk N₀ L₀ hGs hcnt hW hT
    (hv0_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG ℓ aι cJ Tr Gr hGr0 hgrade)
    (hvan_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hcomp ℓ aι haι
      cJ Tr Gr hGr0 hGradd hgrade hcJ hU2 hrep hwU hk hℓ)
    (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_left _ h) hgen
    (hlenA_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hrep hW1 hU
      hL hB hA hv hdU hdh N₀ hans)
    hN (fun s₀ _ hy => hnat_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2
      RT hk N₀ s₀ hy) hnorm dM hLlv Sz lits hSz0 hSzT hlits
    (fun y => cutTab_exps (y := y) ..) (fun r hr => cutTab_ol_B (r := r) (hr := hr) ..)
    (fun y => cutTab_ol_A (y := y) ..) hrepL hrepN
    (fun a c _ => cutTab_vb2_wrap Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa)
      (natCarrierIso I) (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
      hvG hcU hc_l a c)

/-- **The listed data of the odd column at the cut table at half the leaf bound, with the layout of the
completions** (Theorem 44.4,
Steps 3 and 4; Table 45.bounds, rows 17 and 19): when the leaf bound is `2 w'` and the
representatives of the table have depth `< N`, the cutoff `ℓ ≥ (3u' + 2)(2m − 1)` suffices, with
`u' = 2^N w'`. At the leaf bound `6δ` of the construction, `u' = 2^N (3δ)` and `3u' = ℓ_pre`. -/
theorem skelSupplyQ_cutTab_half (hk : 0 < F.k)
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
        prm.2.2.2.2.2.2) (dM : ℕ)
    (hLlv : ∀ μ ∈ LM, wleaves μ.1 ≤ dM ∧ wleaves μ.2.1 ≤ dM)
    (Sz : ℕ) (lits : List (List (List NumC))) (hSz0 : bnd prm.skel ≤ Sz)
    (hSzT : ∀ (s₀ : Shape) (A₀ : ℕ → FM)
      (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀),
      ∀ h ∈ tlOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) hk N₀ s₀ A₀ hF, h.1 ≤ Sz ∧ h.2.1 ≤ Sz)
    (hlits : ∀ p ∈ oddPal I.cc, p.2.2 ∈ lits)
    (hrepL : ∀ r ∈ RT.reps, r.2.wd.length ≤ SymPlGH.Paper.PrintedRows.lRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hrepN : RT.reps.length ≤ SymPlGH.Paper.PrintedRows.nRep w.n (SymPlGH.Paper.PrintedRows.printedPeriod w))
    (hcU : ∀ a, Fintype.card (gc.ltr a).W.unit.ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).W.unit.obj.X)).bim.ι ^ 2))
    (hc_l : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen ((gc.ltr a).W.letter l).obj.X)).bim.ι ^ 2)) :
    SkelSupplyTAt (tcSymReal Od G₀ e) R D hz prm dM bnd
      (fun s => oddRV oddMoreW c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) &&
        gpOK s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) && s.plainGensListed)
      (fun s => oddTests c w s (fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])))
      (fun s => fillReq s (GradTab.gpartOf (TT) hz F.k N₀ [])) (ZetaEnv (tOf c w) L₀)
      (fun s => ∃ lay : Cols.ColsLayout, s.fillUniv.layout Cols.ColsLayout = some lay ∧
        lay.2.1.tail.length = RT.reps.length ∧ s.fillUniv.dims = bimDims (tcSymReal Od G₀ e) R D z ∧
        s.fillUniv.kdim = F.k ∧ (TT).MemQ hz (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT) F.k N₀
          [] s.fillUniv lay ∧
        (SymPlGH.Paper.PrintedRows.CatSharp s →
          SymPlGH.Paper.PrintedRows.VB1Cut c w s (GradTab.gpartOf (TT) hz F.k N₀ []) lay N₀ Sz lits (I.m + 1)))
      (oddDecl I.cc I.iota) Gs :=
  skelSupplyQ_cutTab_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk
    (I.two_le_half hw2) (fun r hr => I.wd_length_le_half hw2 r.2 (hdep r hr)) (OddColumnInputs.leaf_le_half hw2)
    n N₀ L₀ hGs hcnt hW hT hcomp ℓ aι haι cJ Tr Gr hGr0 hGradd hgrade hcJ hℓ hgen hW1 hU hL hB hA hv hdU hdh hans
    hN hnorm dM hLlv Sz lits hSz0 hSzT hlits hrepL hrepN hcU hc_l

end Asm

end SymPlGH.Decision.Compile.Bal.OddCol
