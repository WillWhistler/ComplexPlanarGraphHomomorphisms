module

public import SymPlGH.Paper.PlainLengths.SumTop
public import SymPlGH.Paper.Section44PrintedCutoff
public import SymPlGH.Paper.Section44CutoffMonotone

/-!
# The listed data of the sorted odd branch at the printed cutoff (Theorem 44.4, Steps 3 and 4; row 19)

The construction of the listed data of the sorted odd branch from the column inputs, at the lengths
`paperLengthsP` of the proof of Theorem 44.4, with the relations of the grading taken up to the
printed cutoff `ℓ_p = max{4, (3u′ + 2)(2k − 1)}`, `u′ = 2^N w′` at half the leaf bound `2w′`, and
with a table of columns whose representatives have depth `< N`
(`oddListData_of_inputs_printed`). The graph, its spanning trees, the relations and the graded
realization are built at `ℓ_p` itself; only the numeric bounds are compared with those at the
cutoff of the library, by their monotonicity in the cutoff (Section44CutoffMonotone).

* `printedCutoff_le_oL`: `ℓ_p` is at most the cutoff of the library;
* `ansLenPaper_le`: the answer row grows with its lengths;
* `leaves_decMaps_cutTab_ansLenPaper_of`, `hLd_cutTabP_of`: the memberships of the decoding at a
  representative bound `U`.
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
open SymPlGH.Paper.CandidateSize

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-- **The printed cutoff is at most the cutoff of the library** at half the leaf bound. -/
theorem printedCutoff_le_oL (x : OddInts) {w' : ℕ} (hw2 : x.2.2.1 = 2 * w') :
    printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)) ≤ oL x := by
  have := Nat.mul_le_mul_left (2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1) (show w' ≤ x.2.2.1 by omega)
  refine max_le_max le_rfl (Nat.mul_le_mul ?_ le_rfl)
  unfold oddWordLen oddTableU at *
  show 3 * (2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1 * w') + 2 ≤
    5 * (3 * (2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1 * x.2.2.1) + 4) + 2
  omega

/-- **The answer row grows with its lengths.** -/
theorem ansLenPaper_le {lp S S' W W' : ℕ} (hS : S ≤ S') (hW : W ≤ W') : ansLenPaper lp S W ≤ ansLenPaper lp S' W' := by
  unfold ansLenPaper
  have h1 : (lp + 4) * (S + 2) ≤ (lp + 4) * (S' + 2) := by gcongr
  have h2 := Loops.Cut.redB_mono h1
  have h3 := pow_le_pow_of_pos (Nat.succ_pos _) (Nat.add_le_add_right hW 2) (Nat.add_le_add_right h1 2)
  gcongr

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


/-- **The answer row at a representative bound `U`**: with presented summands of at most `W₀` plain
wires and reduced grade words of at most `l_gw` letters, every membership map of the answer tests of
the decoding is a map between words of at most `ansLenPaper (3U) l_gw W₀` leaves together, when
`U ≥ 2` bounds the words of the representatives and the leaves. -/
theorem leaves_decMaps_cutTab_ansLenPaper_of (hk : 0 < F.k) {U : ℕ} (hU2 : 2 ≤ U)
    (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U) {W₀ lgw : ℕ}
    (hU : ∀ a, LeavesLe (W₀ + 1) (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe (W₀ + 1) ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe (W₀ + 1) (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe (W₀ + 1) (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ lgw) :
    ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤
      ansLenPaper (3 * U) lgw W₀ := by
  obtain ⟨hU', hL', hB', hA', hv'⟩ := cutTab_leaves Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I) (natCarrierIso_unitary I)
    (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG (Nat.le_add_left 1 W₀) hU hL hB hA hv
  refine (TT).leaves_decMaps_joint (HC) (l := 3 * U) (Nat.le_add_left 1 W₀) hU' hL' hB' hA' hv' _ fun og hog => ?_
  have h := cutGens_len_of Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hU2 hrep hwU hk og hog
  omega

/-- **The memberships of the graded table and of the answer tests at the cut table** within `d₀`: the membership maps
of the graded table at wraps of at most `Mw` plain wires and objects of the steps and of the carried wires of at most
`Mr` (`gTab_memList_leaves2`, at most `memD0P Mw Mr nr S mg`), and those of the answer tests of the decoding at
`l_pre = 3U` (`leaves_decMaps_cutTab_ansLenPaper_of`, at most `ansLenPaper l_pre S W₀` for `Mw, Mr ≤ W₀`). -/
theorem hLd_cutTabP_of (hk : 0 < F.k) {U : ℕ} (hU2 : 2 ≤ U)
    (hrep : ∀ r ∈ RT.reps, r.2.wd.length ≤ U) (hwU : x.2.2.1 ≤ U) {Mw Mr W₀ S nr mg d₀ : ℕ} (hM1 : 1 ≤ Mw) (hMw : Mw
        ≤ W₀) (hMr : Mr ≤ W₀)
    (hU : ∀ a, LeavesLe Mw (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe Mr (gc.Rs.B r h)) (hA : ∀ y, LeavesLe Mr (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGl : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) (hd1 : Loops.Cut.memD0P Mw Mr nr S mg ≤ d₀)
    (hd2 : ansLenPaper (3 * U) S W₀ ≤ d₀) :
    ∀ μ ∈ GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
      (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤ d₀ := by
  let _ : Fintype {t : CLu Od (UBa) // ¬ NZc I.W.toLetterData Us τ org horg hfix t} :=
    @Subtype.fintype _ _ (fun _ => instDecidableNot) _
  have h1 : Mw ≤ W₀ + 1 := by omega
  have h2 : Mr ≤ W₀ + 1 := by omega
  exact List.forall_mem_append.2 ⟨fun μ h => (gTab_memList_leaves2 Od G₀ e R D z Gs gc inp _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ hM1 hU hL hB hA hv hnr hGl μ h).trans hd1,
    fun μ h => (leaves_decMaps_cutTab_ansLenPaper_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq
        grade
      hvG hz hO2 RT hk hU2 hrep hwU (fun a => (hU a).mono h1) (fun a l => (hL a l).mono h1) (fun r h' => (hB r
          h').mono h2)
      (fun y => (hA y).mono h2) hv μ h).trans hd2⟩

end CutSizes


section Core

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

set_option maxHeartbeats 800000 in
/-- **The listed data of the sorted odd branch from the column inputs, at the printed cutoff**
(Theorem 44.4, Steps 3 and 4; Table 45.bounds, rows 17 and 19): as the construction of the library at
the lengths `paperLengthsP`, with the relations taken up to `ℓ_p = max{4, (3u′ + 2)(2k − 1)}`,
`u′ = 2^N w′` at half the leaf bound `2w′`, and a table of columns whose representatives have depth
`< N`; the bounds of the construction at `ℓ_p` are within those of the library. -/
theorem oddListData_of_inputs_printed (x : OddInts) (c : SheetCode) (w : PrimCert) (L : List ℝ)
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (Od : OddDetectorData d)
    (sums : ∀ (n : ℕ) (A : Fin n → C), ∃ (X : C) (O : OrthDecomp d X n A), ∀ j x, (Od.Xs x).Natural (O.ι j))
    (Q : CentralDuals Od.R.tcRangeCentralLetters)
    {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)
    (I : OddColumnInputs x c w Od G) (hk : F.k ≤ oddTableK (oddTableQ x.1 x.2.1)) (hk0 : 0 < F.k)
    (hΓ : Fintype.card Od.Γ ≤ 2 * oddTableQ x.1 x.2.1) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hcexp : NormCExp w) (hm : I.m ≤ oddLeafN x) (hx : OddFitsP paperLengthsP x) (hne : 𝟙 (𝟙_ C) ≠ 0) {w' : ℕ}
    (hw2 : x.2.2.1 = 2 * w') :
    ∃ (J : Type) (_ : Fintype J)
      (o : J → (𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens)))
      (_ : ∀ κ, Fact (UnitProj (tcDagger Od.Xs Od.gens) (o κ)))
      (hs : ∀ κ, SimpleUnit (tcDagger Od.Xs Od.gens) (o κ)) (hsep : CornerSep o),
      Fintype.card J ≤ oddTableK (oddTableQ x.1 x.2.1) ∧
      ((∀ κ (w' : List Od.Γ), Fintype.card ((tcRealization Od G).ranges.obj
          (cmpRange (o κ) (listObj (fun p => incl (tcDagger Od.Xs Od.gens) (Od.chainTc p).obj) w'))).bim.ι ≤
            oddDimP (oddTableQ x.1 x.2.1) ^ w'.length * oddTableK (oddTableQ x.1 x.2.1)) →
        ∃ g : GPart, tyNorm gPartT g ≤ oddGBP paperLengthsP x ∧
          OddListDataP paperLengthsP x (reqLenP paperLengthsP x) c w L rows fin Od sums Q o hs hsep (tcRealization Od G) g) := by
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
    (exists_detGenAllP paperLengthsP) Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i}
        => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W))
          paperLengthsP_memValid G
      (n := 2 * oddTableQ x.1 x.2.1) (p := oddDimP (oddTableQ x.1 x.2.1)) (k := oddTableK (oddTableQ x.1 x.2.1))
      hΓ hk hJk hkp hw (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
          (2 * oddTableQ x.1 x.2.1 + 2)
      (ansRowP paperLengthsP x)
  have h1LP : 1 ≤ (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) :=
      (show (1 : ℕ) ≤ 4 by norm_num).trans (four_le_printedCutoff _ _)
  have hLP : (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤ oL x :=
      printedCutoff_le_oL x hw2
  have hmg' : mg ≤ detMgP paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
      (oddTableK (oddTableQ x.1 x.2.1)) (oL x) (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) :=
    hmg.trans (detMgP_le_cut hLP h1LP)
  have hd₀' : d₀ ≤ detD0P paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
      (oddTableK (oddTableQ x.1 x.2.1)) (oL x) (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) :=
    hd₀.trans (detD0P_le hLP h1LP)
  have hE₀' : E₀ ≤ detE0P paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
      (oddTableK (oddTableQ x.1 x.2.1)) (oL x) (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) :=
    hE₀.trans (detE0P_le hLP h1LP)
  have hGsN' : Gs.length ≤ detGsNP paperLengthsP (2 * oddTableQ x.1 x.2.1) (oddDimP (oddTableQ x.1 x.2.1))
      (oddTableK (oddTableQ x.1 x.2.1)) (oL x) (2 * oddTableQ x.1 x.2.1 + 2) (ansRowP paperLengthsP x) :=
    hGsN.trans (detGsNP_le hLP h1LP)
  have hd := (paperLengthsP_memValid.le_mem h1LP).trans hdm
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
    (exists_detGRP paperLengthsP_valid paperLengthsP_memValid) Od rows fin Q sums I.W (oddUs rows fin)
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
      (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
      (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W))
      (hmF.trans hk) (unitSplit_m_pos hne _) (four_le_printedCutoff _ _) (a' := 2 * oddTableQ x.1 x.2.1 + 2) (q :=
          oddTableQ x.1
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
  obtain ⟨RT, hdep⟩ := I.exists_realTable_depth_lt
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
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))).inCorner
        _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
        (toksOf_fits_actual I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
          (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (oddOrg_comp rows fin I.W)
          _ (eJ y))).obj) :=
    fun y => (congrArg widen (hZv y).1).trans rfl
  -- the word length of the branch
  have hMgQ := (detMg_le_oddQLenP paperLengthsP) x
  have hAnsQ : Loops.Cut.ansD0P paperLengthsP.toOddLengths (oK x) (oL x) (oAP x) (oDA x) ≤ (oddParamsP paperLengthsP
      x).2.2.2.1 :=
    ((ansD0_le_oddQLen₀P paperLengthsP) x).trans ((oddQLen₀_le_oddQLenP paperLengthsP) x)
  have hdA : ansRowP paperLengthsP x ≤ d₀ := hdF
  have hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ (oddParamsP paperLengthsP x).2.2.2.1 := fun g hg
      => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans (hmg'.trans hMgQ)
  have hmg₀ : mg ≤ d₀ :=
    (Nat.le_mul_of_pos_left mg (Loops.Cut.one_le_wrapLenP _ _ _ _)).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans hd)
  have hCovT := SumSharpCov.mono (hcov hmg₀) (hmg'.trans hMgQ)
  have hdM : d₀ ≤ reqLenP paperLengthsP x := hd₀'
  -- the declared slots and the count of the generators
  have hncc : I.cc.2.2.1 ≤ x.1 := by
    have h4 : I.cc.2.2.1 ^ 4 = w.n ^ 4 := by
      rw [← I.q₀_eq]
      exact I.hq.symm
    rw [Nat.pow_left_injective (by norm_num) h4]
    exact hwn
  have hCntQ : oddCntXP paperLengthsP x ≤ (oddParamsP paperLengthsP x).2.2.2.2.1 := ((le_oddCntNP paperLengthsP)
      x).trans hx.cnt_le
  have hcnt : (oddDecl I.cc I.iota).length + Gs.length ≤ (oddParamsP paperLengthsP x).2.2.2.2.1 := by
    have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
    rw [length_oddDecl, ← I.period_eq]
    exact (Nat.add_le_add (Nat.add_le_add_right hg _) hGsN').trans hCntQ
  have hDecQ : oDeclX x ≤ (oddParamsP paperLengthsP x).2.2.2.1 := (declDim_le_oddQLenP paperLengthsP) x
  have hLitN : ∀ g ∈ oddGens I.cc, tyNorm (.list (.list Prog.numT)) (oddPalState I.cc g).2.2 ≤
      oddLitN x.1 x.2.1 x.2.2.1 := fun g hg =>
    (tyNorm_oddPalState_le_oddLitX I.cc hncc I.period_eq.symm g hg).trans (le_oddLitN x)
  have hWd : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParamsP paperLengthsP x).2.2.2.1 (oddParamsP paperLengthsP
      x).2.2.2.2.2.1 :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ
      fun g hg => (hLitN g hg).trans hx.litN_le
  have hWN : ∀ h ∈ oddDecl I.cc I.iota, h.Within (oddParamsP paperLengthsP x).2.2.2.1 (oddLitN x.1 x.2.1 x.2.2.1) :=
    within_oddDecl_of_inputs I.cc I.iota I.iota_boxed hncc I.period_eq.symm hDecQ hLitN
  -- the realized sizes of the letters of the cut table
  have hk1 : 0 < oK x := oddTableK_pos _
  have hDS : max 1 (oP x) ^ (2 * oK x + 1) * oK x ≤ oDmP paperLengthsP x := ((le_oddDmSP paperLengthsP) hk1).trans
      (le_max_right _ _)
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
  have hdimL : ∀ c ∈ bimDims (tcSymReal Od G _) _ _ (zeroRangeOf _), c ≤ oDmP paperLengthsP x :=
    bimDims_le_of_gl (tcSymReal Od G _) _ _ (zeroRangeOf _) id_zeroRangeOf (fun l =>
      (card_detGlT_le Od rows fin Q sums (oddUs rows fin) (fun c : {i // oddOrg rows fin I.W i = i} => c.1)
        (fun c => simpleUnit_tcUnit ((oddUs (Od := Od) rows fin).simple c.1))
        (cornerSep_organizers I.W (oddUs rows fin) (oddOrg rows fin I.W) (oddOrg_comp rows fin I.W)) G
        (n := 2 * oddTableQ x.1 x.2.1) hΓ hk hJk hkp hw l).trans (le_max_left _ _))
  have hdimO := card_natOuter_le Od G _ _ _ Gs GR.gc GR.inp (fun b => I.Gw.obj (I.D.letter b))
    (allBridges I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
      (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) (Dm := oDmP paperLengthsP x)
    (fun b => (I.card_letter b).trans (hPB.1.trans hDS))
    (fun o ho => (card_objV_le Od G _ _ _ Gs GR hDZ o ho).trans
      (max_le ((oddDmSL_le hLP h1LP _ _).trans (le_max_right _ _)) hDS))
    (fun i => by
      have h := card_allBridges_le G Od I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W)
        (oddOrg_fix rows fin I.W) (fun t => by
          rcases t with ⟨i, u, j⟩ | ⟨i, s, j⟩
          exacts [hpt u, I.card_chain s]) hk (hmF.trans hk) i
      exact ⟨h.1.trans (hPB.2.2.trans hDS), h.2.trans (hPB.2.2.trans hDS)⟩)
  have hkD : F.k ≤ oDmP paperLengthsP x := hk.trans (hPB.2.1.trans hDS)
  -- the factors and the simple units within the integers of the code
  have hm1 : (oddUs (Od := Od) rows fin).m ≤ oK x := hmF.trans hk
  have hnF : (FactorsC.fac GR.gc.Φ).length ≤ oNF x := by
    rw [GR.fac_eq]
    exact (length_sumFac_le hfac).trans (Nat.mul_le_mul_right _ hJk)
  have hfB : ∀ f ∈ FactorsC.fac GR.gc.Φ, f ≤ oFB x := by
    rw [GR.fac_eq]
    exact fun f hf => (le_of_mem_sumFac hfacB f hf).trans (facBound_le_cut hLP h1LP)
  have hNS := (oddNSL_le hLP h1LP _ _ _ _ _ _).trans ((le_oddNSXP paperLengthsP) x ((Fintype.card_subtype_le (fun t :
      CLu Od (allBridges I.W.toLetterData (oddUs rows fin)
        (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
        (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)) =>
      NZc I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W)
        (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) t)).trans
    (card_CLu_le Od _ ((card_allBridges_I Od I.W.toLetterData (oddUs rows fin) _ _ _ _).le.trans hm1))) hΓ)
  have hGd : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤
      detMgP paperLengthsP (2 * oQ x) (oP x) (oK x) (oL x) (oAP x) (ansRowP paperLengthsP x) := fun g hg => by
    rw [← wleaves_eq_length, ← wleaves_eq_length]
    exact (hGl g hg).trans hmg'
  -- the bounds of the carried graded data
  have hW1 : 1 ≤ Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff
      (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * oddTableQ x.1 x.2.1 + 2) :=
    le_max_of_le_right (le_max_of_le_right (by omega))
  have hnr : ∀ r : Rule GR.gc.Φ.n, r.Legal GR.gc.Φ → (r.lhs GR.gc.Φ).length ≤ paperLengthsP.side
      (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK
          (oddTableQ x.1 x.2.1))) := fun r _ =>
    length_lhs_le_sideP (paperLengthsP_valid.two_le_side _ _) (paperLengthsP_valid.facBound_le_side h1LP)
      (fun f hf => by
        rw [GR.fac_eq] at hf
        obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hf
        exact hfacB _ f hj) r
  have hdUp : oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' + 1 ≤
      oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1 + 4 := by
    have := Nat.mul_le_mul_left (2 ^ oddTableN (oddTableQ x.1 x.2.1) x.2.1) (show w' ≤ x.2.2.1 by omega)
    unfold oddWordLen oddTableU at *
    omega
  have hAnsQ' := (ansD0P_paper_le le_rfl hLP h1LP le_rfl le_rfl
    (a := (2 * oddTableQ x.1 x.2.1 + 2)) (d := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1)).trans hAnsQ
  have hWcut : Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU
      (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * oddTableQ x.1 x.2.1 + 2) ≤
      Loops.Cut.oddWP paperLengthsP.toOddLengths (oK x) (oL x) (oAP x) := oddWP_paper_le le_rfl hLP h1LP le_rfl
  have hScut : paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1)
      x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) ≤ paperLengthsP.word (oK x) (oL x) := word_le_cut hLP h1LP
  have hdA' : ansLenPaper (3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1) (paperLengthsP.word (oddTableK
      (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1
          x.2.1))))
      (Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1)) (printedCutoff (oddTableU
          (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))) (2 * oddTableQ x.1 x.2.1 + 2)) ≤ d₀ :=
    (ansLenPaper_le hScut hWcut).trans hdA
  have hsup := skelSupply_cutTab_half Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ eJ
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
          (eJ y).1)))) hvG id_zeroRangeOf hO2 RT hk0 hw2 hdep (detE0P paperLengthsP (2 * oQ x) (oP x) (oK x) (oL x)
              (oAP x) (ansRowP paperLengthsP
              x)) _
          (prm := oddParamsP paperLengthsP x) (bnd := pairBndST (reqLenP paperLengthsP x)) L hGs hcnt hWd
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _))
    (oddOrg_comp rows fin I.W) _ (fun c => c.1) Subtype.val_injective _ Tr Gr hGr0 hGradd (fun _ => rfl)
    (fun _ => rfl) (le_printedCutoff (hmF.trans hk))
    (fun μ hμ => GenN.mono (cutTab_hgen Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I)
      (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG (genAll_symMove _ hall) _ _
      (cutGens_nat Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I _ id_zeroRangeOf hO2 RT)
      (hLd_cutTabP paperLengthsP_valid paperLengthsP_memValid Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
          rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf hO2 RT hk0 (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
        (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
        (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
        hnr hGl hd hdA') μ hμ) hE₀')
    (W := Loops.Cut.oddWP paperLengthsP.toOddLengths (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1)))
      (2 * oddTableQ x.1 x.2.1 + 2))
    (S := paperLengthsP.word (oddTableK (oddTableQ x.1 x.2.1))
      (printedCutoff (oddTableU (oddTableQ x.1 x.2.1) x.2.1 w') (oddTableK (oddTableQ x.1 x.2.1))))
    (dA := oddWordLen (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 2 * x.2.1) hW1 (fun a i => (GR.wrap_len a).1.2 i)
    (fun a l i => ((GR.wrap_len a).2 l).2 i) (fun r h i => (GR.B_len r h).2 i) (fun y i => (GR.A_len y).2 i)
    (fun y => (hZv y).2) hdUp (by rw [← I.period_eq]; omega) hAnsQ'
    ((hN_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows
        fin) _ _ _ _ eJ _ _ _ _ _ hvG
        id_zeroRangeOf
      hO2 RT hk0
      ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
          rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
      hmom hwn hm hk hm1 (by unfold oDA oQ oddWordLen; omega) (by unfold oDA; rw [← I.period_eq]; omega))
    (fun s₀ A₀ hF => ((norm_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc
        GR.inp I (oddUs rows fin) _ _ _ _ eJ
        _ _ _
        _ _
      hvG id_zeroRangeOf hO2 RT hk0
      ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
          rows fin) _ _ _ _ eJ _ _ _ _ _ hvG
          hm1
        (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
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
        (((le_oddExtraNP paperLengthsP) x).trans hx.extraN_le))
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
    hCovT (reqLenP paperLengthsP x)
    (fun μ hμ => by
      have h := (hLd_cutTabP paperLengthsP_valid paperLengthsP_memValid Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I
        (oddUs rows fin) _ _ _ _ eJ
        (cutRz Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _ (oddOrg_comp rows fin I.W) eJ hZ)
        (cutRz_unitary Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _ _
          (oddOrg_comp rows fin I.W) eJ hZ)
        (lcN_zero Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs rows fin) _ _ _ _)
        (gTab_hEq Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
          (natCarrierIso I) (natCarrierIso_unitary I))
        (fun y => Gr (cutOrg I.W (oddUs rows fin) (naturalRowState Od.Xs rows (𝟙_ (NaturalCat Od.Xs)))
            (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W) (eJ y).1)
          ((Tr _).cnt (edgeStr _ (toksOf I.W.toLetterData (oddUs rows fin) (naturalRowState Od.Xs rows
            (𝟙_ (NaturalCat Od.Xs))) (oddOrg rows fin I.W) (oddOrg_reach rows fin I.W) (oddOrg_fix rows fin I.W)
              (eJ y).1)))) hvG
        id_zeroRangeOf hO2 RT hk0 (Loops.Cut.one_le_wrapLenP _ _ _ _) (Loops.Cut.wrapLenP_le_oddWP _ _ _ _)
        (max_le (Loops.Cut.relCL_le_oddWP _ _ _ _) (Loops.Cut.carCL_le_oddWP _ _ _ _)) hWU hWL
        (fun r h => (hWB r h).mono (le_max_left _ _)) (fun y => (hWA y).mono (le_max_right _ _)) (fun y => (hZv y).2)
        hnr hGl hd hdA' μ hμ).trans hdM
      exact ⟨(Nat.le_add_right _ _).trans h, (Nat.le_add_left _ _).trans h⟩)
  refine ⟨_, ?_, fun _ => hsup⟩
  -- the size of the grading part
  refine (GradTab.tyNorm_gpart_le (T := _) id_zeroRangeOf
    ((sizes_cutTabP paperLengthsP_valid paperLengthsP_memValid) Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp I (oddUs
        rows fin) _ _ _ _ eJ _ _ _ _ _ hvG hm1
      (card_shape_le hΓ) hdimL hdimO hkD hnF hfB (GR.inp_card.trans hNS) hWcut hScut
        (fun a => ⟨(GR.wrap_len a).1.1.trans hNS, (GR.wrap_len a).1.2⟩)
        (fun a l => ⟨((GR.wrap_len a).2 l).1.trans hNS, ((GR.wrap_len a).2 l).2⟩)
        (fun r h => ⟨(GR.B_len r h).1.trans hNS, (GR.B_len r h).2⟩)
        (fun y => ⟨(GR.A_len y).1.trans hNS, (GR.A_len y).2⟩)
        (fun y => (hZv y).2))
    (cutTab_fits Od G _ _ _ (zeroRangeOf _) Gs GR.gc GR.inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) _
      (natCarrierIso I) (natCarrierIso_unitary I) _ eJ _ _ _ _ _ hvG hU0 hL0 hB0 hA0
      (by show 0 < Fintype.card (Fin _); rw [Fintype.card_fin]; exact unitSplit_m_pos hne _)) _).trans ?_
  exact (le_oddGBP paperLengthsP) x

end Core

end SymPlGH.Decision.Compile.Bal.OddCol
