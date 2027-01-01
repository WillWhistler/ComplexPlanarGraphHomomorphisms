module

public import SymPlGH.Decision.Compile.Bal.OddCol.SumCut
public import SymPlGH.Decision.Compile.Bal.OddCol.SumSupply
public import SymPlGH.Decision.Compile.Bal.OddCol.Hvan

/-!
# The listed data of the odd column at the graded table of the cut letters (Section 44)

Section 44 and Theorem 44.4, at the graded table of the cut letters of the odd column
(`cutTab` at the bridges of all simple units): the hypotheses of the completion that the cut table meets.

* `hv0_cutTab`: the input letters of the unit paths have the empty string;
* `hvan_cutTab`: the blocks of the original generators of the decoding vanish across distinct reduced strings;
* `hlenA_cutTab`, `leaves_decMaps_cutTab`: the summands of the answer tests at the words of the layout, and the
  memberships of the answer tests of the decoding, have bounded leaves;
* `DecNatAt`, `hnat_cutTab`: the values of the decoding at the columns of the table lie in the span of the mixed
  replica readings;
* `skelSupply_cutTab`: the completion at the cut table carries the listed data of the branch, given the size bounds,
  the generation of the memberships and the bounds of the carried graded data.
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

/-- **The input letters of the unit paths at the cut table have the empty string** (for Theorem 44.4): the grade of the
input letter of a chosen unit path `D'_i D_i` is the grade of the count of its edge string, which vanishes. -/
theorem hv0_cutTab {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1)))) :
    ∀ i, (TT).inp.v ((HC).ιc (.inr (i, i))) = [] :=
  cutTab_hv0 Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I)
    (natCarrierIso_unitary I) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG
    fun y i hy j => by
      have h1 : toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1 = unitToks I.W.toLetterData Us org horg i :=
        (congrArg (toksOf I.W.toLetterData Us τ org horg hfix) hy).trans rfl
      rw [hgrade y, h1, cnt_unitToks I.W.toLetterData Us org horg ℓ (Tr (cJ y)) i]
      exact hGr0 (cJ y) _ (LoopGraph.SpanTree.InL.zero (Tr (cJ y))) j

variable (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
    (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))).length)
  (RT : I.RealTable)

/-- **The blocks of the original generators of the decoding vanish across distinct reduced strings** (Theorem 44.3):
the original generators are realized maps of words of at most `3u + 3` letters in all, within the
cutoff `ℓ`. -/
theorem hvan_cutTab (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    (hk : 0 < F.k) (hℓ : (3 * UU + 3) * (2 * Us.m - 1) ≤ ℓ) :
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
    fun og hog => (Nat.mul_le_mul_right _ (cutGens_len Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk og hog)).trans hℓ

/-! ### The answer summands at the words of the layout and the memberships of the decoding -/

/-- **The answer summands at the words of the layout have bounded leaves** (Section 44): the column words have at
most `u` letters and the tested word `2 · 2^(t+1)`, within `d + 4`, and the presented objects of the carried graded
data have summands of at most `W` leaves and its input letters strings of at most `S` letters. -/
theorem hlenA_cutTab (hk : 0 < F.k) {W S dA : ℕ} (hW1 : 1 ≤ W) (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe W (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S) (hdU : UU + 1 ≤ dA + 4)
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
  have hx : (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z y.2))).length ≤ UU + 1 :=
    length_flatW_of_mem_layColsC Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hy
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

/-- **The memberships of the answer tests of the decoding have bounded leaves** (Section 44): the cut paths of
the words of the original generators have at most `3u + 3` letters, within `d + 4`. -/
theorem leaves_decMaps_cutTab (hk : 0 < F.k) {W S dA : ℕ} (hW1 : 1 ≤ W)
    (hU : ∀ a, LeavesLe W (gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe W ((gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe W (gc.Rs.B r h)) (hA : ∀ y, LeavesLe W (inp.A y)) (hv : ∀ y, (inp.v y).length ≤ S)
    (hdG : 3 * UU + 3 ≤ dA + 4) :
    ∀ μ ∈ (TT).decMaps (HC) (cutGens Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT), wleaves μ.1 + wleaves μ.2.1 ≤
      2 * ((dA + 4) * (2 + Loops.Cut.redB ((dA + 4) * (S + 2))) * (W + 2) ^ ((dA + 4) * (S + 2) + 2)) := by
  obtain ⟨hU', hL', hB', hA', hv'⟩ := cutTab_leaves Od G₀ e R D z Gs gc inp (natCarrier I)
    (fun b => I.Gw.obj (I.D.letter b)) (UBa) (natCarrierIso I) (natCarrierIso_unitary I)
    (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade hvG hW1 hU hL hB hA hv
  refine (TT).leaves_decMaps (HC) hW1 hU' hL' hB' hA' hv' _ fun og hog => ?_
  have h := cutGens_len Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk og hog
  constructor <;> omega

/-! ### The values of the decoding at the columns of the table -/

/-- **The values of the decoding lie in the span of the mixed replica readings** at a column word `cs` with the
value `cv` and the tested word `yw` (the decoded span), at every pair of end indices, of inner index lists of the cut
lengths, of complete reductions to equal strings and of summands, and every map between them. -/
def DecNatAt (cs : List ℕ) (cv : FM) (yw : List ℕ) : Prop :=
  ∀ (i k : (TT).br.I) (p q : List (TT).br.I),
    p.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z cs))).length - 1 →
    q.length = (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z yw))).length - 1 →
    ∀ (h : (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z cs))) i k p).map
          (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 =
        (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
          ((GradRd.cutLsI (TT).br (Cut.flatW (rnest (carrierWord (tcSymReal Od G₀ e) R D z yw))) i k q).map
            (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2)
      (u : ((TT).ansSrc ((TT).ansPaths h)).ι) (v : ((TT).ansTgt ((TT).ansPaths h)).ι)
      (g : real (gl R D) (((TT).ansSrc ((TT).ansPaths h)).P u) ⟶
        real (gl R D) (((TT).ansTgt ((TT).ansPaths h)).P v)),
    (TT).decVal hz (HC) (litQ I.cc * litQ I.cc)
        (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).decOf cv
        (carrierWord (tcSymReal Od G₀ e) R D z cs) (carrierWord (tcSymReal Od G₀ e) R D z yw) i k p q
        ((TT).ansPaths h) u v g ∈
      Submodule.span ℂ (Replica.mixedReads I.N I.lam (OrdPal.posRep (3 + 1) I.q₀)
        (ReplicaDatum.twoPortNative I.D₀))

local notation "DN" => DecNatAt Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2

/-- At the zero column the values of the decoding vanish. -/
theorem decNatAt_zero (yw : List ℕ) : DN [] 0 yw := fun i k p q _ _ h u v g => by
  rw [GradTab.decVal_zero]
  exact Submodule.zero_mem _

/-- At the column of a representative the values of the decoding are native (for Theorem 44.4). -/
theorem decNatAt_rep (r : Σ g, LineExpr I.tab g) :
    DN ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).codes r.2.wd)
      ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).flat r.2.wd (I.col r.2))
      ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).codes
        (CarrierLetters.testedW I.cc)) := fun i k p q _ _ h u v g =>
  cutTab_decVal_mem Od G₀ e R D z Gs gc inp I (UBa) (NZc I.W.toLetterData Us τ org horg hfix) eJ Rz hRz hz₀ hEq grade
    hvG hz hO2 r.2 i k p q ((TT).ansPaths h) u v g

/-- **The values of the decoding at a column of the table lie in the span of the mixed replica readings** (for
Theorem 44.4): at the zero column the value vanishes, and at the column of a representative it is the native value of
the decoding of its realized map. -/
theorem decNatAt_col {cs : List ℕ} {cv : FM}
    (hcol : ∃ a ∈ (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).colsOf RT,
      a.1 = cs ∧ a.2 = cv) {yw : List ℕ}
    (hyw : yw = (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).codes
      (CarrierLetters.testedW I.cc)) : DN cs cv yw := by
  obtain ⟨a, ha, rfl, rfl⟩ := hcol
  subst hyw
  rcases CarrierLetters.col_mem RT _ ha with h0 | ⟨r, -, h1⟩
  · rw [h0]
    exact decNatAt_zero Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 _
  · rw [h1]
    exact decNatAt_rep Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 r

/-- A column of the layout of the column part is a column of the table, with its value. -/
theorem col_of_mem_layColsC (hk : 0 < F.k) (s₀ : Shape) {y : ℕ × List ℕ}
    (hy : y ∈ layColsC s₀.mats.length s₀.kdim
      ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).colsOf RT)) :
    ∃ a ∈ (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).colsOf RT,
      a.1 = y.2 ∧ a.2 = colVal Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ y.1 := by
  obtain ⟨j, hj, rfl⟩ := exists_of_mem_layColsC hy
  exact ⟨_, List.getElem_mem hj, rfl, ((colVal_eq Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ j).trans
    (congrArg Prod.snd (List.getD_eq_getElem _ _ hj))).symm⟩

/-- **The values of the decoding at the columns of the layout lie in the span of the mixed replica readings**
(for Theorem 44.4), at every skeleton. -/
theorem hnat_cutTab (hk : 0 < F.k) (N₀ : ℕ) (s₀ : Shape) {y : ℕ × List ℕ}
    (hy : y ∈ (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).2.1) :
    DN y.2 (colVal Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT hk s₀ y.1)
      (colLayOf Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) hk N₀ s₀).toRows.2.2.1 :=
  decNatAt_col Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT
    (col_of_mem_layColsC Od G₀ e R D z Gs gc inp I Us τ org horg hfix hz hO2 RT hk s₀ hy)
    (toRows_colLay_eq_map _ _ _ _)

/-! ### The listed data at the cut table -/

local notation "LM" => GradTab.memList (TT) ++ GradTab.decMaps (TT) (HC)
  (cutGens Od G₀ e R D z Gs gc inp I (allBridges I.W.toLetterData Us τ org horg hfix) hz hO2 RT)

/-- **The listed data of the odd column at the cut table** (Theorems 44.4 and 45.2):
the completion of every skeleton by the column part, the decoding slots and the slots of the cut table carries the data
of the branch, when the declared slots and the listed generators fit the integers, the cut table fits its letter
table, the grades of the input letters are read through spanning trees, the memberships of the cut table
generate their maps, the presented objects of the carried graded data have summands of at most `W` leaves, its input
letters strings of at most `S` letters, the answer summands at words of `dA + 4` letters fit the word length, and the
completion fits the slot bound `N₀` and the size bound. -/
theorem skelSupply_cutTab (hk : 0 < F.k) (n N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (L₀ : List ℝ)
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
    (hℓ : (3 * UU + 3) * (2 * Us.m - 1) ≤ ℓ)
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
  skelSupply_completion Od G₀ e R D z Gs gc inp I (UBa) hz hO2 RT (TT) (HC) n (LM) hk N₀ L₀ hGs hcnt hW hT
    (hv0_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG ℓ aι cJ Tr Gr hGr0 hgrade)
    (hvan_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hcomp ℓ aι haι
      cJ Tr Gr hGr0 hGradd hgrade hcJ hk hℓ)
    (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_left _ h) hgen
    (hlenA_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2 RT hk hW1 hU hL
      hB hA hv hdU hdh N₀ hans)
    hN (fun s₀ _ hy => hnat_cutTab Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hz hO2
      RT hk N₀ s₀ hy) hnorm Cov hCov dM hLlv

end Asm

end SymPlGH.Decision.Compile.Bal.OddCol
