module

public import SymPlGH.Decision.Compile.Bal.OddCol.HvanCore
public import SymPlGH.Decision.Compile.Bal.OddCol.SumRz

/-!
# The vanishing of the blocks of the graded table at the cut letters of the odd column

See Section 44. At
the graded table of the cut letters of the odd column (`cutTab`), the blocks of the realized original generators
of length at most the cutoff vanish between cut paths of different reduced strings (`cutTab_hvan`): the cut letters of
the corner are read in the ranges of the natural category through their unitary isomorphisms with the identity ranges
of their objects (`lcNIso`), and products of identity ranges are identity ranges of products (`natUnitTensorIso`).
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
open SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Branch SymPlGH.Decision.Run

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Tab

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

/-- **The blocks of realized original generators vanish between cut paths of different reduced grades**
(Section 44: any nonzero target block `X → Y` has matching outside cuts and gives `[X] = [Y]`; Theorem 44.3): at
the graded table of the cut letters of the odd column, for original generators whose concatenated cut paths have at
most `ℓ` occurrences, with the grades of the input letters read through spanning trees `Tr c` of the classes of the
chosen units `aι c` of the components (`aι` injective). -/
theorem cutTab_hvan (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
    {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hGr0 : ∀ c v, (Tr c).InL v → ∀ i, Gr c v i % (gc.Φ.ord i : ℤ) = 0)
    (hGradd : ∀ c v v' i, (Gr c (fun x => v x + v' x) i - (Gr c v i + Gr c v' i)) % (gc.Φ.ord i : ℤ) = 0)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    (gens : List (OrigGen (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
      (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix))))))
    (hgN : ∀ og ∈ gens, GNat Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
      (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)) (natCarrierIso I) (natCarrierIso_unitary I) og.φ)
    (hlen : ∀ og ∈ gens, (max 1 (Cut.flatW (rnest og.lx)).length + max 1 (Cut.flatW (rnest og.ly)).length) *
      (2 * Us.m - 1) ≤ ℓ) :
    ∀ og ∈ gens, ∀ (i k : (TT).br.I) (p q : List (TT).br.I), p.length = (Cut.flatW (rnest og.lx)).length - 1 →
      q.length = (Cut.flatW (rnest og.ly)).length - 1 →
      (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest og.lx)) i k p).map (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 ≠
      (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp
        ((GradRd.cutLsI (TT).br (Cut.flatW (rnest og.ly)) i k q).map (HC).ιc))).map (FactorsC.cl (TT).gc.Φ))).2 →
      GradRd.tildeI (TT).br i k p q (Cut.listc (d := BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
        (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b))
          (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))))) og.φ) = 0 :=
  cutTab_hvan_of Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG
    (lcNIso Od G₀ e R D z Gs gc inp I Us τ org horg hfix) (natUnitTensorIso Od) hcomp ℓ aι haι cJ Tr Gr hGr0 hGradd
    hgrade hcJ gens hgN hlen

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol
