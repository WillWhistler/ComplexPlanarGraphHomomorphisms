module

public import SymPlGH.Paper.Section44SizeTransport
public import SymPlGH.Decision.Compile.Bal.OddCol.SumCut

/-!
# (VB2) at the graded table of the cut letters (Section 41.4)

The presented objects of the graded table at the cut letters are carried from the graded data along named pairs:
the same summands, and partners whose iterated balanced products have the realized sizes of the original objects
(`card_natReal_npair`). Hence the bound of (VB2) on the graded data, at most `max 1 (dim X)²` summands for the
realized dimension `dim X` of the presented object, holds at the cut table, for the presented wraps
(`cutTab_vb2_wrap`), the objects of the rules (`cutTab_vb2_rule`) and those of the input letters
(`cutTab_vb2_ans`).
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

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Cut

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
  (Wc : Bool → natRanges Od) (Oc : Bool → BimCat F)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b) (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (NZc : CLu Od UB → Prop) [DecidablePred NZc] (eJ : inp.ι ≃ {t // NZc t})
  (Rz : ∀ y, LcN Od G₀ e R D z Gs gc inp Wc UB (eJ y).1 ≅
    natLetter Od G₀ e R D z Wc (gOb Od e R D Gs gc inp (brObs Od UB))
      (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (hRz : ∀ y, (natRangesDagger Od).adjoint (Rz y).hom = (Rz y).inv)
  (hz₀ : ∀ t, ¬ NZc t → 𝟙 (LcN Od G₀ e R D z Gs gc inp Wc UB t) = 0)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))
  (grade : inp.ι → Fin gc.Φ.n → ℤ) (hvG : ∀ y, inp.v y = normStr gc.Φ (grade y))


local notation "TT" => cutTab Od G₀ e R D z Gs gc inp Wc Oc UB cv hcv NZc eJ Rz hRz hz₀ hEq grade hvG
local notation "Ψc" => gΨ Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv hcv
local notation "NC" => gNames Od e R D Gs gc inp

/-- **(VB2) for the presented wraps at the cut table.** -/
theorem cutTab_vb2_wrap
    (hcU : ∀ a, Fintype.card (gc.ltr a).W.unit.ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (gc.ltr a).W.unit.obj.X)).bim.ι ^ 2))
    (hc_l : ∀ a l, Fintype.card ((gc.ltr a).W.letter l).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen ((gc.ltr a).W.letter l).obj.X)).bim.ι ^ 2))
    (a : GLetter (TT).gc.Φ.n) (c : ℕ) :
    Fintype.card ((TT).wrapObj a c).ι ≤ max 1 (Fintype.card ((TT).wrapObj a c).X.bo.bim.ι ^ 2) := by
  unfold GradTab.wrapObj
  split
  · have h := card_natReal_npair Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv
      (NPair.wrap (Ψc) (ltrNs gc.ltr (NC).s (NC).hs a) (ltrNsb gc.ltr (NC).sb (NC).hsb a) (NPair.unit _ _))
    exact (hcU a).trans_eq (congrArg (fun m => max 1 (m ^ 2)) h)
  · rename_i l _
    have h := card_natReal_npair Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv
      (NPair.wrap (Ψc) (ltrNs gc.ltr (NC).s (NC).hs a) (ltrNsb gc.ltr (NC).sb (NC).hsb a)
        (NPair.word _ _ (Sum.inl) (gV_inl Od e R D Gs gc inp) (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB))
          (.letter l)))
    exact (hc_l a l).trans_eq (congrArg (fun m => max 1 (m ^ 2)) h)

/-- **(VB2) for the objects of the rules at the cut table.** -/
theorem cutTab_vb2_rule
    (hcB : ∀ r h, Fintype.card (gc.Rs.B r h).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (gc.Rs.B r h).X)).bim.ι ^ 2))
    (r : Rule (TT).gc.Φ.n) (h : r.Legal (TT).gc.Φ) :
    Fintype.card ((TT).gc.Rs.B r h).ι ≤ max 1 (Fintype.card ((TT).gc.Rs.B r h).X.bo.bim.ι ^ 2) := by
  have e1 : (TT).gc.Rs.B r h = ((gc.Rs.B r h).mapW (Ψc) Sum.inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) ((NC).nB r h)).mono (gens_subset_of_eq hEq) :=
    GRules.ofGens_B hEq _ r h
  have h' := card_natReal_npair Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv ((NC).nB r h)
  have key : Fintype.card (((gc.Rs.B r h).mapW (Ψc) Sum.inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) ((NC).nB r h)).mono (gens_subset_of_eq hEq)).ι ≤
      max 1 (Fintype.card (((gc.Rs.B r h).mapW (Ψc) Sum.inl (gV_inl Od e R D Gs gc inp)
        (gW_inl Od G₀ e R D z Gs gc inp Oc (brObs Od UB)) ((NC).nB r h)).mono (gens_subset_of_eq hEq)).X.bo.bim.ι ^ 2) :=
    (hcB r h).trans_eq (congrArg (fun m => max 1 (m ^ 2)) h')
  exact Eq.mpr (congrArg (fun P : PObj (genWordCat (BalObj.monoidalDagger (extA (tcSymReal Od G₀ e) R D z
      (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))))) (listedGens (extGens (tcSymReal Od G₀ e) R D z
      (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp (brObs Od UB))) Gs))) =>
      Fintype.card P.ι ≤ max 1 (Fintype.card P.X.bo.bim.ι ^ 2)) e1) key

/-- **(VB2) for the objects of the input letters at the cut table**: the carried input letters as in the graded
data, the new input letters at the unit word with one summand. -/
theorem cutTab_vb2_ans
    (hcA : ∀ y, Fintype.card (inp.A y).ι ≤
      max 1 (Fintype.card ((natReal Od G₀).obj (widen (inp.A y).X)).bim.ι ^ 2))
    (t : (TT).inp.ι) :
    Fintype.card ((TT).inp.A t).ι ≤ max 1 (Fintype.card ((TT).inp.A t).X.bo.bim.ι ^ 2) := by
  rcases t with y | y
  · have h := card_natReal_npair Od G₀ e R D z Gs gc inp Wc Oc (brObs Od UB) cv
      (gnA Od G₀ e R D z Gs gc inp Oc (brObs Od UB) y)
    exact (hcA y).trans_eq (congrArg (fun m => max 1 (m ^ 2)) h)
  · show Fintype.card Unit ≤ _
    exact (le_of_eq Fintype.card_unit).trans (le_max_left _ _)

end Cut

end SymPlGH.Decision.Compile.Bal.OddCol
