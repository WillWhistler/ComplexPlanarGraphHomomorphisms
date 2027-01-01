module

public import SymPlGH.Decision.Compile.Bal.OddCol.HvanPath
public import SymPlGH.Decision.Compile.Bal.OddCol.HvanStr
public import SymPlGH.Decision.Compile.Bal.OddCol.NatCarrier
public import SymPlGH.Decision.Compile.Bal.OddCol.DecTests

/-!
# The blocks of realized original generators vanish between cut paths of different reduced grades

See Section 44. At the graded table of the cut letters of the odd column (`cutTab`), a nonzero block of a
realized original generator is a nonzero map between the products of the cut letters along its two paths, all nonzero
(`exists_natBlock_nz`), hence a nonzero map between the concatenated cut paths `P(X)`, `P(Y)`, and bending it puts the
count of the label of `P(Y) P(X)ᵛ` in the lattice of the relator rows (`inL_of_natMap`). The grades of the input
letters are read from these counts at one spanning tree, the tree of the chosen unit of the component, so the sums of
the grades along the two paths agree modulo the orders (`sum_gr_modEq`) and the concatenated normal strings reduce to
one string (`reducePath_flatMap_eq`): blocks between paths of different reduced strings vanish (`cutTab_hvan_of`).

The cut letters are read in the ranges of the natural category through unitary isomorphisms with the identity ranges
of their objects (`ψ`), and products of identity ranges are identity ranges of products (`μ`).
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

/-! ### The graded table at the cut letters of the odd column -/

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
local notation "GB" => gBridges Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
  (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I)
local notation "CB" => cutBr I.W.toLetterData Us τ org horg hfix

/-- **The input letter of a nonzero cut letter** is the chosen input letter of the graded data. -/
theorem cutιc_of_nz {t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix)}
    (h : NZc I.W.toLetterData Us τ org horg hfix t) :
    cutιc Od e R D Gs gc inp (allBridges I.W.toLetterData Us τ org horg hfix)
      (NZc I.W.toLetterData Us τ org horg hfix) eJ t = .inl (eJ.symm ⟨t, h⟩) := by
  simp only [cutιc, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- **The string of the input letter of a nonzero cut letter is the normal string of its grade.** -/
theorem cutTab_v_of_nz {t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix)}
    (h : NZc I.W.toLetterData Us τ org horg hfix t) :
    (TT).inp.v ((HC).ιc t) = normStr gc.Φ (grade (eJ.symm ⟨t, h⟩)) := by
  have e1 : (HC).ιc t = .inl (eJ.symm ⟨t, h⟩) := cutιc_of_nz Od G₀ e R D Gs gc inp I Us τ org horg hfix eJ h
  rw [e1]
  exact hvG _

/-- **Along two lists of nonzero cut letters of one component whose grades have equal sums modulo the orders, the
strings of the input letters reduce to one string** (Section 44): the input letter of a nonzero cut letter carries
the normal string of the grade read at the tree of the chosen unit of its component. -/
theorem cutTab_reducePath_eq {ι : Type} (ℓ : ℕ) (aι : ι → Fin Us.m) (haι : Function.Injective aι) (cJ : inp.ι → ι)
    (Tr : ∀ c, LoopGraph.SpanTree (I.W.toLetterData.graph Us ℓ) (I.W.toLetterData.cls Us (aι c)))
    (Gr : ι → (Fin (I.W.toLetterData.graph Us ℓ).nv × (I.W.toLetterData.graph Us ℓ).Pos → ℤ) → Fin gc.Φ.n → ℤ)
    (hgrade : ∀ y, grade y = Gr (cJ y) ((Tr (cJ y)).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
      (toksOf I.W.toLetterData Us τ org horg hfix (eJ y).1))))
    (hcJ : ∀ y, aι (cJ y) = org (clEnds I.W.toLetterData Us τ org horg hfix (eJ y).1).1)
    {c₀ : ι} {a : Fin Us.m} (hc₀ : aι c₀ = a)
    {ts ts' ts₀ ts₀' : List (CLu Od (allBridges I.W.toLetterData Us τ org horg hfix))}
    (e₀ : ts₀ = ts) (e₀' : ts₀' = ts')
    (hX : ∀ t ∈ ts, NZc I.W.toLetterData Us τ org horg hfix t)
    (hY : ∀ t ∈ ts', NZc I.W.toLetterData Us τ org horg hfix t)
    (oX : ∀ t ∈ ts, org (clEnds I.W.toLetterData Us τ org horg hfix t).1 = a)
    (oY : ∀ t ∈ ts', org (clEnds I.W.toLetterData Us τ org horg hfix t).1 = a)
    (hsum : ∀ j, (ts.map fun t => Gr c₀ ((Tr c₀).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
        (toksOf I.W.toLetterData Us τ org horg hfix t))) j).sum ≡
      (ts'.map fun t => Gr c₀ ((Tr c₀).cnt (edgeStr (I.W.toLetterData.setting Us ℓ).lab
        (toksOf I.W.toLetterData Us τ org horg hfix t))) j).sum [ZMOD (gc.Φ.ord j : ℤ)]) :
    (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp (ts₀.map (HC).ιc))).map
        (FactorsC.cl (TT).gc.Φ))).2 =
      (reducePath (TT).fac ((nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp (ts₀'.map (HC).ιc))).map
        (FactorsC.cl (TT).gc.Φ))).2 := by
  subst ts₀ ts₀'
  have hstr : ∀ l : List (CLu Od (allBridges I.W.toLetterData Us τ org horg hfix)),
      (∀ t ∈ l, NZc I.W.toLetterData Us τ org horg hfix t) →
      (∀ t ∈ l, org (clEnds I.W.toLetterData Us τ org horg hfix t).1 = a) →
      ∀ t ∈ l, (TT).inp.v ((HC).ιc t) = normStr (TT).gc.Φ (Gr c₀ ((Tr c₀).cnt
        (edgeStr (I.W.toLetterData.setting Us ℓ).lab (toksOf I.W.toLetterData Us τ org horg hfix t)))) := by
    intro l hn ho t ht
    have hnt := hn t ht
    have h1 : aι (cJ (eJ.symm ⟨t, hnt⟩)) = org (clEnds I.W.toLetterData Us τ org horg hfix t).1 := by
      rw [hcJ, Equiv.apply_symm_apply]
    have hcy : cJ (eJ.symm ⟨t, hnt⟩) = c₀ := haι (h1.trans ((ho t ht).trans hc₀.symm))
    have hg : grade (eJ.symm ⟨t, hnt⟩) = Gr c₀ ((Tr c₀).cnt
        (edgeStr (I.W.toLetterData.setting Us ℓ).lab (toksOf I.W.toLetterData Us τ org horg hfix t))) := by
      rw [hgrade, hcy, Equiv.apply_symm_apply]
    exact (cutTab_v_of_nz Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG hnt).trans
      (congrArg (normStr gc.Φ) hg)
  have hsX : nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp (ts.map (HC).ιc)) =
      ts.flatMap (fun t => (TT).inp.v ((HC).ιc t)) :=
    (nstr_inWord_flatMap (TT).gc (TT).inp _).trans (List.flatMap_map _ _ _)
  have hsY : nstr (TT).gc (TT).inp (inWord (TT).gc (TT).inp (ts'.map (HC).ιc)) =
      ts'.flatMap (fun t => (TT).inp.v ((HC).ιc t)) :=
    (nstr_inWord_flatMap (TT).gc (TT).inp _).trans (List.flatMap_map _ _ _)
  have key := reducePath_flatMap_eq _ _ (hstr ts hX oX) (hstr ts' hY oY) hsum
  exact (congrArg (fun s => (reducePath (TT).fac (s.map (FactorsC.cl (TT).gc.Φ))).2) hsX).trans
    (key.trans (congrArg (fun s => (reducePath (TT).fac (s.map (FactorsC.cl (TT).gc.Φ))).2) hsY).symm)


variable (ψ : ∀ t : CLu Od (allBridges I.W.toLetterData Us τ org horg hfix),
    LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix) t ≅
      natUnit Od (Cut.Lc (cutBr I.W.toLetterData Us τ org horg hfix) t))
  (μ : ∀ Y Y' : TargetRanges (naturalDagger Od.Xs), natUnit Od Y ⊗ natUnit Od Y' ≅ natUnit Od (Y ⊗ Y'))

include ψ μ in
/-- **The blocks of realized original generators vanish between cut paths of different reduced grades**
(Section 44: any nonzero target block `X → Y` has matching outside cuts and gives `[X] = [Y]`; Theorem 44.3), for
cut letters read in the ranges of the natural category through isomorphisms `ψ` with the identity ranges of their
objects, and products of identity ranges identified with identity ranges of products by `μ`. The grades of the input
letters are read through spanning trees `Tr c` of the classes of the chosen units `aι c` of the components. -/
theorem cutTab_hvan_of (hcomp : ∀ a b, (fullGraph I.W.toLetterData Us).Reachable a b → org a = org b)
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
          (gOb Od e R D Gs gc inp (brObs Od (allBridges I.W.toLetterData Us τ org horg hfix)))))) og.φ) = 0 := by
  intro og hog i k p q hp hq hne
  by_contra hb
  -- the block is the image of a nonzero map between the products of nonzero cut letters
  have H1 := exists_natBlock_nz Od G₀ e R D z Gs gc inp (natCarrier I) (fun b => I.Gw.obj (I.D.letter b))
    (allBridges I.W.toLetterData Us τ org horg hfix) (natCarrierIso I) (natCarrierIso_unitary I) og
    (NZc I.W.toLetterData Us τ org horg hfix) hz₀ (hgN og hog) i k p q hb
  obtain ⟨f, hf, hX, hY⟩ := H1
  -- the products and the cut letters at the bridges of all simple units
  have eX : GradRd.PwI GB (Cut.flatW (rnest og.lx)) i k p = GradRd.PwI CB (Cut.flatW (rnest og.lx)) i k p :=
    (PwI_eq_idxPw GB _ i k p).trans (PwI_eq_idxPw CB _ i k p).symm
  have eY : GradRd.PwI GB (Cut.flatW (rnest og.ly)) i k q = GradRd.PwI CB (Cut.flatW (rnest og.ly)) i k q :=
    (PwI_eq_idxPw GB _ i k q).trans (PwI_eq_idxPw CB _ i k q).symm
  have cX : GradRd.cutLsI (TT).br (Cut.flatW (rnest og.lx)) i k p =
      GradRd.cutLsI CB (Cut.flatW (rnest og.lx)) i k p :=
    (cutLsI_eq_idxCuts (TT).br _ i k p).trans (cutLsI_eq_idxCuts CB _ i k p).symm
  have cY : GradRd.cutLsI (TT).br (Cut.flatW (rnest og.ly)) i k q =
      GradRd.cutLsI CB (Cut.flatW (rnest og.ly)) i k q :=
    (cutLsI_eq_idxCuts (TT).br _ i k q).trans (cutLsI_eq_idxCuts CB _ i k q).symm
  have hX' : ∀ t ∈ GradRd.cutLsI CB (Cut.flatW (rnest og.lx)) i k p, NZc I.W.toLetterData Us τ org horg hfix t :=
    fun t ht => hX t (by rw [← cX] at ht; exact ht)
  have hY' : ∀ t ∈ GradRd.cutLsI CB (Cut.flatW (rnest og.ly)) i k q, NZc I.W.toLetterData Us τ org horg hfix t :=
    fun t ht => hY t (by rw [← cY] at ht; exact ht)
  have hf' : eqToHom (congrArg (real (LcN Od G₀ e R D z Gs gc inp (natCarrier I)
      (allBridges I.W.toLetterData Us τ org horg hfix))) eX).symm ≫ f ≫
      eqToHom (congrArg (real (LcN Od G₀ e R D z Gs gc inp (natCarrier I)
        (allBridges I.W.toLetterData Us τ org horg hfix))) eY) ≠ 0 :=
    fun h => hf (eq_zero_of_eqToHom_conj _ _ h)
  -- the tree of the chosen unit of the component of the left end
  obtain ⟨t₁, ht₁⟩ := List.exists_mem_of_ne_nil _ (GradRd.cutLsI_ne_nil CB (Cut.flatW (rnest og.lx)) i k p)
  have horgX := org_clEnds_of_nz I.W.toLetterData Us τ org horg hfix hcomp _ i k p hX'
  have horgY := org_clEnds_of_nz I.W.toLetterData Us τ org horg hfix hcomp _ i k q hY'
  have hc₁ : aι (cJ (eJ.symm ⟨t₁, hX' t₁ ht₁⟩)) = org i := by
    rw [hcJ, Equiv.apply_symm_apply]
    exact horgX t₁ ht₁
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, aι c₀ = org i := ⟨_, hc₁⟩
  -- the sums of the grades along the two cut paths agree modulo the orders (bending, Theorem 44.3)
  have hsum := sum_gr_modEq_of_natMap Od I.W.toLetterData Us τ org horg hfix
    (LcN Od G₀ e R D z Gs gc inp (natCarrier I) (allBridges I.W.toLetterData Us τ org horg hfix)) ψ μ hcomp hf'
    hX' hY' hp hq ℓ (hlen og hog) hc₀ (Tr c₀) gc.Φ.ord (Gr c₀) (hGr0 c₀) (hGradd c₀)
  -- the strings of the input letters reduce to one string
  exact hne (cutTab_reducePath_eq Od G₀ e R D z Gs gc inp I Us τ org horg hfix eJ Rz hRz hz₀ hEq grade hvG ℓ aι haι cJ
    Tr Gr hgrade hcJ hc₀ cX cY hX' hY' horgX horgY hsum)

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol
