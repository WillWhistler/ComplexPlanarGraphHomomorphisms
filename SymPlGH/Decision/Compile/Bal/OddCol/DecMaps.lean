module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutIns
public import SymPlGH.Decision.Compile.Bal.OddCol.GradAllInst
public import SymPlGH.Decision.Compile.Bal.Graded.GradAns
public import SymPlGH.Decision.Compile.Bal.Graded.OvlDec

/-!
# The membership maps of the answer tests of the corner

Section 44 (for words of unequal grade the answer is zero; at equal grade it is the space of `f` with
`L_Y f L_X^*` admissible, for any chosen complete reductions; each path block of an original specified map is
replaced by `f̃ = J_Y L(f) J_X^*`, adjacent letters by `b b^*`, and adjacent letters or empty paths with at
least one empty path by `b` itself) with Theorem 44.4, completeness direction.

* `GradTab.AnsPaths`, `GradTab.ansPaths`: the complete reductions of the first-rule procedure of the strings of two
  words of input letters, ending at one string when the irreducible strings agree;
* `GradTab.ansMemMaps`: the membership maps of the answer test of a map between two words of input letters (the blocks
  of the bent conjugate of its normal form between two summands, at equal irreducible strings);
* at a completion every membership of the answer test of a map read by a form reads one of these maps
  (`GradTab.ansTest_mems`), and its identity holds when the map vanishes at unequal irreducible strings
  (`GradTab.ansTest_ids`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Maps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs)

/-- **The complete reductions of the first-rule procedure** of the strings of two words of input letters, ending at
one string. -/
structure AnsPaths (es es' : List T.inp.ι) where
  PM : SPath T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es))
  PL : SPath T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es'))
  hPM : codesOf PM = (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).1
  hPL : codesOf PL = (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).1
  hPMe : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
    PM.last.map (FactorsC.cl T.gc.Φ)
  hPLe : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2 =
    PL.last.map (FactorsC.cl T.gc.Φ)
  hl : PL.last = PM.last

/-- **The complete reductions of the first-rule procedure** of the strings of two words of input letters whose
irreducible strings agree. -/
def ansPaths {es es' : List T.inp.ι}
    (h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2) :
    T.AnsPaths es es' where
  PM := Classical.choose (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es)))
  PL := Classical.choose (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es')))
  hPM := (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es)))).1
  hPL := (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es')))).1
  hPMe := (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es)))).2
  hPLe := (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es')))).2
  hl := List.map_injective_iff.2 (FactorsC.cl_injective T.gc.Φ) (by
    rw [← (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es')))).2,
      ← (Classical.choose_spec (exists_reducePath_path T.gc.Φ (nstr T.gc T.inp (inWord T.gc T.inp es)))).2, h])

/-- The presentation of the source of the bent normal form: the presented object of the source word and the object of
its reduction. -/
abbrev ansSrc {es es' : List T.inp.ι} (P : T.AnsPaths es es') :
    PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))) :=
  (GradRd.flatNobj T.gc T.inp es).obj.tensor (GradRd.flatPath T.gc.Rs P.PM).obj

/-- The presentation of the target of the bent normal form: the presented object of the target word, the object of
its reduction and the presentation of `V V̄` of the common string. -/
abbrev ansTgt {es es' : List T.inp.ι} (P : T.AnsPaths es es') :
    PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))) :=
  ((GradRd.flatNobj T.gc T.inp es').obj.tensor (GradRd.flatPath T.gc.Rs P.PL).obj).tensor
    (GradRd.flatPv T.gc.ltr P.PM.last).obj

/-- **The membership maps of a bent normal form**: its blocks between two summands of the flat presentations, with
their scalars. -/
def bentMaps {es es' : List T.inp.ι} (P : T.AnsPaths es es')
    (φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')) :
    List (MemMap G R D z O) :=
  memMaps (A := T.ansSrc P) (B := T.ansTgt P)
    (fun p => GradAll.noS T.gc T.inp es p.1 * GradAll.pathS T.gc.Rs P.PM p.2)
    (fun p => GradAll.noS T.gc T.inp es' p.1.1 * GradAll.pathS T.gc.Rs P.PL p.1.2 *
      GradAll.pvS T.gc.ltr P.PM.last p.2) (GradAll.ansBend P.PM P.PL P.hl φ)

open Classical in
/-- **The membership maps of the answer test of a map between two words of input letters** (Section 44): at equal
irreducible strings, the blocks of the bent conjugate of its normal form by the complete reductions of the first-rule
procedure. -/
def ansMemMaps (es es' : List T.inp.ι)
    (φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')) :
    List (MemMap G R D z O) :=
  if h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2 then
    T.bentMaps (T.ansPaths h) φ
  else []

end GradTab

end Maps

/-! ### The answer tests at a completion -/

section Tests

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}
  {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot} {s₀ : Shape} {A₀ : ℕ → FM}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms
local notation "Rd" => Reads (BalData.flatCat (extData G R D hz O)) (Shape.mat (SS) (AA)) (Shape.rows (SS))
  (Shape.cols (SS))

include hN in
/-- **Every membership of the answer test of a map read by a form reads one of its membership maps** at the
completion. -/
theorem ansTest_mems (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    {es es' : List T.inp.ι} (hX : es ≠ []) (hY : es' ≠ []) {f : TM}
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : Rd f φ) :
    ∀ m ∈ (ansTestOf (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans
        (es.map fun e => (T.eZ.symm e).val) (es'.map fun e => (T.eZ.symm e).val) f).1,
      ∃ μ ∈ T.ansMemMaps es es' φ, Rd m μ.2.2 := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HA := T.let_all hz sc s₀ A₀ hN ex ms
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have HIA := T.in_all hz sc s₀ A₀ hN ex ms
  have HR := T.rule_rd hz sc hN ex ms hF hT H
  have HB := T.rule_all hz sc s₀ A₀ hN ex ms
  have ex1 := HI.nstr_inWord es
  have ey1 := HI.nstr_inWord es'
  intro m hm
  by_cases hxy : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2
  · set P := T.ansPaths hxy with hP
    obtain ⟨qa, qb, hr⟩ := GradAll.rd_ansMems H HA HI HIA HR HB hX hY hφ P.PM P.PL P.hPM P.hPL P.hPMe P.hPLe P.hl m hm
    refine ⟨(⟨(T.ansSrc P).P qa, (T.ansTgt P).P qb, GradAll.memMap (A := T.ansSrc P) (B := T.ansTgt P)
      (fun p => GradAll.noS T.gc T.inp es p.1 * GradAll.pathS T.gc.Rs P.PM p.2)
      (fun p => GradAll.noS T.gc T.inp es' p.1.1 * GradAll.pathS T.gc.Rs P.PL p.1.2 *
        GradAll.pvS T.gc.ltr P.PM.last p.2) (GradAll.ansBend P.PM P.PL P.hl φ) qa qb⟩ : MemMap G R D z O), ?_, hr⟩
    unfold ansMemMaps
    simp only [hxy, ↓reduceDIte]
    exact mem_memMaps _ _ _ qa qb
  · have hxy' : ¬ (reducePath (GP).fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath (GP).fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2 := hxy
    unfold ansTestOf at hm
    rw [← ex1, ← ey1] at hm
    rw [ite_eq_right hxy'] at hm
    exact absurd hm (by simp)

include hN in
/-- **The identity of the answer test of a map read by a form holds** at the completion when the map vanishes at
unequal irreducible strings. -/
theorem ansTest_ids (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) (hT : T.Fits)
    {es es' : List T.inp.ι} {f : TM}
    {φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')} (hφ : Rd f φ)
    (h0 : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 ≠
      (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2 → φ = 0) :
    ∀ e ∈ (ansTestOf (ltabOf (SS) (GP)) (GP).lets (GP).wraps (GP).rules (GP).fac (GP).ans
        (es.map fun e => (T.eZ.symm e).val) (es'.map fun e => (T.eZ.symm e).val) f).2, (SS).IdOK (AA) e := by
  have H := T.let_rd hz sc hN ex ms hF hk hT
  have HI := T.in_rd hz sc hN ex ms hF hT H
  have ex1 := HI.nstr_inWord es
  have ey1 := HI.nstr_inWord es'
  intro e he
  unfold ansTestOf at he
  rw [← ex1, ← ey1] at he
  by_cases hxy : (reducePath (GP).fac ((nstr T.gc T.inp (inWord T.gc T.inp es)).map (FactorsC.cl T.gc.Φ))).2 =
      (reducePath (GP).fac ((nstr T.gc T.inp (inWord T.gc T.inp es')).map (FactorsC.cl T.gc.Φ))).2
  · rw [ite_eq_left hxy] at he
    exact absurd he (by simp)
  · rw [ite_eq_right hxy] at he
    simp only [List.mem_singleton] at he
    subst he
    have hz0 := h0 hxy
    subst hz0
    exact idOK_zeroId hφ

end GradTab

end Tests

end SymPlGH.Decision.Compile.Bal.OddCol
