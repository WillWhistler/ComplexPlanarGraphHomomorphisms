module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradMap
public import SymPlGH.Decision.Compile.Bal.Graded.GradAll

/-!
# Every presenting form of a graded table reads a summand at a completion

Section 43 (a range is given by an isometry `j` into a sum of words), Section 44, completeness
direction. At a completion whose appended slots after `N₀` are those of a graded table, every presenting form of a
listed presentation reads a summand of the presented object with the square root of its weight (`allRd_presJs`): the
slot of the summand number `q` holds the weighted presenting map `√w_q j_q`. Hence the presenting forms of the wraps
of the unit and of the letters (`let_all`), of the objects `B_r` (`rule_all`) and of the objects `A_Z` (`in_all`) read
their summands, the hypotheses of the readings of every listed form of `GradAll`.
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

/-- **Every presenting form of a listed presentation reads a summand** with the square root of its weight, when the
slot of each summand reads its weighted presenting map. -/
theorem allRd_presJs {Db : BalData} {L : Type} {Lf : L → BalObj Db.A} {T : WordCat Lf (BalObj.monoidalDagger Db.A)}
    {mat : ℕ → FM} {rows cols : ℕ → ℕ} (P : PObj T) (idx : ℕ → ℕ)
    (hj : ∀ q (hq : q < Fintype.card P.ι), Reads Db.flatCat mat rows cols
      (LTab.tslot (Db.flatCat.ol P.X) (Db.flatCat.ol (real Lf (P.P (presNum P ⟨q, hq⟩)))) (idx q))
      (presWj P (presNum P ⟨q, hq⟩))) :
    GradAll.AllRd Db.flatCat mat rows cols (presJs (Db.flatCat.ol P.X) (presSums P idx)) P
      fun u => Real.sqrt (P.w u) := by
  intro t ht
  simp only [presJs, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨q, hq, rfl⟩ := GradTab.mem_presSums P idx hx
  exact ⟨presNum P ⟨q, hq⟩, hj q hq⟩

section Inst

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot}
  {N₀ : ℕ} (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)
local notation "AA" => Shape.extendA s₀ A₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc))
local notation "GP" => GradTab.gpartOf T hz F.k N₀ ms

include hN in
/-- **The presenting forms of the wrap entries of a grading letter read the summands of its presented wraps.** -/
theorem allRd_wrapObj (a : GLetter T.gc.Φ.n) {c : ℕ} (hc : c ≤ (bimDims G R D z).length) :
    GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (jW (letOf (GP).lets (FactorsC.cl T.gc.Φ a)) (GP).wraps (letIdx (GP).lets (FactorsC.cl T.gc.Φ a)) c)
      (T.wrapObj a c) fun u => Real.sqrt ((T.wrapObj a c).w u) := by
  rw [T.letOf_gpart hz F.k N₀ ms a, T.letIdx_gpart hz F.k N₀ ms a]
  unfold jW
  rw [T.findWrap_gpart hz F.k N₀ ms a hc]
  simp only [Option.elim]
  rw [← T.ol_wrapObj hz a F.k N₀ hc]
  exact allRd_presJs (Db := extData G R D hz O) (T.wrapObj a c) _ (T.reads_wrapJ hz sc s₀ A₀ hN ex a hc)

include hN in
/-- **The wrap entries of the grading letters read their summands** at the completion. -/
theorem let_all :
    GradAll.LetAll (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (fun x => lcode (bimE G R D z) x + 1) (GP).lets (GP).wraps T.gc.ltr := by
  refine ⟨fun a => T.allRd_wrapObj hz sc s₀ A₀ hN ex ms a (Nat.zero_le _), fun a x => ?_⟩
  have hc : lcode (bimE G R D z) x + 1 ≤ (bimDims G R D z).length :=
    gcodes_le_bimDims G R D (.letter x) _ (by simp [gcodes, leaves])
  have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
      (_ : T.wrapObj a (lcode (bimE G R D z) x + 1) = P),
      GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
        (jW (letOf (GP).lets (FactorsC.cl T.gc.Φ a)) (GP).wraps (letIdx (GP).lets (FactorsC.cl T.gc.Φ a))
          (lcode (bimE G R D z) x + 1)) P fun u => Real.sqrt (P.w u) := by
    intro P hP
    subst hP
    exact T.allRd_wrapObj hz sc s₀ A₀ hN ex ms a hc
  exact key _ (T.wrapObj_of a (objLetter_lcode _ x))

include hN in
/-- **The presenting forms of the rule entries read the summands of the objects `B_r`** at the completion. -/
theorem rule_all :
    GradAll.RuleAll (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (GP).rules T.gc.Rs := by
  intro x h
  have hx := FactorsC.cr_mem_allRules T.gc.Φ h
  rw [T.ruleOf_gpart hz F.k N₀ ms hx]
  have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
      (_ : T.ruleB (FactorsC.cr T.gc.Φ x) = P),
      GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
        (presJ (T.ruleEntry hz F.k N₀ (FactorsC.cr T.gc.Φ x)).2.1) P fun u => Real.sqrt (P.w u) := by
    intro P hP
    subst hP
    exact allRd_presJs (Db := extData G R D hz O) (T.ruleB (FactorsC.cr T.gc.Φ x)) _
      (T.reads_ruleJ hz sc s₀ A₀ hN ex hx)
  exact key _ (T.ruleB_eq h)

include hN in
/-- **The presenting forms of the answer entries read the summands of the objects `A_Z`** at the completion. -/
theorem in_all (i : T.inp.ι) :
    GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
      (presJ (entOf (GP).ans (T.eZ.symm i).val).2.2.1) (T.inp.A i) fun u => Real.sqrt ((T.inp.A i).w u) := by
  rw [T.entOf_gpart hz F.k N₀ ms (T.eZ.symm i).isLt]
  have key : ∀ (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
      (_ : T.ansA (T.eZ.symm i).val = P),
      GradAll.AllRd (extData G R D hz O).flatCat (Shape.mat (SS) (AA)) (Shape.rows (SS)) (Shape.cols (SS))
        (presJ (T.ansEntry hz F.k N₀ (T.eZ.symm i).val).2.2.1) P fun u => Real.sqrt (P.w u) := by
    intro P hP
    subst hP
    exact allRd_presJs (Db := extData G R D hz O) (T.ansA (T.eZ.symm i).val) _
      (T.reads_ansJ hz sc s₀ A₀ hN ex (T.eZ.symm i).isLt)
  exact key _ (T.ansA_eq i)

end GradTab

end Inst

end SymPlGH.Decision.Compile.Bal.OddCol
