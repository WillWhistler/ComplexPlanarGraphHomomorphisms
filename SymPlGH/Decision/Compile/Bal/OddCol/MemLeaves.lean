module

public import SymPlGH.Decision.Compile.Bal.OddCol.CarryBlocks
public import SymPlGH.Decision.Compile.Bal.OddCol.GradMems2
public import SymPlGH.Decision.Spaces.Graded.TransportMono

/-!
# The leaves of the membership maps of a graded table (Section 44)

Theorem 44.4 and Section 44, with `d₀ ≥ 2` bounding the total word length of every listed pair: every listed
membership map of a graded table is a map between two words of at most
`memD0 M nr S mg` leaves in all (`GradTab.memList_leaves`), when the presented wraps of the grading letters, the
objects `B_r` and the objects `A_Z` have summands of at most `M` leaves, the left sides of the legal rules at most `nr`
letters, the strings of the input letters at most `S` letters and the listed generators at most `mg` leaves in all:

* the blocks of the presented objects and the outside actions, `3 M + 1`;
* the wraps of the generators, `M mg`;
* the checks at the object of a code, `2 M + 2 M^nr`;
* the overlap comparisons at strings of at most `2 nr` letters, `2 (1 + redB (2 nr) M^(2 nr) M) + M^(2 nr)`;
* the projection checks of the input letters, `2 M + M^S`.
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
open SymPlGH.Decision.Loops.Cut (redB redB_mono pathSteps pathSteps_le length_last_le length_out_le length_rhs_le)

universe u v

/-- **The word bound of the membership maps of a graded table** whose presented objects have summands of at most `M`
leaves, whose legal rules have left sides of at most `nr` letters, whose input letters have strings of at most `S`
letters and whose listed generators have at most `mg` leaves in all. -/
def memD0 (M nr S mg : ℕ) : ℕ :=
  max (3 * M + 1) (max (M * mg) (max (2 * M + 2 * M ^ nr)
    (max (2 * (1 + redB (2 * nr) * (M ^ (2 * nr) * M)) + M ^ (2 * nr)) (2 * M + M ^ S))))

/-- **The strings of the listed critical overlaps** have at most twice the letters of the longest left side of a legal
rule. -/
theorem length_fst_le_of_mem_overlaps {Φ : Factors} {nr : ℕ}
    (hnr : ∀ r : Rule Φ.n, r.Legal Φ → (r.lhs Φ).length ≤ nr) {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)}
    (ho : o ∈ overlaps (FactorsC.fac Φ)) : o.1.length ≤ 2 * nr := by
  simp only [overlaps, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at ho
  obtain ⟨r₁, hr₁, r₂, hr₂, k, -, wc, hwc, rfl⟩ := ho
  obtain ⟨x₁, hl₁, rfl⟩ := FactorsC.exists_of_mem_allRules Φ hr₁
  obtain ⟨x₂, hl₂, rfl⟩ := FactorsC.exists_of_mem_allRules Φ hr₂
  unfold overlapAt at hwc
  rw [FactorsC.rLhs_cr, FactorsC.rLhs_cr] at hwc
  dsimp only at hwc
  split_ifs at hwc
  simp only [Option.some.injEq] at hwc
  subst hwc
  have h1 := hnr x₁ hl₁
  have h2 := hnr x₂ hl₂
  simp only [List.length_append, List.length_map, List.length_drop]
  omega

/-- A leaf word has one leaf. -/
theorem wleaves_leafO {α : Type} (x : Option α) : wleaves (leafO x) = 1 := by
  cases x <;> rfl

/-- The presented object of the empty word has leaf bound `M` for every `M ≥ 1`. -/
theorem leavesLe_ofWord_empty {τ : Type} {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
    [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L : τ → C}
    {T : WordCat L d} {M : ℕ} (hM : 1 ≤ M) : LeavesLe M (PObj.ofWord T .empty) := fun _ => hM

/-- **The left sides of the legal rules** have at most `2 + B` letters when the orders of the factors are at most
`B`. -/
theorem length_lhs_le_of_fac {Φ : Factors} {B : ℕ} (hB : ∀ f ∈ FactorsC.fac Φ, f ≤ B) (r : Rule Φ.n) :
    (r.lhs Φ).length ≤ 2 + B := by
  cases r with
  | exch a b => simp [Rule.lhs]
  | cancel i s => simp [Rule.lhs]
  | del i =>
    have h := hB (Φ.ord i) (by simp [FactorsC.fac, List.mem_ofFn])
    simp only [Rule.lhs, List.length_replicate]
    omega

/-- The summands of the objects `B_r` keep their leaves over an equal family of generators. -/
theorem leavesLe_ofGens_B {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {κ Λ : Type} {R : κ → C} {D : Λ → C}
    {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} (h : G₁ = G₂) {Φ : Factors}
    {ltr : GLetter Φ.n → GLetS (d := d) G₁} (Rs : GRules ltr) (r : Rule Φ.n) (hr : r.Legal Φ) {n : ℕ}
    (hB : LeavesLe n (Rs.B r hr)) : LeavesLe n ((Rs.ofGens h).B r hr) := by
  subst h; exact hB

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) {M nr S mg : ℕ} (hM : 1 ≤ M)
  (hU : ∀ a, LeavesLe M (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe M ((T.gc.ltr a).W.letter l).obj)
  (hB : ∀ r h, LeavesLe M (T.gc.Rs.B r h)) (hA : ∀ i, LeavesLe M (T.inp.A i))
  (hv : ∀ i, (T.inp.v i).length ≤ S) (hnr : ∀ r : Rule T.gc.Φ.n, r.Legal T.gc.Φ → (r.lhs T.gc.Φ).length ≤ nr)
  (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg)

include hM hU hL hB hA hv hnr hGs in
/-- **Every listed membership map of a graded table is a map between words of bounded leaves** (for Theorem 44.4). -/
theorem memList_leaves : ∀ μ ∈ T.memList, wleaves μ.1 + wleaves μ.2.1 ≤ memD0 M nr S mg := by
  have b1 : 3 * M + 1 ≤ memD0 M nr S mg := le_max_left _ _
  have b2 : M * mg ≤ memD0 M nr S mg := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : 2 * M + 2 * M ^ nr ≤ memD0 M nr S mg :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b4 : 2 * (1 + redB (2 * nr) * (M ^ (2 * nr) * M)) + M ^ (2 * nr) ≤ memD0 M nr S mg :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b5 : 2 * M + M ^ S ≤ memD0 M nr S mg :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hE : LeavesLe M (PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O))
      (listedGens (extGens G R D z O Gs))) .empty) := leavesLe_ofWord_empty hM
  intro μ hμ
  simp only [memList, List.mem_append] at hμ
  rcases hμ with (((((h | h) | h) | h) | h) | h) | h
  · simp only [wrapBlocks, List.mem_flatMap] at h
    obtain ⟨a, -, c, -, h⟩ := h
    have hP : LeavesLe M (T.wrapObj a c) := by
      unfold wrapObj
      split
      exacts [hU a, hL a _]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ruleBlocks, List.mem_flatMap] at h
    obtain ⟨x, -, h⟩ := h
    have hP : LeavesLe M (T.ruleB x) := by
      unfold ruleB
      split
      exacts [hB _ _, hE]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ansBlocks, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    have hP : LeavesLe M (T.ansA zi) := by
      unfold ansA
      split
      exacts [hA _, hE]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [letMaps, letMapsAt, List.mem_flatMap, List.mem_append] at h
    obtain ⟨a, -, (((h | h) | ⟨x, -, h | h⟩) | ⟨g, hg, h⟩) | h⟩ := h
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hU a)) (hU a) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hU a)) (hU a) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hL a x) (hU a)) (hL a x) _ _ _ μ h
      omega
    · have := memMapsG_leaves (leavesLe_tensor (hU a) (hL a x)) (hL a x) _ _ _ μ h
      omega
    · have h1 := leavesLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW (hU a) (hL a) (rnest (leaves g.1))
      have h2 := leavesLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW (hU a) (hL a) (rnest (leaves g.2.1))
      rw [show rnest (leaves g.1) = nest g.1 from rfl, wleaves_nest] at h1
      rw [show rnest (leaves g.2.1) = nest g.2.1 from rfl, wleaves_nest] at h2
      have := memMapsG_leaves h1 h2 _ _ _ μ h
      obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
      have hm := hGs g₀ hg₀
      have hmul := Nat.mul_le_mul_left M hm
      simp only [Nat.mul_add] at hmul
      exact this.trans (hmul.trans b2)
    · have := memMapsG_leaves (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
        (listedGens (extGens G R D z O Gs))) .empty) (hU a) _ _ _ μ h
      have h1 : wleaves (Word.empty : Word (Bool ⊕ κ)) = 1 := rfl
      omega
  · simp only [nMaps, List.mem_flatMap] at h
    obtain ⟨y, -, h⟩ := h
    split at h
    · simp only [List.mem_flatMap] at h
      obtain ⟨c, -, h⟩ := h
      rename_i hy
      have hcw : wleaves (codeWord G R D z c) = 1 := wleaves_leafO _
      have hA' := leavesLe_tensor (leavesLe_flatW T.gc.ltr hU hL ((T.rule hy).lhs T.gc.Φ)
        (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
          (listedGens (extGens G R D z O Gs))) (codeWord G R D z c))) (hB (T.rule hy) (T.rule_legal hy))
      have hB' := leavesLe_tensor (hB (T.rule hy) (T.rule_legal hy)) (leavesLe_flatW T.gc.ltr hU hL (T.rule hy).rhs
        (leavesLe_ofWord (T := genWordCat (BalObj.monoidalDagger (extA G R D z O))
          (listedGens (extGens G R D z O Gs))) (codeWord G R D z c)))
      have := memMapsG_leaves hA' hB' _ _ _ μ h
      have hl := hnr (T.rule hy) (T.rule_legal hy)
      have hr := (length_rhs_le (T.rule hy)).trans hl
      have p1 : M ^ ((T.rule hy).lhs T.gc.Φ).length ≤ M ^ nr := Nat.pow_le_pow_right hM hl
      have p2 : M ^ (T.rule hy).rhs.length ≤ M ^ nr := Nat.pow_le_pow_right hM hr
      rw [hcw] at this
      omega
    · exact absurd h List.not_mem_nil
  · simp only [ovlMaps, List.mem_flatMap] at h
    obtain ⟨o, ho, h⟩ := h
    split at h
    · rename_i hdd
      have hfit := Classical.choose_spec hdd
      have hw : (Classical.choose hdd).w.length ≤ 2 * nr := by
        have h1 := length_fst_le_of_mem_overlaps hnr ho
        rw [hfit.1, List.length_map] at h1
        exact h1
      set dd := Classical.choose hdd
      have hA' := leavesLe_flatPath T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₂ dd.J)
      have hB' := leavesLe_tensor (leavesLe_flatPath T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₁ dd.H))
        (leavesLe_flatPv T.gc.ltr hU hL dd.H.last)
      have := memMapsG_leaves hA' hB' _ _ _ μ h
      have s1 := (pathSteps_le (SPath.step dd.s₂ dd.J)).trans (redB_mono hw)
      have s2 := (pathSteps_le (SPath.step dd.s₁ dd.H)).trans (redB_mono hw)
      have hlast : dd.H.last.length ≤ 2 * nr := ((length_last_le dd.H).trans (length_out_le dd.s₁)).trans hw
      have p1 : M ^ dd.w.length * M ≤ M ^ (2 * nr) * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_right hM hw)
      have p2 : M ^ dd.H.last.length ≤ M ^ (2 * nr) := Nat.pow_le_pow_right hM hlast
      have q1 := Nat.mul_le_mul s1 p1
      have q2 := Nat.mul_le_mul s2 p1
      omega
    · exact absurd h List.not_mem_nil
  · simp only [ansMaps, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    split at h
    · rename_i hzi
      have hB' := leavesLe_tensor (hA (T.eZ ⟨zi, hzi⟩)) (leavesLe_flatPv T.gc.ltr hU hL (T.inp.v (T.eZ ⟨zi, hzi⟩)))
      have := memMapsG_leaves (hA (T.eZ ⟨zi, hzi⟩)) hB' _ _ _ μ h
      have p : M ^ (T.inp.v (T.eZ ⟨zi, hzi⟩)).length ≤ M ^ S := Nat.pow_le_pow_right hM (hv _)
      omega
    · exact absurd h List.not_mem_nil

end GradTab

end Table

end SymPlGH.Decision.Compile.Bal.OddCol
