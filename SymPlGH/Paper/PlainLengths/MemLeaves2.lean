module

public import SymPlGH.Decision.Compile.Bal.OddCol.CutMems
public import SymPlGH.Paper.PlainLengths.Lens

@[expose] public section

attribute [local simp] Function.swap

/-!
# The leaves of the membership maps of a graded table, with separate bounds on the wraps and the objects

The membership maps of the graded table of the odd data, counted with two bounds: `Mw` on the summands of the presented
wraps of the grading letters, and `Mr` on the summands of the objects `B_r` of the rules and of the objects `A_Z` of
the input letters. Every listed membership map is a map between two words of at most `memD0P Mw Mr nr S mg` leaves
in all:

* the blocks of the presented wraps, `2 Mw`, of the objects `B_r` and `A_Z`, `2 Mr`, and the outside actions,
  `3 Mw + 1`;
* the wraps of the generators, `Mw mg`;
* the checks at the object of a code, `2 Mr + 2 Mw^nr`;
* the overlap comparisons at strings of at most `2 nr` letters, `2 (1 + redB (2 nr) Mw^(2 nr) Mr) + Mw^(2 nr)`;
* the projection checks of the input letters, `2 Mr + Mw^S`.

With the wraps at the conjugation length and the objects at the relation length, these are the membership rows of
the length table of Theorem 44.4.

* `leavesLe_flatPath₂`: the object of a reduction of a string of length `L` has summands of at most
  `pathSteps · Mw^L Mr + 1` leaves;
* `GradTab.memList_leaves₂`, `gTab_memList_leaves2`: the bound for a graded table and for the graded table of the
  carried graded data of the natural category.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Loops.Cut
open PObj

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

section Path

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C} {G : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}
  {Φ : Factors} (ltr : GLetter Φ.n → GLetS (d := d) G)

/-- **The object of a reduction of a string of length `L`** has summands of at most `pathSteps · Mw^L Mr + 1`
leaves when the wraps of the grading letters have summands of at most `Mw ≥ 1` leaves and the objects of the rules
at most `Mr`. -/
theorem leavesLe_flatPath₂ (Rs : GRules ltr) {Mw Mr : ℕ} (hM : 1 ≤ Mw)
    (hU : ∀ a, LeavesLe Mw (ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe Mr (Rs.B r h)) :
    ∀ {w : List (GLetter Φ.n)} (P : SPath Φ w),
      LeavesLe (pathSteps P * (Mw ^ w.length * Mr) + 1) (GradRd.flatPath Rs P).obj
  | _, .done _ => fun _ => by simp [GradRd.flatPath, pathSteps, wleaves]
  | w, .step sd rest => fun p => by
    have h1 := leavesLe_flatW ltr hU hL sd.p (hB sd.r sd.h) p.1
    have h2 := leavesLe_flatPath₂ Rs hM hU hL hB rest p.2
    have hp : Mw ^ sd.p.length ≤ Mw ^ w.length := Nat.pow_le_pow_right hM (length_p_le sd)
    have ho : Mw ^ sd.out.length ≤ Mw ^ w.length := Nat.pow_le_pow_right hM (length_out_le sd)
    show wleaves ((flatW ltr sd.p (Rs.B sd.r sd.h)).P p.1) + wleaves ((GradRd.flatPath Rs rest).P p.2) ≤
      pathSteps (SPath.step sd rest) * (Mw ^ w.length * Mr) + 1
    have h3 := Nat.mul_le_mul_right Mr hp
    have h4 := Nat.mul_le_mul_left (pathSteps rest) (Nat.mul_le_mul_right Mr ho)
    simp only [pathSteps]
    nlinarith

end Path

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) {Mw Mr nr S mg : ℕ} (hM : 1 ≤ Mw)
  (hU : ∀ a, LeavesLe Mw (T.gc.ltr a).W.unit.obj) (hL : ∀ a l, LeavesLe Mw ((T.gc.ltr a).W.letter l).obj)
  (hB : ∀ r h, LeavesLe Mr (T.gc.Rs.B r h))
  (hA : ∀ i, (LeavesLe Mr (T.inp.A i) ∧ (T.inp.v i).length ≤ S) ∨ (LeavesLe 1 (T.inp.A i) ∧ (T.inp.v i).length = 0))
  (hnr : ∀ r : Rule T.gc.Φ.n, r.Legal T.gc.Φ → (r.lhs T.gc.Φ).length ≤ nr)
  (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg)

include hM hU hL hB hA hnr hGs in
/-- **Every listed membership map of a graded table is a map between words of bounded leaves**, with the bound `Mw`
on the wraps of the grading letters and the bound `Mr` on the objects `B_r` and on the objects `A_Z` of the input
letters with strings of at most `S` letters; the other input letters have the empty word and the empty string. -/
theorem memList_leaves₂ : ∀ μ ∈ T.memList, wleaves μ.1 + wleaves μ.2.1 ≤ memD0P Mw Mr nr S mg := by
  have b1 : 3 * Mw + 1 ≤ memD0P Mw Mr nr S mg := le_max_left _ _
  have b2 : Mw * mg ≤ memD0P Mw Mr nr S mg := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : 2 * Mr + 2 * Mw ^ nr ≤ memD0P Mw Mr nr S mg :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b4 : 2 * (1 + redB (2 * nr) * (Mw ^ (2 * nr) * Mr)) + Mw ^ (2 * nr) ≤ memD0P Mw Mr nr S mg :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b5 : 2 * Mr + Mw ^ S ≤ memD0P Mw Mr nr S mg :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have p0 : 1 ≤ Mw ^ nr := Nat.one_le_pow _ _ hM
  have hE : LeavesLe 1 (PObj.ofWord (genWordCat (BalObj.monoidalDagger (extA G R D z O))
      (listedGens (extGens G R D z O Gs))) .empty) := leavesLe_ofWord_empty le_rfl
  intro μ hμ
  simp only [memList, List.mem_append] at hμ
  rcases hμ with (((((h | h) | h) | h) | h) | h) | h
  · simp only [wrapBlocks, List.mem_flatMap] at h
    obtain ⟨a, -, c, -, h⟩ := h
    have hP : LeavesLe Mw (T.wrapObj a c) := by
      unfold wrapObj
      split
      exacts [hU a, hL a _]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ruleBlocks, List.mem_flatMap] at h
    obtain ⟨x, -, h⟩ := h
    have hP : LeavesLe (max Mr 1) (T.ruleB x) := by
      unfold ruleB
      split
      exacts [(hB _ _).mono (le_max_left _ _), hE.mono (le_max_right _ _)]
    have := blockMapsG_leaves hP _ μ h
    omega
  · simp only [ansBlocks, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    have hP : LeavesLe (max Mr 1) (T.ansA zi) := by
      unfold ansA
      split
      · rcases hA _ with hA' | hA'
        exacts [hA'.1.mono (le_max_left _ _), hA'.1.mono (le_max_right _ _)]
      · exact hE.mono (le_max_right _ _)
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
      have hmul := Nat.mul_le_mul_left Mw hm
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
      have p1 : Mw ^ ((T.rule hy).lhs T.gc.Φ).length ≤ Mw ^ nr := Nat.pow_le_pow_right hM hl
      have p2 : Mw ^ (T.rule hy).rhs.length ≤ Mw ^ nr := Nat.pow_le_pow_right hM hr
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
      have hA' := leavesLe_flatPath₂ T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₂ dd.J)
      have hB' := leavesLe_tensor (leavesLe_flatPath₂ T.gc.ltr T.gc.Rs hM hU hL hB (SPath.step dd.s₁ dd.H))
        (leavesLe_flatPv T.gc.ltr hU hL dd.H.last)
      have := memMapsG_leaves hA' hB' _ _ _ μ h
      have s1 := (pathSteps_le (SPath.step dd.s₂ dd.J)).trans (redB_mono hw)
      have s2 := (pathSteps_le (SPath.step dd.s₁ dd.H)).trans (redB_mono hw)
      have hlast : dd.H.last.length ≤ 2 * nr := ((length_last_le dd.H).trans (length_out_le dd.s₁)).trans hw
      have p1 : Mw ^ dd.w.length * Mr ≤ Mw ^ (2 * nr) * Mr :=
        Nat.mul_le_mul_right Mr (Nat.pow_le_pow_right hM hw)
      have p2 : Mw ^ dd.H.last.length ≤ Mw ^ (2 * nr) := Nat.pow_le_pow_right hM hlast
      have q1 := Nat.mul_le_mul s1 p1
      have q2 := Nat.mul_le_mul s2 p1
      omega
    · exact absurd h List.not_mem_nil
  · simp only [ansMaps, List.mem_flatMap] at h
    obtain ⟨zi, -, h⟩ := h
    split at h
    · rename_i hzi
      rcases hA (T.eZ ⟨zi, hzi⟩) with ⟨hA', hv'⟩ | ⟨hA', hv'⟩
      · have hB' := leavesLe_tensor hA' (leavesLe_flatPv T.gc.ltr hU hL (T.inp.v (T.eZ ⟨zi, hzi⟩)))
        have := memMapsG_leaves hA' hB' _ _ _ μ h
        have p : Mw ^ (T.inp.v (T.eZ ⟨zi, hzi⟩)).length ≤ Mw ^ S := Nat.pow_le_pow_right hM hv'
        omega
      · have hB' := leavesLe_tensor hA' (leavesLe_flatPv T.gc.ltr hU hL (T.inp.v (T.eZ ⟨zi, hzi⟩)))
        have := memMapsG_leaves hA' hB' _ _ _ μ h
        rw [hv', pow_zero] at this
        omega
    · exact absurd h List.not_mem_nil

end GradTab

end Table

section Carried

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
  (Ob' : List (natRanges Od)) (cv : ∀ b, (natReal Od G₀).obj (Wc b) ≅ Oc b)
  (hcv : ∀ b, adj (cv b).hom = (cv b).inv)
  (hEq : mapGens (gΨ Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv) .inl (gV_inl Od e R D Gs gc inp)
      (gW_inl Od G₀ e R D z Gs gc inp Oc Ob') (symMoveGens e R D (listedGens Gs)) =
    listedGens (extGens (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')) Gs))
  {ι₀ : Type} [Fintype ι₀] (Z₀ : ι₀ → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob')) (h₀ : ∀ y, 𝟙 (Z₀ y) = 0)
  (Zs : inp.ι → BalObj (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
  (uZ : ∀ y, Zs y ≅ cLet id (gEA Od G₀ e R D z Gs gc inp Oc Ob')
    (gcode Od G₀ e R D z Gs gc inp (.inr (objFin gc inp (Z_mem_objList gc inp y)))))
  (huZ : ∀ y, (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob')).adjoint (uZ y).hom = (uZ y).inv)
  (br : Bridges (BalObj.monoidalDagger (gEA Od G₀ e R D z Gs gc inp Oc Ob'))
    (woR (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob')))
    (woD (tcSymReal Od G₀ e) R D z (natOuter Od G₀ Oc (gOb Od e R D Gs gc inp Ob'))))
  (cD cD' : br.I → ℕ) (hD : ∀ i, br.Db i = ⟨.letter (cD i)⟩) (hD' : ∀ i, br.Db' i = ⟨.letter (cD' i)⟩)
  (exps : inp.ι ⊕ ι₀ → List ℤ)
  (hv : ∀ x, ((gInputs Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv Z₀ h₀ Zs uZ huZ).v x).map (FactorsC.cl gc.Φ) =
    ansStr (FactorsC.fac gc.Φ) (exps x))

/-- **Every listed membership map of the graded table of the carried graded data is a map between words of bounded
leaves**, with the bound `Mw ≥ 1` on the summands of the presented wraps of the grading letters and the bound `Mr` on
the summands of the objects `B_r` and `A_Z`: at most `memD0P Mw Mr nr S mg` leaves in all, when the legal rules have
left sides of at most `nr` letters, the input letters strings of at most `S` letters and the listed generators of the
shape at most `mg` leaves in all. -/
theorem gTab_memList_leaves2 {Mw Mr nr S mg : ℕ} (hM : 1 ≤ Mw) (hU : ∀ a, LeavesLe Mw (gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe Mw ((gc.ltr a).W.letter l).obj) (hB : ∀ r h, LeavesLe Mr (gc.Rs.B r h))
    (hA : ∀ y, LeavesLe Mr (inp.A y)) (hvS : ∀ y, (inp.v y).length ≤ S)
    (hnr : ∀ r : Rule gc.Φ.n, r.Legal gc.Φ → (r.lhs gc.Φ).length ≤ nr)
    (hGs : ∀ g ∈ Gs, wleaves g.1 + wleaves g.2.1 ≤ mg) :
    ∀ μ ∈ (gTab Od G₀ e R D z Gs gc inp Wc Oc Ob' cv hcv hEq Z₀ h₀ Zs uZ huZ br cD cD' hD hD' exps hv).memList,
      wleaves μ.1 + wleaves μ.2.1 ≤ memD0P Mw Mr nr S mg := by
  refine GradTab.memList_leaves₂ _ hM (fun a i => hU a i) (fun a l i => hL a l i)
    (fun r h => leavesLe_ofGens_B hEq _ r h (fun i => hB r h i)) ?_ hnr hGs
  rintro (y | y)
  · exact Or.inl ⟨fun i => hA y i, hvS y⟩
  · exact Or.inr ⟨leavesLe_ofWord_empty le_rfl, rfl⟩

end Carried

end SymPlGH.Decision.Compile.Bal.OddCol
