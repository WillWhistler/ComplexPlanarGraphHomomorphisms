module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeInts
public import SymPlGH.Decision.Compile.Bal.OddCol.SumLen

/-!
# The number of the listed membership maps of a graded table

Theorem 45.2 with Section 44: the membership maps of the
grading part of a graded table (`memList`) and of the answer tests of the decoding (`decMaps`) are fixed by the table
before the shape, and their number is the integer `nM` of the slots of the graded table (`oGl`). Every family lists the
blocks of maps between two presented objects over all pairs of summands, so it is bounded by the summands:

* `length_memMaps`, `length_blockMaps`: a map between presented objects of `a` and `b` summands has `a b` blocks;
* the presentations along a string of at most `ℓ` letters have at most `flatCardB N W ℓ = N^(ℓ W^ℓ)` summands and
  those of the complete reductions at most `pathCardB N W ℓ` (`Graded.SumCard`), the critical overlaps are strings of
  at most `2 (fB + 2)` letters (`length_of_mem_overlaps`);
* `length_memList_le`: the membership maps of a graded table within `P`, with at most `nG` listed generators of at most
  `dG` leaves, number at most `memListB P nG dG`;
* `length_decMaps_le`: those of the answer tests of at most `ng` original generators on cut paths of at most `n + 4`
  letters number at most `decMapsB P ng n`;
* `oNG`, `oNM`, `length_memList_cutGens_le`: at the odd column supply the original generators of the column table
  number at most `oNG x` (`length_cutGens_le`), and the listed membership maps at most `oNM x N nG dG`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Bridges.fin

universe u v

/-! ### The critical overlaps -/

/-- The left side of a rule code has at most `fB + 2` letters when the orders of the factors are at most `fB`. -/
theorem length_rLhs_le {fac : List ℕ} {fB : ℕ} (hf : ∀ f ∈ fac, f ≤ fB) (r : RuleC) :
    (rLhs fac r).length ≤ fB + 2 := by
  have hg : ∀ (l : List ℕ) (i : ℕ), (∀ f ∈ l, f ≤ fB) → l.getD i 0 ≤ fB := by
    intro l
    induction l with
    | nil => intro i _; simp
    | cons a l ih =>
      intro i hl
      cases i with
      | zero => simpa using hl a (by simp)
      | succ i => simpa using ih i fun f hf' => hl f (by simp [hf'])
  unfold rLhs
  split_ifs
  · simp only [List.length_cons, List.length_nil]
    omega
  · simp only [List.length_cons, List.length_nil]
    omega
  · rw [List.length_replicate]
    have := hg fac r.2.1.1 hf
    unfold ordAt
    omega

/-- **A listed critical overlap is a string of at most `2 (fB + 2)` letters.** -/
theorem length_of_mem_overlaps {fac : List ℕ} {fB : ℕ} (hf : ∀ f ∈ fac, f ≤ fB)
    {o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)} (ho : o ∈ overlaps fac) : o.1.length ≤ 2 * (fB + 2) := by
  simp only [overlaps, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at ho
  obtain ⟨r₁, -, r₂, -, k, -, wc, hwc, rfl⟩ := ho
  unfold overlapAt at hwc
  dsimp only at hwc
  split_ifs at hwc
  simp only [Option.some.injEq] at hwc
  subst hwc
  have h1 := length_rLhs_le hf r₁
  have h2 := length_rLhs_le hf r₂
  simp only [List.length_append, List.length_drop]
  omega

/-- **The critical overlaps** number at most `|rules|² (fB + 2)`: two rules and an offset in the first left side. -/
theorem length_overlaps_le {fac : List ℕ} {fB : ℕ} (hf : ∀ f ∈ fac, f ≤ fB) :
    (overlaps fac).length ≤ (allRules fac).length * ((allRules fac).length * (fB + 2)) := by
  unfold overlaps
  refine Bal.length_flatMap_le _ _ fun r₁ _ => Bal.length_flatMap_le _ _ fun r₂ _ => ?_
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.length_range]
  exact length_rLhs_le hf r₁

/-! ### The bounds -/

/-- **The summands of a presentation along a string of at most `ℓ` letters** of an object of one summand of one leaf,
when the wraps of the grading letters have at most `N` summands of at most `W` leaves. -/
def flatCardB (N W ℓ : ℕ) : ℕ := N ^ (ℓ * W ^ ℓ)

/-- **The summands of the presentation of a complete reduction** of a string of at most `ℓ` letters, when the wraps
of the grading letters and the objects of the rules have at most `N` summands of at most `W` leaves. -/
def pathCardB (N W ℓ : ℕ) : ℕ := (N * N ^ (W * (ℓ * W ^ ℓ))) ^ Loops.Cut.redB ℓ

/-- **The bound on the membership maps of a graded table** within `P`, with at most `nG` listed generators of at most
`dG` leaves: the blocks of the presented wraps, of the objects `B_r` and `A_Z`, the maps of the grading letters, of the
checks, of the critical overlaps and of the projection checks. -/
def memListB (P : TabSz) (nG dG : ℕ) : ℕ :=
  2 * P.nF * ((P.nT + 1) * (P.N * P.N)) + rulesB P.nF * (P.N * P.N) + P.N * (P.N * P.N) +
    2 * P.nF * (P.N * P.N * P.N * (2 + 2 * P.nT) + nG * P.N ^ dG + P.N) +
    rulesB P.nF * ((P.nT + 1) * (flatCardB P.N P.W (P.fB + 2) * P.N * (P.N * flatCardB P.N P.W (P.fB + 2)))) +
    rulesB P.nF * (rulesB P.nF * (P.fB + 2)) * (pathCardB P.N P.W (2 * (P.fB + 2)) *
      (pathCardB P.N P.W (2 * (P.fB + 2)) * flatCardB P.N P.W (2 * (P.fB + 2)))) +
    P.N * (P.N * (P.N * flatCardB P.N P.W P.S))

/-- The membership maps of the blocks of one original generator on cut paths of at most `n + 4` letters. -/
def memTildeB (P : TabSz) (n : ℕ) : ℕ :=
  P.N * P.N * ((P.N + 1) ^ (n + 4) * ((P.N + 1) ^ (n + 4) *
    (GradTab.ansCardB P.N P.W P.S n * GradTab.ansCardB P.N P.W P.S n)))

/-- The membership maps of the comparisons `b b^*` and `b`. -/
def memCmpB (P : TabSz) (n : ℕ) : ℕ :=
  (4 * (P.N * (P.N * P.N)) + 4 * (P.N * P.N) + P.N) *
    (GradTab.ansCardB P.N P.W P.S n * GradTab.ansCardB P.N P.W P.S n)

/-- **The bound on the membership maps of the answer tests of the decoding**: the blocks of at most `ng` original
generators and the comparisons. -/
def decMapsB (P : TabSz) (ng n : ℕ) : ℕ := ng * memTildeB P n + memCmpB P n

/-- **The number of the original generators of the decoding** at the integers `x`: one for every row of the column
form and term of the row, and the two cups. -/
def oNG (x : OddInts) : ℕ :=
  (1 + (oTabN x + 1) * (oTabN x + 1) + 2 * (oTabN x + 1) + (2 * oddGensN x.1 x.2.1 + 2 * x.2.1)) *
    (oddLeafN x + 1) + 2

/-- **The number of the listed membership maps** (the integer `nM` of `oGl`) at the bound `N` of the summands of the
graded realization, with at most `nG` listed generators of at most `dG` leaves. -/
def oNM (x : OddInts) (N nG dG : ℕ) : ℕ := memListB (oTab x N) nG dG + decMapsB (oTab x N) (oNG x) (oDA x)

/-! ### The blocks of a map between presented objects -/

section Lists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))

/-- A map between presented objects of `a` and `b` summands has `a b` listed blocks. -/
theorem length_memMaps {A B : PObj TT} (cA : A.ι → ℝ) (cB : B.ι → ℝ) (φ : A.X ⟶ B.X) :
    (memMaps cA cB φ).length = Fintype.card A.ι * Fintype.card B.ι := by
  simp only [memMaps, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod]

/-- The range projection of a presented object of `a` summands has `a²` listed blocks. -/
theorem length_blockMaps {P : PObj TT} (c : P.ι → ℝ) :
    (blockMaps c).length = Fintype.card P.ι * Fintype.card P.ι := by
  simp only [blockMaps, List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod]

variable (G R D z) in
/-- The word of the object of a code is one leaf. -/
theorem wleaves_codeWord (c : ℕ) : wleaves (codeWord G R D z c) = 1 := by
  unfold codeWord leafO
  cases GradTab.objLetter (bimE G R D z) c <;> rfl

end Lists

/-! ### The membership maps of a graded table -/

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns) {P : TabSz}

/-- The number of wrap blocks is at most `2 nF (nT + 1) N²`. -/
theorem length_wrapBlocks_le (hH : T.Sizes P) :
    T.wrapBlocks.length ≤ 2 * P.nF * ((P.nT + 1) * (P.N * P.N)) := by
  unfold wrapBlocks
  refine le_trans (Bal.length_flatMap_le _ _ (M := (P.nT + 1) * (P.N * P.N)) fun a _ => ?_) ?_
  · refine le_trans (Bal.length_flatMap_le _ _ (M := P.N * P.N) fun c _ => ?_) ?_
    · rw [length_blockMaps]
      exact Nat.mul_le_mul (hH.wrapObj a c).1 (hH.wrapObj a c).1
    · rw [List.length_range]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hH.nT)
  · rw [GradTab.length_lets]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hH.nF)

/-- The number of rule blocks is at most the rule bound times `N²`. -/
theorem length_ruleBlocks_le (hH : T.Sizes P) : T.ruleBlocks.length ≤ rulesB P.nF * (P.N * P.N) := by
  unfold ruleBlocks
  refine le_trans (Bal.length_flatMap_le _ _ (M := P.N * P.N) fun x _ => ?_)
    (Nat.mul_le_mul_right _ ((length_allRules_le _).trans (rulesB_mono hH.nF)))
  rw [length_blockMaps]
  exact Nat.mul_le_mul (hH.ruleB x).1 (hH.ruleB x).1

/-- The number of answer blocks is at most `N³`. -/
theorem length_ansBlocks_le (hH : T.Sizes P) : T.ansBlocks.length ≤ P.N * (P.N * P.N) := by
  unfold ansBlocks
  refine le_trans (Bal.length_flatMap_le _ _ (M := P.N * P.N) fun zi _ => ?_) ?_
  · rw [length_blockMaps]
    exact Nat.mul_le_mul (hH.ansA zi).1 (hH.ansA zi).1
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ hH.nZ

/-- **The membership maps of a grading letter**: the outside actions at the unit and at the `2 + |κ| ≤ nT` letters,
the wraps of the listed generators (at most `N^dG` blocks each) and the second cup. -/
theorem length_letMapsAt_le (hH : T.Sizes P) (hκ : 2 + Fintype.card κ ≤ P.nT) {nG dG : ℕ} (hGn : Gs.length ≤ nG)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (a : GLetter T.gc.Φ.n) :
    (T.letMapsAt a).length ≤ P.N * P.N * P.N * (2 + 2 * P.nT) + nG * P.N ^ dG + P.N := by
  have hU : CardLe P.N (T.gc.ltr a).W.unit.obj := (hH.wrap a).1.1
  have hL : ∀ l, CardLe P.N ((T.gc.ltr a).W.letter l).obj := fun l => ((hH.wrap a).2 l).1
  have hUU := cardLe_tensor hU hU
  have h0 : CardLe 1 (PObj.ofWord TT .empty) := cardLe_ofWord _
  unfold letMapsAt
  simp only [List.length_append, length_memMaps]
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hUU hU)
    (Nat.mul_le_mul hUU hU)) (Bal.length_flatMap_le _ _ (M := 2 * (P.N * P.N * P.N)) fun x _ => ?_))
    (Bal.length_flatMap_le _ _ (M := P.N ^ dG) fun g hg => ?_)) (Nat.mul_le_mul h0 hU)) ?_
  · simp only [List.length_append, length_memMaps]
    exact le_of_le_of_eq (Nat.add_le_add (Nat.mul_le_mul (cardLe_tensor (hL x) hU) (hL x))
      (Nat.mul_le_mul (cardLe_tensor hU (hL x)) (hL x))) (two_mul _).symm
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hg
    rw [length_memMaps]
    have h1 := cardLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW hU hL (rnest (leaves e'.1))
    have h2 := cardLe_wp (T.gc.ltr a).W (T.gc.ltr a).hW hU hL (rnest (leaves e'.2.1))
    rw [wleaves_rnest _ (leaves_ne _)] at h1 h2
    calc _ ≤ P.N ^ (leaves e'.1).length * P.N ^ (leaves e'.2.1).length := Nat.mul_le_mul h1 h2
      _ = P.N ^ ((leaves e'.1).length + (leaves e'.2.1).length) := (pow_add _ _ _).symm
      _ ≤ P.N ^ dG := Nat.pow_le_pow_right hH.N1 (hGs e' he')
  · rw [Finset.length_toList, Finset.card_univ, Fintype.card_sum, Fintype.card_bool, length_extGens]
    have e1 : (2 + Fintype.card κ) * (2 * (P.N * P.N * P.N)) ≤ P.nT * (2 * (P.N * P.N * P.N)) :=
      Nat.mul_le_mul_right _ hκ
    have e2 : Gs.length * P.N ^ dG ≤ nG * P.N ^ dG := Nat.mul_le_mul_right _ hGn
    have e3 : P.N * P.N * P.N * (2 + 2 * P.nT) = 2 * (P.N * P.N * P.N) + P.nT * (2 * (P.N * P.N * P.N)) := by ring
    rw [e3]
    omega

/-- The number of letter membership maps is at most `2 * nF * (N^3 * (2 + 2 * nT) + nG * N ^ dG +
    N)`. -/
theorem length_letMaps_le (hH : T.Sizes P) (hκ : 2 + Fintype.card κ ≤ P.nT) {nG dG : ℕ} (hGn : Gs.length ≤ nG)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) :
    T.letMaps.length ≤ 2 * P.nF * (P.N * P.N * P.N * (2 + 2 * P.nT) + nG * P.N ^ dG + P.N) := by
  unfold letMaps
  refine le_trans (Bal.length_flatMap_le _ _ fun a _ => T.length_letMapsAt_le hH hκ hGn hGs a) ?_
  rw [GradTab.length_lets]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hH.nF)

/-- **The presentation along a string of at most `ℓ` letters** of an object of one summand of one leaf has at most
`flatCardB` summands. -/
theorem card_flatW_ofWord_le (hH : T.Sizes P) {u : List (GLetter T.gc.Φ.n)} {ℓ : ℕ} (hu : u.length ≤ ℓ)
    (X : Word (Bool ⊕ κ)) (hX : wleaves X = 1) :
    CardLe (flatCardB P.N P.W ℓ) (flatW T.gc.ltr u (PObj.ofWord TT X)).obj := by
  have h := cardLe_flatW T.gc.ltr hH.N1 hH.W1 (fun a => (hH.wrap a).1.1) (fun a l => ((hH.wrap a).2 l).1)
    (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1) u (cardLe_ofWord X) (leavesLe_ofWord X)
  rw [hX, one_mul, one_mul] at h
  exact le_trans h (Nat.pow_le_pow_right hH.N1 (Nat.mul_le_mul hu (Nat.pow_le_pow_right hH.W1 hu)))

/-- The number of overlap maps of a rule at a code is at most `F * N * (N * F)`, where `F` is the
    flat presentation bound `flatCardB N W (fB + 2)`. -/
theorem length_nMapsAt_le (hH : T.Sizes P) (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ) (c : ℕ) :
    (T.nMapsAt x h c).length ≤ flatCardB P.N P.W (P.fB + 2) * P.N * (P.N * flatCardB P.N P.W (P.fB + 2)) := by
  unfold nMapsAt
  rw [length_memMaps]
  have hl := T.length_lhs_le hH h
  have hr := (Loops.Cut.length_rhs_le x).trans hl
  have h1 := T.card_flatW_ofWord_le hH hl (codeWord G R D z c) (wleaves_codeWord G R D z c)
  have h2 := T.card_flatW_ofWord_le hH hr (codeWord G R D z c) (wleaves_codeWord G R D z c)
  exact Nat.mul_le_mul (cardLe_tensor h1 (hH.rule x h).1) (cardLe_tensor (hH.rule x h).1 h2)

/-- The number of overlap maps of all rules is at most `rulesB nF * ((nT + 1) * (F * N * (N *
    F)))`, where `F = flatCardB N W (fB + 2)`. -/
theorem length_nMaps_le (hH : T.Sizes P) :
    T.nMaps.length ≤ rulesB P.nF * ((P.nT + 1) *
      (flatCardB P.N P.W (P.fB + 2) * P.N * (P.N * flatCardB P.N P.W (P.fB + 2)))) := by
  unfold nMaps
  refine le_trans (Bal.length_flatMap_le _ _ (M := (P.nT + 1) *
    (flatCardB P.N P.W (P.fB + 2) * P.N * (P.N * flatCardB P.N P.W (P.fB + 2)))) fun y hy => ?_)
    (Nat.mul_le_mul_right _ ((length_allRules_le _).trans (rulesB_mono hH.nF)))
  simp only [hy, ↓reduceDIte]
  refine le_trans (Bal.length_flatMap_le _ _ fun c _ => T.length_nMapsAt_le hH _ _ c) ?_
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hH.nT)

/-- **The presentation of a complete reduction** of a string of at most `ℓ` letters has at most `pathCardB`
summands (at most `redB ℓ` steps; for Theorem 44.4). -/
theorem card_flatPath_le (hH : T.Sizes P) {w : List (GLetter T.gc.Φ.n)} (Q : SPath T.gc.Φ w) {ℓ : ℕ}
    (hw : w.length ≤ ℓ) : CardLe (pathCardB P.N P.W ℓ) (GradRd.flatPath T.gc.Rs Q).obj := by
  have h := cardLe_flatPath T.gc.ltr T.gc.Rs hH.N1 hH.W1 (fun a => (hH.wrap a).1.1)
    (fun a l => ((hH.wrap a).2 l).1) (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1)
    (fun r h => (hH.rule r h).1) (fun r h => (hH.rule r h).2.1) Q
  have hN : 0 < P.N := hH.N1
  have hb : P.N * P.N ^ (P.W * (w.length * P.W ^ w.length)) ≤ P.N * P.N ^ (P.W * (ℓ * P.W ^ ℓ)) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw
      (Nat.pow_le_pow_right hH.W1 hw))))
  refine le_trans h (le_trans (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_right (Nat.mul_pos hN (pow_pos hN _))
    ((Loops.Cut.pathSteps_le Q).trans (Loops.Cut.redB_mono hw))))

/-- The number of maps of an overlap decomposition is at most `pathCardB N W ℓ * (pathCardB N W ℓ *
    flatCardB N W ℓ)`. -/
theorem length_ovlMapsOf_le (hH : T.Sizes P) (dd : OvlDec T.gc.Φ) {ℓ : ℕ} (hw : dd.w.length ≤ ℓ) :
    (T.ovlMapsOf dd).length ≤ pathCardB P.N P.W ℓ * (pathCardB P.N P.W ℓ * flatCardB P.N P.W ℓ) := by
  unfold ovlMapsOf
  rw [length_memMaps]
  have h1 := T.card_flatPath_le hH (SPath.step dd.s₂ dd.J) hw
  have h2 := T.card_flatPath_le hH (SPath.step dd.s₁ dd.H) hw
  have hl : dd.H.last.length ≤ ℓ :=
    ((Loops.Cut.length_last_le dd.H).trans (Loops.Cut.length_out_le dd.s₁)).trans hw
  have h3 := cardLe_flatPv T.gc.ltr hH.N1 hH.W1 (fun a => (hH.wrap a).1.1) (fun a l => ((hH.wrap a).2 l).1)
    (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1) dd.H.last
  have h3' : CardLe (flatCardB P.N P.W ℓ) (GradRd.flatPv T.gc.ltr dd.H.last).obj :=
    le_trans h3 (Nat.pow_le_pow_right hH.N1 (Nat.mul_le_mul hl (Nat.pow_le_pow_right hH.W1 hl)))
  exact Nat.mul_le_mul h1 (cardLe_tensor h2 h3')

/-- The number of overlap maps is at most `rulesB nF * (rulesB nF * (fB + 2))` times the overlap
    decomposition bound at path length `2 * (fB + 2)`. -/
theorem length_ovlMaps_le (hH : T.Sizes P) :
    T.ovlMaps.length ≤ rulesB P.nF * (rulesB P.nF * (P.fB + 2)) * (pathCardB P.N P.W (2 * (P.fB + 2)) *
      (pathCardB P.N P.W (2 * (P.fB + 2)) * flatCardB P.N P.W (2 * (P.fB + 2)))) := by
  unfold ovlMaps
  refine le_trans (Bal.length_flatMap_le _ _ (M := pathCardB P.N P.W (2 * (P.fB + 2)) *
    (pathCardB P.N P.W (2 * (P.fB + 2)) * flatCardB P.N P.W (2 * (P.fB + 2)))) fun o ho => ?_)
    (Nat.mul_le_mul_right _ ?_)
  · split_ifs with h
    · have hd := Classical.choose_spec h
      have hw : (Classical.choose h).w.length ≤ 2 * (P.fB + 2) := by
        have e := congrArg List.length hd.1
        rw [List.length_map] at e
        rw [← e]
        exact length_of_mem_overlaps hH.fB ho
      exact T.length_ovlMapsOf_le hH _ hw
    · simp
  · have hR := (length_allRules_le T.fac).trans (rulesB_mono hH.nF)
    exact (length_overlaps_le hH.fB).trans (Nat.mul_le_mul hR (Nat.mul_le_mul_right _ hR))

/-- The number of answer maps is at most `N * (N * (N * flatCardB N W S))`. -/
theorem length_ansMaps_le (hH : T.Sizes P) : T.ansMaps.length ≤ P.N * (P.N * (P.N * flatCardB P.N P.W P.S)) := by
  unfold ansMaps
  refine le_trans (Bal.length_flatMap_le _ _ (M := P.N * (P.N * flatCardB P.N P.W P.S)) fun zi _ => ?_) ?_
  · split_ifs with h
    · unfold ansMapsAt
      rw [length_memMaps]
      have hv := hH.strV (T.eZ ⟨zi, h⟩)
      have h3 := cardLe_flatPv T.gc.ltr hH.N1 hH.W1 (fun a => (hH.wrap a).1.1) (fun a l => ((hH.wrap a).2 l).1)
        (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1) (T.inp.v (T.eZ ⟨zi, h⟩))
      have h3' : CardLe (flatCardB P.N P.W P.S) (GradRd.flatPv T.gc.ltr (T.inp.v (T.eZ ⟨zi, h⟩))).obj :=
        le_trans h3 (Nat.pow_le_pow_right hH.N1 (Nat.mul_le_mul hv (Nat.pow_le_pow_right hH.W1 hv)))
      exact Nat.mul_le_mul (hH.ans _).1 (cardLe_tensor (hH.ans _).1 h3')
    · simp
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ hH.nZ

/-- **The membership maps of a graded table** within `P`, with at most `nG` listed generators of at most `dG` leaves,
number at most `memListB P nG dG`. -/
theorem length_memList_le (hH : T.Sizes P) (hκ : 2 + Fintype.card κ ≤ P.nT) {nG dG : ℕ} (hGn : Gs.length ≤ nG)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) :
    T.memList.length ≤ memListB P nG dG := by
  unfold memList memListB
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (T.length_wrapBlocks_le hH) (T.length_ruleBlocks_le hH)) (T.length_ansBlocks_le hH))
    (T.length_letMaps_le hH hκ hGn hGs)) (T.length_nMaps_le hH)) (T.length_ovlMaps_le hH)) (T.length_ansMaps_le hH)

/-- **The membership maps of an answer test** of two words of at most `n + 4` input letters: at most `ansCardB²`. -/
theorem length_ansMemMaps_le (hH : T.Sizes P) {n : ℕ} {es es' : List T.inp.ι} (hes : es.length ≤ n + 4)
    (hes' : es'.length ≤ n + 4)
    (φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es')) :
    (T.ansMemMaps es es' φ).length ≤ ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n := by
  unfold ansMemMaps
  split_ifs with h
  · unfold bentMaps
    rw [length_memMaps]
    obtain ⟨h1, h2⟩ := T.card_ans_le (T.ansPaths h) hH.N1 hH.W1 (fun a => (hH.wrap a).1.1)
      (fun a l => ((hH.wrap a).2 l).1) (fun r h => (hH.rule r h).1) (fun y => (hH.ans y).1)
      (fun a => (hH.wrap a).1.2.1) (fun a l => ((hH.wrap a).2 l).2.1) (fun r h => (hH.rule r h).2.1)
      (fun y => (hH.ans y).2.1) hH.strV hes hes'
    exact Nat.mul_le_mul h1 h2
  · simp

/-- The number of index lists of length `m ≤ n + 4` is at most `(N + 1)^(n + 4)`. -/
theorem length_idxLists_le_pow (hH : T.Sizes P) {m n : ℕ} (hm : m ≤ n + 4) :
    (T.idxLists m).length ≤ (P.N + 1) ^ (n + 4) :=
  ((T.length_idxLists_le m).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hH.nI) _)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hm)

/-- **The membership maps of the blocks of an original generator** whose words have cut paths of at most `n + 4`
letters. -/
theorem length_tildeMems_le (hH : T.Sizes P) {n : ℕ} (og : OrigGen G R D z O)
    (hx : (Cut.flatW (rnest og.lx)).length ≤ n + 4) (hy : (Cut.flatW (rnest og.ly)).length ≤ n + 4) :
    (T.tildeMems hci og).length ≤ memTildeB P n := by
  unfold tildeMems memTildeB
  refine le_trans (Bal.length_flatMap_le _ _ (M := (P.N + 1) ^ (n + 4) * ((P.N + 1) ^ (n + 4) *
    (ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n))) fun ik _ => ?_) ?_
  · refine le_trans (Bal.length_flatMap_le _ _ (M := (P.N + 1) ^ (n + 4) *
      (ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n)) fun p _ => ?_)
      (Nat.mul_le_mul_right _ (T.length_idxLists_le_pow hH hx))
    refine le_trans (Bal.length_flatMap_le _ _ (M := ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n)
      fun q _ => ?_) (Nat.mul_le_mul_right _ (T.length_idxLists_le_pow hH hy))
    have h1 := length_cutLsI_le T.br (Cut.flatW (rnest og.lx)) ik.1 ik.2 p
    have h2 := length_cutLsI_le T.br (Cut.flatW (rnest og.ly)) ik.1 ik.2 q
    exact T.length_ansMemMaps_le hH (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) _
  · rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, T.card_brI]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hH.nI hH.nI)

/-- **The membership maps of the comparisons** at most `(4 nI³ + 4 nI² + nI) ansCardB²`. -/
theorem length_cmpMems_le (hH : T.Sizes P) (n : ℕ) : (T.cmpMems hci).length ≤ memCmpB P n := by
  have hA : ∀ {es es' : List T.inp.ι}, es.length ≤ 2 → es'.length ≤ 2 →
      ∀ φ : mreal T.gc T.inp (inWord T.gc T.inp es) ⟶ mreal T.gc T.inp (inWord T.gc T.inp es'),
      (T.ansMemMaps es es' φ).length ≤ ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n :=
    fun h h' φ => T.length_ansMemMaps_le hH (by omega) (by omega) φ
  unfold cmpMems memCmpB
  simp only [List.length_append]
  set A := ansCardB P.N P.W P.S n * ansCardB P.N P.W P.S n with hAd
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (Bal.length_flatMap_le _ _ (M := A) fun x _ => hA (by simp) (by simp) _)
    (Bal.length_flatMap_le _ _ (M := A + A) fun x _ => ?_))
    (Bal.length_flatMap_le _ _ (M := A) fun x _ => hA (by simp) (by simp) _)) ?_
  · rw [List.length_append]
    exact Nat.add_le_add (hA (by simp) (by simp) _) (hA (by simp) (by simp) _)
  · simp only [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_empty, Nat.add_zero, T.card_brI]
    have hn := hH.nI
    have f3 := Nat.mul_le_mul_right A (Nat.mul_le_mul hn (Nat.mul_le_mul hn hn))
    have f2 := Nat.mul_le_mul_right A (Nat.mul_le_mul hn hn)
    have f1 := Nat.mul_le_mul_right A hn
    calc _ = 4 * (T.nI * (T.nI * T.nI) * A) + 4 * (T.nI * T.nI * A) + T.nI * A := by ring
      _ ≤ 4 * (P.N * (P.N * P.N) * A) + 4 * (P.N * P.N * A) + P.N * A := by omega
      _ = _ := by ring

/-- **The membership maps of the answer tests of the decoding** of at most `ng` original generators whose words have
cut paths of at most `n + 4` letters number at most `decMapsB P ng n`. -/
theorem length_decMaps_le (hH : T.Sizes P) (gens : List (OrigGen G R D z O)) {ng n : ℕ} (hgn : gens.length ≤ ng)
    (hgl : ∀ og ∈ gens, (Cut.flatW (rnest og.lx)).length ≤ n + 4 ∧ (Cut.flatW (rnest og.ly)).length ≤ n + 4) :
    (T.decMaps hci gens).length ≤ decMapsB P ng n := by
  unfold decMaps decMapsB
  rw [List.length_append]
  exact Nat.add_le_add ((Bal.length_flatMap_le _ _ fun og hog =>
    T.length_tildeMems_le hci hH og (hgl og hog).1 (hgl og hog).2).trans (Nat.mul_le_mul_right _ hgn))
    (T.length_cmpMems_le hci hH n)

/-- **The listed membership maps at the integers of the code** (the integer `nM` of `oGl`): those of a graded table
within `oTab x N` and of the answer tests of at most `oNG x` original generators whose words have cut paths of at
most `oDA x + 4` letters number at most `oNM x N nG dG`. -/
theorem length_le_oNM {x : OddInts} {N : ℕ} (hH : T.Sizes (oTab x N)) (hκ : 2 + Fintype.card κ ≤ (oTab x N).nT)
    {nG dG : ℕ} (hGn : Gs.length ≤ nG) (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG)
    (gens : List (OrigGen G R D z O)) (hgn : gens.length ≤ oNG x)
    (hgl : ∀ og ∈ gens, (Cut.flatW (rnest og.lx)).length ≤ oDA x + 4 ∧
      (Cut.flatW (rnest og.ly)).length ≤ oDA x + 4) :
    (T.memList ++ T.decMaps hci gens).length ≤ oNM x N nG dG := by
  unfold oNM
  rw [List.length_append]
  exact Nat.add_le_add (T.length_memList_le hH hκ hGn hGs) (T.length_decMaps_le hci hH gens hgn hgl)

end GradTab

end Table

/-! ### The original generators of the column table -/

section Supply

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
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)

/-- **The original generators of the column table** number at most `oNG x` (for Theorem 44.4): one for every row
of the column form and term of the row, and the two cups, when the certificate has normalized moments with at most
`x.1` labels and the rows at most `oddLeafN x` terms. -/
theorem length_cutGens_le (hmom : NormMoments w) (hwn : w.n ≤ x.1) (hm : I.m ≤ oddLeafN x) :
    (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT).length ≤ oNG x := by
  have hg := length_oddGens_le hmom hwn I.cc_eq I.period_eq.symm
  have h1 : RT.reps.length + 1 ≤ oTabN x + 1 := Nat.succ_le_succ RT.len_le
  have h2 : (oddLeafD I.cc).length ≤ 2 * oddGensN x.1 x.2.1 + 2 * x.2.1 := by
    rw [length_oddLeafD (cc := I.cc), ← I.period_eq]
    omega
  have h3 := Nat.mul_le_mul h1 h1
  have h4 := Nat.mul_le_mul (show 1 + (RT.reps.length + 1) * (RT.reps.length + 1) + 2 * (RT.reps.length + 1) +
      (oddLeafD I.cc).length ≤ 1 + (oTabN x + 1) * (oTabN x + 1) + 2 * (oTabN x + 1) +
      (2 * oddGensN x.1 x.2.1 + 2 * x.2.1) by omega) (Nat.add_le_add_right hm 1)
  unfold cutGens oNG
  rw [List.length_append, length_flatMap_eqLen _ (c := I.m + 1) (fun dd => by simp), length_rowDs]
  simp only [List.length_cons, List.length_nil]
  omega

/-- **The listed membership maps of the odd column supply** (the integer `nM` of `oGl`): those of a graded table
within `oTab x N` and of the answer tests of the original generators of the column table number at most
`oNM x N nG dG`, with at most `nG` listed generators of at most `dG` leaves. -/
theorem length_memList_cutGens_le (hk : 0 < F.k) {N nG dG : ℕ} (hH : T.Sizes (oTab x N))
    (hκ : 2 + Fintype.card κ ≤ (oTab x N).nT) (hGn : Gs.length ≤ nG)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hm : I.m ≤ oddLeafN x) :
    (T.memList ++ T.decMaps hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)).length ≤ oNM x N nG dG := by
  refine T.length_le_oNM hci hH hκ hGn hGs _
    (length_cutGens_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT hmom hwn hm) fun og hog => ?_
  have h := cutGens_len Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk og hog
  have h2 : 3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 3 ≤ oDA x + 4 := by
    unfold oDA oQ oddWordLen
    omega
  constructor <;> omega

end Supply

end SymPlGH.Decision.Compile.Bal.OddCol
