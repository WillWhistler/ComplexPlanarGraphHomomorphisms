module

public import SymPlGH.Decision.Compile.Bal.OddCol.GradBrg

/-!
# The combinatorial checks of the grading part of a graded table

Section 43, completeness direction. At a completion whose appended slots after `N₀`
are those of a graded table, the Boolean conditions of the test of its grading part hold:

* the basis slots are the literal unit columns (`basisLit_gpart`), the action slots of the letters of the shape and of
  the outer letters have their sizes (`actSizesB_completion`, `outerSizesB_gpart`), so the outer letters pass
  (`outerOK_gpart`);
* the factors, the entries of the grading letters, the wrap entries at every object code, the rule entries for every
  legal rule and the codes of their words (`facs_gpart`, `validLets_gpart`, `allLets_gpart`, `letCodes_gpart`,
  `wrapsFound_gpart`, `wrapCodes_gpart`, `rulesFound_gpart`, `ruleCodes_gpart`), and so `combOK` given the overlaps
  (`combOK_gpart`).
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

section Chk

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0)

/-! ### Entries that do not depend on the shape -/

/-- No factor of the grading part of a graded table has order one. -/
theorem facs_gpart (k N₀ : ℕ) (ms : List MemC) : (T.gpartOf hz k N₀ ms).fac.all (fun o => decide (o ≠ 1)) = true := by
  show (FactorsC.fac T.gc.Φ).all _ = true
  simp only [FactorsC.fac, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq, forall_exists_index]
  rintro _ i rfl
  exact T.gc.Φ.ord_ne_one i

/-- Every letter code below the number of factors is a letter of the grading part. -/
theorem mem_lets_code (k N₀ : ℕ) (ms : List MemC) {a : LetC} (ha : a.1 < T.gc.Φ.n) :
    (T.gpartOf hz k N₀ ms).lets.any (fun ℓ => decide (ℓ.1 = a)) = true := by
  rw [List.any_eq_true, T.lets_gpartOf hz k N₀ ms]
  refine ⟨T.letEntry k N₀ (⟨a.1, ha⟩, a.2), List.mem_map.2 ⟨_, T.mem_lets _, rfl⟩, ?_⟩
  simp [letEntry, FactorsC.cl]

/-- Every valid letter is a letter of the grading part. -/
theorem validLets_gpart (k N₀ : ℕ) (ms : List MemC) :
    (validLets (T.gpartOf hz k N₀ ms).fac).all (fun a => (T.gpartOf hz k N₀ ms).lets.any
      fun ℓ => decide (ℓ.1 = a)) = true := by
  rw [List.all_eq_true]
  intro a ha
  simp only [validLets, List.mem_flatMap, List.mem_range] at ha
  obtain ⟨i, hi, ha⟩ := ha
  have hi' : i < T.gc.Φ.n := by
    have : (T.gpartOf hz k N₀ ms).fac.length = T.gc.Φ.n := FactorsC.length_fac T.gc.Φ
    omega
  have ha1 : a.1 = i := by
    split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl <;> rfl
  exact T.mem_lets_code hz k N₀ ms (by rw [ha1]; exact hi')

/-- Every letter of the factor list of the grading part of the table has a listed letter entry. -/
theorem allLets_gpart (k N₀ : ℕ) (ms : List MemC) :
    (allLets (T.gpartOf hz k N₀ ms).fac).all (fun a => (T.gpartOf hz k N₀ ms).lets.any
      fun ℓ => decide (ℓ.1 = a)) = true := by
  rw [List.all_eq_true]
  intro a ha
  simp only [allLets, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at ha
  obtain ⟨i, hi, ha⟩ := ha
  have hi' : i < T.gc.Φ.n := by
    have : (T.gpartOf hz k N₀ ms).fac.length = T.gc.Φ.n := FactorsC.length_fac T.gc.Φ
    omega
  rcases ha with rfl | rfl <;> exact T.mem_lets_code hz k N₀ ms hi'

/-- The strand codes of every letter of the grading part are positive and at most `n`. -/
theorem letCodes_gpart (k N₀ : ℕ) (ms : List MemC) {n : ℕ} (hc : ∀ a, T.cS a + 1 ≤ n ∧ T.cSb a + 1 ≤ n) :
    (T.gpartOf hz k N₀ ms).lets.all (fun ℓ => decide ((0 < lS ℓ ∧ lS ℓ ≤ n) ∧ (0 < lSb ℓ ∧ lSb ℓ ≤ n))) = true := by
  rw [List.all_eq_true, T.lets_gpartOf hz k N₀ ms]
  intro ℓ hℓ
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hℓ
  exact decide_eq_true ⟨⟨Nat.succ_pos _, (hc a).1⟩, ⟨Nat.succ_pos _, (hc a).2⟩⟩

/-- Every rule of the factors is listed in the grading part. -/
theorem rulesFound_gpart (k N₀ : ℕ) (ms : List MemC) :
    (allRules (T.gpartOf hz k N₀ ms).fac).all (fun r => (T.gpartOf hz k N₀ ms).rules.any
      fun x => decide (x.1 = r)) = true := by
  rw [List.all_eq_true]
  intro r hr
  rw [List.any_eq_true]
  exact ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, by simp⟩

/-- **The words of the presentations of the wraps are words of the shape.** -/
theorem wrapCodes_gpart (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).wraps.all (fun w => w.2.2.all fun x => x.1.all fun c =>
      decide (c ≤ (bimDims G R D z).length)) = true := by
  rw [List.all_eq_true, T.wraps_gpartOf hz k N₀ ms]
  intro w hw
  obtain ⟨p, -, hwp⟩ := List.mem_flatMap.1 hw
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hwp
  rw [List.all_eq_true]
  intro x hx
  simp only [presSums, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [hq, ↓reduceDIte, List.all_eq_true, decide_eq_true_eq]
  intro c' hc'
  rw [ol_extGl O hz] at hc'
  exact gcodes_le_bimDims G R D _ c' hc'

/-- **The words of the presentations of the objects `B_r` are words of the shape.** -/
theorem ruleCodes_gpart (k N₀ : ℕ) (ms : List MemC) :
    (T.gpartOf hz k N₀ ms).rules.all (fun x => x.2.1.2.all fun y => y.1.all fun c =>
      decide (c ≤ (bimDims G R D z).length)) = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
  rw [List.all_eq_true]
  intro y hy
  simp only [presC, presSums, List.mem_map, List.mem_range] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  simp only [hq, ↓reduceDIte, List.all_eq_true, decide_eq_true_eq]
  intro c' hc'
  rw [ol_extGl O hz] at hc'
  exact gcodes_le_bimDims G R D _ c' hc'

variable (sc : List ℂ) (s₀ : Shape) (A₀ : ℕ → FM) {pre : List DSlot} {N₀ : ℕ}
  (hN : s₀.mats.length + pre.length ≤ N₀) (ex : List (List MTok × List MTok)) (ms : List MemC)
include hN

local notation "SS" => Shape.fillUniv (Shape.extend s₀ (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex)

variable {prm : PairInts} {bnd : SkelInts → ℕ} {hs : List DSlot}

/-- **The basis slots of the grading part are the literal unit columns.** -/
theorem basisLit_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) :
    basisLit (SS) (T.gpartOf hz F.k N₀ ms) = true := by
  have hk : (SS).kdim = F.k := hF.kdim
  unfold basisLit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨by rw [basis_gpartOf, hk]; simp, fun i hi => ?_⟩
  rw [hk] at hi
  have hb : (T.gpartOf hz F.k N₀ ms).basis.getD i 0 = N₀ + i := by
    rw [basis_gpartOf, List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  have hlen : i < (T.gtlOf hz F.k sc).length := by rw [T.length_gtlOf hz F.k sc]; simp only [offS, offI]; omega
  have he : (T.gtlOf hz F.k sc)[i] = DSlot.basis F.k i := by
    rw [← List.getD_eq_getElem _ DSlot.empty hlen]; exact T.gtlOf_basis hz F.k sc hi
  rw [hb, padSlot_rows s₀ _ hN ex hlen, padSlot_cols s₀ _ hN ex hlen, T.gtlOf_basis hz F.k sc hi, hk]
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  show Encodable.encode (((s₀.extend (padSlots s₀.mats.length N₀ pre (T.gtlOf hz F.k sc)) ex).mats.getD (N₀ + i)
    (0, 0, none)).2.2) = _
  rw [Shape.mats_extend_padSlots s₀ ex _ hN hlen, he]
  rfl

/-- **The action slots of the letters of the shape have their sizes** at the completion. -/
theorem actSizesB_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) : actSizesB (SS) = true := by
  unfold actSizesB
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro c hc i hi
  have hc' : c ≤ s₀.dims.length := by
    have : (SS).dims.length = s₀.dims.length := rfl
    omega
  obtain ⟨h1, h2, h3, h4⟩ := hF.actSz_extend _ ex hc' i hi
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- **The action slots of the outer letters have their sizes.** -/
theorem outerSizesB_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    outerSizesB (SS) (T.gpartOf hz F.k N₀ ms) = true := by
  have hO := outerSizes_of_balFacts (T.balFacts_gpart hz sc hN ex ms hF hk)
  unfold outerSizesB
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro m hm i hi
  obtain ⟨h1, h2, h3, h4⟩ := hO m hm i hi
  exact ⟨⟨h1, h2⟩, h3, h4⟩

/-- The symmetric letters of the completed shape are among its listed letters. -/
theorem nsym_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) : (SS).nsym ≤ (SS).dims.length := by
  show s₀.nsym ≤ s₀.dims.length
  rw [hF.nsym, hF.dims]
  exact length_bimDims_ge G R D z

/-- **The outer letters of the grading part pass.** -/
theorem outerOK_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    outerOK (SS) (T.gpartOf hz F.k N₀ ms) = true := by
  unfold outerOK
  rw [T.outerSizesB_gpart hz sc s₀ A₀ hN ex ms hF hk, T.basisLit_gpart hz sc s₀ A₀ hN ex ms hF,
    T.actSizesB_completion hz sc s₀ A₀ hN ex hF]
  have hns := T.nsym_completion hz sc s₀ A₀ hN ex hF
  have hk' : 0 < (SS).kdim := by rw [show (SS).kdim = F.k from hF.kdim]; exact hk
  simp [hns, hk']

/-- **Every grading letter has a wrap entry at every object code.** -/
theorem wrapsFound_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) :
    (List.range (T.gpartOf hz F.k N₀ ms).lets.length).all (fun li => (objCodes (SS)).all fun a =>
      (findWrap (T.gpartOf hz F.k N₀ ms).wraps li a).isSome) = true := by
  simp only [List.all_eq_true, List.mem_range, objCodes]
  intro li hli a ha
  rw [T.lets_gpartOf hz F.k N₀ ms, List.length_map] at hli
  have ha' : a ≤ (bimDims G R D z).length := by
    have : (SS).dims.length = (bimDims G R D z).length := by
      show s₀.dims.length = _; rw [hF.dims]
    omega
  have hidx : T.lets.idxOf T.lets[li] = li := (T.lets_nodup).idxOf_getElem li hli
  rw [← hidx, T.findWrap_gpart hz F.k N₀ ms T.lets[li] ha']
  rfl

/-- **The words of the generators of the whole category are words of the shape.** -/
theorem catCodes_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) :
    (SS).catGens.all (fun e => (e.1 ++ e.2.1).all fun c => decide (c ≤ (SS).dims.length)) = true := by
  have hd : (SS).dims.length = (bimDims G R D z).length := by
    show s₀.dims.length = _; rw [hF.dims]
  rw [hd, List.all_eq_true]
  intro e he
  have hcat := congrArg (fun l => (e.1, e.2.1) ∈ l) hF.cat
  simp only [eq_iff_iff] at hcat
  obtain ⟨x, -, hx⟩ := List.mem_map.1 (hcat.1 (List.mem_map.2 ⟨e, he, rfl⟩))
  simp only [Prod.mk.injEq] at hx
  simp only [List.all_eq_true, List.mem_append, decide_eq_true_eq]
  rintro c (hc | hc)
  · rw [← hx.1] at hc; exact gcodes_le_bimDims G R D _ c hc
  · rw [← hx.2] at hc; exact gcodes_le_bimDims G R D _ c hc

/-- **The words of the generators of the whole category are nonempty.** -/
theorem catNonempty_completion (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) :
    (SS).catGens.all (fun e => decide (0 < e.1.length ∧ 0 < e.2.1.length)) = true := by
  rw [List.all_eq_true]
  intro e he
  have hcat := congrArg (fun l => (e.1, e.2.1) ∈ l) hF.cat
  simp only [eq_iff_iff] at hcat
  obtain ⟨x, -, hx⟩ := List.mem_map.1 (hcat.1 (List.mem_map.2 ⟨e, he, rfl⟩))
  simp only [Prod.mk.injEq] at hx
  simp only [decide_eq_true_eq]
  rw [← hx.1, ← hx.2]
  exact ⟨List.length_pos_of_ne_nil (gcodes_ne _), List.length_pos_of_ne_nil (gcodes_ne _)⟩

/-- **The facts of the letter table for the answers and the bridges hold.** -/
theorem envOK_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k) :
    envOK (SS) (T.gpartOf hz F.k N₀ ms) = true := by
  unfold envOK
  rw [T.basisLit_gpart hz sc s₀ A₀ hN ex ms hF, T.actSizesB_completion hz sc s₀ A₀ hN ex hF,
    T.catNonempty_completion hz sc s₀ A₀ hN ex hF]
  have hns := T.nsym_completion hz sc s₀ A₀ hN ex hF
  have hk' : 0 < (SS).kdim := by rw [show (SS).kdim = F.k from hF.kdim]; exact hk
  simp [hns, hk']

/-- **The combinatorial conditions of the grading part hold** given the overlaps of its factors. -/
theorem combOK_gpart (hF : SkelFacts G R D hz prm bnd hs Gs s₀ A₀) (hk : 0 < F.k)
    (hc : ∀ a, T.cS a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms) ∧ T.cSb a + 1 ≤ nO (SS) (T.gpartOf hz F.k N₀ ms))
    (hovl : (overlaps (T.gpartOf hz F.k N₀ ms).fac).all (ovlEq (T.gpartOf hz F.k N₀ ms).fac) = true) :
    combOK (SS) (T.gpartOf hz F.k N₀ ms) = true := by
  have hd : (SS).dims.length = (bimDims G R D z).length := by
    show s₀.dims.length = _; rw [hF.dims]
  unfold combOK
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨T.facs_gpart hz F.k N₀ ms, T.validLets_gpart hz F.k N₀ ms⟩,
    T.letCodes_gpart hz F.k N₀ ms hc⟩, T.outerOK_gpart hz sc s₀ A₀ hN ex ms hF hk⟩,
    T.wrapsFound_gpart hz sc s₀ A₀ hN ex ms hF⟩, ?_⟩, T.catCodes_completion hz sc s₀ A₀ hN ex hF⟩,
    T.rulesFound_gpart hz F.k N₀ ms⟩, ?_⟩, hovl⟩, ?_⟩
  · rw [hd]; exact T.wrapCodes_gpart hz F.k N₀ ms
  · rw [hd]; exact T.ruleCodes_gpart hz F.k N₀ ms
  · rw [T.basisLit_gpart hz sc s₀ A₀ hN ex ms hF, T.actSizesB_completion hz sc s₀ A₀ hN ex hF]
    have hk' : 0 < (SS).kdim := by rw [show (SS).kdim = F.k from hF.kdim]; exact hk
    simp [hk']

end GradTab

end Chk

end SymPlGH.Decision.Compile.Bal.OddCol
