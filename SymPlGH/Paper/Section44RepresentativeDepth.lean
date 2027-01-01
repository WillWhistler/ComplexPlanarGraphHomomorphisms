module

public import SymPlGH.Decision.Compile.Bal.OddCol.Table

@[expose] public section

attribute [local simp] Function.swap

/-!
# Representatives of depth below the tuple bound (Theorem 44.4, Step 3; Table 45.bounds, row 17)

The existence lemma of the table of columns with representatives of depth *strictly* below the
tuple bound `n`. The tuples of the expressions of depth `< k` increase with `k`, are empty at
`k = 0`, and agree at some `k ≤ n` and `k + 1`; a representative of depth `< k` for each tuple
covers every leaf, every join of two representatives and every bend of a representative, since
these rows have depth `< k + 1` (a leaf has depth `0`).

* `LineExpr.depth_lt_of_mem_rowsOver`: the rows over representatives of depth `< k` have depth
  `< k + 1`;
* `WordPassages.exists_line_table_depth_lt`: the table with representatives of depth `< n`;
* `OddColumnInputs.exists_table_depth_lt`, `OddColumnInputs.exists_realTable_depth_lt`: the table of
  columns of the odd branch with representatives of depth `< N`, `N` the tuple bound;
* `OddColumnInputs.wd_length_le_half`: a representative of depth `< N` has a word of at most
  `2^N w'` letters when the leaf bound is `2 w'`. With the leaf bound `6δ` of the construction
  (`δ` the period of Section 44.1) this is `2^d (6δ) = 2^{d+1} (3δ) ≤ 2^N (3δ)`, the printed bound
  `2^N ℓ_giv` with `ℓ_giv = 3δ`;
* `OddColumnInputs.leaf_le_half`: a leaf, of at most `2 w'` letters, is within the same bound.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

namespace LineExpr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : LineData C}

/-- The rows over representatives of depth `< k` have depth `< k + 1`. -/
theorem depth_lt_of_mem_rowsOver {reps : List (Σ g, LineExpr T g)} {Ys : List T.Y} {k : ℕ}
    (hr : ∀ r ∈ reps, r.2.depth < k) {e : Σ g, LineExpr T g} (he : e ∈ rowsOver reps Ys) :
    e.2.depth < k + 1 := by
  simp only [rowsOver, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨i, -, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨y, -, a, ha, rfl⟩
  · exact Nat.succ_pos _
  · have := hr a ha
    have := hr b hb
    simp only [depth]
    omega
  · have := hr a ha
    simp only [depth]
    omega

end LineExpr

namespace WordPassages

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {T : LineData C} (Xs : Ξ → WordPassages d T)

/-- **A finite table of columns with representatives of depth below the tuple bound**: under the
hypotheses of `exists_line_table`, there are at most `n` representatives, each nonzero of depth
`< n`, such that every leaf, every join of two representatives and every bend of a representative
at a listed carrier vanishes or is `u_a B`, on the same line, with `B` intertwining every passage. -/
theorem exists_line_table_depth_lt (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T)
    (proj : LineProj Xs) (fin : LineTuples Xs n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth < n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev := by
  classical
  unfold LineGram at gram
  unfold LinePos at pos
  unfold LineProj at proj
  unfold LineTuples at fin
  obtain ⟨l, hl, hmem⟩ := fin
  choose cE hE hspec using gram
  have hcne : ∀ g (e : LineExpr T g), e.ev ≠ 0 → cE g e ≠ 0 := fun g e he h0 =>
    he (pos g e _ _ (hspec g e).1 h0)
  have hin : ∀ g (e : LineExpr T g), e.ev ≠ 0 →
      ∃ i : Fin l.length, l.get i = lineKey Xs e.ev (cE g e) (hE g e) := fun g e he =>
    List.mem_iff_get.1 (hmem g e _ _ (hspec g e).1 (hspec g e).2.1 (hspec g e).2.2 (hcne g e he))
  -- the tuples of the expressions of depth `< k`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Fin l.length), ∀ k i, i ∈ S k ↔ ∃ r : Σ g, LineExpr T g,
      r.2.depth < k ∧ r.2.ev ≠ 0 ∧ l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) :=
    ⟨fun k => Finset.univ.filter fun i => ∃ r : Σ g, LineExpr T g, r.2.depth < k ∧ r.2.ev ≠ 0 ∧
      l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2), fun k i => by simp⟩
  have hSmono : ∀ k, S k ⊆ S (k + 1) := fun k i hi => by
    obtain ⟨r, hr, h1, h2⟩ := (hS k i).1 hi
    exact (hS (k + 1) i).2 ⟨r, by omega, h1, h2⟩
  -- the sets agree at some `k ≤ n` and `k + 1`
  have hk : ∃ k ≤ n, S (k + 1) ⊆ S k := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ n + 1, k ≤ (S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk1
        have hne : S k ≠ S (k + 1) := fun h => hno k (by omega) (fun a ha => h ▸ ha)
        have hlt : (S k).card < (S (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSmono k, hne⟩)
        have := ih (by omega)
        omega
    have h1 := hgrow (n + 1) le_rfl
    have h2 : (S (n + 1)).card ≤ l.length := (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨k, hkn, hsub⟩ := hk
  -- one representative of depth `< k` per tuple
  have hex : ∀ i ∈ S k, ∃ r : Σ g, LineExpr T g, r.2.depth < k ∧ r.2.ev ≠ 0 ∧
      l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) := fun i hi => (hS k i).1 hi
  choose pick hpick using hex
  have hrep : ∀ r ∈ (S k).attach.toList.map (fun i => pick i.1 i.2), r.2.depth < k ∧ r.2.ev ≠ 0 := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨(hpick i.1 i.2).1, (hpick i.1 i.2).2.1⟩
  refine ⟨(S k).attach.toList.map fun i => pick i.1 i.2, ?_,
    fun r hr => ⟨lt_of_lt_of_le (hrep r hr).1 hkn, (hrep r hr).2⟩, ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_attach]
    exact ((Finset.card_le_univ _).trans (by simp)).trans hl
  · rintro ⟨g, e⟩ he
    have hdep := LineExpr.depth_lt_of_mem_rowsOver (fun r hr => (hrep r hr).1) he
    by_cases h0 : e.ev = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ := hin g e h0
      have hik : i ∈ S k := hsub ((hS (k + 1) i).2 ⟨⟨g, e⟩, hdep, h0, hi⟩)
      have hrm : pick i hik ∈ (S k).attach.toList.map (fun j => pick j.1 j.2) :=
        List.mem_map.2 ⟨⟨i, hik⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩
      obtain ⟨-, hne, ht⟩ := hpick i hik
      generalize pick i hik = r at hrm hne ht
      obtain ⟨g', r⟩ := r
      have hsig := ht.symm.trans hi
      unfold lineKey at hsig
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hsig
      have hpr := eq_of_heq hh
      simp only [Prod.mk.injEq] at hpr
      obtain ⟨hhE, htup⟩ := hpr
      have hu := (hspec _ r).1
      have hhu := (hspec _ r).2.1
      rw [hhE] at hu hhu
      refine ⟨⟨_, r⟩, hrm, rfl, (cE _ r)⁻¹ • (d.adjoint r.ev ≫ e.ev), fun x => ?_, ?_⟩
      · exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul _ (passTuple_coeff_natural hu (hspec _ e).1 hhu
          (hspec _ e).2.1 (hspec _ e).2.2 (hcne _ r hne) (hcne _ e h0) (proj _ r x) (proj _ e x) (congrFun htup x))
      · simp only [eqToHom_refl, Category.id_comp]
        exact line_coeff_comp hu (hspec _ e).2.1 (hcne _ r hne)

end WordPassages

end SymPlGH.Decision.Spaces.Pair

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Branch
open SymPlGH.Decision.Run SymPlGH.Decision.Loops.Cut
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Detectors (PassNatural)

universe u v

/-- `2^d (2a) ≤ 2^N a` for `d < N`: one level of depth pays for a factor two in the leaf bound. -/
theorem two_pow_mul_two_mul_le {d N : ℕ} (h : d < N) (a : ℕ) : 2 ^ d * (2 * a) ≤ 2 ^ N * a := by
  have e : 2 ^ d * (2 * a) = 2 ^ (d + 1) * a := by rw [pow_succ]; ring
  rw [e]
  exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by norm_num) h)

/-- The tuple bound `N = (Q!)² 2^K 3^{4Qφ(h)T²}` is positive. -/
theorem oddTableN_pos (q h : ℕ) : 0 < oddTableN q h := by
  unfold oddTableN
  rw [factF_eq]
  positivity

namespace OddColumnInputs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {x : OddInts} {c : SheetCode} {w : PrimCert} {Od : OddDetectorData d} {G : BimFunctor d F}
  (I : OddColumnInputs x c w Od G)


/-- **The table of columns at the realization with representatives of depth below the tuple
bound** (Theorem 44.4, Step 3): at most `N` representatives, each nonzero of depth `< N`, such that
every leaf, every join of two representatives and every bend of a representative at a carrier
vanishes or is `u_a Gw(A)` on the same line, for a map `A` of the words whose image in the ambient
is natural for the detectors. -/
theorem exists_table_depth_lt : ∃ reps : List (Σ g, LineExpr I.tab g), reps.length ≤ I.tabN ∧
    (∀ r ∈ reps, r.2.depth < I.tabN ∧ r.2.ev ≠ 0) ∧
    ∀ e ∈ LineExpr.rowsOver reps [false, true], e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
      (A : I.D.wordObj r.2.wd ⟶ I.D.wordObj e.2.wd), (∀ y, (Od.Xs y).Natural (I.E.map A)) ∧
        r.2.ev ≫ I.Gw.map A = eqToHom (congrArg I.tab.Lo hg) ≫ e.2.ev := by
  obtain ⟨reps, hlen, hreps, hrow⟩ :=
    WordPassages.exists_line_table_depth_lt I.passes I.tabN [false, true] I.lineGram (linePos_bimCat _)
      I.lineProj I.tup
  refine ⟨reps, hlen, hreps, fun e he => ?_⟩
  rcases hrow e he with h0 | ⟨r, hr, hg, B, hB, hrB⟩
  · exact Or.inl h0
  · right
    obtain ⟨g, r⟩ := r
    obtain ⟨g', e⟩ := e
    dsimp only at hg hB hrB ⊢
    subst hg
    simp only [eqToHom_refl, Category.id_comp] at hrB ⊢
    obtain ⟨cr, hh, hcr, hhr, -⟩ := I.lineGram g r
    have hc : cr ≠ 0 := fun h0 => (hreps ⟨g, r⟩ hr).2 (linePos_bimCat _ g r cr hh hcr h0)
    obtain ⟨A, -, hA⟩ := I.amb g e r
    refine ⟨⟨g, r⟩, hr, rfl, cr⁻¹ • A, fun y => ?_, ?_⟩
    · have hP : (I.passes y).Natural (adj r.ev ≫ r.ev) := I.lineProj g r y
      have hnat : (I.passes y).Natural (cr⁻¹ • ((adj r.ev ≫ r.ev) ≫ B)) :=
        PassNatural.smul _ (PassNatural.comp hP (hB y))
      have heq : cr⁻¹ • ((adj r.ev ≫ r.ev) ≫ B) = I.Gw.map (cr⁻¹ • A) := by
        rw [Category.assoc, hrB, hA, map_smul]
      rw [heq] at hnat
      exact I.natural_of_natural_passes hnat
    · have hhe : hh ≫ e.ev = e.ev := by rw [← hrB, ← Category.assoc, hhr]
      rw [eqToHom_refl, Category.id_comp]
      change r.ev ≫ I.Gw.map (cr⁻¹ • A) = e.ev
      rw [map_smul, Linear.comp_smul, ← hA, ← Category.assoc]
      change cr⁻¹ • ((r.ev ≫ bimMonoidalDagger.adjoint r.ev) ≫ e.ev) = e.ev
      rw [hcr, Linear.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul, hhe]

/-- **The table of columns at the realization exists with representatives of depth below the tuple
bound** (Theorem 44.4, Step 3): a table whose representatives all have depth `< N`. -/
theorem exists_realTable_depth_lt : ∃ RT : I.RealTable, ∀ r ∈ RT.reps, r.2.depth < I.tabN := by
  classical
  obtain ⟨reps, hlen, hreps, hrow⟩ := I.exists_table_depth_lt
  have mleaf : ∀ i : Fin I.m, (⟨I.tab.ll i, LineExpr.leaf (T := I.tab) i⟩ : Σ g, LineExpr I.tab g) ∈
      LineExpr.rowsOver reps [false, true] := fun i =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
  have mjoin : ∀ a b : Fin reps.length, (⟨I.tab.jl (reps.get a).1 (reps.get b).1,
      LineExpr.join (reps.get a).2 (reps.get b).2⟩ : Σ g, LineExpr I.tab g) ∈
      LineExpr.rowsOver reps [false, true] := fun a b =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨reps.get a, List.get_mem _ _,
      List.mem_map.2 ⟨reps.get b, List.get_mem _ _, rfl⟩⟩))
  have mbend : ∀ (y : Bool) (a : Fin reps.length), (⟨(reps.get a).1, LineExpr.bend y (reps.get a).2⟩ :
      Σ g, LineExpr I.tab g) ∈ LineExpr.rowsOver reps [false, true] := fun y a =>
    List.mem_append_right _ (List.mem_flatMap.2 ⟨y, by cases y <;> simp,
      List.mem_map.2 ⟨reps.get a, List.get_mem _ _, rfl⟩⟩)
  have hl := fun i => I.rep_of_mem reps hrow _ (mleaf i)
  have hj := fun a b => I.rep_of_mem reps hrow _ (mjoin a b)
  have hb := fun y a => I.rep_of_mem reps hrow _ (mbend y a)
  exact ⟨{
    reps := reps
    len_le := hlen
    depth_le := fun r hr => Nat.le_of_lt (hreps r hr).1
    leafRep := fun i => if h : I.col (LineExpr.leaf (T := I.tab) i) = 0 then none else
      some ⟨((hl i).resolve_left h).choose, ((hl i).resolve_left h).choose_spec.choose⟩
    leafRep_none := fun i hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    leafRep_some := fun i t ht => by
      by_cases h : I.col (LineExpr.leaf (T := I.tab) i) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hl i).resolve_left h).choose_spec.choose_spec
    joinRep := fun a b => if h : I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = 0 then none else
      some ⟨((hj a b).resolve_left h).choose, ((hj a b).resolve_left h).choose_spec.choose⟩
    joinRep_none := fun a b hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    joinRep_some := fun a b t ht => by
      by_cases h : I.col (LineExpr.join (reps.get a).2 (reps.get b).2) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hj a b).resolve_left h).choose_spec.choose_spec
    bendRep := fun y a => if h : I.col (LineExpr.bend y (reps.get a).2) = 0 then none else
      some ⟨((hb y a).resolve_left h).choose, ((hb y a).resolve_left h).choose_spec.choose⟩
    bendRep_none := fun y a hi => by
      by_contra h
      simp only [h, ↓reduceDIte, reduceCtorEq] at hi
    bendRep_some := fun y a t ht => by
      by_cases h : I.col (LineExpr.bend y (reps.get a).2) = 0
      · simp only [h, ↓reduceDIte, reduceCtorEq] at ht
      · simp only [h, ↓reduceDIte, Option.some.injEq] at ht
        subst ht
        exact ((hb y a).resolve_left h).choose_spec.choose_spec }, fun r hr => (hreps r hr).1⟩

/-- **The words of the representatives of depth below the tuple bound at half the leaf bound**
(Table 45.bounds, row 17): when the leaf bound is `2 w'`, an expression of depth `< N` has a word of
at most `u' = 2^N w'` letters, since `2^d (2w') ≤ 2^N w'`. -/
theorem wd_length_le_half {w' : ℕ} (hw : x.2.2.1 = 2 * w') {g : I.Tl.Gl} (e : LineExpr I.tab g)
    (he : e.depth < I.tabN) : e.wd.length ≤ oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' := by
  have h := I.wd_length_le e
  rw [hw] at h
  exact h.trans (two_pow_mul_two_mul_le he w')

/-- **A leaf is within half the leaf bound at the representative bound**: a leaf has at most
`2 w' ≤ 2^N w'` letters. -/
theorem leaf_le_half {w' : ℕ} (hw : x.2.2.1 = 2 * w') : x.2.2.1 ≤ oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' := by
  have h := two_pow_mul_two_mul_le (oddTableN_pos (oddTableQ x.1 x.2.1) x.2.1) w'
  rw [pow_zero, one_mul] at h
  rw [hw]
  exact h

include I in
/-- At half the leaf bound the representative bound is at least two. -/
theorem two_le_half {w' : ℕ} (hw : x.2.2.1 = 2 * w') : 2 ≤ oddTableU (oddTableQ x.1 x.2.1) x.2.1 w' :=
  I.two_le.trans (leaf_le_half hw)

end OddColumnInputs

end SymPlGH.Decision.Compile.Bal.OddCol
