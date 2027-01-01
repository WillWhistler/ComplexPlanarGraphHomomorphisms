module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LineTuples

/-!
# The table count of the ordinary line without a key for zero

Step 2 of the proof of Theorem 43.9 counts the representatives by their restricted passages, one for each
nonzero vector. The existence lemma of the table of columns only ever reads the keys of nonzero expressions,
so the count needs no key for the vanishing expressions.

* **Keys of the nonzero expressions** (`NonzeroLineTuples`): the keys (line, projection, normalized passage tuples)
  of the nonzero expressions lie in a list of length at most `n`.
* **The table** (`exists_line_table_nonzero`): the existence lemma of the table of columns from this hypothesis,
  with at most `n` representatives of depth at most `n`.
* **The count on the ordinary line** (`ordLine_nonzeroTuples`): on the scalar line with one detector, the keys of
  the nonzero expressions are the restricted tuples read back by adding the swap, so they lie in a list of length
  at most `3 ^ (b t²)`, `b` the degree of the field of the lift and `t` the square of its order.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair

universe u v

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace WordPassages

variable {Ξ : Type} {T : LineData C} (Xs : Ξ → Pair.WordPassages d T)

/-- **The keys of the nonzero expressions are at most `n`**, at passages through the words: the keys (line, `h`,
`c⁻¹ t_X(U)`) of the expressions with nonzero value lie in a list of length at most `n`. -/
def NonzeroLineTuples (n : ℕ) : Prop :=
  ∃ l : List (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj),
    l.length ≤ n ∧ ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g),
      e.ev ≫ d.adjoint e.ev = c • h → h ≫ e.ev = e.ev → d.adjoint h = h → e.ev ≠ 0 → c ≠ 0 →
        Pair.WordPassages.lineKey Xs e.ev c h ∈ l

/-- **A finite table of columns from the keys of the nonzero expressions** (the existence lemma of the table, at
passages through the words): as `Pair.WordPassages.exists_line_table`, with keys only for the nonzero expressions. -/
theorem exists_line_table_nonzero (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T)
    (proj : Pair.WordPassages.LineProj Xs) (fin : NonzeroLineTuples Xs n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth ≤ n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev := by
  classical
  unfold LineGram at gram
  unfold LinePos at pos
  unfold Pair.WordPassages.LineProj at proj
  unfold NonzeroLineTuples at fin
  obtain ⟨l, hl, hmem⟩ := fin
  choose cE hE hspec using gram
  have hcne : ∀ g (e : LineExpr T g), e.ev ≠ 0 → cE g e ≠ 0 := fun g e he h0 =>
    he (pos g e _ _ (hspec g e).1 h0)
  have hin : ∀ g (e : LineExpr T g), e.ev ≠ 0 →
      ∃ i : Fin l.length, l.get i = Pair.WordPassages.lineKey Xs e.ev (cE g e) (hE g e) := fun g e he =>
    List.mem_iff_get.1 (hmem g e _ _ (hspec g e).1 (hspec g e).2.1 (hspec g e).2.2 he (hcne g e he))
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Fin l.length), ∀ k i, i ∈ S k ↔ ∃ r : Σ g, LineExpr T g,
      r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧ l.get i = Pair.WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) :=
    ⟨fun k => Finset.univ.filter fun i => ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = Pair.WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2), fun k i => by simp⟩
  have hSmono : ∀ k, S k ⊆ S (k + 1) := fun k i hi => by
    obtain ⟨r, hr, h1, h2⟩ := (hS k i).1 hi
    exact (hS (k + 1) i).2 ⟨r, by omega, h1, h2⟩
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
  have hex : ∀ i ∈ S k, ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = Pair.WordPassages.lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) := fun i hi => (hS k i).1 hi
  choose pick hpick using hex
  have hrep : ∀ r ∈ (S k).attach.toList.map (fun i => pick i.1 i.2), r.2.depth ≤ k ∧ r.2.ev ≠ 0 := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨(hpick i.1 i.2).1, (hpick i.1 i.2).2.1⟩
  refine ⟨(S k).attach.toList.map fun i => pick i.1 i.2, ?_, fun r hr => ⟨(hrep r hr).1.trans hkn, (hrep r hr).2⟩,
    ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_attach]
    exact ((Finset.card_le_univ _).trans (by simp)).trans hl
  · rintro ⟨g, e⟩ he
    have hdep := LineExpr.depth_le_of_mem_rowsOver (fun r hr => (hrep r hr).1) he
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
      unfold Pair.WordPassages.lineKey at hsig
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

variable {Ξ : Type} (Xs : Ξ → DetectorPassage d) (T : LineData C)

/-- **The keys of the nonzero expressions are at most `n`** (at detectors): the keys (line, `h`, `c⁻¹ t_X(U)`) of
the expressions with nonzero value lie in a list of length at most `n`. -/
def NonzeroLineTuples (n : ℕ) : Prop :=
  ∃ l : List (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj),
    l.length ≤ n ∧ ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g),
      e.ev ≫ d.adjoint e.ev = c • h → h ≫ e.ev = e.ev → d.adjoint h = h → e.ev ≠ 0 → c ≠ 0 →
        lineKey Xs T e.ev c h ∈ l

/-- **A finite table of columns from the keys of the nonzero expressions** (the existence lemma of the table): at
most `n` representatives, each nonzero of depth at most `n`, such that every row over them vanishes or is a
representative followed by a map intertwining every passage. -/
theorem exists_line_table_nonzero (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T)
    (proj : LineProj Xs T) (fin : NonzeroLineTuples Xs T n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth ≤ n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev :=
  WordPassages.exists_line_table_nonzero (fun x => (Xs x).atWords T) n Ys gram pos proj fin

/-- A larger bound for the keys of the nonzero expressions. -/
theorem NonzeroLineTuples.mono {n n' : ℕ} (h : NonzeroLineTuples Xs T n) (hn : n ≤ n') :
    NonzeroLineTuples Xs T n' := by
  obtain ⟨l, hl, hmem⟩ := h
  exact ⟨l, hl.trans hn, hmem⟩

end Table

section Ordinary

open SymPlGH.Decision.Compile.Bal.OrdPal SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.Palette
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Assembly SymPlGH.FiniteType Module

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ}
  {M : Matrix (Fin q) (Fin q) K} (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)
  [CharZero K] [FiniteDimensional ℚ K] (N : ℕ) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))

include scale in
/-- **The count of the ordinary table** (Theorem 43.9, Step 2): on the scalar line with one detector, the keys of
the nonzero expressions lie in a list of length at most `3 ^ (b t²)`, `b` the degree of the field of the lift and
`t` the square of its order: each key is read back from the restricted tuple of the expression, and the restricted
tuples are at most `3 ^ (b t²)` (`lineTupleSet_finite_ncard`). -/
theorem ordLine_nonzeroTuples (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    NonzeroLineTuples (fun _ : Unit => liftAggDetector L hdiag scale frt) (leafLineData N pw pv cup)
      (3 ^ (finrank ℚ K * (L.order ^ 2) ^ 2)) := by
  classical
  obtain ⟨hfin, hcard⟩ := lineTupleSet_finite_ncard L hdiag scale frt N pw pv cup hpv hcup
  let read : (trivBim (L.order * L.order) ⟶ trivBim (L.order * L.order)) →
      (Σ g' : (leafLineData N pw pv cup).Gl, ((leafLineData N pw pv cup).Lo g' ⟶ (leafLineData N pw pv cup).Lo g') ×
        ∀ x : Unit, (liftAggDetector L hdiag scale frt).obj ⊗ (leafLineData N pw pv cup).Lo g' ⟶
          (leafLineData N pw pv cup).Lo g' ⊗ (liftAggDetector L hdiag scale frt).obj) :=
    fun t => ⟨(), 𝟙 _, fun _ => ofSflat ((BimCat.mat t).submatrix (tupleOut L.order).symm (tupleIn L.order).symm +
      restSwap (pinchChannel (liftAtoms L frt)))⟩
  refine ⟨hfin.toFinset.toList.map read, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, ← Set.ncard_eq_toFinset_card _ hfin]
    calc _ ≤ 3 ^ (finrank ℚ K * (L.order * L.order) ^ 2) := hcard
      _ = _ := by rw [sq L.order]
  · intro g e c h hgram hfix _ he hc
    have hscale : c • h = stateGram e.ev • 𝟙 _ := hgram.symm.trans (gram_eq_stateGram e.ev)
    have hsc := congrArg (fun f => f ≫ e.ev) hscale
    simp only [Linear.smul_comp, hfix, Category.id_comp] at hsc
    have hbc : stateGram e.ev = c := (smul_left_injective ℂ he hsc).symm
    have hp : 𝟙 _ = h := by
      rw [hbc] at hscale
      exact smul_right_injective _ hc hscale.symm
    cases g
    refine List.mem_map.mpr ⟨trivTuple (resTuple L hdiag frt e.ev),
      Finset.mem_toList.2 ((Set.Finite.mem_toFinset hfin).2 ⟨(), e, he, rfl⟩), ?_⟩
    have hr := restrict_trivTuple L hdiag scale frt e.ev (stateGram_ne_zero he)
    rw [hbc] at hr
    simp only [read, lineKey, hp]
    congr 2
    funext x
    exact hr

end Ordinary

end SymPlGH.Paper.OddMomentSharp
