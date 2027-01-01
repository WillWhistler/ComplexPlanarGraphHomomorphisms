module

public import SymPlGH.Decision.Compile.Bal.CompileMem

/-!
# The tests on the decompositions as formulas

Lemma 43.2: the tests of the maps `b` at the blocks of the isometries `e_{il}`
(`RemainderTests`), the range tests `e^* e'` (`RangeTests`) and the prefix tests (`PrefixTests`). In
a model whose flat matrices are the values of the symbolic matrices and pass the map tests, each is a
finite list of formulas (`Shape.remF`, `Shape.rangeF`, `Shape.pfxF` and `Model.remainder_iff`,
`Model.range_iff`, `Model.pfx_iff`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest

namespace Shape

variable (s : Shape) (Ms : ℕ → SM)

/-- The test of the listed map `b` at the blocks `x`, `x'` of `e_{il}`, `e_{jl}`. -/
def remOne (b : ℕ × ℕ × List ℕ × ℕ) (l : s.Rem) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemF Ms (s.odec x.1) (.tensor (s.canonS x.2.1) (s.canonS b.2.2.1)) (s.odec x'.1)
    (.tensor (s.canonS x'.2.1) .empty)
    (s.sbTest Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1))
      [s.gc (.inr l)] (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1))
      (s.sl (s.canonS x'.2.1)) (s.spl Ms (s.canonS b.2.2.1) (.inr l))
      (s.spl Ms .empty (.inr l)) (Ms b.2.2.2) (Ms x.2.2) (Ms x'.2.2))

/-- The formulas of the tests. -/
def remF : List RFormula :=
  s.bmaps.flatMap fun b => if s.bok b then (List.finRange s.nrem).flatMap fun l =>
    (s.eblk b.1 l.val).flatMap fun x => (s.eblk b.2.1 l.val).map fun x' => s.remOne Ms b l x x'
    else []

/-- The range test at the blocks `x`, `x'` of `e_{im}`. -/
def rangeOne (k : ℕ) (m : s.Rem) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemF Ms (s.odec x.1) (s.canonS x.2.1) (s.odec x'.1) (s.canonS x'.2.1)
    (s.scomp (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) [s.rcodeN k, s.nsym + m.val + 1]
      (s.rl (s.odec x'.1) ++ s.sl (s.canonS x'.2.1)) (Ms x'.2.2)
      (s.sadj [s.rcodeN k, s.nsym + m.val + 1] (s.rl (s.odec x.1) ++ s.sl (s.canonS x.2.1)) (Ms x.2.2)))

/-- The formulas of the range tests. -/
def rangeF : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => (List.finRange s.nrem).flatMap fun m =>
    (s.eblk k m.val).flatMap fun x => (s.eblk k m.val).map fun x' => s.rangeOne Ms k m x x'

/-- The prefix test of the listed map `b : R_m B → R_{m'}` at the blocks `x`, `x'` of `e_{im}`,
`e_{im'}`. -/
def pfxOne (k : ℕ) (b : ℕ × ℕ × List ℕ × ℕ) (x x' : ℕ × List ℕ × ℕ) : RFormula :=
  s.lmemF Ms (s.odec x.1) (.tensor (s.canonS x.2.1) (s.canonS b.2.2.1)) (s.odec x'.1)
    (.tensor (s.canonS x'.2.1) .empty)
    (s.spre Ms [s.rcodeN k] (s.rl (s.odec b.1)) (s.rl (s.odec b.2.1)) (s.sl (s.canonS b.2.2.1)) [0]
      (s.rl (s.odec x.1)) (s.sl (s.canonS x.2.1)) (s.rl (s.odec x'.1)) (s.sl (s.canonS x'.2.1))
      (Ms x.2.2) (Ms x'.2.2)
      (s.sbHat Ms (s.rl (s.odec b.1)) (s.sl (s.canonS b.2.2.1)) (s.rl (s.odec b.2.1)) (Ms b.2.2.2)))

/-- The formulas of the prefix tests. -/
def pfxF : List RFormula :=
  (List.range (s.nrem + 1)).flatMap fun k => s.bmaps.flatMap fun b =>
    if s.bok b ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then
      (s.eblk k (b.1 - 1)).flatMap fun x => (s.eblk k (b.2.1 - 1)).map fun x' => s.pfxOne Ms k b x x'
    else []

end Shape

/-- Statements matched along a pointwise relation hold for all members of one list exactly when
    they hold for all members of the other. -/
theorem forall₂_forall_iff' {α β : Type*} {R : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (H : ∀ a b, R a b → (P a ↔ Q b)) :
    (∀ a ∈ l₁, P a) ↔ ∀ b ∈ l₂, Q b := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.mem_cons, forall_eq_or_imp]; rw [H _ _ hab, ih]

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) {Ms : ℕ → SM} {y : ℕ → ℝ} {Dt : M.WData}

/-- The relation of a block of the data to an entry of the list of blocks. -/
def BlkRel {X : M.C} (x : Block M.R M.D X) (e : ℕ × List ℕ × ℕ) : Prop :=
  x.1 = s.odec e.1 ∧ x.2.1 = s.canonS e.2.1 ∧ M.r.read x.2.2 = s.mat A e.2.2

/-- Statements matched by the block relation hold for all blocks of the data exactly when they hold
    for all listed blocks of the shape. -/
theorem blocks_iff (hD : Dt.Matches) (i : Option s.Rem) (l : s.Rem)
    {P : Block M.R M.D (rem M.R i ⊗ gl M.R M.D (.inr l)) → Prop} {Q : ℕ × List ℕ × ℕ → Prop}
    (H : ∀ x e, M.BlkRel x e → (P x ↔ Q e)) :
    (∀ x ∈ Dt.E.blocks i l, P x) ↔ ∀ e ∈ s.eblk (s.ocode i) l.val, Q e :=
  forall₂_forall_iff' (hD.blocks i l) H

/-- **The tests are formulas.** -/
theorem remainder_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ {i j : Option s.Rem} (b : Dt.bs.idx i j) (l : s.Rem),
      ∀ x ∈ Dt.E.blocks i l, ∀ x' ∈ Dt.E.blocks j l,
        M.LMem x.1 (.tensor x.2.1 (Dt.bs.word b)) x'.1 (.tensor x'.2.1 .empty)
          (bTest (d := M.d) Dt.P (Dt.bs.map b) x x')) ↔ ∀ φ ∈ s.remF Ms, φ.Holds y := by
  have key : ∀ {i j : Option s.Rem} (b : Dt.bs.idx i j) (eb : ℕ × ℕ × List ℕ × ℕ) (hi : eb.1 = s.ocode i)
      (hj : eb.2.1 = s.ocode j) (hbw : Dt.bs.word b = s.canonS eb.2.2.1)
      (hbr : M.r.read (Dt.bs.map b) = s.mat A eb.2.2.2) (l : s.Rem),
      (∀ x ∈ Dt.E.blocks i l, ∀ x' ∈ Dt.E.blocks j l,
        M.LMem x.1 (.tensor x.2.1 (Dt.bs.word b)) x'.1 (.tensor x'.2.1 .empty)
          (bTest (d := M.d) Dt.P (Dt.bs.map b) x x')) ↔
        ∀ e ∈ s.eblk eb.1 l.val, ∀ e' ∈ s.eblk eb.2.1 l.val, (s.remOne Ms eb l e e').Holds y := by
    intro i j b eb hi hj hbw hbr l
    rw [hi, hj]
    refine M.blocks_iff hD i l fun x e hxe => M.blocks_iff hD j l fun x' e' hxe' => ?_
    obtain ⟨k, V, φ⟩ := x
    obtain ⟨k', V', φ'⟩ := x'
    obtain ⟨h1, h2, h3⟩ := hxe
    obtain ⟨h1', h2', h3'⟩ := hxe'
    dsimp only at h1 h2 h3 h1' h2' h3' ⊢
    subst h1 h2 h1' h2'
    rw [M.lmem_iff_holds hM hS (M.eval_sbTest hM hD (Dt.bs.map b) ⟨_, _, φ⟩ ⟨_, _, φ'⟩
      (by rw [hM, hbr]) (by rw [hM, h3]) (by rw [hM, h3']))]
    rw [Shape.remOne, hi, hj, s.odec_ocode, s.odec_ocode, ← hbw]
  simp only [Shape.remF, List.mem_flatMap]
  constructor
  · rintro h φ ⟨eb, hb, hφ⟩
    split_ifs at hφ with hc
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hφ
      obtain ⟨l, e, he, e', he', rfl⟩ := hφ
      have h1 := (bok_iff _).1 hc
      obtain ⟨b, hbw, hbr⟩ := hD.bs_from eb hb (s.odec eb.1) (s.odec eb.2.1) (s.ocode_odec h1.1).symm
        (s.ocode_odec h1.2).symm
      exact (key b eb (s.ocode_odec h1.1).symm (s.ocode_odec h1.2).symm hbw hbr l).1 (h b l) e he e' he'
    · simp at hφ
  · intro h i j b l
    obtain ⟨eb, hb, h1, h2, hbw, hbr⟩ := hD.bs_to b
    refine (key b eb h1 h2 hbw hbr l).2 fun e he e' he' => h _ ⟨eb, hb, ?_⟩
    rw [ite_of (bok_of h1 h2)]
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    exact ⟨l, e, he, e', he', rfl⟩

/-- **The range tests are formulas.** -/
theorem range_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ (i : Option s.Rem) (m : s.Rem), ∀ x ∈ Dt.E.blocks i m, ∀ x' ∈ Dt.E.blocks i m,
      M.LMem x.1 x.2.1 x'.1 x'.2.1 (M.d.adjoint x.2.2 ≫ x'.2.2)) ↔ ∀ φ ∈ s.rangeF Ms, φ.Holds y := by
  refine (forall_rem_iff (Q := fun k => ∀ (m : s.Rem), ∀ x ∈ s.eblk k m.val, ∀ x' ∈ s.eblk k m.val,
    (s.rangeOne Ms k m x x').Holds y) fun i => forall_congr' fun m => ?_).trans ?_
  · refine M.blocks_iff hD i m fun x e hxe => M.blocks_iff hD i m fun x' e' hxe' => ?_
    obtain ⟨k, V, φ⟩ := x
    obtain ⟨k', V', φ'⟩ := x'
    obtain ⟨h1, h2, h3⟩ := hxe
    obtain ⟨h1', h2', h3'⟩ := hxe'
    dsimp only at h1 h2 h3 h1' h2' h3' ⊢
    subst h1 h2 h1' h2'
    have hr : SM.eval y (Ms e.2.2) = M.r.read φ := by rw [hM, h3]
    have hr' : SM.eval y (Ms e'.2.2) = M.r.read φ' := by rw [hM, h3']
    exact M.lmem_iff_holds hM hS (M.eval_scomp (M.ol_normal _ _) (M.ol_remR i m) (M.ol_normal _ _)
      (M.eval_sadj (M.ol_remR i m) (M.ol_normal _ _) hr) hr')
  · simp only [Shape.rangeF, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and]
    constructor
    · rintro h φ ⟨k, hk, m, x, hx, x', hx', rfl⟩
      exact h k hk m x hx x' hx'
    · intro h k hk m x hx x' hx'
      exact h _ ⟨k, hk, m, x, hx, x', hx', rfl⟩

/-- A nonzero code at most the number of remainder letters decodes to the remainder letter of index
    `k - 1`. -/
theorem odec_pos {k : ℕ} (h0 : k ≠ 0) (h : k ≤ s.nrem) : s.odec k = some ⟨k - 1, by omega⟩ := by
  unfold Shape.odec; rw [ite_of_not h0, dite_of (by omega)]

/-- **The prefix tests are formulas.** -/
theorem pfx_iff (hM : ∀ k, SM.eval y (Ms k) = s.mat A k) (hS : M.SlotsRead) (hD : Dt.Matches) :
    (∀ (i : Option s.Rem) {m m' : s.Rem} (b : Dt.bs.idx (some m) (some m')),
      ∀ x ∈ Dt.E.blocks i m, ∀ x' ∈ Dt.E.blocks i m',
        M.LMem x.1 (.tensor x.2.1 (Dt.bs.word b)) x'.1 (.tensor x'.2.1 .empty)
          (pre (d := M.d) x x' (bHat (Dt.bs.map b)))) ↔ ∀ φ ∈ s.pfxF Ms, φ.Holds y := by
  have key : ∀ (i : Option s.Rem) {m m' : s.Rem} (b : Dt.bs.idx (some m) (some m'))
      (eb : ℕ × ℕ × List ℕ × ℕ) (hi : eb.1 = s.ocode (some m)) (hj : eb.2.1 = s.ocode (some m'))
      (hbw : Dt.bs.word b = s.canonS eb.2.2.1) (hbr : M.r.read (Dt.bs.map b) = s.mat A eb.2.2.2),
      (∀ x ∈ Dt.E.blocks i m, ∀ x' ∈ Dt.E.blocks i m',
        M.LMem x.1 (.tensor x.2.1 (Dt.bs.word b)) x'.1 (.tensor x'.2.1 .empty)
          (pre (d := M.d) x x' (bHat (Dt.bs.map b)))) ↔
        ∀ e ∈ s.eblk (s.ocode i) (eb.1 - 1), ∀ e' ∈ s.eblk (s.ocode i) (eb.2.1 - 1),
          (s.pfxOne Ms (s.ocode i) eb e e').Holds y := by
    intro i m m' b eb hi hj hbw hbr
    have e₁ : eb.1 - 1 = m.val := by rw [hi]; simp [Shape.ocode]
    have e₂ : eb.2.1 - 1 = m'.val := by rw [hj]; simp [Shape.ocode]
    rw [e₁, e₂]
    refine M.blocks_iff hD i m fun x e hxe => M.blocks_iff hD i m' fun x' e' hxe' => ?_
    obtain ⟨k, V, φ⟩ := x
    obtain ⟨k', V', φ'⟩ := x'
    obtain ⟨h1, h2, h3⟩ := hxe
    obtain ⟨h1', h2', h3'⟩ := hxe'
    dsimp only at h1 h2 h3 h1' h2' h3' ⊢
    subst h1 h2 h1' h2'
    rw [M.lmem_iff_holds hM hS (M.eval_spre hM ⟨_, _, φ⟩ ⟨_, _, φ'⟩ (bHat (Dt.bs.map b))
      (by rw [hM, h3]) (by rw [hM, h3']) (M.eval_sbHat hM (by rw [hM, hbr])))]
    rw [Shape.pfxOne, hi, hj, s.odec_ocode, s.odec_ocode, ← hbw, ← rl_eq]
    rfl
  refine (forall_rem_iff (Q := fun k => ∀ b ∈ s.bmaps, (s.bok b = true ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0) →
    ∀ x ∈ s.eblk k (b.1 - 1), ∀ x' ∈ s.eblk k (b.2.1 - 1), (s.pfxOne Ms k b x x').Holds y)
    fun i => ?_).trans ?_
  · constructor
    · intro h eb hb hc
      have hb' := (bok_iff _).1 hc.1
      have hm : s.odec eb.1 = some ⟨eb.1 - 1, by omega⟩ := odec_pos hc.2.1 hb'.1
      have hm' : s.odec eb.2.1 = some ⟨eb.2.1 - 1, by omega⟩ := odec_pos hc.2.2 hb'.2
      obtain ⟨b, hbw, hbr⟩ := hD.bs_from eb hb (some ⟨eb.1 - 1, by omega⟩) (some ⟨eb.2.1 - 1, by omega⟩)
        (by simp only [Shape.ocode]; omega) (by simp only [Shape.ocode]; omega)
      exact (key i b eb (by simp only [Shape.ocode]; omega) (by simp only [Shape.ocode]; omega) hbw hbr).1
        (h b)
    · intro h m m' b
      obtain ⟨eb, hb, h1, h2, hbw, hbr⟩ := hD.bs_to b
      refine (key i b eb h1 h2 hbw hbr).2 (h eb hb ⟨bok_of h1 h2, ?_, ?_⟩)
      · rw [h1]; simp [Shape.ocode]
      · rw [h2]; simp [Shape.ocode]
  · simp only [Shape.pfxF, List.mem_flatMap, List.mem_range]
    constructor
    · rintro h φ ⟨k, hk, b, hb, hφ⟩
      split_ifs at hφ with hc
      · simp only [List.mem_flatMap, List.mem_map] at hφ
        obtain ⟨x, hx, x', hx', rfl⟩ := hφ
        exact h k hk b hb hc x hx x' hx'
      · simp at hφ
    · intro h k hk b hb hc x hx x' hx'
      have hm : s.pfxOne Ms k b x x' ∈ (if s.bok b = true ∧ b.1 ≠ 0 ∧ b.2.1 ≠ 0 then
          (s.eblk k (b.1 - 1)).flatMap fun x => (s.eblk k (b.2.1 - 1)).map fun x' => s.pfxOne Ms k b x x'
          else []) := by
        rw [ite_of hc]
        exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hx'⟩
      exact h _ ⟨k, hk, b, hb, hm⟩

end Model

end SymPlGH.Decision.Compile.Bal
