module

public import SymPlGH.Paper.Section14RecordPlusRunsCompRight
public import SymPlGH.Paper.Section14RecordPlusRunsFormRuns
public import SymPlGH.Paper.Section14RecordPlusRunsOffset

/-!
# The runs of a composite with a part without joins

For a composite `E ; Q` whose second arm `Q` has no joins, no crossings and no composites of its own (the identities
around a bend or a cup), the leaves are those of `E` and those of `Q` moved past them (`leavesFrom_comp0`); the letters
(`runLetter_comp0`), the occurrences (`occAt_comp0`), the joins (`runJoins_comp0`) and the composites
(`compPairs_comp0`) split accordingly. A run of `E` none of whose letters lies in its target is a run of the composite
(`runLinked_comp0_of`). An occurrence chain of `E` is one of the composite (`chainLinked_comp0_mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section CompZero

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- The leaves of an expression lie from its first leaf on, before the leaf after its last. -/
theorem leavesFrom_bound : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, o ≤ e.1 ∧ e.1 < o + leafCount c
  | .comp f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := leavesFrom_bound f o e h; omega
      · have := leavesFrom_bound g _ e h; omega
  | .tensor f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := leavesFrom_bound f o e h; omega
      · have := leavesFrom_bound g _ e h; omega
  | .occ _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .read _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .select _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .table _ _ _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .identity _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .cup _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]
  | .cap _, o, e, h => by simp only [leavesFrom, List.mem_singleton] at h; subst h; simp [leafCount]

/-- **The leaves of a composite**: those of the first arm, then those of the second moved past them. -/
theorem leavesFrom_comp0 (f g : CExpr S) :
    leavesFrom (.comp f g) 0 = leavesFrom f 0 ++ (leavesFrom g 0).map fun e => (e.1 + leafCount f, e.2) := by
  simp only [leavesFrom, Nat.zero_add]
  rw [leavesFrom_offset g (leafCount f)]

theorem mem_leavesFrom_comp0 (f g : CExpr S) (e : ℕ × CExpr S) :
    e ∈ leavesFrom (.comp f g) 0 ↔ (e ∈ leavesFrom f 0 ∧ e.1 < leafCount f) ∨
      (leafCount f ≤ e.1 ∧ (e.1 - leafCount f, e.2) ∈ leavesFrom g 0) := by
  rw [leavesFrom_comp0, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨e₀, he₀, rfl⟩)
    · exact Or.inl ⟨h, by have := leavesFrom_bound f 0 e h; omega⟩
    · right; refine ⟨by simp, ?_⟩; simpa using he₀
  · rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · right; exact ⟨_, h2, by ext <;> simp; omega⟩

theorem runSrc_shift (c : CExpr S) (o l : ℕ) :
    runSrc W c (o + l) = (runSrc W c o).map (shiftLB l) := by
  rw [runSrc_offset W c (o + l), runSrc_offset W c o, List.map_map, shiftLB_add]

theorem runTgt_shift (c : CExpr S) (o l : ℕ) :
    runTgt W c (o + l) = (runTgt W c o).map (shiftLB l) := by
  rw [runTgt_offset W c (o + l), runTgt_offset W c o, List.map_map, shiftLB_add]

theorem mem_map_shiftLB {l : List ((ℕ × ℕ) × Bool)} {o : ℕ} {x : ℕ × ℕ} :
    x ∈ (l.map (shiftLB o)).map Prod.fst ↔ o ≤ x.1 ∧ (x.1 - o, x.2) ∈ l.map Prod.fst := by
  simp only [List.map_map, List.mem_map, Function.comp_def, shiftLB, shiftL]
  constructor
  · rintro ⟨vb, hvb, rfl⟩
    exact ⟨by simp, vb, hvb, by ext <;> simp⟩
  · rintro ⟨h, vb, hvb, e⟩
    exact ⟨vb, hvb, by rw [e]; ext <;> simp; omega⟩

/-- **The letters of a composite**: those of the first arm, and those of the second moved past them. -/
theorem runLetter_comp0 (f g : CExpr S) (x : ℕ × ℕ) :
    RunLetter W (.comp f g) x ↔ (x.1 < leafCount f ∧ RunLetter W f x) ∨
      (leafCount f ≤ x.1 ∧ RunLetter W g (x.1 - leafCount f, x.2)) := by
  unfold RunLetter
  constructor
  · rintro ⟨e, he, h1, h2⟩
    rcases (mem_leavesFrom_comp0 f g e).mp he with ⟨he, hl⟩ | ⟨hl, he⟩
    · exact Or.inl ⟨by omega, e, he, h1, h2⟩
    · right
      refine ⟨by omega, (e.1 - leafCount f, e.2), he, by simp; omega, ?_⟩
      have ee : e.1 = (e.1 - leafCount f) + leafCount f := by omega
      rw [ee, runSrc_shift, runTgt_shift, mem_map_shiftLB, mem_map_shiftLB] at h2
      simp only at h2 ⊢
      rcases h2 with ⟨-, h⟩ | ⟨-, h⟩
      · left; exact h
      · right; exact h
  · rintro (⟨hl, e, he, h1, h2⟩ | ⟨hl, e, he, h1, h2⟩)
    · exact ⟨e, (mem_leavesFrom_comp0 f g e).mpr (Or.inl ⟨he, by omega⟩), h1, h2⟩
    · refine ⟨(e.1 + leafCount f, e.2), (mem_leavesFrom_comp0 f g _).mpr (Or.inr ⟨by simp, by simpa using he⟩),
        by simp at h1 ⊢; omega, ?_⟩
      simp only
      rw [runSrc_shift, runTgt_shift, mem_map_shiftLB, mem_map_shiftLB]
      simp only at h1
      rcases h2 with h | h
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr ⟨by omega, h⟩

/-- **The occurrences in a composite**: those of the first arm, and those of the second moved past them. -/
theorem occAt_comp0 (f g : CExpr S) (Q : ℕ) (B : OccBlock) :
    OccAt W (.comp f g) Q B ↔ (B.leaf < leafCount f ∧ OccAt W f Q B) ∨
      (leafCount f ≤ B.leaf ∧ OccAt W g Q { B with leaf := B.leaf - leafCount f }) := by
  unfold OccAt
  constructor
  · rintro ⟨e, he, h1, h2⟩
    rcases (mem_leavesFrom_comp0 f g e).mp he with ⟨he, hl⟩ | ⟨hl, he⟩
    · exact Or.inl ⟨by omega, e, he, h1, h2⟩
    · exact Or.inr ⟨by omega, _, he, by simp; omega, h2⟩
  · rintro (⟨hl, e, he, h1, h2⟩ | ⟨hl, e, he, h1, h2⟩)
    · exact ⟨e, (mem_leavesFrom_comp0 f g e).mpr (Or.inl ⟨he, by omega⟩), h1, h2⟩
    · refine ⟨(e.1 + leafCount f, e.2), (mem_leavesFrom_comp0 f g _).mpr (Or.inr ⟨by simp, by simpa using he⟩),
        by simp at h1 ⊢; omega, h2⟩

theorem occAt_leaf_lt {c : CExpr S} {Q : ℕ} {B : OccBlock} (h : OccAt W c Q B) : B.leaf < leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  have := leavesFrom_bound c 0 e he; omega

/-- **The composites of a composite**: the composite itself, then those of the arms. -/
theorem compPairs_comp0 (f g : CExpr S) :
    compPairs W (.comp f g) 0 = ((runTgt W f 0).map Prod.fst, (runSrc W g (leafCount f)).map Prod.fst) ::
      (compPairs W f 0 ++ compPairs W g (leafCount f)) := by
  simp [compPairs]

/-- **The joins of a composite whose second arm has no joins.** -/
theorem runJoins_comp0 (f g : CExpr S) (hg : ∀ o x y φ, ¬ RunJoins W g o x y φ) (x y : ℕ × ℕ) (φ : Bool) :
    RunJoins W (.comp f g) 0 x y φ ↔ RunJoins W f 0 x y φ ∨
      ∃ (k : ℕ) (a b : Bool), (runTgt W f 0)[k]? = some (x, a) ∧
        (runSrc W g (leafCount f))[k]? = some (y, b) ∧ φ = (a != b) := by
  simp only [RunJoins, Nat.zero_add]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h (hg _ _ _ _)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- A run of the first arm is a run of the composite. -/
theorem runLinked_comp0_mono (f g : CExpr S) {u v : ℕ × ℕ} (h : RunLinked W f u v) :
    RunLinked W (.comp f g) u v := by
  induction h with
  | rel a b hab => obtain ⟨φ, hφ⟩ := hab; exact Relation.EqvGen.rel _ _ ⟨φ, Or.inl hφ⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- A set closed under a relation in both directions is closed under its classes. -/
theorem eqvGen_closed {α : Type} {R : α → α → Prop} (T : α → Prop) (h₁ : ∀ a b, R a b → T a → T b)
    (h₂ : ∀ a b, R a b → T b → T a) {x y : α} (h : Relation.EqvGen R x y) : T x ↔ T y := by
  induction h with
  | rel a b hab => exact ⟨h₁ a b hab, h₂ a b hab⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A run of the first arm that meets no letter of its target is a run of the composite**: for `x` on such a run
(`T` closed along the runs of `f`, holding at no letter of the target of `f`), the letters on the run of `x` in the
composite are those on its run in `f`. -/
theorem runLinked_comp0_of (f g : CExpr S) (hg : ∀ o x y φ, ¬ RunJoins W g o x y φ) (T : ℕ × ℕ → Prop)
    (hT : ∀ x y, RunLinked W f x y → T x → T y) (hTt : ∀ vb ∈ runTgt W f 0, ¬ T vb.1)
    {x y : ℕ × ℕ} (hx : T x) (hxl : x.1 < leafCount f) (h : RunLinked W (.comp f g) x y) :
    RunLinked W f x y ∧ y.1 < leafCount f := by
  have key := eqvGen_closed (fun z => RunLinked W f x z ∧ z.1 < leafCount f)
    (R := fun a b => ∃ φ, RunJoins W (.comp f g) 0 a b φ) ?_ ?_ h
  · exact key.mp ⟨Relation.EqvGen.refl _, hxl⟩
  · rintro a b ⟨φ, hab⟩ ⟨hxa, -⟩
    rcases (runJoins_comp0 W f g hg a b φ).mp hab with hj | ⟨k, a', b', ha, -, -⟩
    · exact ⟨Relation.EqvGen.trans _ _ _ hxa (Relation.EqvGen.rel _ _ ⟨φ, hj⟩),
        by have := runJoins_lt W f 0 a b φ hj; omega⟩
    · exact absurd (hT x a hxa hx) (hTt _ (List.mem_of_getElem? ha))
  · rintro a b ⟨φ, hab⟩ ⟨hxb, hb⟩
    rcases (runJoins_comp0 W f g hg a b φ).mp hab with hj | ⟨k, a', b', -, hb', -⟩
    · exact ⟨Relation.EqvGen.trans _ _ _ hxb (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hj⟩)),
        by have := runJoins_lt W f 0 a b φ hj; omega⟩
    · have hm := List.mem_of_getElem? hb'
      rw [runSrc_offset W g (leafCount f)] at hm
      obtain ⟨vb, -, e⟩ := List.mem_map.mp hm
      simp only [shiftLB, shiftL, Prod.mk.injEq] at e
      obtain ⟨e, -⟩ := e
      rw [← e] at hb; simp at hb

/-- A step of the first arm is a step of the composite. -/
theorem chainStep_comp0_mono (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainStep W f Q B B') :
    ChainStep W (.comp f g) Q B B' := by
  rcases h with ⟨l, s, t, hl, h1, h2, h3, h4⟩ | ⟨T, Sr, hT, h⟩
  · exact Or.inl ⟨l, s, t, (mem_leavesFrom_comp0 f g _).mpr
      (Or.inl ⟨hl, by have := leavesFrom_bound f 0 _ hl; omega⟩), h1, h2, h3, h4⟩
  · refine Or.inr ⟨T, Sr, ?_, h⟩
    rw [compPairs_comp0]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hT)

/-- **An occurrence chain of the first arm is one of the composite.** -/
theorem chainLinked_comp0_mono (f g : CExpr S) {Q : ℕ} {B B' : OccBlock} (h : ChainLinked W f Q B B') :
    ChainLinked W (.comp f g) Q B B' := by
  induction h with
  | rel a b hab =>
      obtain ⟨h1, h2, h3⟩ := hab
      exact Relation.EqvGen.rel _ _ ⟨(occAt_comp0 W f g Q a).mpr (Or.inl ⟨occAt_leaf_lt W h1, h1⟩),
        (occAt_comp0 W f g Q b).mpr (Or.inl ⟨occAt_leaf_lt W h2, h2⟩), chainStep_comp0_mono W f g h3⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end CompZero

end SymPlGH.Paper.Section14Record
