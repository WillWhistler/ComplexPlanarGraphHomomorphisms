module

public import SymPlGH.Paper.Section14RecordPlusRunsSimLists
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTensorRuns
public import SymPlGH.Paper.Section14RecordPlusRunsFormComp

/-!
# A simulation of the runs of one expression by those of another (Lemma 14.39, the stored forms)

The map of a stored form joins its legs as its node does, each run subdivided, its displacement letters apart. This
file gives a relation between the runs of two expressions `A` and `B` that composes along the parts of the
expressions (`RunSim`): the letters of `A` other than its new letters `NA` go back to letters of `B` (`back`); the new
letters are closed along the joins, the joins of `A` go to runs of `B`, the joins of `B` lift to runs of `A` along a
map `ℓ` with `x` on the run of `ℓ (back x)`; the sources and the targets of the two correspond place by place, apart
from the new letters. Such relations are kept by a juxtaposition (`RunSim.tensor`) and by a composite whose two
parts meet with the same pattern of new letters (`RunSim.comp`); the identity is one (`RunSim.refl`); two letters of
`A` lie on one run exactly when their images do (`RunSim.linked_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Sim

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

/-- The test of a letter of a list of sources or targets for not being new. -/
def keepP (N : ℕ × ℕ → Prop) (vb : (ℕ × ℕ) × Bool) : Bool := !decide (N vb.1)

/-- **A place at an end of a join of `A`.** -/
def JEnd (A : CExpr S) (x : ℕ × ℕ) : Prop := ∃ y, JoinsAt W A 0 x y ∨ JoinsAt W A 0 y x

/-- **A letter of `A`, or a place at an end of one of its joins.** -/
def LJ (A : CExpr S) (x : ℕ × ℕ) : Prop := LetterAt W A 0 x ∨ JEnd W A x

/-- **The runs of `A` simulated by those of `B`** (see the head of the file). -/
structure RunSim (A B : CExpr S) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) : Prop where
  closedA : ∀ x y, JoinsAt W A 0 x y → (NA x ↔ NA y)
  closedB : ∀ x y, JoinsAt W B 0 x y → (NB x ↔ NB y)
  letter : ∀ x, LetterAt W A 0 x → ¬ NA x → LetterAt W B 0 (back x) ∧ ¬ NB (back x)
  backNew : ∀ x, LJ W A x → ¬ NA x → LJ W B (back x) ∧ ¬ NB (back x)
  joinBack : ∀ x y, JoinsAt W A 0 x y → ¬ NA x → LinkedAt W B 0 (back x) (back y)
  lift : ∃ ℓ : ℕ × ℕ → ℕ × ℕ, (∀ c d, JoinsAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (ℓ c) (ℓ d)) ∧
    ∀ x, LetterAt W A 0 x → ¬ NA x → LinkedAt W A 0 x (ℓ (back x))
  src : ((runSrc W A 0).filter (keepP NA)).map (fun vb => back vb.1) = ((runSrc W B 0).filter (keepP NB)).map Prod.fst
  tgt : ((runTgt W A 0).filter (keepP NA)).map (fun vb => back vb.1) = ((runTgt W B 0).filter (keepP NB)).map Prod.fst

variable {W}

theorem eqvGen_closed_iff {α : Type} {R : α → α → Prop} {T : α → Prop} (h : ∀ a b, R a b → (T a ↔ T b))
    {a b : α} (hab : Relation.EqvGen R a b) : T a ↔ T b := by
  induction hab with
  | rel a b h' => exact h a b h'
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

namespace RunSim

variable {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} (h : RunSim W A B back NA NB)
include h

theorem closedA' {x y : ℕ × ℕ} (hl : LinkedAt W A 0 x y) : NA x ↔ NA y := eqvGen_closed_iff h.closedA hl

theorem closedB' {x y : ℕ × ℕ} (hl : LinkedAt W B 0 x y) : NB x ↔ NB y := eqvGen_closed_iff h.closedB hl

/-- **The runs of `A` go to runs of `B`.** -/
theorem linkBack {x y : ℕ × ℕ} (hl : LinkedAt W A 0 x y) (hx : ¬ NA x) : LinkedAt W B 0 (back x) (back y) := by
  have key : ∀ a b, LinkedAt W A 0 a b → (¬ NA a → LinkedAt W B 0 (back a) (back b)) := by
    intro a b hab
    induction hab with
    | rel a b h' => exact fun ha => h.joinBack a b h' ha
    | refl => exact fun _ => Relation.EqvGen.refl _
    | symm a b hab ih =>
      intro hb
      have ha : ¬ NA a := fun ha => hb ((h.closedA' hab).mp ha)
      exact (ih ha).symm'
    | trans a b c hab _ ih₁ ih₂ =>
      intro ha
      have hb : ¬ NA b := fun hb => ha ((h.closedA' hab).mpr hb)
      exact (ih₁ ha).trans' (ih₂ hb)
  exact key x y hl hx

/-- **Two letters of `A` away from its new letters lie on one run exactly when their images do.** -/
theorem linked_iff {x y : ℕ × ℕ} (hx : LetterAt W A 0 x) (hxn : ¬ NA x) (hy : LetterAt W A 0 y) (hyn : ¬ NA y) :
    LinkedAt W A 0 x y ↔ LinkedAt W B 0 (back x) (back y) := by
  refine ⟨fun hl => h.linkBack hl hxn, fun hl => ?_⟩
  obtain ⟨ℓ, hj, hb⟩ := h.lift
  have key : ∀ c d, LinkedAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (ℓ c) (ℓ d) := by
    intro c d hcd
    induction hcd with
    | rel a b h' => exact fun ha => hj a b h' ha
    | refl => exact fun _ => Relation.EqvGen.refl _
    | symm a b hab ih =>
      intro hb'
      have ha : ¬ NB a := fun ha => hb' ((h.closedB' hab).mp ha)
      exact (ih ha).symm'
    | trans a b c hab _ ih₁ ih₂ =>
      intro ha
      have hb' : ¬ NB b := fun hb' => ha ((h.closedB' hab).mpr hb')
      exact (ih₁ ha).trans' (ih₂ hb')
  exact (hb x hx hxn).trans' ((key _ _ hl (h.letter x hx hxn).2).trans' (hb y hy hyn).symm')

end RunSim

/-! ## The identity -/

theorem lj_range {A : CExpr S} {x : ℕ × ℕ} (h : LJ W A x) : x.1 < leafCount A := by
  rcases h with h | ⟨y, h | h⟩
  · have := letterAt_range h; simpa using this.2
  · have := joinsAt_range (ws := W) A 0 h; simpa using this.1.2
  · have := joinsAt_range (ws := W) A 0 h; simpa using this.2.2

theorem jEnd_lj {A : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W A 0 x y) : LJ W A x := .inr ⟨y, .inl h⟩

theorem jEnd_lj' {A : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W A 0 x y) : LJ W A y := .inr ⟨x, .inr h⟩

theorem RunSim.refl (A : CExpr S) : RunSim W A A id (fun _ => False) (fun _ => False) where
  closedA _ _ _ := Iff.rfl
  closedB _ _ _ := Iff.rfl
  letter x hx _ := ⟨hx, id⟩
  backNew x hx _ := ⟨hx, id⟩
  joinBack x y hj _ := Relation.EqvGen.rel _ _ hj
  lift := ⟨id, fun c d hj _ => Relation.EqvGen.rel _ _ hj, fun _ _ _ => Relation.EqvGen.refl _⟩
  src := by simp
  tgt := by simp

end Sim

/-! ## Composites -/

section Comp

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The image of a letter of a composite: by the first map on the first arm, by the second, moved, on the second. -/
def backC (L M : ℕ) (b₁ b₂ : ℕ × ℕ → ℕ × ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 < L then b₁ x else shiftL M (b₂ (unshiftL L x))

/-- The new letters of a composite: those of the first arm, and those of the second moved. -/
def newC (L : ℕ) (N₁ N₂ : ℕ × ℕ → Prop) (x : ℕ × ℕ) : Prop := if x.1 < L then N₁ x else N₂ (unshiftL L x)

theorem unshiftL_shiftL (L : ℕ) (x : ℕ × ℕ) : unshiftL L (shiftL L x) = x := by
  simp [unshiftL, shiftL]

theorem shiftL_unshiftL {L : ℕ} {x : ℕ × ℕ} (h : L ≤ x.1) : shiftL L (unshiftL L x) = x := shiftL_sub h

theorem shiftL_fst_ge (L : ℕ) (x : ℕ × ℕ) : L ≤ (shiftL L x).1 := by simp [shiftL]

theorem backC_lt {L M : ℕ} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ} {x : ℕ × ℕ} (h : x.1 < L) : backC L M b₁ b₂ x = b₁ x := by
  simp [backC, h]

theorem backC_shift (L M : ℕ) (b₁ b₂ : ℕ × ℕ → ℕ × ℕ) (x : ℕ × ℕ) :
    backC L M b₁ b₂ (shiftL L x) = shiftL M (b₂ x) := by
  simp [backC, shiftL, unshiftL]

theorem newC_lt {L : ℕ} {N₁ N₂ : ℕ × ℕ → Prop} {x : ℕ × ℕ} (h : x.1 < L) : newC L N₁ N₂ x ↔ N₁ x := by
  simp [newC, h]

theorem newC_shift (L : ℕ) (N₁ N₂ : ℕ × ℕ → Prop) (x : ℕ × ℕ) : newC L N₁ N₂ (shiftL L x) ↔ N₂ x := by
  simp [newC, shiftL, unshiftL]

theorem getElem?_shiftLB {l : List ((ℕ × ℕ) × Bool)} {L k : ℕ} {vb : (ℕ × ℕ) × Bool} (h : l[k]? = some vb) :
    (l.map (shiftLB L))[k]? = some (shiftL L vb.1, vb.2) := by
  rw [List.getElem?_map, h]; rfl

theorem runSrc_zero_add (c : CExpr S) (L : ℕ) : runSrc W c (0 + L) = (runSrc W c 0).map (shiftLB L) := by
  rw [Nat.zero_add, runSrc_offset W c L]

theorem runTgt_zero_add (c : CExpr S) (L : ℕ) : runTgt W c (0 + L) = (runTgt W c 0).map (shiftLB L) := by
  rw [Nat.zero_add, runTgt_offset W c L]

/-- **The joins of a composite**: of its first arm, of its second moved, or a letter of the target of the first with
the letter at its place in the source of the second. -/
theorem joinsAt_comp0 (f g : CExpr S) {x y : ℕ × ℕ} (h : JoinsAt W (.comp f g) 0 x y) :
    (x.1 < leafCount f ∧ y.1 < leafCount f ∧ JoinsAt W f 0 x y) ∨
    (leafCount f ≤ x.1 ∧ leafCount f ≤ y.1 ∧
      JoinsAt W g 0 (unshiftL (leafCount f) x) (unshiftL (leafCount f) y)) ∨
    ∃ (k : ℕ) (a b : Bool) (y₀ : ℕ × ℕ), (runTgt W f 0)[k]? = some (x, a) ∧ (runSrc W g 0)[k]? = some (y₀, b) ∧
      y = shiftL (leafCount f) y₀ := by
  obtain ⟨φ, h⟩ := h
  rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
  · have := joinsAt_range (ws := W) f 0 ⟨φ, h⟩
    exact .inl ⟨by omega, by omega, ⟨φ, h⟩⟩
  · have hr := joinsAt_range (ws := W) g _ ⟨φ, h⟩
    refine .inr (.inl ⟨by omega, by omega, φ, ?_⟩)
    rw [← runJoins_offset W g (leafCount f), shiftL_unshiftL (by omega), shiftL_unshiftL (by omega)]
    simpa using h
  · rw [runSrc_zero_add, List.getElem?_map] at hy
    cases hk : (runSrc W g 0)[k]? with
    | none => rw [hk] at hy; cases hy
    | some vb =>
      rw [hk] at hy
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      exact .inr (.inr ⟨k, a, vb.2, vb.1, hx, hk, rfl⟩)

theorem linkedAt_comp_right0 {f g : CExpr S} {x y : ℕ × ℕ} (h : LinkedAt W g 0 x y) :
    LinkedAt W (.comp f g) 0 (shiftL (leafCount f) x) (shiftL (leafCount f) y) := by
  refine LinkedAt.comp_right ?_
  rw [Nat.zero_add, linkedAt_offset]; exact h

theorem linkedAt_comp_zip0 {f g : CExpr S} {k : ℕ} {x y : ℕ × ℕ} {a b : Bool} (hx : (runTgt W f 0)[k]? = some (x, a))
    (hy : (runSrc W g 0)[k]? = some (y, b)) : LinkedAt W (.comp f g) 0 x (shiftL (leafCount f) y) :=
  linkedAt_zip hx (by rw [runSrc_zero_add]; exact getElem?_shiftLB hy)

theorem keep_pattern {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {N₁ N₂ : ℕ × ℕ → Prop} (h : l₁.map (keepP N₁) = l₂.map (keepP N₂))
    {k : ℕ} {u v : (ℕ × ℕ) × Bool} (hu : l₁[k]? = some u) (hv : l₂[k]? = some v) : N₁ u.1 ↔ N₂ v.1 := by
  have e := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_map, hu, hv, Option.map_some, Option.some.injEq, keepP] at e
  simpa using e

theorem keepP_true {N : ℕ × ℕ → Prop} {vb : (ℕ × ℕ) × Bool} : keepP N vb = true ↔ ¬ N vb.1 := by simp [keepP]

theorem joinsAt_comp_left0 {f g : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W f 0 x y) : JoinsAt W (.comp f g) 0 x y := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ, .inl h⟩

theorem joinsAt_comp_right0 {f g : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W g 0 x y) :
    JoinsAt W (.comp f g) 0 (shiftL (leafCount f) x) (shiftL (leafCount f) y) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, .inr (.inl (by rw [Nat.zero_add, runJoins_offset]; exact h))⟩

/-- **The letters and ends of joins of a composite**: those of the first arm, and those of the second moved. -/
theorem lj_comp0 (f g : CExpr S) (x : ℕ × ℕ) :
    LJ W (.comp f g) x ↔ (x.1 < leafCount f ∧ LJ W f x) ∨
      (leafCount f ≤ x.1 ∧ LJ W g (unshiftL (leafCount f) x)) := by
  constructor
  · rintro (hx | ⟨y, hj | hj⟩)
    · rcases (runLetter_comp0 W f g x).mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, .inl h2⟩
      · exact .inr ⟨h1, .inl h2⟩
    · rcases joinsAt_comp0 f g hj with ⟨hx, -, hj⟩ | ⟨hx, -, hj⟩ | ⟨k, a, b, y₀, hxk, -, -⟩
      · exact .inl ⟨hx, jEnd_lj hj⟩
      · exact .inr ⟨hx, jEnd_lj hj⟩
      · have hl := runTgt_letter (ws := W) f 0 _ (List.mem_of_getElem? hxk)
        exact .inl ⟨by have := letterAt_range hl; simpa using this.2, .inl hl⟩
    · rcases joinsAt_comp0 f g hj with ⟨-, hx, hj⟩ | ⟨-, hx, hj⟩ | ⟨k, a, b, y₀, -, hyk, rfl⟩
      · exact .inl ⟨hx, jEnd_lj' hj⟩
      · exact .inr ⟨hx, jEnd_lj' hj⟩
      · refine .inr ⟨shiftL_fst_ge _ _, ?_⟩
        rw [unshiftL_shiftL]
        exact .inl (runSrc_letter (ws := W) g 0 _ (List.mem_of_getElem? hyk))
  · rintro (⟨hl, hx | ⟨y, hj | hj⟩⟩ | ⟨hl, hx | ⟨y, hj | hj⟩⟩)
    · exact .inl ((runLetter_comp0 W f g x).mpr (.inl ⟨hl, hx⟩))
    · exact jEnd_lj (joinsAt_comp_left0 hj)
    · exact jEnd_lj' (joinsAt_comp_left0 hj)
    · exact .inl ((runLetter_comp0 W f g x).mpr (.inr ⟨hl, hx⟩))
    · have := jEnd_lj (joinsAt_comp_right0 (f := f) hj); rwa [shiftL_unshiftL hl] at this
    · have := jEnd_lj' (joinsAt_comp_right0 (f := f) hj); rwa [shiftL_unshiftL hl] at this

variable {A₁ A₂ B₁ B₂ : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ} {NA₁ NA₂ NB₁ NB₂ : ℕ × ℕ → Prop}

/-- **A composite whose parts meet with the same pattern of new letters keeps the simulation.** -/
theorem RunSim.comp (h₁ : RunSim W A₁ B₁ b₁ NA₁ NB₁) (h₂ : RunSim W A₂ B₂ b₂ NA₂ NB₂)
    (hA : (runTgt W A₁ 0).map (keepP NA₁) = (runSrc W A₂ 0).map (keepP NA₂))
    (hB : (runTgt W B₁ 0).map (keepP NB₁) = (runSrc W B₂ 0).map (keepP NB₂)) :
    RunSim W (.comp A₁ A₂) (.comp B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) := by
  set L := leafCount A₁ with hL
  set M := leafCount B₁ with hM
  have tgtLt : ∀ {c : CExpr S} {k : ℕ} {x : ℕ × ℕ} {a : Bool}, (runTgt W c 0)[k]? = some (x, a) → x.1 < leafCount c :=
    fun hx => by have := letterAt_range (runTgt_letter (ws := W) _ 0 _ (List.mem_of_getElem? hx)); simpa using this.2
  have srcLt : ∀ {c : CExpr S} {k : ℕ} {x : ℕ × ℕ} {a : Bool}, (runSrc W c 0)[k]? = some (x, a) → x.1 < leafCount c :=
    fun hx => by have := letterAt_range (runSrc_letter (ws := W) _ 0 _ (List.mem_of_getElem? hx)); simpa using this.2
  have letterLt : ∀ {c : CExpr S} {x : ℕ × ℕ}, LetterAt W c 0 x → x.1 < leafCount c :=
    fun hx => by have := letterAt_range hx; simpa using this.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the new letters of `A₁ ; A₂` are closed
    intro x y hj
    rcases joinsAt_comp0 A₁ A₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · rw [newC_lt hx, newC_lt hy]; exact h₁.closedA x y hj
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h₂.closedA _ _ hj
    · rw [newC_lt (tgtLt hxk), newC_shift]; exact keep_pattern hA hxk hyk
  · intro x y hj
    rcases joinsAt_comp0 B₁ B₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · rw [newC_lt hx, newC_lt hy]; exact h₁.closedB x y hj
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h₂.closedB _ _ hj
    · rw [newC_lt (tgtLt hxk), newC_shift]; exact keep_pattern hB hxk hyk
  · -- letters
    intro x hx hxn
    rcases (runLetter_comp0 W A₁ A₂ x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rw [newC_lt hl] at hxn
      obtain ⟨h1, h2⟩ := h₁.letter x hx hxn
      rw [backC_lt hl]
      exact ⟨(runLetter_comp0 W B₁ B₂ _).mpr (.inl ⟨letterLt h1, h1⟩), by rw [newC_lt (letterLt h1)]; exact h2⟩
    · rw [← shiftL_unshiftL hl] at hxn ⊢
      rw [newC_shift] at hxn
      obtain ⟨h1, h2⟩ := h₂.letter _ hx hxn
      rw [backC_shift]
      refine ⟨(runLetter_comp0 W B₁ B₂ _).mpr (.inr ⟨shiftL_fst_ge _ _, ?_⟩), ?_⟩
      · show LetterAt W B₂ 0 ((b₂ (unshiftL L x)).1 + M - leafCount B₁, (b₂ (unshiftL L x)).2)
        rw [hM, Nat.add_sub_cancel]; exact h1
      rw [newC_shift]; exact h2
  · intro x hxl hxn
    rcases (lj_comp0 A₁ A₂ x).mp hxl with ⟨hx, hxl⟩ | ⟨hx, hxl⟩
    · rw [newC_lt hx] at hxn
      obtain ⟨h1, h2⟩ := h₁.backNew x hxl hxn
      rw [backC_lt hx]
      have hr := lj_range h1
      exact ⟨(lj_comp0 B₁ B₂ _).mpr (.inl ⟨hr, h1⟩), by rw [newC_lt hr]; exact h2⟩
    · rw [← shiftL_unshiftL hx] at hxn ⊢
      rw [newC_shift] at hxn
      obtain ⟨h1, h2⟩ := h₂.backNew _ hxl hxn
      rw [backC_shift]
      exact ⟨(lj_comp0 B₁ B₂ _).mpr (.inr ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact h1⟩),
        by rw [newC_shift]; exact h2⟩
  · -- joins go back
    intro x y hj hxn
    rcases joinsAt_comp0 A₁ A₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · rw [newC_lt hx] at hxn
      rw [backC_lt hx, backC_lt hy]
      exact (h₁.joinBack x y hj hxn).comp_left
    · rw [← shiftL_unshiftL hx] at hxn ⊢
      rw [← shiftL_unshiftL hy]
      rw [newC_shift] at hxn
      rw [backC_shift, backC_shift]
      exact linkedAt_comp_right0 (h₂.joinBack _ _ hj hxn)
    · have hxl := tgtLt hxk
      rw [newC_lt hxl] at hxn
      rw [backC_lt hxl, backC_shift]
      obtain ⟨k', e, z, ht, hs, -, -⟩ := iface_transfer (fun vb : (ℕ × ℕ) × Bool => b₁ vb.1)
        (fun vb : (ℕ × ℕ) × Bool => b₂ vb.1) hA hB h₁.tgt h₂.src hxk hyk (keepP_true.mpr hxn)
      exact linkedAt_comp_zip0 ht hs
  · -- joins of `B₁ ; B₂` lift
    obtain ⟨ℓ₁, hj₁, hb₁⟩ := h₁.lift
    obtain ⟨ℓ₂, hj₂, hb₂⟩ := h₂.lift
    refine ⟨backC M L ℓ₁ ℓ₂, ?_, ?_⟩
    · intro c d hj hcn
      rcases joinsAt_comp0 B₁ B₂ hj with ⟨hc, hd, hj⟩ | ⟨hc, hd, hj⟩ | ⟨k, a, b, d₀, hck, hdk, rfl⟩
      · rw [newC_lt hc] at hcn
        rw [backC_lt hc, backC_lt hd]
        exact (hj₁ c d hj hcn).comp_left
      · rw [← shiftL_unshiftL hc] at hcn ⊢
        rw [← shiftL_unshiftL hd]
        rw [newC_shift] at hcn
        rw [backC_shift, backC_shift]
        exact linkedAt_comp_right0 (hj₂ _ _ hj hcn)
      · have hcl := tgtLt hck
        rw [newC_lt hcl] at hcn
        rw [backC_lt hcl, backC_shift]
        obtain ⟨k₀, u, v, hu, hv, hu1, hv1, hpu, hpv⟩ := iface_back (fun vb : (ℕ × ℕ) × Bool => b₁ vb.1)
          (fun vb : (ℕ × ℕ) × Bool => b₂ vb.1) hA hB h₁.tgt h₂.src hck hdk (keepP_true.mpr hcn)
        simp only at hu1 hv1
        have l1 : LinkedAt W A₁ 0 u.1 (ℓ₁ c) := by
          rw [← hu1]; exact hb₁ u.1 (runTgt_letter (ws := W) A₁ 0 u (List.mem_of_getElem? hu)) (keepP_true.mp hpu)
        have l2 : LinkedAt W A₂ 0 v.1 (ℓ₂ d₀) := by
          rw [← hv1]; exact hb₂ v.1 (runSrc_letter (ws := W) A₂ 0 v (List.mem_of_getElem? hv)) (keepP_true.mp hpv)
        exact l1.comp_left.symm'.trans' ((linkedAt_comp_zip0 hu hv).trans' (linkedAt_comp_right0 l2))
    · intro x hx hxn
      rcases (runLetter_comp0 W A₁ A₂ x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
      · rw [newC_lt hl] at hxn
        rw [backC_lt hl, backC_lt (letterLt (h₁.letter x hx hxn).1)]
        exact (hb₁ x hx hxn).comp_left
      · rw [← shiftL_unshiftL hl] at hxn ⊢
        rw [newC_shift] at hxn
        rw [backC_shift, backC_shift]
        exact linkedAt_comp_right0 (hb₂ _ hx hxn)
  · -- sources
    have eA : ((runSrc W A₁ 0).filter (keepP (newC L NA₁ NA₂))).map (fun vb => backC L M b₁ b₂ vb.1) =
        ((runSrc W A₁ 0).filter (keepP NA₁)).map (fun vb => b₁ vb.1) := by
      have hc : ∀ vb ∈ runSrc W A₁ 0, vb.1.1 < L := fun vb hvb => by
        have := letterAt_range (runSrc_letter (ws := W) A₁ 0 vb hvb); simpa using this.2
      rw [List.filter_congr (p := keepP (newC L NA₁ NA₂)) (q := keepP NA₁)
        (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
      exact List.map_congr_left fun vb hvb => backC_lt (hc vb (List.mem_of_mem_filter hvb))
    have eB : ((runSrc W B₁ 0).filter (keepP (newC M NB₁ NB₂))).map Prod.fst =
        ((runSrc W B₁ 0).filter (keepP NB₁)).map Prod.fst := by
      have hc : ∀ vb ∈ runSrc W B₁ 0, vb.1.1 < M := fun vb hvb => by
        have := letterAt_range (runSrc_letter (ws := W) B₁ 0 vb hvb); simpa using this.2
      rw [List.filter_congr (p := keepP (newC M NB₁ NB₂)) (q := keepP NB₁)
        (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
    show ((runSrc W A₁ 0).filter _).map _ = ((runSrc W B₁ 0).filter _).map _
    rw [eA, eB]; exact h₁.src
  · -- targets
    show ((runTgt W A₂ (0 + L)).filter _).map _ = ((runTgt W B₂ (0 + M)).filter _).map _
    rw [runTgt_zero_add, runTgt_zero_add, List.filter_map, List.filter_map, List.map_map, List.map_map]
    have e1 : (keepP (newC L NA₁ NA₂) ∘ shiftLB L) = keepP NA₂ := by
      funext vb; simp only [Function.comp, keepP, shiftLB, newC_shift]
    have e2 : (keepP (newC M NB₁ NB₂) ∘ shiftLB M) = keepP NB₂ := by
      funext vb; simp only [Function.comp, keepP, shiftLB, newC_shift]
    rw [e1, e2]
    have e3 : ((fun vb : (ℕ × ℕ) × Bool => backC L M b₁ b₂ vb.1) ∘ shiftLB L) =
        (shiftL M) ∘ (fun vb : (ℕ × ℕ) × Bool => b₂ vb.1) := by
      funext vb; simp only [Function.comp, shiftLB, backC_shift]
    have e4 : (Prod.fst ∘ shiftLB M) = (shiftL M) ∘ (Prod.fst : (ℕ × ℕ) × Bool → ℕ × ℕ) := by
      funext vb; rfl
    rw [e3, e4]
    have := congrArg (List.map (shiftL M)) h₂.tgt
    simpa only [List.map_map] using this

end Comp

/-! ## Juxtapositions -/

section Tensor

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem runLetter_tensor0 (f g : CExpr S) (x : ℕ × ℕ) :
    RunLetter W (.tensor f g) x ↔ (x.1 < leafCount f ∧ RunLetter W f x) ∨
      (leafCount f ≤ x.1 ∧ RunLetter W g (x.1 - leafCount f, x.2)) :=
  runLetter_comp0 W f g x

theorem joinsAt_tensor0 (f g : CExpr S) {x y : ℕ × ℕ} (h : JoinsAt W (.tensor f g) 0 x y) :
    (x.1 < leafCount f ∧ y.1 < leafCount f ∧ JoinsAt W f 0 x y) ∨
    (leafCount f ≤ x.1 ∧ leafCount f ≤ y.1 ∧
      JoinsAt W g 0 (unshiftL (leafCount f) x) (unshiftL (leafCount f) y)) := by
  obtain ⟨φ, h⟩ := h
  rcases h with h | h
  · have := joinsAt_range (ws := W) f 0 ⟨φ, h⟩
    exact .inl ⟨by omega, by omega, ⟨φ, h⟩⟩
  · have hr := joinsAt_range (ws := W) g _ ⟨φ, h⟩
    refine .inr ⟨by omega, by omega, φ, ?_⟩
    rw [← runJoins_offset W g (leafCount f), shiftL_unshiftL (by omega), shiftL_unshiftL (by omega)]
    simpa using h

theorem linkedAt_tensor_right0 {f g : CExpr S} {x y : ℕ × ℕ} (h : LinkedAt W g 0 x y) :
    LinkedAt W (.tensor f g) 0 (shiftL (leafCount f) x) (shiftL (leafCount f) y) := by
  refine LinkedAt.tensor_right ?_
  rw [Nat.zero_add, linkedAt_offset]; exact h

theorem filter_map_shift_keep (l : List ((ℕ × ℕ) × Bool)) (L : ℕ) (N₁ N₂ : ℕ × ℕ → Prop) :
    (l.map (shiftLB L)).filter (keepP (newC L N₁ N₂)) = (l.filter (keepP N₂)).map (shiftLB L) := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro vb _
  simp only [Function.comp, keepP, shiftLB, newC_shift]

theorem joinsAt_tensor_left0 {f g : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W f 0 x y) :
    JoinsAt W (.tensor f g) 0 x y := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ, .inl h⟩

theorem joinsAt_tensor_right0 {f g : CExpr S} {x y : ℕ × ℕ} (h : JoinsAt W g 0 x y) :
    JoinsAt W (.tensor f g) 0 (shiftL (leafCount f) x) (shiftL (leafCount f) y) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, .inr (by rw [Nat.zero_add, runJoins_offset]; exact h)⟩

theorem lj_tensor0 (f g : CExpr S) (x : ℕ × ℕ) :
    LJ W (.tensor f g) x ↔ (x.1 < leafCount f ∧ LJ W f x) ∨
      (leafCount f ≤ x.1 ∧ LJ W g (unshiftL (leafCount f) x)) := by
  constructor
  · rintro (hx | ⟨y, hj | hj⟩)
    · rcases (runLetter_tensor0 f g x).mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, .inl h2⟩
      · exact .inr ⟨h1, .inl h2⟩
    · rcases joinsAt_tensor0 f g hj with ⟨hx, -, hj⟩ | ⟨hx, -, hj⟩
      · exact .inl ⟨hx, jEnd_lj hj⟩
      · exact .inr ⟨hx, jEnd_lj hj⟩
    · rcases joinsAt_tensor0 f g hj with ⟨-, hx, hj⟩ | ⟨-, hx, hj⟩
      · exact .inl ⟨hx, jEnd_lj' hj⟩
      · exact .inr ⟨hx, jEnd_lj' hj⟩
  · rintro (⟨hl, hx | ⟨y, hj | hj⟩⟩ | ⟨hl, hx | ⟨y, hj | hj⟩⟩)
    · exact .inl ((runLetter_tensor0 f g x).mpr (.inl ⟨hl, hx⟩))
    · exact jEnd_lj (joinsAt_tensor_left0 hj)
    · exact jEnd_lj' (joinsAt_tensor_left0 hj)
    · exact .inl ((runLetter_tensor0 f g x).mpr (.inr ⟨hl, hx⟩))
    · have := jEnd_lj (joinsAt_tensor_right0 (f := f) hj); rwa [shiftL_unshiftL hl] at this
    · have := jEnd_lj' (joinsAt_tensor_right0 (f := f) hj); rwa [shiftL_unshiftL hl] at this

variable {A₁ A₂ B₁ B₂ : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ} {NA₁ NA₂ NB₁ NB₂ : ℕ × ℕ → Prop}

/-- **A juxtaposition keeps the simulation.** -/
theorem RunSim.tensor (h₁ : RunSim W A₁ B₁ b₁ NA₁ NB₁) (h₂ : RunSim W A₂ B₂ b₂ NA₂ NB₂) :
    RunSim W (.tensor A₁ A₂) (.tensor B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) := by
  set L := leafCount A₁ with hL
  set M := leafCount B₁ with hM
  have letterLt : ∀ {c : CExpr S} {x : ℕ × ℕ}, LetterAt W c 0 x → x.1 < leafCount c :=
    fun hx => by have := letterAt_range hx; simpa using this.2
  have listLt : ∀ {c : CExpr S} {l : List ((ℕ × ℕ) × Bool)}, (∀ vb ∈ l, LetterAt W c 0 vb.1) →
      ∀ vb ∈ l, vb.1.1 < leafCount c := fun hl vb hvb => letterLt (hl vb hvb)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hj
    rcases joinsAt_tensor0 A₁ A₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩
    · rw [newC_lt hx, newC_lt hy]; exact h₁.closedA x y hj
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h₂.closedA _ _ hj
  · intro x y hj
    rcases joinsAt_tensor0 B₁ B₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩
    · rw [newC_lt hx, newC_lt hy]; exact h₁.closedB x y hj
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h₂.closedB _ _ hj
  · intro x hx hxn
    rcases (runLetter_tensor0 A₁ A₂ x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · rw [newC_lt hl] at hxn
      obtain ⟨h1, h2⟩ := h₁.letter x hx hxn
      rw [backC_lt hl]
      exact ⟨(runLetter_tensor0 B₁ B₂ _).mpr (.inl ⟨letterLt h1, h1⟩), by rw [newC_lt (letterLt h1)]; exact h2⟩
    · rw [← shiftL_unshiftL hl] at hxn ⊢
      rw [newC_shift] at hxn
      obtain ⟨h1, h2⟩ := h₂.letter _ hx hxn
      rw [backC_shift]
      refine ⟨(runLetter_tensor0 B₁ B₂ _).mpr (.inr ⟨shiftL_fst_ge _ _, ?_⟩), ?_⟩
      · show LetterAt W B₂ 0 ((b₂ (unshiftL L x)).1 + M - leafCount B₁, (b₂ (unshiftL L x)).2)
        rw [hM, Nat.add_sub_cancel]; exact h1
      · rw [newC_shift]; exact h2
  · intro x hxl hxn
    rcases (lj_tensor0 A₁ A₂ x).mp hxl with ⟨hx, hxl⟩ | ⟨hx, hxl⟩
    · rw [newC_lt hx] at hxn
      obtain ⟨h1, h2⟩ := h₁.backNew x hxl hxn
      rw [backC_lt hx]
      have hr := lj_range h1
      exact ⟨(lj_tensor0 B₁ B₂ _).mpr (.inl ⟨hr, h1⟩), by rw [newC_lt hr]; exact h2⟩
    · rw [← shiftL_unshiftL hx] at hxn ⊢
      rw [newC_shift] at hxn
      obtain ⟨h1, h2⟩ := h₂.backNew _ hxl hxn
      rw [backC_shift]
      exact ⟨(lj_tensor0 B₁ B₂ _).mpr (.inr ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact h1⟩),
        by rw [newC_shift]; exact h2⟩
  · intro x y hj hxn
    rcases joinsAt_tensor0 A₁ A₂ hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, hj⟩
    · rw [newC_lt hx] at hxn
      rw [backC_lt hx, backC_lt hy]
      exact (h₁.joinBack x y hj hxn).tensor_left
    · rw [← shiftL_unshiftL hx] at hxn ⊢
      rw [← shiftL_unshiftL hy]
      rw [newC_shift] at hxn
      rw [backC_shift, backC_shift]
      exact linkedAt_tensor_right0 (h₂.joinBack _ _ hj hxn)
  · obtain ⟨ℓ₁, hj₁, hb₁⟩ := h₁.lift
    obtain ⟨ℓ₂, hj₂, hb₂⟩ := h₂.lift
    refine ⟨backC M L ℓ₁ ℓ₂, ?_, ?_⟩
    · intro c d hj hcn
      rcases joinsAt_tensor0 B₁ B₂ hj with ⟨hc, hd, hj⟩ | ⟨hc, hd, hj⟩
      · rw [newC_lt hc] at hcn
        rw [backC_lt hc, backC_lt hd]
        exact (hj₁ c d hj hcn).tensor_left
      · rw [← shiftL_unshiftL hc] at hcn ⊢
        rw [← shiftL_unshiftL hd]
        rw [newC_shift] at hcn
        rw [backC_shift, backC_shift]
        exact linkedAt_tensor_right0 (hj₂ _ _ hj hcn)
    · intro x hx hxn
      rcases (runLetter_tensor0 A₁ A₂ x).mp hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
      · rw [newC_lt hl] at hxn
        rw [backC_lt hl, backC_lt (letterLt (h₁.letter x hx hxn).1)]
        exact (hb₁ x hx hxn).tensor_left
      · rw [← shiftL_unshiftL hl] at hxn ⊢
        rw [newC_shift] at hxn
        rw [backC_shift, backC_shift]
        exact linkedAt_tensor_right0 (hb₂ _ hx hxn)
  · show ((runSrc W A₁ 0 ++ runSrc W A₂ (0 + L)).filter _).map _ = ((runSrc W B₁ 0 ++ runSrc W B₂ (0 + M)).filter _).map _
    have hcA := listLt (c := A₁) (l := runSrc W A₁ 0) fun vb hvb => runSrc_letter (ws := W) A₁ 0 vb hvb
    have hcB := listLt (c := B₁) (l := runSrc W B₁ 0) fun vb hvb => runSrc_letter (ws := W) B₁ 0 vb hvb
    rw [runSrc_zero_add, runSrc_zero_add, List.filter_append, List.filter_append, filter_map_shift_keep,
      filter_map_shift_keep, List.map_append, List.map_append,
      List.filter_congr (p := keepP (newC L NA₁ NA₂)) (q := keepP NA₁)
        (fun vb hvb => by simp only [keepP, newC_lt (show vb.1.1 < L from hcA vb hvb)]),
      List.filter_congr (p := keepP (newC M NB₁ NB₂)) (q := keepP NB₁)
        (fun vb hvb => by simp only [keepP, newC_lt (show vb.1.1 < M from hcB vb hvb)]),
      List.map_congr_left (fun vb hvb => backC_lt (show vb.1.1 < L from hcA vb (List.mem_of_mem_filter hvb))), h₁.src,
      List.map_map, List.map_map]
    congr 1
    have e3 : ((fun vb : (ℕ × ℕ) × Bool => backC L M b₁ b₂ vb.1) ∘ shiftLB L) =
        (shiftL M) ∘ (fun vb : (ℕ × ℕ) × Bool => b₂ vb.1) := by
      funext vb; simp only [Function.comp, shiftLB, backC_shift]
    have e4 : (Prod.fst ∘ shiftLB M) = (shiftL M) ∘ (Prod.fst : (ℕ × ℕ) × Bool → ℕ × ℕ) := by funext vb; rfl
    rw [e3, e4]
    have := congrArg (List.map (shiftL M)) h₂.src
    simpa only [List.map_map] using this
  · show ((runTgt W A₁ 0 ++ runTgt W A₂ (0 + L)).filter _).map _ = ((runTgt W B₁ 0 ++ runTgt W B₂ (0 + M)).filter _).map _
    have hcA := listLt (c := A₁) (l := runTgt W A₁ 0) fun vb hvb => runTgt_letter (ws := W) A₁ 0 vb hvb
    have hcB := listLt (c := B₁) (l := runTgt W B₁ 0) fun vb hvb => runTgt_letter (ws := W) B₁ 0 vb hvb
    rw [runTgt_zero_add, runTgt_zero_add, List.filter_append, List.filter_append, filter_map_shift_keep,
      filter_map_shift_keep, List.map_append, List.map_append,
      List.filter_congr (p := keepP (newC L NA₁ NA₂)) (q := keepP NA₁)
        (fun vb hvb => by simp only [keepP, newC_lt (show vb.1.1 < L from hcA vb hvb)]),
      List.filter_congr (p := keepP (newC M NB₁ NB₂)) (q := keepP NB₁)
        (fun vb hvb => by simp only [keepP, newC_lt (show vb.1.1 < M from hcB vb hvb)]),
      List.map_congr_left (fun vb hvb => backC_lt (show vb.1.1 < L from hcA vb (List.mem_of_mem_filter hvb))), h₁.tgt,
      List.map_map, List.map_map]
    congr 1
    have e3 : ((fun vb : (ℕ × ℕ) × Bool => backC L M b₁ b₂ vb.1) ∘ shiftLB L) =
        (shiftL M) ∘ (fun vb : (ℕ × ℕ) × Bool => b₂ vb.1) := by
      funext vb; simp only [Function.comp, shiftLB, backC_shift]
    have e4 : (Prod.fst ∘ shiftLB M) = (shiftL M) ∘ (Prod.fst : (ℕ × ℕ) × Bool → ℕ × ℕ) := by funext vb; rfl
    rw [e3, e4]
    have := congrArg (List.map (shiftL M)) h₂.tgt
    simpa only [List.map_map] using this

end Tensor

/-! ## Composing simulations -/

section Trans

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

theorem RunSim.liftLink {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} (h : RunSim W A B back NA NB)
    {ℓ : ℕ × ℕ → ℕ × ℕ} (hj : ∀ c d, JoinsAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (ℓ c) (ℓ d)) {c d : ℕ × ℕ}
    (hcd : LinkedAt W B 0 c d) (hc : ¬ NB c) : LinkedAt W A 0 (ℓ c) (ℓ d) := by
  have key : ∀ c d, LinkedAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (ℓ c) (ℓ d) := by
    intro c d hcd
    induction hcd with
    | rel a b h' => exact fun ha => hj a b h' ha
    | refl => exact fun _ => Relation.EqvGen.refl _
    | symm a b hab ih =>
      intro hb'
      have ha : ¬ NB a := fun ha => hb' ((h.closedB' hab).mp ha)
      exact (ih ha).symm'
    | trans a b c hab _ ih₁ ih₂ =>
      intro ha
      have hb' : ¬ NB b := fun hb' => ha ((h.closedB' hab).mpr hb')
      exact (ih₁ ha).trans' (ih₂ hb')
  exact key c d hcd hc

/-- **A lift of the joins of `B` that keeps letters and ends of joins away from the new letters.** -/
def LiftC (A B : CExpr S) (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) : Prop :=
  ∃ ℓ : ℕ × ℕ → ℕ × ℕ, (∀ c d, JoinsAt W B 0 c d → ¬ NB c → LinkedAt W A 0 (ℓ c) (ℓ d)) ∧
    (∀ x, LetterAt W A 0 x → ¬ NA x → LinkedAt W A 0 x (ℓ (back x))) ∧
    ∀ y, LJ W B y → ¬ NB y → LJ W A (ℓ y) ∧ ¬ NA (ℓ y)

/-- **Simulations compose**, the new letters of the middle expression being the same for both, when the joins of
the last lift away from the new letters. -/
theorem RunSim.trans {A B C : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ} {NA NB NC : ℕ × ℕ → Prop}
    (h₁ : RunSim W A B b₁ NA NB) (h₂ : RunSim W B C b₂ NB NC) (h₂' : LiftC (W := W) B C b₂ NB NC) :
    RunSim W A C (b₂ ∘ b₁) NA NC := by
  obtain ⟨ℓ₁, hj₁, hb₁⟩ := h₁.lift
  obtain ⟨ℓ₂, hj₂, hb₂, hr₂⟩ := h₂'
  refine ⟨h₁.closedA, h₂.closedB, fun x hx hxn => ?_, fun x hxl hxn => ?_, fun x y hj hxn => ?_,
    ⟨ℓ₁ ∘ ℓ₂, fun c d hj hc => ?_, fun x hx hxn => ?_⟩, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h₁.letter x hx hxn
    exact h₂.letter _ h1 h2
  · obtain ⟨h1, h2⟩ := h₁.backNew x hxl hxn
    exact h₂.backNew _ h1 h2
  · exact h₂.linkBack (h₁.joinBack x y hj hxn) (h₁.backNew x (jEnd_lj hj) hxn).2
  · exact h₁.liftLink hj₁ (hj₂ c d hj hc) (hr₂ c (jEnd_lj hj) hc).2
  · obtain ⟨h1, h2⟩ := h₁.letter x hx hxn
    exact (hb₁ x hx hxn).trans' (h₁.liftLink hj₁ (hb₂ _ h1 h2) h2)
  · have e : ((runSrc W A 0).filter (keepP NA)).map (fun vb => (b₂ ∘ b₁) vb.1) =
        (((runSrc W A 0).filter (keepP NA)).map fun vb => b₁ vb.1).map b₂ := by rw [List.map_map]; rfl
    rw [e, h₁.src, List.map_map]
    exact h₂.src
  · have e : ((runTgt W A 0).filter (keepP NA)).map (fun vb => (b₂ ∘ b₁) vb.1) =
        (((runTgt W A 0).filter (keepP NA)).map fun vb => b₁ vb.1).map b₂ := by rw [List.map_map]; rfl
    rw [e, h₁.tgt, List.map_map]
    exact h₂.tgt

theorem LiftC.refl (A : CExpr S) : LiftC (W := W) A A id (fun _ => False) (fun _ => False) :=
  ⟨id, fun _ _ hj _ => Relation.EqvGen.rel _ _ hj, fun _ _ _ => Relation.EqvGen.refl _, fun _ hy _ => ⟨hy, id⟩⟩

end Trans

/-! ## Absorbing an identity layer, and padding by new letters -/

section Absorb

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The image of a letter of `I ; B`: a letter of `I` goes to the letter at its place in the source of `B`. -/
def absorbBack (I B : CExpr S) (W : WordProgram) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 < leafCount I then ((runSrc W B 0).map Prod.fst).getD (((runTgt W I 0).map Prod.fst).idxOf x) (0, 0)
  else unshiftL (leafCount I) x

variable {I B : CExpr S} (hIs : runSrc W I 0 = runTgt W I 0) (hIj : ∀ o x y φ, ¬ RunJoins W I o x y φ)
  (hIl : ∀ x, LetterAt W I 0 x → x ∈ (runTgt W I 0).map Prod.fst)
  (hInd : ((runTgt W I 0).map Prod.fst).Nodup) (hlen : (runTgt W I 0).length = (runSrc W B 0).length)
include hIs hIj hIl hInd hlen

omit hIs hIj hIl in
theorem absorbBack_tgt {k : ℕ} {x : ℕ × ℕ} {a : Bool} (hx : (runTgt W I 0)[k]? = some (x, a)) :
    ∃ y b, (runSrc W B 0)[k]? = some (y, b) ∧ absorbBack I B W x = y := by
  have hk : k < (runTgt W I 0).length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
  have hlt : x.1 < leafCount I := by
    have := letterAt_range (runTgt_letter (ws := W) I 0 _ (List.mem_of_getElem? hx)); simpa using this.2
  obtain ⟨⟨y, b⟩, hy⟩ : ∃ yb, (runSrc W B 0)[k]? = some yb := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨y, b, hy, ?_⟩
  have hxk : ((runTgt W I 0).map Prod.fst)[k]? = some x := by rw [List.getElem?_map, hx]; rfl
  have hidx : ((runTgt W I 0).map Prod.fst).idxOf x = k := by
    have hk' : k < ((runTgt W I 0).map Prod.fst).length := by simpa using hk
    rw [List.getElem?_eq_getElem hk', Option.some.injEq] at hxk
    rw [← hxk]; exact List.Nodup.idxOf_getElem hInd k hk'
  simp only [absorbBack, hlt, ↓reduceIte, hidx, List.getD_eq_getElem?_getD, List.getElem?_map, hy, Option.map_some,
    Option.getD_some]

/-- **An identity layer before `B` is absorbed**: `I ; B` simulates `B`, a letter of `I` going to the letter at its
place in the source of `B`. -/
theorem RunSim.absorb : RunSim W (.comp I B) B (absorbBack I B W) (fun _ => False) (fun _ => False) := by
  have tgtI : ∀ {x : ℕ × ℕ}, x.1 < leafCount I → LJ W (.comp I B) x → ∃ (k : ℕ) (a : Bool), (runTgt W I 0)[k]? = some (x, a) := by
    intro x hl hx
    rcases (lj_comp0 I B x).mp hx with ⟨-, hx | ⟨y, hj | hj⟩⟩ | ⟨h, -⟩
    · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp (hIl x hx)
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
      exact ⟨k, vb.2, hk⟩
    · obtain ⟨φ, hj⟩ := hj; exact absurd hj (hIj 0 _ _ φ)
    · obtain ⟨φ, hj⟩ := hj; exact absurd hj (hIj 0 _ _ φ)
    · omega
  refine ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun x hx _ => ⟨?_, id⟩, fun x hx _ => ⟨?_, id⟩,
    fun x y hj _ => ?_, ⟨shiftL (leafCount I), fun c d hj _ => ?_, fun x hx _ => ?_⟩, ?_, ?_⟩
  · by_cases hl : x.1 < leafCount I
    · obtain ⟨k, a, hk⟩ := tgtI hl (.inl hx)
      obtain ⟨y, b, hy, he⟩ := absorbBack_tgt hInd hlen hk
      rw [he]; exact runSrc_letter (ws := W) B 0 _ (List.mem_of_getElem? hy)
    · rcases (runLetter_comp0 W I B x).mp hx with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hl
      · simp only [absorbBack, hl, ↓reduceIte]; exact h
  · by_cases hl : x.1 < leafCount I
    · obtain ⟨k, a, hk⟩ := tgtI hl hx
      obtain ⟨y, b, hy, he⟩ := absorbBack_tgt hInd hlen hk
      rw [he]; exact .inl (runSrc_letter (ws := W) B 0 _ (List.mem_of_getElem? hy))
    · rcases (lj_comp0 I B x).mp hx with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hl
      · simp only [absorbBack, hl, ↓reduceIte]; exact h
  · rcases joinsAt_comp0 I B hj with ⟨-, -, ⟨φ, hj⟩⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · exact absurd hj (hIj 0 _ _ φ)
    · simp only [absorbBack, show ¬ x.1 < leafCount I from by omega, show ¬ y.1 < leafCount I from by omega,
        ↓reduceIte]
      exact Relation.EqvGen.rel _ _ hj
    · obtain ⟨y, b', hy, he⟩ := absorbBack_tgt hInd hlen hxk
      rw [hyk] at hy; cases hy
      rw [he]
      simp only [absorbBack, shiftL, show ¬ y₀.1 + leafCount I < leafCount I from by omega, ↓reduceIte, unshiftL,
        Nat.add_sub_cancel]
      exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ (joinsAt_comp_right0 hj)
  · by_cases hl : x.1 < leafCount I
    · obtain ⟨k, a, hk⟩ := tgtI hl (.inl hx)
      obtain ⟨y, b, hy, he⟩ := absorbBack_tgt hInd hlen hk
      rw [he]; exact linkedAt_comp_zip0 hk hy
    · simp only [absorbBack, hl, ↓reduceIte]
      rw [shiftL_unshiftL (not_lt.mp hl)]; exact Relation.EqvGen.refl _
  · -- the source of `I ; B` is that of `I`, its target
    have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
    show ((runSrc W I 0).filter _).map _ = ((runSrc W B 0).filter _).map _
    rw [hk, List.filter_true, List.filter_true, hIs]
    apply List.ext_getElem (by simpa using hlen)
    intro k h₁ h₂
    have hx : (runTgt W I 0)[k]? = some ((runTgt W I 0)[k]'(by simpa using h₁)) := List.getElem?_eq_getElem _
    obtain ⟨y, b, hy, he⟩ := absorbBack_tgt hInd hlen hx
    simp only [List.getElem_map]
    simp only [List.get_eq_getElem] at he
    rw [he]
    rw [List.getElem?_eq_getElem (by simpa using h₂), Option.some.injEq] at hy
    rw [hy]
  · have hk : keepP (fun _ : ℕ × ℕ => False) = fun _ => true := by funext vb; simp [keepP]
    show ((runTgt W B (0 + leafCount I)).filter _).map _ = ((runTgt W B 0).filter _).map _
    rw [hk, List.filter_true, List.filter_true, runTgt_zero_add, List.map_map]
    apply List.map_congr_left
    intro vb _
    simp only [Function.comp, absorbBack, shiftLB, shiftL, show ¬ vb.1.1 + leafCount I < leafCount I from by omega,
      ↓reduceIte, unshiftL, Nat.add_sub_cancel]

theorem LiftC.absorb : LiftC (W := W) (.comp I B) B (absorbBack I B W) (fun _ => False) (fun _ => False) := by
  obtain ⟨ℓ, hj, hb⟩ := (RunSim.absorb hIs hIj hIl hInd hlen).lift
  refine ⟨shiftL (leafCount I), fun c d hj _ => Relation.EqvGen.rel _ _ (joinsAt_comp_right0 hj), ?_,
    fun y hy _ => ⟨(lj_comp0 I B _).mpr (.inr ⟨shiftL_fst_ge _ _, by rw [unshiftL_shiftL]; exact hy⟩), id⟩⟩
  intro x hx _
  by_cases hl : x.1 < leafCount I
  · rcases (runLetter_comp0 W I B x).mp hx with ⟨-, h⟩ | ⟨h, -⟩
    · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.mp (hIl _ h)
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hvb
      obtain ⟨y, b, hy, he⟩ := absorbBack_tgt hInd hlen hk
      rw [he]; exact linkedAt_comp_zip0 hk hy
    · omega
  · simp only [absorbBack, hl, ↓reduceIte]
    rw [shiftL_unshiftL (not_lt.mp hl)]; exact Relation.EqvGen.refl _

end Absorb

section Pad

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ}
  {NA NB : ℕ × ℕ → Prop}

theorem filter_keep_all_new (l : List ((ℕ × ℕ) × Bool)) {L : ℕ} {N : ℕ × ℕ → Prop} (hl : ∀ vb ∈ l, vb.1.1 < L) :
    l.filter (keepP (newC L (fun _ => True) N)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro vb hvb
  simp [keepP, newC_lt (hl vb hvb)]

/-- **A part of new letters on the left of a simulation.** -/
theorem RunSim.padL (E : CExpr S) (h : RunSim W A B back NA NB) :
    RunSim W (.tensor E A) B (fun x => back (unshiftL (leafCount E) x)) (newC (leafCount E) (fun _ => True) NA) NB := by
  set L := leafCount E with hL
  have geL : ∀ {x : ℕ × ℕ}, ¬ newC L (fun _ => True) NA x → L ≤ x.1 := fun hx => by
    by_contra hl; exact hx (by rw [newC_lt (not_le.mp hl)]; trivial)
  refine ⟨?_, h.closedB, fun x hx hxn => ?_, fun x hx hxn => ?_, fun x y hj hxn => ?_, ?_, ?_, ?_⟩
  · intro x y hj
    rcases joinsAt_tensor0 E A hj with ⟨hx, hy, -⟩ | ⟨hx, hy, hj⟩
    · rw [newC_lt hx, newC_lt hy]
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h.closedA _ _ hj
  · have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (runLetter_tensor0 E A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · exact h.letter _ hx hxn
  · have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (lj_tensor0 E A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · exact h.backNew _ hx hxn
  · have hl := geL hxn
    rcases joinsAt_tensor0 E A hj with ⟨h1, -, -⟩ | ⟨-, -, hj⟩
    · omega
    · rw [← shiftL_unshiftL hl, newC_shift] at hxn
      exact h.joinBack _ _ hj hxn
  · obtain ⟨ℓ, hj, hb⟩ := h.lift
    refine ⟨fun y => shiftL L (ℓ y), fun c d hcd hc => linkedAt_tensor_right0 (hj c d hcd hc), fun x hx hxn => ?_⟩
    have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (runLetter_tensor0 E A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · have := linkedAt_tensor_right0 (f := E) (hb _ hx hxn)
      have e : shiftL (leafCount E) (x.1 - leafCount E, x.2) = x := shiftL_unshiftL hl
      rwa [e] at this
  · show ((runSrc W E 0 ++ runSrc W A (0 + L)).filter _).map _ = _
    rw [runSrc_zero_add, List.filter_append, filter_map_shift_keep, filter_keep_all_new _
      (fun vb hvb => by have := letterAt_range (runSrc_letter (ws := W) E 0 vb hvb); simpa using this.2),
      List.nil_append, List.map_map]
    rw [← h.src]
    apply List.map_congr_left
    intro vb _
    simp [shiftLB, unshiftL_shiftL]
  · show ((runTgt W E 0 ++ runTgt W A (0 + L)).filter _).map _ = _
    rw [runTgt_zero_add, List.filter_append, filter_map_shift_keep, filter_keep_all_new _
      (fun vb hvb => by have := letterAt_range (runTgt_letter (ws := W) E 0 vb hvb); simpa using this.2),
      List.nil_append, List.map_map]
    rw [← h.tgt]
    apply List.map_congr_left
    intro vb _
    simp [shiftLB, unshiftL_shiftL]

/-- **A part of new letters on the right of a simulation.** -/
theorem RunSim.padR (E : CExpr S) (h : RunSim W A B back NA NB) :
    RunSim W (.tensor A E) B back (newC (leafCount A) NA (fun _ => True)) NB := by
  set L := leafCount A with hL
  have ltL : ∀ {x : ℕ × ℕ}, ¬ newC L NA (fun _ => True) x → x.1 < L := fun hx => by
    by_contra hl
    exact hx (by rw [← shiftL_unshiftL (not_lt.mp hl), newC_shift]; trivial)
  refine ⟨?_, h.closedB, fun x hx hxn => ?_, fun x hx hxn => ?_, fun x y hj hxn => ?_, ?_, ?_, ?_⟩
  · intro x y hj
    rcases joinsAt_tensor0 A E hj with ⟨hx, hy, hj⟩ | ⟨hx, hy, -⟩
    · rw [newC_lt hx, newC_lt hy]; exact h.closedA _ _ hj
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]
  · have hl := ltL hxn
    rw [newC_lt hl] at hxn
    rcases (runLetter_tensor0 A E x).mp hx with ⟨-, hx⟩ | ⟨h1, -⟩
    · exact h.letter _ hx hxn
    · omega
  · have hl := ltL hxn
    rw [newC_lt hl] at hxn
    rcases (lj_tensor0 A E x).mp hx with ⟨-, hx⟩ | ⟨h1, -⟩
    · exact h.backNew _ hx hxn
    · omega
  · have hl := ltL hxn
    rcases joinsAt_tensor0 A E hj with ⟨-, -, hj⟩ | ⟨h1, -, -⟩
    · rw [newC_lt hl] at hxn; exact h.joinBack _ _ hj hxn
    · omega
  · obtain ⟨ℓ, hj, hb⟩ := h.lift
    refine ⟨ℓ, fun c d hcd hc => (hj c d hcd hc).tensor_left, fun x hx hxn => ?_⟩
    have hl := ltL hxn
    rw [newC_lt hl] at hxn
    rcases (runLetter_tensor0 A E x).mp hx with ⟨-, hx⟩ | ⟨h1, -⟩
    · exact (hb _ hx hxn).tensor_left
    · omega
  · show ((runSrc W A 0 ++ runSrc W E (0 + L)).filter _).map _ = _
    have hc : ∀ vb ∈ runSrc W A 0, vb.1.1 < L := fun vb hvb => by
      have := letterAt_range (runSrc_letter (ws := W) A 0 vb hvb); simpa using this.2
    have hE : ((runSrc W E (0 + L)).filter (keepP (newC L NA (fun _ => True)))) = [] := by
      rw [runSrc_zero_add, filter_map_shift_keep]
      simp [keepP]
    rw [List.filter_append, hE, List.append_nil,
      List.filter_congr (p := keepP (newC L NA (fun _ => True))) (q := keepP NA)
        (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
    exact h.src
  · show ((runTgt W A 0 ++ runTgt W E (0 + L)).filter _).map _ = _
    have hc : ∀ vb ∈ runTgt W A 0, vb.1.1 < L := fun vb hvb => by
      have := letterAt_range (runTgt_letter (ws := W) A 0 vb hvb); simpa using this.2
    have hE : ((runTgt W E (0 + L)).filter (keepP (newC L NA (fun _ => True)))) = [] := by
      rw [runTgt_zero_add, filter_map_shift_keep]
      simp [keepP]
    rw [List.filter_append, hE, List.append_nil,
      List.filter_congr (p := keepP (newC L NA (fun _ => True))) (q := keepP NA)
        (fun vb hvb => by simp only [keepP, newC_lt (hc vb hvb)])]
    exact h.tgt

end Pad

end SymPlGH.Paper.Section14Record
