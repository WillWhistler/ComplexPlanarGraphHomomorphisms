module

public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# The strands of a state of a compressed expression

The runs of `D⁺` (Section 14.10, 'Runs and ribbons') are found piece by piece: the expansion of a node of the
expressions with no source letters is a **state**, and its runs are **strands**, each with two boundary points, a leg
of a local tensor (a marker) or a letter of its target. `Strands ws c o π`: the boundary points of the expression `c`
whose leaves are numbered from `o` are paired by the involution `π` without fixed points, each point lying on one run
with its partner, and every letter lies on the run of a boundary point. The strands of a leaf, of a juxtaposition, of a
state followed by identities and caps (a closing), and of a state put between identities after cups (a rotation) are
given by the strands of their parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Local

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- Two letters joined in the expression `c` whose leaves are numbered from `o`. -/
def JoinsAt (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) : Prop := ∃ φ, RunJoins ws c o x y φ

/-- Two letters on one run of the expression `c` whose leaves are numbered from `o`. -/
def LinkedAt (c : CExpr S) (o : ℕ) : ℕ × ℕ → ℕ × ℕ → Prop := Relation.EqvGen (JoinsAt ws c o)

/-- A letter of the expression `c` whose leaves are numbered from `o`. -/
def LetterAt (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ e ∈ leavesFrom c o, e.1 = x.1 ∧
    (x ∈ (runSrc ws e.2 e.1).map Prod.fst ∨ x ∈ (runTgt ws e.2 e.1).map Prod.fst)

theorem runLinked_eq (c : CExpr S) : RunLinked ws c = LinkedAt ws c 0 := rfl

theorem runLetter_eq (c : CExpr S) : RunLetter ws c = LetterAt ws c 0 := rfl

variable {ws}

theorem LinkedAt.mono {c d : CExpr S} {o o' : ℕ} (h : ∀ x y, JoinsAt ws c o x y → JoinsAt ws d o' x y)
    {x y : ℕ × ℕ} (hl : LinkedAt ws c o x y) : LinkedAt ws d o' x y := by
  induction hl with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (h a b hab)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem LinkedAt.comp_left {f g : CExpr S} {o : ℕ} {x y : ℕ × ℕ} (h : LinkedAt ws f o x y) :
    LinkedAt ws (.comp f g) o x y :=
  h.mono fun _ _ ⟨φ, hj⟩ => ⟨φ, Or.inl hj⟩

theorem LinkedAt.comp_right {f g : CExpr S} {o : ℕ} {x y : ℕ × ℕ} (h : LinkedAt ws g (o + leafCount f) x y) :
    LinkedAt ws (.comp f g) o x y :=
  h.mono fun _ _ ⟨φ, hj⟩ => ⟨φ, Or.inr (Or.inl hj)⟩

theorem LinkedAt.tensor_left {f g : CExpr S} {o : ℕ} {x y : ℕ × ℕ} (h : LinkedAt ws f o x y) :
    LinkedAt ws (.tensor f g) o x y :=
  h.mono fun _ _ ⟨φ, hj⟩ => ⟨φ, Or.inl hj⟩

theorem LinkedAt.tensor_right {f g : CExpr S} {o : ℕ} {x y : ℕ × ℕ} (h : LinkedAt ws g (o + leafCount f) x y) :
    LinkedAt ws (.tensor f g) o x y :=
  h.mono fun _ _ ⟨φ, hj⟩ => ⟨φ, Or.inr hj⟩

theorem LinkedAt.trans' {c : CExpr S} {o : ℕ} {x y z : ℕ × ℕ} (h₁ : LinkedAt ws c o x y)
    (h₂ : LinkedAt ws c o y z) : LinkedAt ws c o x z := Relation.EqvGen.trans _ _ _ h₁ h₂

theorem LinkedAt.symm' {c : CExpr S} {o : ℕ} {x y : ℕ × ℕ} (h : LinkedAt ws c o x y) : LinkedAt ws c o y x :=
  Relation.EqvGen.symm _ _ h

theorem linkedAt_zip {f g : CExpr S} {o k : ℕ} {x y : ℕ × ℕ} {a b : Bool}
    (hx : (runTgt ws f o)[k]? = some (x, a)) (hy : (runSrc ws g (o + leafCount f))[k]? = some (y, b)) :
    LinkedAt ws (.comp f g) o x y :=
  Relation.EqvGen.rel _ _ ⟨a != b, Or.inr (Or.inr ⟨k, a, b, hx, hy, rfl⟩)⟩

theorem letterAt_comp {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} :
    LetterAt ws (.comp f g) o x ↔ LetterAt ws f o x ∨ LetterAt ws g (o + leafCount f) x := by
  simp only [LetterAt, leavesFrom, List.mem_append]
  constructor
  · rintro ⟨e, he | he, h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, Or.inl he, h⟩
    · exact ⟨e, Or.inr he, h⟩

theorem letterAt_tensor {f g : CExpr S} {o : ℕ} {x : ℕ × ℕ} :
    LetterAt ws (.tensor f g) o x ↔ LetterAt ws f o x ∨ LetterAt ws g (o + leafCount f) x := by
  simp only [LetterAt, leavesFrom, List.mem_append]
  constructor
  · rintro ⟨e, he | he, h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, Or.inl he, h⟩
    · exact ⟨e, Or.inr he, h⟩

/-! ## Leaves, letters and joins lie in the range of the leaves -/

theorem one_le_leafCount : ∀ c : CExpr S, 1 ≤ leafCount c
  | .comp f _ => by have := one_le_leafCount f; simp only [leafCount]; omega
  | .tensor f _ => by have := one_le_leafCount f; simp only [leafCount]; omega
  | .occ _ => le_refl _ | .read _ => le_refl _ | .select _ => le_refl _ | .table _ _ _ => le_refl _
  | .identity _ => le_refl _ | .cup _ => le_refl _ | .cap _ => le_refl _

theorem leavesFrom_range : ∀ (c : CExpr S) (o : ℕ), ∀ e ∈ leavesFrom c o, o ≤ e.1 ∧ e.1 < o + leafCount c
  | .comp f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leavesFrom_range f o e he; simp only [leafCount]; omega
      · have := leavesFrom_range g _ e he; simp only [leafCount]; omega
  | .tensor f g, o, e, he => by
      simp only [leavesFrom, List.mem_append] at he
      rcases he with he | he
      · have := leavesFrom_range f o e he; simp only [leafCount]; omega
      · have := leavesFrom_range g _ e he; simp only [leafCount]; omega
  | .occ _, o, e, he | .read _, o, e, he | .select _, o, e, he | .table _ _ _, o, e, he | .identity _, o, e, he
  | .cup _, o, e, he | .cap _, o, e, he => by
      simp only [leavesFrom, List.mem_singleton] at he; subst he; simp [leafCount]

theorem letterAt_range {c : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : LetterAt ws c o x) :
    o ≤ x.1 ∧ x.1 < o + leafCount c := by
  obtain ⟨e, he, h1, -⟩ := h
  rw [← h1]; exact leavesFrom_range c o e he

theorem lettersAt_mem_fst {o m : ℕ} {b : Bool} {p : (ℕ × ℕ) × Bool} (h : p ∈ lettersAt o m b) : p.1.1 = o := by
  simp only [lettersAt, List.mem_map, List.mem_range] at h
  obtain ⟨i, -, rfl⟩ := h; rfl

theorem runSrc_letter : ∀ (c : CExpr S) (o : ℕ), ∀ p ∈ runSrc ws c o, LetterAt ws c o p.1
  | .comp f g, o, p, hp => letterAt_comp.mpr (Or.inl (runSrc_letter f o p hp))
  | .tensor f g, o, p, hp => by
      simp only [runSrc, List.mem_append] at hp
      rcases hp with hp | hp
      · exact letterAt_tensor.mpr (Or.inl (runSrc_letter f o p hp))
      · exact letterAt_tensor.mpr (Or.inr (runSrc_letter g _ p hp))
  | .occ k, o, p, hp | .read k, o, p, hp | .select k, o, p, hp | .identity k, o, p, hp | .cup k, o, p, hp
  | .cap k, o, p, hp => ⟨_, List.mem_singleton_self _, by
      first
      | exact (lettersAt_mem_fst (by simpa [runSrc] using hp)).symm
      | (simp only [runSrc, List.mem_append, List.mem_reverse] at hp
         rcases hp with hp | hp <;> exact (lettersAt_mem_fst hp).symm), Or.inl (List.mem_map_of_mem hp)⟩
  | .table l s t, o, p, hp => ⟨_, List.mem_singleton_self _, (lettersAt_mem_fst (by simpa [runSrc] using hp)).symm,
      Or.inl (List.mem_map_of_mem hp)⟩

theorem runTgt_letter : ∀ (c : CExpr S) (o : ℕ), ∀ p ∈ runTgt ws c o, LetterAt ws c o p.1
  | .comp f g, o, p, hp => letterAt_comp.mpr (Or.inr (runTgt_letter g _ p hp))
  | .tensor f g, o, p, hp => by
      simp only [runTgt, List.mem_append] at hp
      rcases hp with hp | hp
      · exact letterAt_tensor.mpr (Or.inl (runTgt_letter f o p hp))
      · exact letterAt_tensor.mpr (Or.inr (runTgt_letter g _ p hp))
  | .identity k, o, p, hp => ⟨_, List.mem_singleton_self _,
      (lettersAt_mem_fst (by simpa [runTgt] using hp)).symm, Or.inr (List.mem_map_of_mem hp)⟩
  | .cup k, o, p, hp => ⟨_, List.mem_singleton_self _, by
      simp only [runTgt, List.mem_append, List.mem_reverse] at hp
      rcases hp with hp | hp <;> exact (lettersAt_mem_fst hp).symm, Or.inr (List.mem_map_of_mem hp)⟩
  | .cap k, o, p, hp => by simp [runTgt] at hp
  | .occ k, o, p, hp => ⟨_, List.mem_singleton_self _, by
      simp only [runTgt, List.mem_map, List.mem_range] at hp; obtain ⟨j, -, rfl⟩ := hp; rfl,
      Or.inr (List.mem_map_of_mem hp)⟩
  | .read k, o, p, hp => ⟨_, List.mem_singleton_self _, by
      simp only [runTgt, List.mem_singleton] at hp; subst hp; rfl, Or.inr (List.mem_map_of_mem hp)⟩
  | .select k, o, p, hp => ⟨_, List.mem_singleton_self _, by
      simp only [runTgt, List.mem_map, List.mem_range] at hp; obtain ⟨j, -, rfl⟩ := hp; rfl,
      Or.inr (List.mem_map_of_mem hp)⟩
  | .table l s t, o, p, hp => ⟨_, List.mem_singleton_self _, by
      simp only [runTgt, List.mem_map, List.mem_range] at hp; obtain ⟨j, -, rfl⟩ := hp; rfl,
      Or.inr (List.mem_map_of_mem hp)⟩

theorem joinsAt_range : ∀ (c : CExpr S) (o : ℕ) {x y : ℕ × ℕ}, JoinsAt ws c o x y →
    (o ≤ x.1 ∧ x.1 < o + leafCount c) ∧ (o ≤ y.1 ∧ y.1 < o + leafCount c)
  | .comp f g, o, x, y, ⟨φ, h⟩ => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · have := joinsAt_range f o ⟨φ, h⟩; simp only [leafCount]; omega
      · have := joinsAt_range g _ ⟨φ, h⟩; simp only [leafCount]; omega
      · have h1 := letterAt_range (runTgt_letter f o _ (List.mem_of_getElem? hx))
        have h2 := letterAt_range (runSrc_letter g _ _ (List.mem_of_getElem? hy))
        dsimp only at h1 h2
        simp only [leafCount]; omega
  | .tensor f g, o, x, y, ⟨φ, h⟩ => by
      rcases h with h | h
      · have := joinsAt_range f o ⟨φ, h⟩; simp only [leafCount]; omega
      · have := joinsAt_range g _ ⟨φ, h⟩; simp only [leafCount]; omega
  | .read _, o, x, y, ⟨φ, h⟩ => by obtain ⟨rfl, rfl, -⟩ := h; simp [leafCount]
  | .select _, o, x, y, ⟨φ, h⟩ => by obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .table _ _ _, o, x, y, ⟨φ, h⟩ => by obtain ⟨j, -, rfl, rfl, -⟩ := h; simp [leafCount]
  | .occ _, _, _, _, ⟨_, h⟩ | .identity _, _, _, _, ⟨_, h⟩ | .cup _, _, _, _, ⟨_, h⟩ | .cap _, _, _, _, ⟨_, h⟩ =>
      h.elim

/-! ## Boundary points and strands -/

variable (ws)

/-- **The ends of an expression** whose leaves are numbered from `o`: the source letters of its markers. -/
def endsAt (c : CExpr S) (o : ℕ) : List (ℕ × ℕ) :=
  (leavesFrom c o).filterMap fun e => match e.2 with
    | .table _ s t => if s.2 && t.2 && s == t then some (e.1, 0) else none
    | _ => none

/-- The letters of the target of an expression, in order. -/
def tgtL (c : CExpr S) (o : ℕ) : List (ℕ × ℕ) := (runTgt ws c o).map Prod.fst

/-- **A boundary point** of a state: an end, or a position of its target. -/
inductive BPt
  | e (x : ℕ × ℕ)
  | t (k : ℕ)
  deriving DecidableEq

/-- A boundary point of the expression `c`. -/
def BPt.Valid (c : CExpr S) (o : ℕ) : BPt → Prop
  | .e x => x ∈ endsAt c o
  | .t k => k < (runTgt ws c o).length

/-- The letter of a boundary point. -/
def BPt.letter (c : CExpr S) (o : ℕ) : BPt → ℕ × ℕ
  | .e x => x
  | .t k => (tgtL ws c o).getD k (0, 0)

/-- A boundary point moved on by `d` target positions. -/
def BPt.shift (d : ℕ) : BPt → BPt
  | .e x => .e x
  | .t k => .t (k + d)

/-- **The strands of a state** (Lemma 14.40): the expression `c`, whose leaves are numbered from `o`, has no source
letters; its boundary points are paired by the involution `π` without fixed points, each lying on one run with its
partner; and every letter lies on the run of a boundary point. -/
structure Strands (c : CExpr S) (o : ℕ) (π : BPt → BPt) : Prop where
  src : runSrc ws c o = []
  valid : ∀ b : BPt, b.Valid ws c o → (π b).Valid ws c o
  invol : ∀ b : BPt, b.Valid ws c o → π (π b) = b
  ne : ∀ b : BPt, b.Valid ws c o → π b ≠ b
  link : ∀ b : BPt, b.Valid ws c o → LinkedAt ws c o (b.letter ws c o) ((π b).letter ws c o)
  cover : ∀ x, LetterAt ws c o x → ∃ b : BPt, b.Valid ws c o ∧ LinkedAt ws c o x (b.letter ws c o)

variable {ws}

theorem endsAt_comp (f g : CExpr S) (o : ℕ) : endsAt (.comp f g) o = endsAt f o ++ endsAt g (o + leafCount f) := by
  simp [endsAt, leavesFrom, List.filterMap_append]

theorem endsAt_tensor (f g : CExpr S) (o : ℕ) :
    endsAt (.tensor f g) o = endsAt f o ++ endsAt g (o + leafCount f) := by
  simp [endsAt, leavesFrom, List.filterMap_append]

theorem endsAt_range {c : CExpr S} {o : ℕ} {x : ℕ × ℕ} (h : x ∈ endsAt c o) : o ≤ x.1 ∧ x.1 < o + leafCount c := by
  simp only [endsAt, List.mem_filterMap] at h
  obtain ⟨e, he, hx⟩ := h
  have := leavesFrom_range c o e he
  split at hx
  · split at hx
    · simp only [Option.some.injEq] at hx; subst hx; exact this
    · cases hx
  · cases hx

theorem tgtL_tensor (f g : CExpr S) (o : ℕ) : tgtL ws (.tensor f g) o = tgtL ws f o ++ tgtL ws g (o + leafCount f) := by
  simp [tgtL, runTgt]

theorem tgtL_comp (f g : CExpr S) (o : ℕ) : tgtL ws (.comp f g) o = tgtL ws g (o + leafCount f) := rfl

theorem length_tgtL (c : CExpr S) (o : ℕ) : (tgtL ws c o).length = (runTgt ws c o).length := by simp [tgtL]

/-! ## Juxtaposition -/

section Tensor

/-- The pairing of a juxtaposition: that of the left part on its boundary, that of the right part, moved on, on
the rest. -/
def tensorPi (T o' : ℕ) (πf πg : BPt → BPt) : BPt → BPt
  | .e x => if x.1 < o' then πf (.e x) else (πg (.e x)).shift T
  | .t k => if k < T then πf (.t k) else (πg (.t (k - T))).shift T

variable {f g : CExpr S} {o : ℕ} {πf πg : BPt → BPt}

theorem tensor_valid_iff (b : BPt) : b.Valid ws (.tensor f g) o ↔
    (∃ x, b = .e x ∧ (x ∈ endsAt f o ∨ x ∈ endsAt g (o + leafCount f))) ∨
    (∃ k, b = .t k ∧ k < (runTgt ws f o).length + (runTgt ws g (o + leafCount f)).length) := by
  cases b with
  | e x => simp [BPt.Valid, endsAt_tensor]
  | t k => simp [BPt.Valid, runTgt]

theorem tensor_letter_left {k : ℕ} (hk : k < (runTgt ws f o).length) :
    (BPt.t k).letter ws (.tensor f g) o = (BPt.t k).letter ws f o := by
  simp only [BPt.letter, tgtL_tensor, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [length_tgtL]; exact hk)]

theorem tensor_letter_right (k : ℕ) :
    (BPt.t (k + (runTgt ws f o).length)).letter ws (.tensor f g) o = (BPt.t k).letter ws g (o + leafCount f) := by
  simp only [BPt.letter, tgtL_tensor, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [length_tgtL]; omega), length_tgtL, Nat.add_sub_cancel]

theorem shift_letter_right (b : BPt) (hb : b.Valid ws g (o + leafCount f)) :
    (b.shift (runTgt ws f o).length).letter ws (.tensor f g) o = b.letter ws g (o + leafCount f) := by
  cases b with
  | e x => rfl
  | t k => exact tensor_letter_right k

theorem shift_valid_right (b : BPt) (hb : b.Valid ws g (o + leafCount f)) :
    (b.shift (runTgt ws f o).length).Valid ws (.tensor f g) o := by
  cases b with
  | e x => simp only [BPt.shift, BPt.Valid, endsAt_tensor, List.mem_append]; exact Or.inr hb
  | t k => simp only [BPt.shift, BPt.Valid, runTgt, List.length_append] at hb ⊢; omega

theorem left_letter (b : BPt) (hb : b.Valid ws f o) : b.letter ws (.tensor f g) o = b.letter ws f o := by
  cases b with
  | e x => rfl
  | t k => exact tensor_letter_left hb

theorem left_valid (b : BPt) (hb : b.Valid ws f o) : b.Valid ws (.tensor f g) o := by
  cases b with
  | e x => simp only [BPt.Valid, endsAt_tensor, List.mem_append]; exact Or.inl hb
  | t k => simp only [BPt.Valid, runTgt, List.length_append] at hb ⊢; omega

/-- **The strands of a juxtaposition.** -/
theorem Strands.tensor (hf : Strands ws f o πf) (hg : Strands ws g (o + leafCount f) πg) :
    Strands ws (.tensor f g) o (tensorPi (runTgt ws f o).length (o + leafCount f) πf πg) := by
  set T := (runTgt ws f o).length
  set o' := o + leafCount f
  -- the boundary points of the left part and of the right part
  have hL : ∀ b : BPt, b.Valid ws f o → tensorPi T o' πf πg b = πf b := by
    intro b hb
    cases b with
    | e x =>
      have h : x.1 < o' := (endsAt_range hb).2
      simp [tensorPi, h]
    | t k =>
      have h : k < T := hb
      simp [tensorPi, h]
  have hR : ∀ b : BPt, b.Valid ws g o' → tensorPi T o' πf πg (b.shift T) = (πg b).shift T := by
    intro b hb
    cases b with
    | e x =>
      have h : ¬ x.1 < o' := by have := endsAt_range hb; omega
      simp [BPt.shift, tensorPi, h]
    | t k =>
      have h : ¬ k + T < T := by omega
      simp [BPt.shift, tensorPi, h]
  have hsplit : ∀ b : BPt, b.Valid ws (.tensor f g) o → b.Valid ws f o ∨ ∃ b' : BPt, b'.Valid ws g o' ∧ b = b'.shift T := by
    intro b hb
    rcases (tensor_valid_iff b).mp hb with ⟨x, rfl, hx | hx⟩ | ⟨k, rfl, hk⟩
    · exact Or.inl hx
    · exact Or.inr ⟨.e x, hx, rfl⟩
    · have hk' : k < T + (runTgt ws g o').length := hk
      by_cases h : k < T
      · exact Or.inl h
      · exact Or.inr ⟨.t (k - T), by simp only [BPt.Valid]; omega, by simp only [BPt.shift]; congr 1; omega⟩
  have hshift_inj : ∀ b b' : BPt, b.shift T = b'.shift T → b = b' := by
    intro b b' h
    cases b <;> cases b' <;> simp_all [BPt.shift]
  refine ⟨by simp only [runSrc, hf.src, List.nil_append]; exact hg.src, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_, fun b hb => ?_,
    fun x hx => ?_⟩
  · rcases hsplit b hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb]; exact left_valid _ (hf.valid b hb)
    · rw [hR b' hb']; exact shift_valid_right _ (hg.valid b' hb')
  · rcases hsplit b hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb, hL _ (hf.valid b hb), hf.invol b hb]
    · rw [hR b' hb', hR _ (hg.valid b' hb'), hg.invol b' hb']
  · rcases hsplit b hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb]; exact hf.ne b hb
    · rw [hR b' hb']; exact fun h => hg.ne b' hb' (hshift_inj _ _ h)
  · rcases hsplit b hb with hb | ⟨b', hb', rfl⟩
    · rw [hL b hb, left_letter _ hb, left_letter _ (hf.valid b hb)]; exact (hf.link b hb).tensor_left
    · rw [hR b' hb', shift_letter_right _ hb', shift_letter_right _ (hg.valid b' hb')]
      exact (hg.link b' hb').tensor_right
  · rcases letterAt_tensor.mp hx with hx | hx
    · obtain ⟨b, hb, hl⟩ := hf.cover x hx
      exact ⟨b, left_valid _ hb, by rw [left_letter _ hb]; exact hl.tensor_left⟩
    · obtain ⟨b, hb, hl⟩ := hg.cover x hx
      exact ⟨b.shift T, shift_valid_right _ hb, by rw [shift_letter_right _ hb]; exact hl.tensor_right⟩

end Tensor

/-! ## Identities and caps after a state -/

variable (ws) in
/-- The letters of the source of an expression, in order. -/
def srcLs (c : CExpr S) (o : ℕ) : List (ℕ × ℕ) := (runSrc ws c o).map Prod.fst

theorem length_srcLs (c : CExpr S) (o : ℕ) : (srcLs ws c o).length = (runSrc ws c o).length := by simp [srcLs]

theorem linkedAt_zipL {f g : CExpr S} {o k : ℕ} (h1 : k < (tgtL ws f o).length)
    (h2 : k < (srcLs ws g (o + leafCount f)).length) :
    LinkedAt ws (.comp f g) o ((tgtL ws f o).getD k (0, 0)) ((srcLs ws g (o + leafCount f)).getD k (0, 0)) := by
  rw [length_tgtL] at h1
  rw [length_srcLs] at h2
  obtain ⟨⟨x, a⟩, hx⟩ : ∃ p, (runTgt ws f o)[k]? = some p := ⟨_, List.getElem?_eq_getElem h1⟩
  obtain ⟨⟨y, b⟩, hy⟩ : ∃ p, (runSrc ws g (o + leafCount f))[k]? = some p := ⟨_, List.getElem?_eq_getElem h2⟩
  have e1 : (tgtL ws f o).getD k (0, 0) = x := by simp [tgtL, List.getD_eq_getElem?_getD, hx]
  have e2 : (srcLs ws g (o + leafCount f)).getD k (0, 0) = y := by simp [srcLs, List.getD_eq_getElem?_getD, hy]
  rw [e1, e2]
  exact linkedAt_zip hx hy

variable (ws) in
/-- **A piece of identities**: no joins, no ends, its source and target letters the same, each once, and no other
letters. -/
structure PassPiece (A : CExpr S) (o : ℕ) : Prop where
  noJoin : ∀ x y, ¬ JoinsAt ws A o x y
  noEnds : endsAt A o = []
  same : srcLs ws A o = tgtL ws A o
  nodup : (tgtL ws A o).Nodup
  letters : ∀ x, LetterAt ws A o x → x ∈ tgtL ws A o

theorem passPiece_identity (w : ℕ × Bool) (o : ℕ) : PassPiece ws (CExpr.identity (S := S) w) o := by
  refine ⟨fun x y h => ?_, by simp [endsAt, leavesFrom], rfl, ?_, fun x hx => ?_⟩
  · obtain ⟨_, h⟩ := h; exact h
  · simp only [tgtL, runTgt, lettersAt, List.map_map]
    exact List.Nodup.map (fun i j h => by simpa using h) List.nodup_range
  · obtain ⟨e, he, -, hx⟩ := hx
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp only [runSrc, runTgt, or_self] at hx
    exact hx

theorem PassPiece.tensor {A B : CExpr S} {o : ℕ} (hA : PassPiece ws A o) (hB : PassPiece ws B (o + leafCount A)) :
    PassPiece ws (.tensor A B) o := by
  refine ⟨fun x y ⟨φ, h⟩ => ?_, by rw [endsAt_tensor, hA.noEnds, hB.noEnds]; rfl, ?_, ?_, fun x hx => ?_⟩
  · rcases h with h | h
    · exact hA.noJoin x y ⟨φ, h⟩
    · exact hB.noJoin x y ⟨φ, h⟩
  · simp only [srcLs, tgtL, runSrc, runTgt, List.map_append]
    exact congrArg₂ (· ++ ·) hA.same hB.same
  · rw [tgtL_tensor, List.nodup_append]
    refine ⟨hA.nodup, hB.nodup, fun a ha b hb hab => ?_⟩
    subst hab
    simp only [tgtL, List.mem_map] at ha hb
    obtain ⟨p, hp, rfl⟩ := ha
    obtain ⟨p', hp', e⟩ := hb
    have h1 := letterAt_range (runTgt_letter A o p hp)
    have h2 := letterAt_range (runTgt_letter B _ p' hp')
    rw [e] at h2
    omega
  · rw [tgtL_tensor, List.mem_append]
    rcases letterAt_tensor.mp hx with hx | hx
    · exact Or.inl (hA.letters x hx)
    · exact Or.inr (hB.letters x hx)

/-! ## A closing: a cap after a state -/

section Glue

theorem tgtL_letter {c : CExpr S} {o k : ℕ} (hk : k < (tgtL ws c o).length) :
    LetterAt ws c o ((tgtL ws c o).getD k (0, 0)) := by
  rw [length_tgtL] at hk
  have h := runTgt_letter c o _ (List.getElem_mem hk)
  simpa [tgtL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h

/-- The target position of the state below a position of the target after a cap at `a` of `2L` letters. -/
def gSig (a L i : ℕ) : ℕ := if i < a then i else i + 2 * L

/-- The position of the target after the cap above a position of the state outside the cap. -/
def gInv (a L k : ℕ) : ℕ := if k < a then k else k - 2 * L

/-- The position that the cap joins to a position of its source. -/
def gMir (a L k : ℕ) : ℕ := 2 * a + 2 * L - 1 - k

/-- A boundary point of the closed state, seen in the state. -/
def liftG (a L : ℕ) : BPt → BPt
  | .e y => .e y
  | .t i => .t (gSig a L i)

/-- A boundary point of the state outside the cap, seen after the closing. -/
def gConv (a L : ℕ) : BPt → BPt
  | .e y => .e y
  | .t k => .t (gInv a L k)

/-- Across the cap: a position of the cap goes on to the partner of the position the cap joins it to. -/
def stepG (a L : ℕ) (π : BPt → BPt) : BPt → BPt
  | .e y => .e y
  | .t k => if a ≤ k ∧ k < a + 2 * L then π (.t (gMir a L k)) else .t k

/-- **The pairing after a closing.** -/
def gluePi (a L : ℕ) (π : BPt → BPt) (u : BPt) : BPt := gConv a L (stepG a L π (π (liftG a L u)))

/-- A boundary point off the cap. -/
def OffCap (a L : ℕ) : BPt → Prop
  | .e _ => True
  | .t k => ¬ (a ≤ k ∧ k < a + 2 * L)

theorem stepG_off {a L : ℕ} {π : BPt → BPt} {v : BPt} (h : OffCap a L v) : stepG a L π v = v := by
  cases v with
  | e y => rfl
  | t k => simp only [stepG]; exact if_neg h

theorem liftG_gConv {a L : ℕ} {v : BPt} (h : OffCap a L v) : liftG a L (gConv a L v) = v := by
  cases v with
  | e y => rfl
  | t k =>
    simp only [OffCap] at h
    simp only [gConv, liftG, gInv, gSig]
    split_ifs <;> first | rfl | (congr 1; omega) | omega

theorem gConv_liftG (a L : ℕ) (u : BPt) : gConv a L (liftG a L u) = u := by
  cases u with
  | e y => rfl
  | t i => simp only [liftG, gConv, gSig, gInv]; split_ifs <;> first | rfl | (congr 1; omega) | omega

theorem offCap_liftG (a L : ℕ) (u : BPt) : OffCap a L (liftG a L u) := by
  cases u with
  | e y => trivial
  | t i => simp only [liftG, OffCap, gSig]; split_ifs <;> omega

variable {x A B : CExpr S} {w : ℕ × Bool} {o : ℕ} {π : BPt → BPt}

/-- The letters of the source of a cap. -/
theorem srcLs_cap (w : ℕ × Bool) (o j : ℕ) (hj : j < 2 * (portWordAt ws w).length) :
    (srcLs ws (CExpr.cap (S := S) w) o).getD j (0, 0) =
      (o, if j < (portWordAt ws w).length then (portWordAt ws w).length - 1 - j
        else j - (portWordAt ws w).length) := by
  simp only [srcLs, runSrc, lettersAt, List.map_append, List.map_reverse, List.map_map]
  generalize (portWordAt ws w).length = L at hj ⊢
  by_cases h : j < L
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_reverse]
    simp [h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [h]

/-- **The strands of a closing**: a state `x` followed by a piece `M` with no ends whose source is the letters `SA`,
then the `2L` letters `C` of a cap (the letter `j` and the letter `2L - 1 - j` the same), then the letters `SB`, and
whose target is `SA SB`; no strand of the state has both its points on the cap. -/
theorem Strands.glueM {M : CExpr S} {SA C SB : List (ℕ × ℕ)} {L : ℕ} (hx : Strands ws x o π)
    (hMe : endsAt M (o + leafCount x) = [])
    (hMs : srcLs ws M (o + leafCount x) = SA ++ C ++ SB) (hMt : tgtL ws M (o + leafCount x) = SA ++ SB)
    (hCl : C.length = 2 * L) (hCm : ∀ j < 2 * L, C.getD j (0, 0) = C.getD (2 * L - 1 - j) (0, 0))
    (hMl : ∀ y, LetterAt ws M (o + leafCount x) y → y ∈ srcLs ws M (o + leafCount x) ∨ y ∈ tgtL ws M (o + leafCount x))
    (hlen : (runTgt ws x o).length = SA.length + 2 * L + SB.length)
    (hcap : ∀ k, SA.length ≤ k → k < SA.length + 2 * L → OffCap SA.length L (π (.t k))) :
    Strands ws (.comp x M) o (gluePi SA.length L π) := by
  set o₁ := o + leafCount x
  set a := SA.length
  set nB := SB.length
  have hlenM : (srcLs ws M o₁).length = a + 2 * L + nB := by
    rw [hMs]; simp only [List.length_append, hCl]; rfl
  have hlx : (tgtL ws x o).length = a + 2 * L + nB := by rw [length_tgtL]; exact hlen
  have hends : endsAt (.comp x M) o = endsAt x o := by rw [endsAt_comp, hMe, List.append_nil]
  have hT : (runTgt ws (.comp x M) o).length = a + nB := by
    rw [← length_tgtL, tgtL_comp, hMt, List.length_append]
  have hzip : ∀ k < a + 2 * L + nB, LinkedAt ws (.comp x M) o ((tgtL ws x o).getD k (0, 0))
      ((srcLs ws M o₁).getD k (0, 0)) := by
    have hlenM' : (srcLs ws M (o + leafCount x)).length = a + 2 * L + nB := hlenM
    exact fun k hk => linkedAt_zipL (by omega) (by omega)
  have hsrcA : ∀ i < a, (srcLs ws M o₁).getD i (0, 0) = (tgtL ws M o₁).getD i (0, 0) := by
    intro i hi
    rw [hMs, hMt, List.append_assoc, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
  have hsrcB : ∀ i, a ≤ i → i < a + nB →
      (srcLs ws M o₁).getD (i + 2 * L) (0, 0) = (tgtL ws M o₁).getD i (0, 0) := by
    intro i h1 h2
    rw [hMs, hMt, List.getD_append_right _ _ _ _ (by simp only [List.length_append, hCl]; omega),
      List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.length_append, hCl]
    congr 1; omega
  have hsrcC : ∀ j < 2 * L, (srcLs ws M o₁).getD (a + j) (0, 0) = C.getD j (0, 0) := by
    intro j hj
    rw [hMs, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by omega)]
  have hvalid_iff : ∀ u : BPt, u.Valid ws (.comp x M) o ↔
      (u.Valid ws x o ∧ ∃ y, u = .e y) ∨ ∃ i, u = .t i ∧ i < a + nB := by
    intro u
    cases u with
    | e y => simp [BPt.Valid, hends]
    | t i => simp [BPt.Valid, hT]
  have hlift_valid : ∀ u : BPt, u.Valid ws (.comp x M) o → (liftG a L u).Valid ws x o := by
    intro u hu
    rcases (hvalid_iff u).mp hu with ⟨hv, y, rfl⟩ | ⟨i, rfl, hi⟩
    · exact hv
    · simp only [liftG, BPt.Valid, gSig, ← length_tgtL, hlx]; split_ifs <;> omega
  have hconv_valid : ∀ v : BPt, v.Valid ws x o → OffCap a L v → (gConv a L v).Valid ws (.comp x M) o := by
    intro v hv hoff
    cases v with
    | e y => simp only [gConv]; rw [hvalid_iff]; exact Or.inl ⟨hv, y, rfl⟩
    | t k =>
      simp only [BPt.Valid, ← length_tgtL, hlx] at hv
      simp only [OffCap] at hoff
      simp only [gConv]; rw [hvalid_iff]
      exact Or.inr ⟨_, rfl, by simp only [gInv]; split_ifs <;> omega⟩
  have hmir_valid : ∀ k, a ≤ k → k < a + 2 * L → (BPt.t (gMir a L k)).Valid ws x o := by
    intro k h1 h2
    simp only [BPt.Valid, ← length_tgtL, hlx, gMir]; omega
  have hstep : ∀ v : BPt, v.Valid ws x o →
      (stepG a L π v).Valid ws x o ∧ OffCap a L (stepG a L π v) := by
    intro v hv
    cases v with
    | e y => exact ⟨hv, trivial⟩
    | t k =>
      by_cases hc : a ≤ k ∧ k < a + 2 * L
      · rw [show stepG a L π (BPt.t k) = π (BPt.t (gMir a L k)) from if_pos hc]
        exact ⟨hx.valid _ (hmir_valid k hc.1 hc.2),
          hcap _ (by simp only [gMir]; omega) (by simp only [gMir]; omega)⟩
      · rw [show stepG a L π (BPt.t k) = BPt.t k from if_neg hc]; exact ⟨hv, hc⟩
  have hlift_link : ∀ u : BPt, u.Valid ws (.comp x M) o →
      LinkedAt ws (.comp x M) o (u.letter ws (.comp x M) o) ((liftG a L u).letter ws x o) := by
    intro u hu
    rcases (hvalid_iff u).mp hu with ⟨-, y, rfl⟩ | ⟨i, rfl, hi⟩
    · exact Relation.EqvGen.refl _
    · simp only [liftG, BPt.letter, tgtL_comp, gSig]
      split_ifs with h
      · rw [← hsrcA i h]; exact (hzip i (by omega)).symm'
      · rw [← hsrcB i (by omega) hi]; exact (hzip (i + 2 * L) (by omega)).symm'
  have hcap_link : ∀ k, a ≤ k → k < a + 2 * L → LinkedAt ws (.comp x M) o ((BPt.t k).letter ws x o)
      ((BPt.t (gMir a L k)).letter ws x o) := by
    intro k h1 h2
    simp only [BPt.letter]
    have e1 := hsrcC (k - a) (by omega)
    have e2 := hsrcC (gMir a L k - a) (by simp only [gMir]; omega)
    rw [show a + (k - a) = k by omega] at e1
    rw [show a + (gMir a L k - a) = gMir a L k by simp only [gMir]; omega] at e2
    have e3 : (srcLs ws M o₁).getD k (0, 0) = (srcLs ws M o₁).getD (gMir a L k) (0, 0) := by
      rw [e1, e2, hCm (k - a) (by omega)]; simp only [gMir]; congr 1; omega
    exact (hzip k (by omega)).trans' (by rw [e3]; exact (hzip _ (by simp only [gMir]; omega)).symm')
  have hconv_link : ∀ v : BPt, v.Valid ws x o → OffCap a L v →
      LinkedAt ws (.comp x M) o (v.letter ws x o) ((gConv a L v).letter ws (.comp x M) o) := by
    intro v hv hoff
    have h := hlift_link _ (hconv_valid v hv hoff)
    rw [liftG_gConv hoff] at h
    exact h.symm'
  have hstep_link : ∀ v : BPt, v.Valid ws x o →
      LinkedAt ws (.comp x M) o (v.letter ws x o) ((stepG a L π v).letter ws x o) := by
    intro v hv
    cases v with
    | e y => exact Relation.EqvGen.refl _
    | t k =>
      by_cases hc : a ≤ k ∧ k < a + 2 * L
      · rw [show stepG a L π (BPt.t k) = π (BPt.t (gMir a L k)) from if_pos hc]
        exact (hcap_link k hc.1 hc.2).trans' (hx.link _ (hmir_valid k hc.1 hc.2)).comp_left
      · rw [show stepG a L π (BPt.t k) = BPt.t k from if_neg hc]; exact Relation.EqvGen.refl _
  have hxcov : ∀ y, LetterAt ws x o y → ∃ u : BPt, u.Valid ws (.comp x M) o ∧
      LinkedAt ws (.comp x M) o y (u.letter ws (.comp x M) o) := by
    intro y hy
    obtain ⟨b, hb, hl⟩ := hx.cover y hy
    by_cases hoff : OffCap a L b
    · exact ⟨_, hconv_valid b hb hoff, hl.comp_left.trans' (hconv_link b hb hoff)⟩
    · cases b with
      | e z => exact absurd trivial hoff
      | t k =>
        simp only [OffCap, not_not] at hoff
        have h1 := hcap k hoff.1 hoff.2
        have h2 := hx.valid _ hb
        exact ⟨_, hconv_valid _ h2 h1, hl.comp_left.trans' ((hx.link _ hb).comp_left.trans' (hconv_link _ h2 h1))⟩
  have htgt_pt : ∀ i < a + nB, LinkedAt ws (.comp x M) o ((tgtL ws M o₁).getD i (0, 0))
      ((BPt.t i).letter ws (.comp x M) o) := fun i _ => Relation.EqvGen.refl _
  refine ⟨by simp only [runSrc]; exact hx.src, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun y hy => ?_⟩
  · have h1 := hx.valid _ (hlift_valid u hu)
    exact hconv_valid _ (hstep _ h1).1 (hstep _ h1).2
  · have hl := hlift_valid u hu
    have hv := hx.valid _ hl
    obtain ⟨hs1, hs2⟩ := hstep _ hv
    have hinv := hx.invol _ hl
    simp only [gluePi]
    rw [liftG_gConv hs2]
    cases hvv : π (liftG a L u) with
    | e y =>
      rw [show stepG a L π (BPt.e y) = BPt.e y from rfl, ← hvv, hinv, stepG_off (offCap_liftG a L u),
        gConv_liftG]
    | t k =>
      by_cases hc : a ≤ k ∧ k < a + 2 * L
      · rw [show stepG a L π (BPt.t k) = π (BPt.t (gMir a L k)) from if_pos hc,
          hx.invol _ (hmir_valid k hc.1 hc.2)]
        have hc' : a ≤ gMir a L k ∧ gMir a L k < a + 2 * L := by simp only [gMir]; omega
        rw [show stepG a L π (BPt.t (gMir a L k)) = π (BPt.t (gMir a L (gMir a L k))) from if_pos hc',
          show gMir a L (gMir a L k) = k by simp only [gMir]; omega, ← hvv, hinv, gConv_liftG]
      · rw [show stepG a L π (BPt.t k) = BPt.t k from if_neg hc, ← hvv, hinv, stepG_off (offCap_liftG a L u),
          gConv_liftG]
  · intro heq
    have hl := hlift_valid u hu
    have hv := hx.valid _ hl
    obtain ⟨hs1, hs2⟩ := hstep _ hv
    have h2 : stepG a L π (π (liftG a L u)) = liftG a L u := by
      have := congrArg (liftG a L) heq
      simp only [gluePi] at this
      rwa [liftG_gConv hs2] at this
    cases hvv : π (liftG a L u) with
    | e y =>
      rw [hvv] at h2
      exact hx.ne _ hl (by rw [hvv]; exact h2)
    | t k =>
      by_cases hc : a ≤ k ∧ k < a + 2 * L
      · rw [hvv, show stepG a L π (BPt.t k) = π (BPt.t (gMir a L k)) from if_pos hc] at h2
        have hk : (BPt.t k).Valid ws x o := by rw [← hvv]; exact hv
        have h3 : π (BPt.t k) = liftG a L u := by rw [← hvv, hx.invol _ hl]
        have h4 : BPt.t (gMir a L k) = BPt.t k := by
          rw [← hx.invol _ (hmir_valid k hc.1 hc.2), h2, ← h3, hx.invol _ hk]
        simp only [BPt.t.injEq, gMir] at h4; omega
      · rw [hvv, show stepG a L π (BPt.t k) = BPt.t k from if_neg hc] at h2
        exact hx.ne _ hl (by rw [hvv, h2])
  · have hl := hlift_valid u hu
    have hv := hx.valid _ hl
    obtain ⟨hs1, hs2⟩ := hstep _ hv
    exact (hlift_link u hu).trans' ((hx.link _ hl).comp_left.trans' ((hstep_link _ hv).trans'
      (hconv_link _ hs1 hs2)))
  · rcases letterAt_comp.mp hy with hy | hy
    · exact hxcov y hy
    · rcases hMl y hy with hm | hm
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        rw [← List.getD_eq_getElem _ (0, 0) hk]
        rw [hlenM] at hk
        by_cases h1 : k < a
        · exact ⟨.t k, (hvalid_iff _).mpr (Or.inr ⟨k, rfl, by omega⟩), by rw [hsrcA k h1]; exact htgt_pt k (by omega)⟩
        · by_cases h2 : k < a + 2 * L
          · obtain ⟨u, hu, hl⟩ := hxcov _ (tgtL_letter (show k < (tgtL ws x o).length by omega))
            exact ⟨u, hu, (hzip k hk).symm'.trans' hl⟩
          · have e := hsrcB (k - 2 * L) (by omega) (by omega)
            rw [show k - 2 * L + 2 * L = k by omega] at e
            exact ⟨.t (k - 2 * L), (hvalid_iff _).mpr (Or.inr ⟨_, rfl, by omega⟩),
              by rw [e]; exact htgt_pt _ (by omega)⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        rw [← List.getD_eq_getElem _ (0, 0) hk]
        have hk' : k < a + nB := by rw [hMt, List.length_append] at hk; exact hk
        exact ⟨.t k, (hvalid_iff _).mpr (Or.inr ⟨k, rfl, hk'⟩), htgt_pt k hk'⟩

/-- The letters of a cap read at the mirror position are the same. -/
theorem srcLs_cap_mirror (w : ℕ × Bool) (o : ℕ) : ∀ j < 2 * (portWordAt ws w).length,
    (srcLs ws (CExpr.cap (S := S) w) o).getD j (0, 0) =
      (srcLs ws (CExpr.cap (S := S) w) o).getD (2 * (portWordAt ws w).length - 1 - j) (0, 0) := by
  intro j hj
  rw [srcLs_cap w o j hj, srcLs_cap w o _ (by omega)]
  congr 1
  by_cases h : j < (portWordAt ws w).length
  · have h' : ¬ (2 * (portWordAt ws w).length - 1 - j < (portWordAt ws w).length) := by omega
    simp only [h, h', if_true, if_false]; omega
  · have h' : 2 * (portWordAt ws w).length - 1 - j < (portWordAt ws w).length := by omega
    simp only [h, h', if_true, if_false]; omega

theorem length_srcLs_cap (w : ℕ × Bool) (o : ℕ) :
    (srcLs ws (CExpr.cap (S := S) w) o).length = 2 * (portWordAt ws w).length := by
  simp [srcLs, runSrc, lettersAt]; omega

theorem letterAt_cap {w : ℕ × Bool} {o : ℕ} {y : ℕ × ℕ} (h : LetterAt ws (CExpr.cap (S := S) w) o y) :
    y ∈ srcLs ws (CExpr.cap (S := S) w) o := by
  obtain ⟨e, he, -, hy⟩ := h
  simp only [leavesFrom, List.mem_singleton] at he
  subst he
  simpa [runTgt, srcLs] using hy

/-- **The strands of a closing** at the position `a`: identities, a cap on `2L` letters and identities. -/
theorem Strands.glue (hx : Strands ws x o π) (hA : PassPiece ws A (o + leafCount x))
    (hB : PassPiece ws B (o + leafCount x + leafCount A + 1))
    (hlen : (runTgt ws x o).length = (tgtL ws A (o + leafCount x)).length + 2 * (portWordAt ws w).length +
      (tgtL ws B (o + leafCount x + leafCount A + 1)).length)
    (hcap : ∀ k, (tgtL ws A (o + leafCount x)).length ≤ k →
      k < (tgtL ws A (o + leafCount x)).length + 2 * (portWordAt ws w).length →
      OffCap (tgtL ws A (o + leafCount x)).length (portWordAt ws w).length (π (.t k))) :
    Strands ws (.comp x (.tensor A (.tensor (.cap w) B))) o
      (gluePi (tgtL ws A (o + leafCount x)).length (portWordAt ws w).length π) := by
  set o₁ := o + leafCount x
  set oc := o₁ + leafCount A
  refine hx.glueM (SA := tgtL ws A o₁) (C := srcLs ws (CExpr.cap (S := S) w) oc) (SB := tgtL ws B (oc + 1))
    ?_ ?_ ?_ (length_srcLs_cap w oc) (srcLs_cap_mirror w oc) ?_ hlen hcap
  · have e : endsAt (CExpr.tensor A (CExpr.tensor (CExpr.cap (S := S) w) B)) o₁ =
        endsAt A o₁ ++ (endsAt (CExpr.cap (S := S) w) oc ++ endsAt B (oc + 1)) := by
      simp only [endsAt_tensor]; rfl
    rw [e, hA.noEnds, hB.noEnds]; rfl
  · have e : srcLs ws (CExpr.tensor A (CExpr.tensor (CExpr.cap (S := S) w) B)) o₁ =
        srcLs ws A o₁ ++ (srcLs ws (CExpr.cap (S := S) w) oc ++ srcLs ws B (oc + 1)) := by
      simp [srcLs, runSrc, leafCount, oc]
    rw [e, hA.same, hB.same, List.append_assoc]
  · simp only [tgtL, runTgt, List.map_append, List.nil_append, List.map_nil]; rfl
  · intro y hy
    have e : srcLs ws (CExpr.tensor A (CExpr.tensor (CExpr.cap (S := S) w) B)) o₁ =
        srcLs ws A o₁ ++ (srcLs ws (CExpr.cap (S := S) w) oc ++ srcLs ws B (oc + 1)) := by
      simp [srcLs, runSrc, leafCount, oc]
    left
    rw [e]
    rcases letterAt_tensor.mp hy with hy | hy
    · exact List.mem_append_left _ (by rw [hA.same]; exact hA.letters y hy)
    · rcases letterAt_tensor.mp hy with hy | hy
      · exact List.mem_append_right _ (List.mem_append_left _ (letterAt_cap hy))
      · exact List.mem_append_right _ (List.mem_append_right _ (by rw [hB.same]; exact hB.letters y hy))

/-- **The strands of a closing** at the first position: a cap on `2L` letters, then identities. -/
theorem Strands.glue0 (hx : Strands ws x o π) (hB : PassPiece ws B (o + leafCount x + 1))
    (hlen : (runTgt ws x o).length = 2 * (portWordAt ws w).length + (tgtL ws B (o + leafCount x + 1)).length)
    (hcap : ∀ k, k < 2 * (portWordAt ws w).length → OffCap 0 (portWordAt ws w).length (π (.t k))) :
    Strands ws (.comp x (.tensor (.cap w) B)) o (gluePi 0 (portWordAt ws w).length π) := by
  set o₁ := o + leafCount x
  refine hx.glueM (SA := []) (C := srcLs ws (CExpr.cap (S := S) w) o₁) (SB := tgtL ws B (o₁ + 1))
    ?_ ?_ ?_ (length_srcLs_cap w o₁) (srcLs_cap_mirror w o₁) ?_ (by simpa using hlen)
    (fun k _ hk => hcap k (by simpa using hk))
  · have e : endsAt (CExpr.tensor (CExpr.cap (S := S) w) B) o₁ = endsAt (CExpr.cap (S := S) w) o₁ ++
        endsAt B (o₁ + 1) := endsAt_tensor _ _ _
    rw [e, hB.noEnds]; rfl
  · rw [show srcLs ws (CExpr.tensor (CExpr.cap (S := S) w) B) o₁ =
        srcLs ws (CExpr.cap (S := S) w) o₁ ++ srcLs ws B (o₁ + 1) by simp only [srcLs, runSrc, List.map_append]; rfl,
      hB.same, List.nil_append]
  · simp only [tgtL, runTgt, List.map_append, List.nil_append, List.map_nil]; rfl
  · intro y hy
    left
    rw [show srcLs ws (CExpr.tensor (CExpr.cap (S := S) w) B) o₁ =
        srcLs ws (CExpr.cap (S := S) w) o₁ ++ srcLs ws B (o₁ + 1) by simp only [srcLs, runSrc, List.map_append]; rfl]
    rcases letterAt_tensor.mp hy with hy | hy
    · exact List.mem_append_left _ (letterAt_cap hy)
    · refine List.mem_append_right _ ?_
      rw [hB.same]
      exact hB.letters y hy

end Glue

/-! ## A rotation: a state put between identities after a state -/

section Insert

/-- A boundary point of the outer state, after the inner state of `m` target letters is put at its position `a`. -/
def insS (a m : ℕ) : BPt → BPt
  | .e x => .e x
  | .t k => .t (if k < a then k else k + m)

/-- **The pairing after an insertion**: the outer state `s` and the inner state of `m` target letters put at the
position `a` (its ends from the leaf `oN` on). -/
def insPi (a m oN : ℕ) (πs πy : BPt → BPt) : BPt → BPt
  | .e x => if x.1 < oN then insS a m (πs (.e x)) else (πy (.e x)).shift a
  | .t i => if i < a then insS a m (πs (.t i)) else if i < a + m then (πy (.t (i - a))).shift a
      else insS a m (πs (.t (i - m)))

variable {s A y B : CExpr S} {o : ℕ} {πs πy : BPt → BPt}

/-- **The strands of an insertion**: a state `s` followed by identities, a state `y` and identities. -/
theorem Strands.insert (hs : Strands ws s o πs) (hA : PassPiece ws A (o + leafCount s))
    (hy : Strands ws y (o + leafCount s + leafCount A) πy)
    (hB : PassPiece ws B (o + leafCount s + leafCount A + leafCount y))
    (hlen : (runTgt ws s o).length = (tgtL ws A (o + leafCount s)).length +
      (tgtL ws B (o + leafCount s + leafCount A + leafCount y)).length) :
    Strands ws (.comp s (.tensor A (.tensor y B))) o
      (insPi (tgtL ws A (o + leafCount s)).length (runTgt ws y (o + leafCount s + leafCount A)).length
        (o + leafCount s) πs πy) := by
  set oN := o + leafCount s
  set oy := oN + leafCount A
  set oB := oy + leafCount y
  set a := (tgtL ws A oN).length
  set m := (runTgt ws y oy).length
  set b := (tgtL ws B oB).length
  set N := CExpr.tensor A (CExpr.tensor y B)
  have hsrcN : srcLs ws N oN = srcLs ws A oN ++ srcLs ws B oB := by
    have e : srcLs ws N oN = srcLs ws A oN ++ (srcLs ws y oy ++ srcLs ws B oB) := by
      simp only [N, srcLs, runSrc, List.map_append]; rfl
    rw [e, show srcLs ws y oy = [] by simp [srcLs, hy.src], List.nil_append]
  have htgtN : tgtL ws N oN = tgtL ws A oN ++ (tgtL ws y oy ++ tgtL ws B oB) := by
    simp only [N, tgtL, runTgt, List.map_append]; rfl
  have hendsN : endsAt N oN = endsAt y oy := by
    have e : endsAt N oN = endsAt A oN ++ (endsAt y oy ++ endsAt B oB) := by
      simp only [N, endsAt_tensor]; rfl
    rw [e, hA.noEnds, hB.noEnds, List.nil_append, List.append_nil]
  have hends : endsAt (.comp s N) o = endsAt s o ++ endsAt y oy := by rw [endsAt_comp, hendsN]
  have hlm : (tgtL ws y oy).length = m := length_tgtL _ _
  have hT : (runTgt ws (.comp s N) o).length = a + m + b := by
    rw [← length_tgtL, tgtL_comp, htgtN]; simp only [List.length_append, hlm]; omega
  have hls : (tgtL ws s o).length = a + b := by rw [length_tgtL]; exact hlen
  have hlenN : (srcLs ws N oN).length = a + b := by
    rw [hsrcN, List.length_append, hA.same, hB.same]
  have hzip : ∀ k < a + b, LinkedAt ws (.comp s N) o ((tgtL ws s o).getD k (0, 0))
      ((srcLs ws N oN).getD k (0, 0)) := by
    have hlenN' : (srcLs ws N (o + leafCount s)).length = a + b := hlenN
    exact fun k hk => linkedAt_zipL (by omega) (by omega)
  -- the boundary points of the two states in the composite
  have hS : ∀ c : BPt, c.Valid ws s o → insPi a m oN πs πy (insS a m c) = insS a m (πs c) := by
    intro c hc
    cases c with
    | e x =>
      have h : x.1 < oN := (endsAt_range hc).2
      simp [insS, insPi, h]
    | t k =>
      by_cases h : k < a
      · simp [insS, insPi, h]
      · have h1 : ¬ k + m < a := by omega
        have h2 : ¬ k + m < a + m := by omega
        simp [insS, insPi, h, h1, h2]
  have hY : ∀ c : BPt, c.Valid ws y oy → insPi a m oN πs πy (c.shift a) = (πy c).shift a := by
    intro c hc
    cases c with
    | e x =>
      have h : ¬ x.1 < oN := by have := endsAt_range hc; omega
      simp [BPt.shift, insPi, h]
    | t j =>
      have hj : j < m := hc
      have h1 : ¬ j + a < a := by omega
      have h2 : j + a < a + m := by omega
      simp [BPt.shift, insPi, h1, h2]
  have hvS : ∀ c : BPt, c.Valid ws s o → (insS a m c).Valid ws (.comp s N) o := by
    intro c hc
    cases c with
    | e x => simp only [insS, BPt.Valid, hends, List.mem_append]; exact Or.inl hc
    | t k =>
      simp only [BPt.Valid, ← length_tgtL, hls] at hc
      simp only [insS, BPt.Valid, hT]; split_ifs <;> omega
  have hvY : ∀ c : BPt, c.Valid ws y oy → (c.shift a).Valid ws (.comp s N) o := by
    intro c hc
    cases c with
    | e x => simp only [BPt.shift, BPt.Valid, hends, List.mem_append]; exact Or.inr hc
    | t j => simp only [BPt.shift, BPt.Valid, hT]; have : j < m := hc; omega
  have hsplit : ∀ u : BPt, u.Valid ws (.comp s N) o →
      (∃ c : BPt, c.Valid ws s o ∧ u = insS a m c) ∨ ∃ c : BPt, c.Valid ws y oy ∧ u = c.shift a := by
    intro u hu
    cases u with
    | e x =>
      simp only [BPt.Valid, hends, List.mem_append] at hu
      rcases hu with hu | hu
      · exact Or.inl ⟨.e x, hu, rfl⟩
      · exact Or.inr ⟨.e x, hu, rfl⟩
    | t i =>
      simp only [BPt.Valid, hT] at hu
      by_cases h1 : i < a
      · exact Or.inl ⟨.t i, by simp only [BPt.Valid, ← length_tgtL, hls]; omega, by simp [insS, h1]⟩
      · by_cases h2 : i < a + m
        · exact Or.inr ⟨.t (i - a), show i - a < m by omega, by simp only [BPt.shift]; congr 1; omega⟩
        · refine Or.inl ⟨.t (i - m), by simp only [BPt.Valid, ← length_tgtL, hls]; omega, ?_⟩
          simp only [insS, show ¬ i - m < a by omega, if_false]; congr 1; omega
  have hinjS : ∀ c c' : BPt, insS a m c = insS a m c' → c = c' := by
    intro c c' h
    cases c <;> cases c' <;> simp only [insS, BPt.e.injEq, BPt.t.injEq, reduceCtorEq] at h ⊢ <;>
      first | exact h | (split_ifs at h <;> omega)
  have hinjY : ∀ c c' : BPt, c.shift a = c'.shift a → c = c' := by
    intro c c' h
    cases c <;> cases c' <;> simp_all [BPt.shift]
  have hlS : ∀ c : BPt, c.Valid ws s o →
      LinkedAt ws (.comp s N) o ((insS a m c).letter ws (.comp s N) o) (c.letter ws s o) := by
    intro c hc
    cases c with
    | e x => exact Relation.EqvGen.refl _
    | t k =>
      simp only [BPt.Valid, ← length_tgtL, hls] at hc
      simp only [insS, BPt.letter, tgtL_comp]
      split_ifs with h
      · have e : (srcLs ws N oN).getD k (0, 0) = (tgtL ws N oN).getD k (0, 0) := by
          rw [hsrcN, htgtN, List.getD_append _ _ _ _ (by rw [hA.same]; omega),
            List.getD_append _ _ _ _ (by omega), hA.same]
        rw [← e]; exact (hzip k hc).symm'
      · have e : (srcLs ws N oN).getD k (0, 0) = (tgtL ws N oN).getD (k + m) (0, 0) := by
          rw [hsrcN, htgtN, List.getD_append_right _ _ _ _ (by rw [hA.same]; omega),
            List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by rw [hlm]; omega),
            hA.same, hB.same, hlm]
          congr 1; omega
        rw [← e]; exact (hzip k hc).symm'
  have hlY : ∀ c : BPt, c.Valid ws y oy →
      (c.shift a).letter ws (.comp s N) o = c.letter ws y oy := by
    intro c hc
    cases c with
    | e x => rfl
    | t j =>
      have hj : j < m := hc
      simp only [BPt.shift, BPt.letter, tgtL_comp]
      show (tgtL ws N oN).getD (j + a) (0, 0) = _
      rw [htgtN, List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      congr 1; omega
  have hliftY : ∀ {u v : ℕ × ℕ}, LinkedAt ws y oy u v → LinkedAt ws (.comp s N) o u v :=
    fun h => (h.tensor_left (g := B)).tensor_right (f := A) |>.comp_right (f := s)
  refine ⟨by simp only [runSrc]; exact hs.src, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_,
    fun x hx => ?_⟩
  · rcases hsplit u hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [hS c hc]; exact hvS _ (hs.valid c hc)
    · rw [hY c hc]; exact hvY _ (hy.valid c hc)
  · rcases hsplit u hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [hS c hc, hS _ (hs.valid c hc), hs.invol c hc]
    · rw [hY c hc, hY _ (hy.valid c hc), hy.invol c hc]
  · rcases hsplit u hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [hS c hc]; exact fun h => hs.ne c hc (hinjS _ _ h)
    · rw [hY c hc]; exact fun h => hy.ne c hc (hinjY _ _ h)
  · rcases hsplit u hu with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [hS c hc]
      exact (hlS c hc).trans' ((hs.link c hc).comp_left.trans' (hlS _ (hs.valid c hc)).symm')
    · rw [hY c hc, hlY c hc, hlY _ (hy.valid c hc)]
      exact hliftY (hy.link c hc)
  · rcases letterAt_comp.mp hx with hx | hx
    · obtain ⟨c, hc, hl⟩ := hs.cover x hx
      exact ⟨_, hvS c hc, hl.comp_left.trans' (hlS c hc).symm'⟩
    · rcases letterAt_tensor.mp hx with hx | hx
      · have hm := hA.letters x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        refine ⟨.t i, by simp only [BPt.Valid, hT]; omega, ?_⟩
        show LinkedAt ws _ o _ ((tgtL ws N oN).getD i (0, 0))
        rw [htgtN, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
        exact Relation.EqvGen.refl _
      · rcases letterAt_tensor.mp hx with hx | hx
        · obtain ⟨c, hc, hl⟩ := hy.cover x hx
          exact ⟨_, hvY c hc, by rw [hlY c hc]; exact hliftY hl⟩
        · have hm := hB.letters x hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
          refine ⟨.t (a + m + i), by simp only [BPt.Valid, hT]; omega, ?_⟩
          show LinkedAt ws _ o _ ((tgtL ws N oN).getD (a + m + i) (0, 0))
          rw [htgtN, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
            List.getD_eq_getElem _ _ (by omega)]
          simp only [hlm, show a + m + i - (tgtL ws A oN).length - m = i by omega]
          exact Relation.EqvGen.refl _

end Insert

/-! ## Leaves and regrouping -/

section Leaves

/-- The pairing of a cup on `L` letters: the position `k` and the position `2L - 1 - k` read the same letter. -/
def cupPi (L : ℕ) : BPt → BPt
  | .e x => .e x
  | .t k => .t (2 * L - 1 - k)

/-- **The strands of a cup.** -/
theorem strands_cup (w : ℕ × Bool) (o : ℕ) :
    Strands ws (CExpr.cup (S := S) w) o (cupPi (portWordAt ws w).length) := by
  set L := (portWordAt ws w).length
  have hT : (runTgt ws (CExpr.cup (S := S) w) o).length = 2 * L := by
    simp [runTgt, lettersAt, L]; omega
  have hends : endsAt (CExpr.cup (S := S) w) o = [] := by simp [endsAt, leavesFrom]
  have hlet : ∀ k < 2 * L, (BPt.t k).letter ws (CExpr.cup (S := S) w) o = (o, if k < L then k else 2 * L - 1 - k) := by
    intro k hk
    simp only [BPt.letter, tgtL, runTgt, lettersAt, List.map_append, List.map_reverse, List.map_map]
    by_cases h : k < L
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp [h]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_reverse]
      simp [h]
      omega
  refine ⟨rfl, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun x hx => ?_⟩
  · cases u with
    | e x => simp [BPt.Valid, hends] at hu
    | t k => simp only [cupPi, BPt.Valid, hT] at hu ⊢; omega
  · cases u with
    | e x => simp [BPt.Valid, hends] at hu
    | t k => simp only [BPt.Valid, hT] at hu; simp only [cupPi]; congr 1; omega
  · cases u with
    | e x => simp [BPt.Valid, hends] at hu
    | t k => simp only [BPt.Valid, hT] at hu; simp only [cupPi, ne_eq, BPt.t.injEq]; omega
  · cases u with
    | e x => simp [BPt.Valid, hends] at hu
    | t k =>
      simp only [BPt.Valid, hT] at hu
      simp only [cupPi]
      rw [hlet k hu, hlet _ (by omega)]
      have : (if k < L then k else 2 * L - 1 - k) = (if 2 * L - 1 - k < L then 2 * L - 1 - k
          else 2 * L - 1 - (2 * L - 1 - k)) := by split_ifs <;> omega
      rw [this]; exact Relation.EqvGen.refl _
  · obtain ⟨e, he, -, hx⟩ := hx
    simp only [leavesFrom, List.mem_singleton] at he
    subst he
    simp only [runSrc, List.map_nil, List.not_mem_nil, false_or] at hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    refine ⟨.t k, by simp only [BPt.Valid]; simpa using hk, ?_⟩
    simp only [BPt.letter, tgtL, List.getD_eq_getElem _ _ hk]
    exact Relation.EqvGen.refl _

theorem joinsAt_assoc (f g h : CExpr S) (o : ℕ) (x y : ℕ × ℕ) :
    JoinsAt ws (.comp f (.comp g h)) o x y ↔ JoinsAt ws (.comp (.comp f g) h) o x y := by
  simp only [JoinsAt, RunJoins, runSrc, runTgt, leafCount, Nat.add_assoc]
  constructor
  · rintro ⟨φ, h | (h | h | h) | h⟩
    · exact ⟨φ, Or.inl (Or.inl h)⟩
    · exact ⟨φ, Or.inl (Or.inr (Or.inl h))⟩
    · exact ⟨φ, Or.inr (Or.inl h)⟩
    · exact ⟨φ, Or.inr (Or.inr h)⟩
    · exact ⟨φ, Or.inl (Or.inr (Or.inr h))⟩
  · rintro ⟨φ, (h | h | h) | h | h⟩
    · exact ⟨φ, Or.inl h⟩
    · exact ⟨φ, Or.inr (Or.inl (Or.inl h))⟩
    · exact ⟨φ, Or.inr (Or.inr h)⟩
    · exact ⟨φ, Or.inr (Or.inl (Or.inr (Or.inl h)))⟩
    · exact ⟨φ, Or.inr (Or.inl (Or.inr (Or.inr h)))⟩

/-- **Regrouping a composite keeps the strands.** -/
theorem Strands.assoc {f g h : CExpr S} {o : ℕ} {π : BPt → BPt} (hs : Strands ws (.comp (.comp f g) h) o π) :
    Strands ws (.comp f (.comp g h)) o π := by
  have hJ : ∀ x y, JoinsAt ws (.comp f (.comp g h)) o x y ↔ JoinsAt ws (.comp (.comp f g) h) o x y :=
    joinsAt_assoc f g h o
  have hL : ∀ x y, LinkedAt ws (.comp f (.comp g h)) o x y ↔ LinkedAt ws (.comp (.comp f g) h) o x y :=
    fun x y => ⟨fun l => l.mono fun a b => (hJ a b).mp, fun l => l.mono fun a b => (hJ a b).mpr⟩
  have hlet : ∀ x, LetterAt ws (.comp f (.comp g h)) o x ↔ LetterAt ws (.comp (.comp f g) h) o x := by
    intro x
    simp only [LetterAt, leavesFrom, leafCount, Nat.add_assoc, List.append_assoc]
  have hends : endsAt (.comp f (.comp g h)) o = endsAt (.comp (.comp f g) h) o := by
    simp only [endsAt_comp, leafCount, Nat.add_assoc, List.append_assoc]
  have htgt : runTgt ws (.comp f (.comp g h)) o = runTgt ws (.comp (.comp f g) h) o := by
    simp only [runTgt, leafCount, Nat.add_assoc]
  have hV : ∀ b : BPt, b.Valid ws (.comp f (.comp g h)) o ↔ b.Valid ws (.comp (.comp f g) h) o := by
    intro b; cases b <;> simp only [BPt.Valid, hends, htgt]
  have hB : ∀ b : BPt, b.letter ws (.comp f (.comp g h)) o = b.letter ws (.comp (.comp f g) h) o := by
    intro b; cases b <;> simp only [BPt.letter, tgtL, htgt]
  refine ⟨by simp only [runSrc] at hs ⊢; exact hs.src, fun b hb => (hV _).mpr (hs.valid b ((hV b).mp hb)),
    fun b hb => hs.invol b ((hV b).mp hb), fun b hb => hs.ne b ((hV b).mp hb),
    fun b hb => by rw [hB, hB, hL]; exact hs.link b ((hV b).mp hb), fun x hx => ?_⟩
  obtain ⟨b, hb, hl⟩ := hs.cover x ((hlet x).mp hx)
  exact ⟨b, (hV b).mpr hb, by rw [hB, hL]; exact hl⟩

end Leaves


/-! ## StrandAnchored states -/

section StrandAnchored

variable (ws) in
/-- **An anchored pairing**: every target position is paired with an end. -/
def StrandAnchored (c : CExpr S) (o : ℕ) (π : BPt → BPt) : Prop :=
  ∀ k, (BPt.t k).Valid ws c o → ∃ y, π (.t k) = .e y

variable (ws) in
/-- **An anchored state with `n` target letters**, wherever its leaves are numbered from. -/
def AState (c : CExpr S) (n : ℕ) : Prop :=
  ∀ o, (runTgt ws c o).length = n ∧ ∃ π, Strands ws c o π ∧ StrandAnchored ws c o π

/-- **A juxtaposition of anchored states.** -/
theorem AState.tensor {f g : CExpr S} {n m : ℕ} (hf : AState ws f n) (hg : AState ws g m) :
    AState ws (.tensor f g) (n + m) := by
  intro o
  obtain ⟨hn, πf, hsf, haf⟩ := hf o
  obtain ⟨hm, πg, hsg, hag⟩ := hg (o + leafCount f)
  refine ⟨by simp [runTgt, hn, hm], _, hsf.tensor hsg, fun k hk => ?_⟩
  simp only [BPt.Valid, runTgt, List.length_append, hn, hm] at hk
  simp only [tensorPi, hn]
  by_cases h : k < n
  · rw [if_pos h]; exact haf k (by simp only [BPt.Valid, hn]; exact h)
  · rw [if_neg h]
    obtain ⟨y, hy⟩ := hag (k - n) (by simp only [BPt.Valid, hm]; omega)
    exact ⟨y, by rw [hy]; rfl⟩

/-- **A closing of an anchored state**, at any position. -/
theorem AState.glue {x A B : CExpr S} {w : ℕ × Bool} {n nA nB : ℕ} (hx : AState ws x n)
    (hA : ∀ o, PassPiece ws A o) (hB : ∀ o, PassPiece ws B o) (hnA : ∀ o, (tgtL ws A o).length = nA)
    (hnB : ∀ o, (tgtL ws B o).length = nB) (hn : n = nA + 2 * (portWordAt ws w).length + nB) :
    AState ws (.comp x (.tensor A (.tensor (.cap w) B))) (nA + nB) := by
  intro o
  obtain ⟨hlx, π, hs, ha⟩ := hx o
  have hcap : ∀ k, (tgtL ws A (o + leafCount x)).length ≤ k →
      k < (tgtL ws A (o + leafCount x)).length + 2 * (portWordAt ws w).length →
      OffCap (tgtL ws A (o + leafCount x)).length (portWordAt ws w).length (π (.t k)) := by
    intro k _ h2
    obtain ⟨y, hy⟩ := ha k (by simp only [BPt.Valid, hlx, hnA] at h2 ⊢; omega)
    rw [hy]; trivial
  have hg := hs.glue (hA _) (hB _) (by rw [hlx, hnA, hnB, hn]) hcap
  refine ⟨?_, _, hg, fun k hk => ?_⟩
  · rw [← length_tgtL, tgtL_comp]
    simp only [tgtL, runTgt, List.map_append, List.length_append] at hnA hnB ⊢
    rw [hnA, hnB]; simp
  · simp only [gluePi]
    set a := (tgtL ws A (o + leafCount x)).length
    set L := (portWordAt ws w).length
    have hk' : (liftG a L (.t k)).Valid ws x o := by
      have h1 : (runTgt ws (.comp x (.tensor A (.tensor (.cap w) B))) o).length = nA + nB := by
        rw [← length_tgtL, tgtL_comp]
        simp only [tgtL, runTgt, List.map_append, List.length_append] at hnA hnB ⊢
        rw [hnA, hnB]; simp
      simp only [BPt.Valid, h1] at hk
      simp only [liftG, BPt.Valid, hlx, gSig, a, hnA]; split_ifs <;> omega
    obtain ⟨y, hy⟩ := ha _ hk'
    exact ⟨y, by show gConv a L (stepG a L π (π (BPt.t (gSig a L k)))) = _; rw [hy]; rfl⟩

end StrandAnchored


section AnchoredRot

theorem length_tgtL_identity (w : ℕ × Bool) (o : ℕ) :
    (tgtL ws (CExpr.identity (S := S) w) o).length = (portWordAt ws w).length := by
  simp [tgtL, runTgt, lettersAt]

theorem length_runTgt_cup (w : ℕ × Bool) (o : ℕ) :
    (runTgt ws (CExpr.cup (S := S) w) o).length = 2 * (portWordAt ws w).length := by
  simp [runTgt, lettersAt]; omega

/-- **A rotation of an anchored state** by its first port `q` of `L` letters: the cup of the dual port, the state
between identities, the cap of `q` and identities on the rest of its target followed by `q`. -/
theorem AState.rot {x B : CExpr S} {q qd : ℕ × Bool} {L m : ℕ} (hx : AState ws x m)
    (hL : (portWordAt ws q).length = L) (hLd : (portWordAt ws qd).length = L) (hLm : L ≤ m)
    (hB : ∀ o, PassPiece ws B o) (hnB : ∀ o, (tgtL ws B o).length = m) :
    AState ws (.comp (.cup qd) (.comp (.tensor (.identity qd) (.tensor x (.identity q))) (.tensor (.cap q) B))) m := by
  intro o
  set N := CExpr.tensor (CExpr.identity (S := S) qd) (CExpr.tensor x (CExpr.identity q))
  obtain ⟨hlx, πx, hsx, hax⟩ := hx (o + 1 + 1)
  have hs := strands_cup (ws := ws) (S := S) qd o
  rw [hLd] at hs
  have h1 := hs.insert (A := CExpr.identity qd) (y := x) (B := CExpr.identity q) (passPiece_identity qd _) hsx
    (passPiece_identity q _) (by rw [length_runTgt_cup, length_tgtL_identity, length_tgtL_identity, hL, hLd]; ring)
  have hlx' : (runTgt ws x (o + leafCount (CExpr.cup (S := S) qd) + leafCount (CExpr.identity (S := S) qd))).length
      = m := hlx
  rw [length_tgtL_identity, hLd, hlx'] at h1
  set π1 := insPi L m (o + leafCount (CExpr.cup (S := S) qd)) (cupPi L) πx
  have hlen1 : (runTgt ws (.comp (.cup qd) N) o).length = 2 * L + m := by
    simp only [N, runTgt, List.length_append]
    rw [show leafCount (CExpr.cup (S := S) qd) = 1 from rfl]
    simp only [lettersAt, List.length_map, List.length_range, hLd, hL, hlx]
    rw [show runTgt ws x (o + 1 + leafCount (CExpr.identity (S := S) qd)) = runTgt ws x (o + 1 + 1) from rfl, hlx]
    omega
  have hcap : ∀ k, k < 2 * (portWordAt ws q).length → OffCap 0 (portWordAt ws q).length (π1 (.t k)) := by
    intro k hk
    rw [hL] at hk ⊢
    by_cases hk1 : k < L
    · simp only [π1, insPi, if_pos hk1, cupPi, insS, show ¬ (2 * L - 1 - k < L) by omega, if_false, OffCap]
      omega
    · obtain ⟨y, hy⟩ := hax (k - L) (by simp only [BPt.Valid, hlx]; omega)
      simp only [π1, insPi, if_neg hk1, show k < L + m by omega, if_true, hy, BPt.shift, OffCap]
  have h2 := h1.glue0 (w := q) (B := B) (hB _) (by rw [hlen1, hnB, hL]) hcap
  have hTc : (runTgt ws (.comp (.cup qd) (.comp N (.tensor (.cap q) B))) o).length = m := by
    simp only [runTgt, List.nil_append]
    rw [← length_tgtL, hnB]
  refine ⟨hTc, _, h2.assoc, fun k hk => ?_⟩
  · have hkm : k < m := by
      simp only [BPt.Valid, hTc] at hk; exact hk
    rw [hL]
    show ∃ y, gConv 0 L (stepG 0 L π1 (π1 (.t (gSig 0 L k)))) = .e y
    have hg : gSig 0 L k = k + 2 * L := by simp [gSig]
    rw [hg]
    by_cases hk2 : k + 2 * L < L + m
    · obtain ⟨y, hy⟩ := hax (k + 2 * L - L) (by simp only [BPt.Valid, hlx]; omega)
      refine ⟨y, ?_⟩
      simp only [π1, insPi, show ¬ (k + 2 * L < L) by omega, if_false, hk2, if_true, hy, BPt.shift]
      rfl
    · have hc : 0 ≤ m - 1 - k ∧ m - 1 - k < 0 + 2 * L := by omega
      have e1 : π1 (.t (k + 2 * L)) = .t (m - 1 - k) := by
        simp only [π1, insPi, show ¬ (k + 2 * L < L) by omega, hk2, if_false, cupPi, insS,
          show 2 * L - 1 - (k + 2 * L - m) < L by omega, if_true]
        congr 1; omega
      obtain ⟨y, hy⟩ := hax ((L + k - m)) (by simp only [BPt.Valid, hlx]; omega)
      refine ⟨y, ?_⟩
      rw [e1, show stepG 0 L π1 (.t (m - 1 - k)) = π1 (.t (gMir 0 L (m - 1 - k))) from if_pos hc]
      have hA1 : k < m := hkm
      have hA2 : m ≤ k + L := by omega
      have e2 : gMir 0 L (m - 1 - k) = L + ((L + k - m)) := by
        show 2 * 0 + 2 * L - 1 - (m - 1 - k) = L + ((L + k - m))
        omega
      rw [e2]
      simp only [π1, insPi, show ¬ (L + ((L + k - m)) < L) by omega, if_false,
        show L + ((L + k - m)) < L + m by omega, if_true, show L + ((L + k - m)) - L = (L + k - m) by omega, hy,
        BPt.shift]
      rfl

/-- **A closing at the junction of an anchored state and a cup**: the cap closes the last `L` letters of the state
against the first port of the cup, of `L` letters. -/
theorem AState.glueCup {x A B : CExpr S} {qc w : ℕ × Bool} {n L : ℕ} (hx : AState ws x n)
    (hLc : (portWordAt ws qc).length = L) (hLw : (portWordAt ws w).length = L) (hLn : L ≤ n)
    (hA : ∀ o, PassPiece ws A o) (hB : ∀ o, PassPiece ws B o) (hnA : ∀ o, (tgtL ws A o).length = n - L)
    (hnB : ∀ o, (tgtL ws B o).length = L) :
    AState ws (.comp (.tensor x (.cup qc)) (.tensor A (.tensor (.cap w) B))) (n - L + L) := by
  intro o
  obtain ⟨hlx, πx, hsx, hax⟩ := hx o
  have hs := strands_cup (ws := ws) (S := S) qc (o + leafCount x)
  rw [hLc] at hs
  have h1 := hsx.tensor hs
  rw [hlx] at h1
  set π1 := tensorPi n (o + leafCount x) πx (cupPi L)
  have hlen1 : (runTgt ws (.tensor x (.cup qc)) o).length = n + 2 * L := by
    show (runTgt ws x o ++ runTgt ws (CExpr.cup qc) (o + leafCount x)).length = _
    rw [List.length_append, hlx, length_runTgt_cup, hLc]
  have hcap : ∀ k, (tgtL ws A (o + leafCount (CExpr.tensor x (CExpr.cup qc)))).length ≤ k →
      k < (tgtL ws A (o + leafCount (CExpr.tensor x (CExpr.cup qc)))).length + 2 * (portWordAt ws w).length →
      OffCap (tgtL ws A (o + leafCount (CExpr.tensor x (CExpr.cup qc)))).length (portWordAt ws w).length
        (π1 (.t k)) := by
    intro k h1 h2
    simp only [hnA, hLw] at h1 h2 ⊢
    by_cases hk : k < n
    · obtain ⟨y, hy⟩ := hax k (by simp only [BPt.Valid, hlx]; exact hk)
      simp only [π1, tensorPi, if_pos hk, hy, OffCap]
    · simp only [π1, tensorPi, if_neg hk, cupPi, BPt.shift, OffCap]; omega
  have h2 := h1.glue (hA _) (hB _) (by rw [hlen1, hnA, hnB, hLw]; omega) hcap
  rw [hnA, hLw] at h2
  have hT : (runTgt ws (.comp (.tensor x (.cup qc)) (.tensor A (.tensor (.cap w) B))) o).length = n - L + L := by
    rw [← length_tgtL, tgtL_comp]
    have a1 := hnA (o + leafCount (CExpr.tensor x (CExpr.cup qc)))
    have a2 := hnB (o + leafCount (CExpr.tensor x (CExpr.cup qc)) + leafCount A + 1)
    simp only [tgtL, runTgt, List.map_append, List.length_append] at a1 a2 ⊢
    rw [a1]; simp only [show leafCount (CExpr.cap (S := S) w) = 1 from rfl, Nat.add_assoc] at a2 ⊢
    rw [a2]; simp
  refine ⟨hT, _, h2, fun k hk => ?_⟩
  simp only [BPt.Valid, hT] at hk
  show ∃ y, gConv (n - L) L (stepG (n - L) L π1 (π1 (.t (gSig (n - L) L k)))) = .e y
  by_cases hk1 : k < n - L
  · obtain ⟨y, hy⟩ := hax k (by simp only [BPt.Valid, hlx]; omega)
    refine ⟨y, ?_⟩
    simp only [gSig, if_pos hk1, π1, tensorPi, show k < n by omega, if_true, hy]
    rfl
  · have hg : gSig (n - L) L k = k + 2 * L := by simp [gSig, hk1]
    rw [hg]
    have e1 : π1 (.t (k + 2 * L)) = .t (2 * L - 1 - (k + 2 * L - n) + n) := by
      simp only [π1, tensorPi, show ¬ (k + 2 * L < n) by omega, if_false, cupPi, BPt.shift]
    have hc : n - L ≤ 2 * L - 1 - (k + 2 * L - n) + n ∧ 2 * L - 1 - (k + 2 * L - n) + n < n - L + 2 * L := by omega
    obtain ⟨y, hy⟩ := hax (gMir (n - L) L (2 * L - 1 - (k + 2 * L - n) + n)) (by
      simp only [BPt.Valid, hlx, gMir]; omega)
    refine ⟨y, ?_⟩
    rw [e1, show stepG (n - L) L π1 (.t (2 * L - 1 - (k + 2 * L - n) + n)) =
      π1 (.t (gMir (n - L) L (2 * L - 1 - (k + 2 * L - n) + n))) from if_pos hc]
    simp only [π1, tensorPi, show gMir (n - L) L (2 * L - 1 - (k + 2 * L - n) + n) < n by simp only [gMir]; omega,
      if_true, hy]
    rfl

end AnchoredRot

end Local

end SymPlGH.Paper.Section14Record
