module

public import SymPlGH.Paper.Section14RecordPlusRunsSim

/-!
# The runs of the stored forms of the entrance, step by step: boxes, cups, closings, scalars

The stored form of a content of the entrance is written step by step with the content (Lemma 14.21, proof of
Lemma 14.23, `Boxes`). For the steps on boxes, cups, closings and fixed scalars the runs of the map of the form are
simulated by those of its node (`RunSim`):

* two expressions that differ only in the labels of their crossings have the same runs (`RunSim.of_erase`);
* a part of new letters is simulated by a part without letters (`RunSim.allNew`);
* the local tensor of a completed map is simulated by that of its box, the letters of its source new
  (`RunSim.occ`), and the completed map with its legs by the box with its legs (`RunSim.box`);
* a closing puts the same layer after both (`RunSim.compSame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-! ## Expressions that differ only in the labels of their crossings -/

/-- An expression with the labels of its crossings erased. -/
def eraseL : CExpr S → CExpr S
  | .table _ s t => .table 0 s t
  | .comp f g => .comp (eraseL f) (eraseL g)
  | .tensor f g => .tensor (eraseL f) (eraseL g)
  | c => c

theorem leafCount_eraseL : ∀ c : CExpr S, leafCount (eraseL c) = leafCount c
  | .comp f g => by simp only [eraseL, leafCount, leafCount_eraseL f, leafCount_eraseL g]
  | .tensor f g => by simp only [eraseL, leafCount, leafCount_eraseL f, leafCount_eraseL g]
  | .table _ _ _ | .occ _ | .read _ | .select _ | .identity _ | .cup _ | .cap _ => rfl

theorem runSrc_eraseL : ∀ (c : CExpr S) (o : ℕ), runSrc W (eraseL c) o = runSrc W c o
  | .comp f g, o => by simp only [eraseL, runSrc, runSrc_eraseL f]
  | .tensor f g, o => by simp only [eraseL, runSrc, runSrc_eraseL f, runSrc_eraseL g, leafCount_eraseL]
  | .table _ _ _, _ | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => rfl

theorem runTgt_eraseL : ∀ (c : CExpr S) (o : ℕ), runTgt W (eraseL c) o = runTgt W c o
  | .comp f g, o => by simp only [eraseL, runTgt, runTgt_eraseL g, leafCount_eraseL]
  | .tensor f g, o => by simp only [eraseL, runTgt, runTgt_eraseL f, runTgt_eraseL g, leafCount_eraseL]
  | .table _ _ _, _ | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => rfl

theorem runJoins_eraseL : ∀ (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool),
    RunJoins W (eraseL c) o x y φ ↔ RunJoins W c o x y φ
  | .comp f g, o, x, y, φ => by
    simp only [eraseL, RunJoins, runJoins_eraseL f, runJoins_eraseL g, leafCount_eraseL, runTgt_eraseL,
      runSrc_eraseL]
  | .tensor f g, o, x, y, φ => by
    simp only [eraseL, RunJoins, runJoins_eraseL f, runJoins_eraseL g, leafCount_eraseL]
  | .table _ _ _, _, _, _, _ | .occ _, _, _, _, _ | .read _, _, _, _, _ | .select _, _, _, _, _
  | .identity _, _, _, _, _ | .cup _, _, _, _, _ | .cap _, _, _, _, _ => by simp [eraseL, RunJoins]

theorem leavesFrom_eraseL : ∀ (c : CExpr S) (o : ℕ),
    leavesFrom (eraseL c) o = (leavesFrom c o).map fun e => (e.1, eraseL e.2)
  | .comp f g, o => by simp only [eraseL, leavesFrom, leavesFrom_eraseL f, leavesFrom_eraseL g, leafCount_eraseL,
      List.map_append]
  | .tensor f g, o => by simp only [eraseL, leavesFrom, leavesFrom_eraseL f, leavesFrom_eraseL g, leafCount_eraseL,
      List.map_append]
  | .table _ _ _, _ | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => rfl

theorem letterAt_eraseL (c : CExpr S) (o : ℕ) (x : ℕ × ℕ) : LetterAt W (eraseL c) o x ↔ LetterAt W c o x := by
  unfold LetterAt
  rw [leavesFrom_eraseL]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨e', he', h1, by simpa only [runSrc_eraseL, runTgt_eraseL] using h2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨(e.1, eraseL e.2), List.mem_map_of_mem he, h1, by simpa only [runSrc_eraseL, runTgt_eraseL] using h2⟩

theorem joinsAt_eraseL (c : CExpr S) : JoinsAt W (eraseL c) 0 = JoinsAt W c 0 := by
  funext x y; unfold JoinsAt; simp only [runJoins_eraseL]

/-- **Two expressions that differ only in the labels of their crossings have the same runs.** -/
theorem RunSim.of_erase {A B : CExpr S} (h : eraseL A = eraseL B) :
    RunSim W A B id (fun _ => False) (fun _ => False) := by
  have hJ : JoinsAt W B 0 = JoinsAt W A 0 := by rw [← joinsAt_eraseL B, ← h, joinsAt_eraseL]
  have hL : LetterAt W B 0 = LetterAt W A 0 := by
    funext x; apply propext; rw [← letterAt_eraseL B, ← h, letterAt_eraseL]
  have hS : runSrc W B 0 = runSrc W A 0 := by rw [← runSrc_eraseL B, ← h, runSrc_eraseL]
  have hT : runTgt W B 0 = runTgt W A 0 := by rw [← runTgt_eraseL B, ← h, runTgt_eraseL]
  have hLJ : LJ W B = LJ W A := by funext x; unfold LJ JEnd; rw [hL, hJ]
  have hLk : LinkedAt W B 0 = LinkedAt W A 0 := by unfold LinkedAt; rw [hJ]
  have hr := RunSim.refl (W := W) A
  refine ⟨hr.closedA, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hJ]; exact hr.closedB
  · rw [hL]; exact hr.letter
  · rw [hLJ]; exact hr.backNew
  · rw [hLk]; exact hr.joinBack
  · rw [hJ]; exact hr.lift
  · rw [hS]; exact hr.src
  · rw [hT]; exact hr.tgt

/-! ## A part of new letters -/

/-- **A part of new letters is simulated by a part without letters.** -/
theorem RunSim.allNew (A : CExpr S) {B : CExpr S} (hBl : ∀ x, ¬ LetterAt W B 0 x) (hBj : ∀ x y, ¬ JoinsAt W B 0 x y)
    (hBs : runSrc W B 0 = []) (hBt : runTgt W B 0 = []) :
    RunSim W A B (fun _ => (0, 0)) (fun _ => True) (fun _ => False) := by
  refine ⟨fun _ _ _ => Iff.rfl, fun x y hj => absurd hj (hBj x y), fun _ _ h => absurd trivial h,
    fun _ _ h => absurd trivial h, fun _ _ _ h => absurd trivial h,
    ⟨id, fun c d hj => absurd hj (hBj c d), fun _ _ h => absurd trivial h⟩, ?_, ?_⟩
  · rw [hBs]; simp [keepP]
  · rw [hBt]; simp [keepP]

/-! ## The local tensor of a completed map -/

theorem letterAt_occ (k : Fin S.coupons) (x : ℕ × ℕ) :
    LetterAt W (CExpr.occ k) 0 x ↔ x.1 = 0 ∧ x.2 < (S.input k).length + (S.output k).length := by
  obtain ⟨a, b⟩ := x
  simp [LetterAt, leavesFrom, runSrc, runTgt, lettersAt]
  constructor
  · rintro ⟨rfl, ⟨hb, -⟩ | ⟨c, hc, -, rfl⟩⟩ <;> exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    by_cases hb : b < (S.input k).length
    · exact Or.inl ⟨hb, rfl⟩
    · exact Or.inr ⟨b - (S.input k).length, by omega, rfl, by omega⟩

theorem joinsAt_occ (k : Fin S.coupons) (x y : ℕ × ℕ) : ¬ JoinsAt W (CExpr.occ k) 0 x y := by
  rintro ⟨φ, h⟩; exact h

/-- The letter of the local tensor of the box at the place of a letter of that of the completed map. -/
def occBack (m : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (0, x.2 - m)

/-- **The local tensor of a completed map is simulated by that of its box**, the letters of its source new. -/
theorem RunSim.occ (kA kB : Fin S.coupons) (hin : (S.input kB).length = 0)
    (hout : (S.output kA).length = (S.output kB).length) :
    RunSim W (CExpr.occ kA) (CExpr.occ kB) (occBack (S.input kA).length) (fun x => x.2 < (S.input kA).length)
      (fun _ => False) := by
  refine ⟨fun x y h => absurd h (joinsAt_occ kA x y), fun x y h => absurd h (joinsAt_occ kB x y),
    fun x hx hxn => ?_, fun x hx hxn => ?_, fun x y h => absurd h (joinsAt_occ kA x y),
    ⟨fun y => (0, y.2 + (S.input kA).length), fun c d h => absurd h (joinsAt_occ kB c d), fun x hx hxn => ?_⟩,
    ?_, ?_⟩
  · rw [letterAt_occ] at hx ⊢
    exact ⟨⟨rfl, by simp only [occBack]; omega⟩, id⟩
  · rcases hx with hx | ⟨y, h | h⟩
    · rw [letterAt_occ] at hx
      exact ⟨Or.inl ((letterAt_occ kB _).mpr ⟨rfl, by simp only [occBack]; omega⟩), id⟩
    · exact absurd h (joinsAt_occ kA _ _)
    · exact absurd h (joinsAt_occ kA _ _)
  · rw [letterAt_occ] at hx
    obtain ⟨h0, -⟩ := hx
    have : (0, (occBack (S.input kA).length x).2 + (S.input kA).length) = x := by
      ext
      · simp [h0]
      · simp only [occBack]; omega
    show LinkedAt W _ 0 x (0, (occBack (S.input kA).length x).2 + (S.input kA).length)
    rw [this]; exact Relation.EqvGen.refl _
  · simp only [runSrc, lettersAt, hin, List.range_zero, List.map_nil, List.filter_nil]
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro vb hvb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvb
      simp [keepP, List.mem_range.mp hi]
  · simp only [runTgt]
    rw [List.filter_eq_self.mpr (fun vb hvb => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hvb; simp [keepP]),
      List.filter_eq_self.mpr (fun vb _ => by simp [keepP])]
    simp only [List.map_map, Function.comp_def, occBack, Nat.add_sub_cancel_left, hout, hin, Nat.zero_add]

/-! ## Composites with one layer after both -/

/-- **One layer after both parts of a simulation**, when no target letter of either is new. -/
theorem RunSim.compSame {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} (Q : CExpr S)
    (h : RunSim W A B back NA NB) (hA : ∀ vb ∈ runTgt W A 0, ¬ NA vb.1) (hB : ∀ vb ∈ runTgt W B 0, ¬ NB vb.1)
    (hlA : (runTgt W A 0).length = (runSrc W Q 0).length) (hlB : (runTgt W B 0).length = (runSrc W Q 0).length) :
    RunSim W (.comp A Q) (.comp B Q) (backC (leafCount A) (leafCount B) back id)
      (newC (leafCount A) NA fun _ => False) (newC (leafCount B) NB fun _ => False) := by
  refine RunSim.comp h (RunSim.refl Q) ?_ ?_
  · apply List.ext_getElem (by simp [hlA])
    intro i h1 h2
    simp only [List.getElem_map, keepP, decide_false, Bool.not_false]
    simpa using hA _ (List.getElem_mem _)
  · apply List.ext_getElem (by simp [hlB])
    intro i h1 h2
    simp only [List.getElem_map, keepP, decide_false, Bool.not_false]
    simpa using hB _ (List.getElem_mem _)

/-! ## A completed map with its legs against its box -/

theorem keepP_map_const {N : ℕ × ℕ → Prop} {l : List ((ℕ × ℕ) × Bool)} (b : Bool)
    (h : ∀ vb ∈ l, keepP N vb = b) : l.map (keepP N) = List.replicate l.length b := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_replicate]
  exact h _ (List.getElem_mem _)

/-- **A completed map with its legs is simulated by its box with its legs**: the map is `RA₀ ; (kA ; RA)` with the
legs `RA₀` of its source, the box `RB₀ ; (kB ; RB)` with a part `RB₀` without letters; the legs of the targets differ
only in their labels. The letters of the source of the map are new, and no letter of either target is. -/
theorem RunSim.box {RA₀ RB₀ RA RB : CExpr S} (kA kB : Fin S.coupons) (hin : (S.input kB).length = 0)
    (hout : (S.output kA).length = (S.output kB).length) (hlab : eraseL RA = eraseL RB)
    (hBl : ∀ x, ¬ LetterAt W RB₀ 0 x) (hBj : ∀ x y, ¬ JoinsAt W RB₀ 0 x y)
    (hBs : runSrc W RB₀ 0 = []) (hBt : runTgt W RB₀ 0 = [])
    (huA : (runTgt W RA₀ 0).length = (S.input kA).length)
    (hvA : (runSrc W RA 0).length = (S.output kA).length) :
    ∃ back NA NB, RunSim W (.comp RA₀ (.comp (.occ kA) RA)) (.comp RB₀ (.comp (.occ kB) RB)) back NA NB ∧
      (∀ vb ∈ runSrc W (.comp RA₀ (.comp (.occ kA) RA)) 0, NA vb.1) ∧
      (∀ vb ∈ runTgt W (.comp RA₀ (.comp (.occ kA) RA)) 0, ¬ NA vb.1) ∧
      (∀ vb ∈ runTgt W (.comp RB₀ (.comp (.occ kB) RB)) 0, ¬ NB vb.1) := by
  have h2 := RunSim.comp (RunSim.occ (W := W) kA kB hin hout) (RunSim.of_erase (W := W) hlab) ?p1 ?p2
  case p1 =>
    rw [keepP_map_const true (fun vb hvb => ?_), keepP_map_const true (fun vb _ => by simp [keepP])]
    · simp [runTgt, hvA]
    · simp only [runTgt, List.mem_map, List.mem_range] at hvb
      obtain ⟨j, -, rfl⟩ := hvb
      simp [keepP]
  case p2 =>
    rw [keepP_map_const true (fun vb _ => by simp [keepP]), keepP_map_const true (fun vb _ => by simp [keepP])]
    have e : runSrc W RB 0 = runSrc W RA 0 := by rw [← runSrc_eraseL RB, ← hlab, runSrc_eraseL]
    simp [runTgt, e, hvA, hout]
  have h := RunSim.comp (RunSim.allNew (W := W) RA₀ hBl hBj hBs hBt) h2 ?q1 ?q2
  case q1 =>
    rw [keepP_map_const false (fun vb _ => by simp [keepP]), keepP_map_const false (fun vb hvb => ?_)]
    · simp [runSrc, lettersAt, huA]
    · simp only [runSrc, lettersAt, List.mem_map, List.mem_range] at hvb
      obtain ⟨i, hi, rfl⟩ := hvb
      simp [keepP, newC, leafCount, hi]
  case q2 =>
    rw [hBt]
    simp [runSrc, lettersAt, hin]
  refine ⟨_, _, _, h, fun vb hvb => ?_, fun vb hvb => ?_, fun vb hvb => ?_⟩
  · have hl := letterAt_range (runSrc_letter (ws := W) RA₀ 0 vb hvb)
    simp only [newC, show vb.1.1 < leafCount RA₀ by simpa using hl.2, if_true]
  · simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb₁, -, rfl⟩ := List.mem_map.mp hvb
    intro hN
    simp only [shiftLB, shiftL, newC, unshiftL, leafCount] at hN
    simp only [show ∀ a b : ℕ, ¬ (a + (0 + b + 1) < b) from fun a b => by omega,
      show ∀ a b : ℕ, ¬ (a + (0 + b + 1) - b < 1) from fun a b => by omega, ite_false] at hN
  · simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb₁, -, rfl⟩ := List.mem_map.mp hvb
    intro hN
    simp only [shiftLB, shiftL, newC, unshiftL, leafCount] at hN
    simp only [show ∀ a b : ℕ, ¬ (a + (0 + b + 1) < b) from fun a b => by omega,
      show ∀ a b : ℕ, ¬ (a + (0 + b + 1) - b < 1) from fun a b => by omega, ite_false] at hN

end SymPlGH.Paper.Section14Record
