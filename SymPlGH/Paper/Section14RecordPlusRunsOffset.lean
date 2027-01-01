module

public import SymPlGH.Paper.Section14RecordPlusRunsGraph

/-!
# The letters of an expression read from another first leaf

The letters of a compressed expression whose first leaf is `o` are those read from the first leaf `0`, with every
leaf number moved by `o` (`shiftL`): its source (`runSrc_offset`), its target (`runTgt_offset`), its leaves
(`leavesFrom_offset`) and its joins (`runJoins_offset`; they lie on leaves from `o` on, `runJoins_ge`). So the second
arm of a composite or a tensor, and an expression placed inside a larger one, keep their runs with their letters
moved.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Offset

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- A letter moved by `o` leaves. -/
def shiftL (o : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + o, x.2)

/-- A letter with its flag moved by `o` leaves. -/
def shiftLB (o : ℕ) (vb : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool := (shiftL o vb.1, vb.2)

theorem shiftL_injective (o : ℕ) : Function.Injective (shiftL o) := by
  intro x y h
  simp only [shiftL, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.2

theorem shiftL_add (o o' : ℕ) (x : ℕ × ℕ) : shiftL o (shiftL o' x) = shiftL (o' + o) x := by
  simp [shiftL, Nat.add_assoc]

theorem shiftLB_add (o o' : ℕ) : shiftLB o ∘ shiftLB o' = shiftLB (o' + o) := by
  funext vb; simp [shiftLB, shiftL, Nat.add_assoc]

theorem lettersAt_offset (o m : ℕ) (b : Bool) : lettersAt o m b = (lettersAt 0 m b).map (shiftLB o) := by
  simp [lettersAt, shiftLB, shiftL]

/-- **The source of an expression read from the first leaf `o`.** -/
theorem runSrc_offset : ∀ (c : CExpr S) (o : ℕ), runSrc ws c o = (runSrc ws c 0).map (shiftLB o)
  | .occ _, o => lettersAt_offset o _ _
  | .read _, o => lettersAt_offset o _ _
  | .select _, o => lettersAt_offset o _ _
  | .table _ _ _, o => lettersAt_offset o _ _
  | .identity _, o => lettersAt_offset o _ _
  | .cup _, _ => rfl
  | .cap _, o => by
      simp only [runSrc, List.map_append, List.map_reverse]
      rw [lettersAt_offset o _ true, lettersAt_offset o _ false]
  | .comp f _, o => runSrc_offset f o
  | .tensor f g, o => by
      simp only [runSrc, List.map_append, Nat.zero_add]
      rw [runSrc_offset f o, runSrc_offset g (o + leafCount f), runSrc_offset g (leafCount f), List.map_map,
        shiftLB_add, Nat.add_comm o]

/-- **The target of an expression read from the first leaf `o`.** -/
theorem runTgt_offset : ∀ (c : CExpr S) (o : ℕ), runTgt ws c o = (runTgt ws c 0).map (shiftLB o)
  | .occ _, o => by simp [runTgt, shiftLB, shiftL]
  | .read _, o => by simp [runTgt, shiftLB, shiftL]
  | .select _, o => by simp [runTgt, shiftLB, shiftL]
  | .table _ _ _, o => by simp [runTgt, shiftLB, shiftL]
  | .identity _, o => lettersAt_offset o _ _
  | .cup _, o => by
      simp only [runTgt, List.map_append, List.map_reverse]
      rw [lettersAt_offset o _ true, lettersAt_offset o _ false]
  | .cap _, _ => rfl
  | .comp f g, o => by
      simp only [runTgt, Nat.zero_add]
      rw [runTgt_offset g (o + leafCount f), runTgt_offset g (leafCount f), List.map_map, shiftLB_add,
        Nat.add_comm o]
  | .tensor f g, o => by
      simp only [runTgt, List.map_append, Nat.zero_add]
      rw [runTgt_offset f o, runTgt_offset g (o + leafCount f), runTgt_offset g (leafCount f), List.map_map,
        shiftLB_add, Nat.add_comm o]

/-- **The leaves of an expression numbered from the first leaf `o`.** -/
theorem leavesFrom_offset : ∀ (c : CExpr S) (o : ℕ), leavesFrom c o = (leavesFrom c 0).map fun e => (e.1 + o, e.2)
  | .comp f g, o => by
      simp only [leavesFrom, List.map_append, Nat.zero_add]
      rw [leavesFrom_offset f o, leavesFrom_offset g (o + leafCount f), leavesFrom_offset g (leafCount f),
        List.map_map]
      congr 2
      funext e
      simp [Nat.add_assoc, Nat.add_comm o]
  | .tensor f g, o => by
      simp only [leavesFrom, List.map_append, Nat.zero_add]
      rw [leavesFrom_offset f o, leavesFrom_offset g (o + leafCount f), leavesFrom_offset g (leafCount f),
        List.map_map]
      congr 2
      funext e
      simp [Nat.add_assoc, Nat.add_comm o]
  | .occ _, o => by simp [leavesFrom]
  | .read _, o => by simp [leavesFrom]
  | .select _, o => by simp [leavesFrom]
  | .table _ _ _, o => by simp [leavesFrom]
  | .identity _, o => by simp [leavesFrom]
  | .cup _, o => by simp [leavesFrom]
  | .cap _, o => by simp [leavesFrom]

theorem getElem?_map_shiftLB (l : List ((ℕ × ℕ) × Bool)) (o k : ℕ) (x : ℕ × ℕ) (a : Bool) :
    (l.map (shiftLB o))[k]? = some (shiftL o x, a) ↔ l[k]? = some (x, a) := by
  rw [List.getElem?_map]
  cases h : l[k]? with
  | none => simp
  | some vb =>
      simp only [Option.map_some, Option.some.injEq, shiftLB, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact Prod.ext (shiftL_injective o h1) h2
      · rintro rfl
        exact ⟨rfl, rfl⟩

theorem getElem?_map_shiftLB_ge {l : List ((ℕ × ℕ) × Bool)} {o k : ℕ} {x : ℕ × ℕ} {a : Bool}
    (h : (l.map (shiftLB o))[k]? = some (x, a)) : o ≤ x.1 := by
  rw [List.getElem?_map] at h
  cases h' : l[k]? with
  | none => rw [h'] at h; cases h
  | some vb =>
      rw [h'] at h
      simp only [Option.map_some, Option.some.injEq, shiftLB, shiftL, Prod.mk.injEq] at h
      obtain ⟨h1, -⟩ := h
      rw [← h1]
      simp

/-- **The joins of an expression read from the first leaf `o` lie on leaves from `o` on.** -/
theorem runJoins_ge : ∀ (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool), RunJoins ws c o x y φ → o ≤ x.1 ∧ o ≤ y.1
  | .read _, _, _, _, _, h => by
      obtain ⟨rfl, rfl, -⟩ := h; exact ⟨le_refl _, le_refl _⟩
  | .select _, _, _, _, _, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; exact ⟨le_refl _, le_refl _⟩
  | .table _ _ _, _, _, _, _, h => by
      obtain ⟨j, -, rfl, rfl, -⟩ := h; exact ⟨le_refl _, le_refl _⟩
  | .occ _, _, _, _, _, h => h.elim
  | .identity _, _, _, _, _, h => h.elim
  | .cup _, _, _, _, _, h => h.elim
  | .cap _, _, _, _, _, h => h.elim
  | .comp f g, o, x, y, φ, h => by
      rcases h with h | h | ⟨k, a, b, hx, hy, -⟩
      · exact runJoins_ge f o x y φ h
      · have := runJoins_ge g _ x y φ h; omega
      · rw [runTgt_offset ws f o] at hx
        rw [runSrc_offset ws g (o + leafCount f)] at hy
        have h1 := getElem?_map_shiftLB_ge hx
        have h2 := getElem?_map_shiftLB_ge hy
        exact ⟨h1, by omega⟩
  | .tensor f g, o, x, y, φ, h => by
      rcases h with h | h
      · exact runJoins_ge f o x y φ h
      · have := runJoins_ge g _ x y φ h; omega

theorem shiftL_sub {o : ℕ} {x : ℕ × ℕ} (h : o ≤ x.1) : shiftL o (x.1 - o, x.2) = x := by
  simp only [shiftL]; exact Prod.ext (by simp; omega) rfl

/-- The second arm, read after `m` leaves, from the joins of the arm moved. -/
theorem runJoins_offset_arm (g : CExpr S)
    (ih : ∀ (o : ℕ) (x y : ℕ × ℕ) (φ : Bool), RunJoins ws g o (shiftL o x) (shiftL o y) φ ↔ RunJoins ws g 0 x y φ)
    (o : ℕ) (x y : ℕ × ℕ) (φ : Bool) {m : ℕ} :
    RunJoins ws g (o + m) (shiftL o x) (shiftL o y) φ ↔ RunJoins ws g (0 + m) x y φ := by
  constructor
  · intro h
    obtain ⟨hx1, hy1⟩ := runJoins_ge ws g _ _ _ _ h
    simp only [shiftL] at hx1 hy1
    rw [← shiftL_sub (o := o + m) (x := shiftL o x) (by simp only [shiftL]; omega),
      ← shiftL_sub (o := o + m) (x := shiftL o y) (by simp only [shiftL]; omega), ih] at h
    rw [← shiftL_sub (o := 0 + m) (x := x) (by omega), ← shiftL_sub (o := 0 + m) (x := y) (by omega),
      ih]
    convert h using 2 <;> simp only [shiftL] <;> omega
  · intro h
    obtain ⟨hx1, hy1⟩ := runJoins_ge ws g _ _ _ _ h
    rw [← shiftL_sub (o := 0 + m) (x := x) (by omega), ← shiftL_sub (o := 0 + m) (x := y) (by omega),
      ih] at h
    rw [← shiftL_sub (o := o + m) (x := shiftL o x) (by simp only [shiftL]; omega),
      ← shiftL_sub (o := o + m) (x := shiftL o y) (by simp only [shiftL]; omega), ih]
    convert h using 2 <;> simp only [shiftL] <;> omega


/-- **The joins of an expression read from the first leaf `o`** are its joins from `0`, moved by `o`. -/
theorem runJoins_offset : ∀ (c : CExpr S) (o : ℕ) (x y : ℕ × ℕ) (φ : Bool),
    RunJoins ws c o (shiftL o x) (shiftL o y) φ ↔ RunJoins ws c 0 x y φ
  | .read _, o, x, y, φ => by
      simp only [RunJoins, shiftL, Prod.ext_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
  | .select _, o, x, y, φ => by
      simp only [RunJoins, shiftL, Prod.ext_iff]
      constructor
      · rintro ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
      · rintro ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
  | .table _ _ _, o, x, y, φ => by
      simp only [RunJoins, shiftL, Prod.ext_iff]
      constructor
      · rintro ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
      · rintro ⟨j, hj, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩; exact ⟨j, hj, ⟨by omega, h2⟩, ⟨by omega, h4⟩, h5⟩
  | .occ _, _, _, _, _ => by simp [RunJoins]
  | .identity _, _, _, _, _ => by simp [RunJoins]
  | .cup _, _, _, _, _ => by simp [RunJoins]
  | .cap _, _, _, _, _ => by simp [RunJoins]
  | .comp f g, o, x, y, φ => by
      have hc : (∃ (k : ℕ) (a b : Bool), (runTgt ws f o)[k]? = some (shiftL o x, a) ∧
            (runSrc ws g (o + leafCount f))[k]? = some (shiftL o y, b) ∧ φ = (a != b)) ↔
          (∃ (k : ℕ) (a b : Bool), (runTgt ws f 0)[k]? = some (x, a) ∧
            (runSrc ws g (0 + leafCount f))[k]? = some (y, b) ∧ φ = (a != b)) := by
        have e1 : runSrc ws g (o + leafCount f) = (runSrc ws g (0 + leafCount f)).map (shiftLB o) := by
          rw [runSrc_offset ws g (o + leafCount f), runSrc_offset ws g (0 + leafCount f), List.map_map,
            shiftLB_add, Nat.zero_add, Nat.add_comm o]
        rw [runTgt_offset ws f o, e1]
        simp only [getElem?_map_shiftLB]
      simp only [RunJoins]
      rw [runJoins_offset f o x y φ, runJoins_offset_arm ws g (runJoins_offset g) o x y φ, hc]
  | .tensor f g, o, x, y, φ => by
      simp only [RunJoins]
      rw [runJoins_offset f o x y φ, runJoins_offset_arm ws g (runJoins_offset g) o x y φ]

end Offset

end SymPlGH.Paper.Section14Record
