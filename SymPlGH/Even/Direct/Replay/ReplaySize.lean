module

public import SymPlGH.Even.Direct.Replay.ReplayGood

/-!
# The size of a replay state from its counts

Lemma 14.23 (the count) and Lemma 14.34 (the program has
polynomial size). The bit length of a replay state is at most a constant times the square of its number of objects
times the bit length of the largest number written in it (`macroState_size_le`): every list of the state has at
most `objectCount` entries (the nesting record when it has at most one entry per port), every entry is a bounded
tuple of numbers or a recipe with at most `objectCount` constructors, and every number has at most `Nat.size B` bits
when the state has its numbers below `B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record SymPlGH.NativeOwner

/-- A number at most `B` has bit size at most the size of `B`. -/
theorem nat_size_le_of_le {v B : ℕ} (h : v ≤ B) : natBitEncoding.size v ≤ Nat.size B := by
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le_size h

/-- The serialization of an expression has one token per constructor. -/
theorem length_serialize (e : Expr) : e.serialize.length = e.nodeCount := by
  induction e with
  | coupon => rfl
  | identity => rfl
  | cup => rfl
  | cap => rfl
  | comp f g ihf ihg => simp only [Expr.serialize, Expr.nodeCount, List.length_append, ihf, ihg]; rfl
  | tensor f g ihf ihg => simp only [Expr.serialize, Expr.nodeCount, List.length_append, ihf, ihg]; rfl

/-- A token with its numbers below `B` has at most `7 · size B + 3` bits. -/
theorem token_size_le {B : ℕ} (t : Token) (h : t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2.1 ≤ B ∧ t.2.2.2 ≤ B) :
    tokenBits.size t ≤ 7 * Nat.size B + 3 := by
  have h1 := nat_size_le_of_le h.1
  have h2 := nat_size_le_of_le h.2.1
  have h3 := nat_size_le_of_le h.2.2.1
  have h4 := nat_size_le_of_le h.2.2.2
  simp only [tokenBits, prodBitEncoding_size]
  omega

/-- A recipe with its numbers below `B` has at most `2 · (n · (7 · size B + 4) + 1)` bits, `n` its constructors. -/
theorem expr_size_le {B : ℕ} (e : Expr) (h : e.NumbersBelow B) :
    exprBits.size e ≤ 2 * (e.nodeCount * (7 * Nat.size B + 4) + 1) := by
  change (listBitEncoding tokenBits).size e.serialize ≤ _
  have := listBitEncoding_size_le tokenBits e.serialize (7 * Nat.size B + 3) fun t ht => token_size_le t (h t ht)
  rw [length_serialize] at this
  simpa using this

/-- A word node with bounded codes has bounded size. -/
theorem wordNode_size_le {B : ℕ} (nd : WordNode ℕ ℕ)
    (h : (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B) :
    wordNodeBits.size nd ≤ 5 * Nat.size B + 2 := by
  have h1 := nat_size_le_of_le h.1
  have h2 := nat_size_le_of_le h.2.1
  have h3 := nat_size_le_of_le h.2.2
  change (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size (wordNodeCode nd) ≤ _
  simp only [prodBitEncoding_size]
  omega

/-- A member of a list of naturals is at most its sum. -/
theorem replay_le_sum_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := List.le_sum_of_mem h

/-- The arithmetic of `macroState_size_le`. -/
theorem size_arith (O b a1 a2 a3 a4 a5 a6 a7 : ℕ) (O1 : 1 ≤ O)
    (h1 : a1 ≤ 2 * (O * (5 * b + 3) + 1)) (h2 : a2 ≤ 2 * (O * (3 * b + 2) + 1))
    (h3 : a3 ≤ 2 * (O * (2 * (2 * (O * (7 * b + 4) + 1) + 1) + 1 + 2 * (O * (2 * b + 3) + 1) + 1) + 1))
    (h4 : a4 ≤ 2 * (O * (2 * b + 1 + 2 * (O * (5 * b + 3) + 1) + 1) + 1)) (h5 : a5 ≤ 2 * (O * (3 * b + 2) + 1))
    (h6 : a6 ≤ 2 * (O * (2 * (O * (7 * b + 4) + 1) + 1) + 1)) (h7 : a7 ≤ 2 * (O * (5 * b + 4) + 1)) :
    2 * (2 * a1 + 1 + (2 * a2 + 1 + a3)) + 1 + (2 * a4 + 1 + (2 * a5 + 1 + (2 * a6 + 1 + a7))) ≤
      1000 * O ^ 2 * (b + 1) := by
  have OO : O ≤ O * O := Nat.le_mul_of_pos_left O O1
  have Y1 : 1 ≤ O * O * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have P1 : O * (b + 1) ≤ O * O * (b + 1) := Nat.mul_le_mul_right _ OO
  have P2 : O ≤ O * O * (b + 1) := OO.trans (Nat.le_mul_of_pos_right _ (by omega))
  have e1 : O * b ≤ O * O * (b + 1) := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ b)) P1
  have e2 : O * (O * b) ≤ O * O * (b + 1) := by
    calc O * (O * b) = O * O * b := (Nat.mul_assoc _ _ _).symm
      _ ≤ O * O * (b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ b)
  have e3 : O * O ≤ O * O * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hres : 1000 * O ^ 2 * (b + 1) = 1000 * (O * O * (b + 1)) := by ring
  rw [hres]
  have f1 : O * (5 * b + 3) = 5 * (O * b) + 3 * O := by ring
  have f2 : O * (3 * b + 2) = 3 * (O * b) + 2 * O := by ring
  have f3 : O * (2 * (2 * (O * (7 * b + 4) + 1) + 1) + 1 + 2 * (O * (2 * b + 3) + 1) + 1) =
      28 * (O * (O * b)) + 16 * (O * O) + 4 * (O * (O * b)) + 6 * (O * O) + 10 * O := by ring
  have f4 : O * (2 * b + 1 + 2 * (O * (5 * b + 3) + 1) + 1) =
      2 * (O * b) + 10 * (O * (O * b)) + 6 * (O * O) + 4 * O := by ring
  have f6 : O * (2 * (O * (7 * b + 4) + 1) + 1) = 14 * (O * (O * b)) + 8 * (O * O) + 3 * O := by ring
  have f7 : O * (5 * b + 4) = 5 * (O * b) + 4 * O := by ring
  rw [f1] at h1; rw [f2] at h2 h5; rw [f3] at h3; rw [f4] at h4; rw [f6] at h6; rw [f7] at h7
  omega

/-- **The bit length of a replay state** (for Lemma 14.13): with its numbers below `B` and at most one entry of its
nesting record per port, at most `1000 · (objectCount + 1)² · (size B + 1)`. -/
theorem macroState_size_le {B : ℕ} (m : MacroState) (h : m.NumbersBelow B)
    (nested : m.nesting.length ≤ (portList m.1.2.2).length) :
    macroStateBits.size m ≤ 1000 * (m.objectCount + 1) ^ 2 * (Nat.size B + 1) := by
  obtain ⟨hw, hr, hv, he, hs, hp, hn⟩ := h
  set O := m.objectCount + 1 with hO
  have O1 : 1 ≤ O := by omega
  -- the lengths and the recipe sizes are at most the objects
  have lw : m.1.1.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have lr : m.1.2.1.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have lv : m.1.2.2.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have le : m.wiring.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have ls : m.strands.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have lp : m.probes.length ≤ O := by simp only [hO, MacroState.objectCount]; omega
  have ln : m.nesting.length ≤ O := by
    have hports : (portList m.1.2.2).length = (m.1.2.2.map fun v => v.2.length).sum := by
      simp only [portList, List.length_flatMap, List.length_map]
    simp only [hO, MacroState.objectCount]; omega
  have recipeLe : ∀ v ∈ m.1.2.2, ∀ e, v.1 = .inr e → e.nodeCount ≤ O := by
    intro v hv' e he'
    have : v.recipeCount ≤ (m.1.2.2.map MacroVertex.recipeCount).sum :=
      replay_le_sum_of_mem (List.mem_map_of_mem hv')
    have hrc : v.recipeCount = e.nodeCount := by simp [MacroVertex.recipeCount, he']
    simp only [hO, MacroState.objectCount]; omega
  have portLe : ∀ v ∈ m.1.2.2, v.2.length ≤ O := by
    intro v hv'
    have : v.2.length ≤ (m.1.2.2.map fun v => v.2.length).sum := replay_le_sum_of_mem (List.mem_map_of_mem hv')
    simp only [hO, MacroState.objectCount]; omega
  have intLe : ∀ ev ∈ m.wiring, ev.2.length ≤ O := by
    intro ev hev
    have : ev.2.length ≤ (m.wiring.map fun ev => ev.2.length).sum := replay_le_sum_of_mem (List.mem_map_of_mem hev)
    simp only [hO, MacroState.objectCount]; omega
  have probeLe : ∀ e ∈ m.probes, e.nodeCount ≤ O := by
    intro e he'
    have : e.nodeCount ≤ (m.probes.map Expr.nodeCount).sum := replay_le_sum_of_mem (List.mem_map_of_mem he')
    simp only [hO, MacroState.objectCount]; omega
  -- the parts
  have A1 : (listBitEncoding wordNodeBits).size m.1.1 ≤ 2 * (O * (5 * B.size + 3) + 1) := by
    refine (listBitEncoding_size_le _ _ (5 * B.size + 2) fun nd hnd => wordNode_size_le nd (hw nd hnd)).trans ?_
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ lw) 1)
  have A2 : (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.1.2.1 ≤ 2 * (O * (3 * B.size + 2) + 1) := by
    refine (listBitEncoding_size_le _ _ (3 * B.size + 1) fun r hr' => ?_).trans ?_
    · have := nat_size_le_of_le (hr r hr').1
      have := nat_size_le_of_le (hr r hr').2
      simp only [prodBitEncoding_size]; omega
    · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ lr) 1)
  have vertexLe : ∀ v ∈ m.1.2.2, macroVertexBits.size v ≤ 2 * (2 * (O * (7 * B.size + 4) + 1) + 1) + 1 +
      2 * (O * (2 * B.size + 3) + 1) := by
    intro v hv'
    obtain ⟨hl, hexp, hports⟩ := hv v hv'
    simp only [macroVertexBits, prodBitEncoding_size]
    have first : (sumBitEncoding natBitEncoding exprBits).size v.1 ≤ 2 * (O * (7 * B.size + 4) + 1) + 1 := by
      rcases hv1 : v.1 with l | e
      · rw [sumBitEncoding_size_inl]
        have := nat_size_le_of_le (hl l hv1)
        have : B.size ≤ 2 * (O * (7 * B.size + 4) + 1) := by nlinarith
        omega
      · rw [sumBitEncoding_size_inr]
        have := (expr_size_le e (hexp e hv1)).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
          (Nat.mul_le_mul_right _ (recipeLe v hv' e hv1)) 1))
        omega
    have second : (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding)).size v.2 ≤
        2 * (O * (2 * B.size + 3) + 1) := by
      refine (listBitEncoding_size_le _ _ (2 * B.size + 2) fun p hp' => ?_).trans ?_
      · have := nat_size_le_of_le (hports p hp')
        simp only [prodBitEncoding_size, boolBitEncoding_size]; omega
      · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (portLe v hv')) 1)
    omega
  have A3 : (listBitEncoding macroVertexBits).size m.1.2.2 ≤ 2 * (O * (2 * (2 * (O * (7 * B.size + 4) + 1) + 1) + 1 +
      2 * (O * (2 * B.size + 3) + 1) + 1) + 1) := by
    refine (listBitEncoding_size_le _ _ _ vertexLe).trans ?_
    exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ lv) 1)
  have A4 : (listBitEncoding wiringEventBits).size m.wiring ≤ 2 * (O * (2 * B.size + 1 + 2 * (O * (5 * B.size + 3) + 1) + 1) + 1) := by
    refine (listBitEncoding_size_le _ _ (2 * B.size + 1 + 2 * (O * (5 * B.size + 3) + 1)) fun ev hev => ?_).trans ?_
    · obtain ⟨hk, hiv⟩ := he ev hev
      simp only [wiringEventBits, prodBitEncoding_size]
      have := nat_size_le_of_le hk
      have : (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding))).size
          ev.2 ≤ 2 * (O * (5 * B.size + 3) + 1) := by
        refine (listBitEncoding_size_le _ _ (5 * B.size + 2) fun iv hiv' => ?_).trans ?_
        · have := nat_size_le_of_le (hiv iv hiv').1
          have := nat_size_le_of_le (hiv iv hiv').2.1
          have := nat_size_le_of_le (hiv iv hiv').2.2
          simp only [prodBitEncoding_size]; omega
        · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (intLe ev hev)) 1)
      omega
    · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 1)
  have A5 : (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.strands ≤ 2 * (O * (3 * B.size + 2) + 1) := by
    refine (listBitEncoding_size_le _ _ (3 * B.size + 1) fun st hst => ?_).trans ?_
    · have := nat_size_le_of_le (hs st hst).1
      have := nat_size_le_of_le (hs st hst).2
      simp only [prodBitEncoding_size]; omega
    · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ ls) 1)
  have A6 : (listBitEncoding exprBits).size m.probes ≤ 2 * (O * (2 * (O * (7 * B.size + 4) + 1) + 1) + 1) := by
    refine (listBitEncoding_size_le _ _ (2 * (O * (7 * B.size + 4) + 1)) fun e he' => ?_).trans ?_
    · exact (expr_size_le e (hp e he')).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (probeLe e he')) 1))
    · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ lp) 1)
  have A7 : (listBitEncoding (prodBitEncoding natBitEncoding
      (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))).size m.nesting ≤
      2 * (O * (5 * B.size + 4) + 1) := by
    refine (listBitEncoding_size_le _ _ (5 * B.size + 3) fun ne hne => ?_).trans ?_
    · obtain ⟨h1, h2⟩ := hn ne hne
      have := nat_size_le_of_le h1
      simp only [prodBitEncoding_size]
      rcases hne2 : ne.2 with _ | p
      · rw [optionBitEncoding_size_none]; omega
      · rw [optionBitEncoding_size_some, prodBitEncoding_size]
        have := nat_size_le_of_le (h2 p hne2).1
        have := nat_size_le_of_le (h2 p hne2).2
        omega
    · exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ ln) 1)
  -- assemble
  have total : macroStateBits.size m =
      2 * (2 * (listBitEncoding wordNodeBits).size m.1.1 + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.1.2.1 + 1 +
          (listBitEncoding macroVertexBits).size m.1.2.2)) + 1 +
      (2 * (listBitEncoding wiringEventBits).size m.wiring + 1 +
        (2 * (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size m.strands + 1 +
          (2 * (listBitEncoding exprBits).size m.probes + 1 +
            (listBitEncoding (prodBitEncoding natBitEncoding
              (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))).size m.nesting))) := by
    simp only [macroStateBits, macroBits, prodBitEncoding_size]
  rw [total]
  exact size_arith _ _ _ _ _ _ _ _ _ O1 A1 A2 A3 A4 A5 A6 A7

end SymPlGH.Record.Direct
