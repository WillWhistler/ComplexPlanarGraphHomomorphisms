module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramAdjacency
public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramPhase

/-!
# The label system and the phase at a label word

A label word of length `2n` holds the first bits of all vertices followed by their
second bits. The written label system has exactly the words of the labellings in
the solution space as solutions, and the phase computed at a word is the phase of
its labelling: the quartic phase plus the linear terms of the pinned frequencies.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured

/-! ## The pin table -/

theorem getD_foldl_set : ∀ (pins : List (ℕ × ℕ)) (table : List (Option ℕ)) (v : ℕ),
    (pins.map Prod.fst).Nodup →
      (pins.foldl (fun t pin => t.set pin.1 (some pin.2)) table).getD v none =
        match pins.find? (fun pin => pin.1 = v) with
        | some pin => if v < table.length then some pin.2 else none
        | none => table.getD v none
  | [], table, v, _ => by simp
  | pin :: rest, table, v, hnodup => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rw [List.foldl_cons, getD_foldl_set rest _ v hnodup.2, List.find?_cons]
    by_cases hv : pin.1 = v
    · have hnone : rest.find? (fun q => q.1 = v) = none := by
        rw [List.find?_eq_none]
        intro q hq hqv
        exact hnodup.1 ⟨q, hq, (of_decide_eq_true hqv).trans hv.symm⟩
      rw [hnone]
      simp only [hv, decide_true]
      subst hv
      by_cases hlt : pin.1 < table.length
      · simp [hlt, List.getD_eq_getElem?_getD]
      · simp [hlt, List.getD_eq_getElem?_getD]
    · simp only [hv, decide_false]
      cases rest.find? (fun q => q.1 = v) with
      | some q => simp [List.length_set]
      | none =>
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_set_ne hv]

variable (source : PinnedGraphCode 64)

theorem pinTable_getD (hnodup : (source.pins.map Prod.fst).Nodup)
    (v : Fin source.val.1.val.variableCount) :
    (pinTable source.val.1.val.variableCount source.val.2).getD v none =
      if v ∈ pinnedSet source then some (pinState (by norm_num) source v).val else none := by
  have hraw := pinnedGraphCode_pins_raw source
  have hnodup' : (source.val.2.map Prod.fst).Nodup := by
    have : source.val.2.map Prod.fst = (source.pins.map Prod.fst).map Fin.val := by
      rw [← hraw, List.map_map, List.map_map]
      rfl
    rw [this]
    exact hnodup.map Fin.val_injective
  rw [pinTable, getD_foldl_set _ _ _ hnodup', ← hraw, List.find?_map]
  have hpred : ((fun p : ℕ × ℕ => decide (p.1 = v.val)) ∘
      fun pin : Fin source.val.1.val.variableCount × Fin 64 => (pin.1.val, pin.2.val)) =
      fun pin => decide (pin.1 = v) := by
    funext pin
    simp [Fin.val_inj]
  rw [hpred]
  simp only [List.length_replicate, v.isLt, ite_true]
  unfold pinState pinnedSet
  cases hf : source.pins.find? (fun pin => pin.1 = v) with
  | some pin =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpv := of_decide_eq_true (List.find?_some
      (p := fun pin : Fin source.val.1.val.variableCount × Fin 64 => decide (pin.1 = v)) hf)
    have hv : v ∈ (source.pins.map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      exact ⟨pin, hmem, hpv⟩
    simp [hv]
  | none =>
    have hv : v ∉ (source.pins.map Prod.fst).toFinset := by
      simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
      intro pin hmem hpv
      have := List.find?_eq_none.mp hf pin hmem
      simp [hpv] at this
    simp [hv]

/-! ## Label words -/

/-- The labelling of a label word: the first bit of `v` at position `v`, the
second at position `n + v`. -/
def labelOfWord {n : ℕ} (a : Fin (2 * n) → Bool) (v : Fin n) : ZMod 2 × ZMod 2 :=
  (boolToF2 (a ⟨v, by omega⟩), boolToF2 (a ⟨n + v, by omega⟩))

theorem ofFn_split {n : ℕ} (a : Fin (2 * n) → Bool) :
    List.ofFn a = List.ofFn (fun i : Fin n => a ⟨i, by omega⟩) ++
      List.ofFn (fun i : Fin n => a ⟨n + i, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    rw [List.getElem_append]
    split_ifs with h
    · simp
    · simp only [List.getElem_ofFn]
      congr 1
      ext
      simp at h ⊢
      omega

theorem boolDot_append : ∀ (l₁ m₁ l₂ m₂ : List Bool), l₁.length = m₁.length →
    boolDot (l₁ ++ l₂) (m₁ ++ m₂) = (boolDot l₁ m₁ ^^ boolDot l₂ m₂)
  | [], [], _, _, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: l₁, y :: m₁, l₂, m₂, h => by
    simp only [List.cons_append, boolDot_cons]
    rw [boolDot_append l₁ m₁ l₂ m₂ (by simpa using h), Bool.xor_assoc]

theorem boolDot_replicate_false' : ∀ (n : ℕ) (l : List Bool), boolDot (List.replicate n false) l =
    false
  | 0, _ => by simp
  | n + 1, [] => by simp
  | n + 1, _ :: l => by
    rw [List.replicate_succ, boolDot_cons, boolDot_replicate_false' n l]
    simp

theorem stateLabel_eq : ∀ s : Fin 64, (twistDecode (twistColour s).2.1).2 =
    (boolToF2 (s.val.testBit 2), boolToF2 (s.val.testBit 1)) := by decide

theorem stateFrequency_eq : ∀ s : Fin 64, (twistDecode (twistColour s).2.1).1 =
    (boolToF2 (s.val.testBit 4), boolToF2 (s.val.testBit 3)) := by decide

/-- The pinned colours of the code. -/
def pinColours (v : Fin source.val.1.val.variableCount) : Colour 16 :=
  twistColour (pinState (by norm_num) source v)

theorem adjacencyRow_length (v : Fin source.val.1.val.variableCount) :
    ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v []).length =
      source.val.1.val.variableCount :=
  adjacencyRows_getD_length _ v.isLt

theorem neighbourSum_labelOfWord_fst
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) (v : Fin source.val.1.val.variableCount) :
    boolToF2 (boolDot ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v [])
        (List.ofFn fun i : Fin source.val.1.val.variableCount => a ⟨i, by omega⟩)) =
      (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).1 := by
  rw [boolDot_adjacencyRow]
  have h := map_neighbourSum (codeGraph source.val.1) (labelOfWord a) (AddMonoidHom.fst _ _) v
  simp only [AddMonoidHom.coe_fst] at h
  rw [h]
  rfl

theorem neighbourSum_labelOfWord_snd
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) (v : Fin source.val.1.val.variableCount) :
    boolToF2 (boolDot ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v [])
        (List.ofFn fun i : Fin source.val.1.val.variableCount =>
          a ⟨source.val.1.val.variableCount + i, by omega⟩)) =
      (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).2 := by
  rw [boolDot_adjacencyRow]
  have h := map_neighbourSum (codeGraph source.val.1) (labelOfWord a) (AddMonoidHom.snd _ _) v
  simp only [AddMonoidHom.coe_snd] at h
  rw [h]
  rfl

theorem bool_false_iff (b : Bool) : b = false ↔ boolToF2 b = 0 := by cases b <;> decide

/-- **The label system has the solution space as solutions.** -/
theorem labelRows_satisfied_iff (hnodup : (source.pins.map Prod.fst).Nodup)
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) :
    (∀ row ∈ labelRows source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2),
        BoolParityRow.Satisfied row (List.ofFn a)) ↔
      labelOfWord a ∈ solutionSet (codeGraph source.val.1) (pinnedSet source)
        (pinLabelBits twistDecode (pinColours source)) := by
  have hrow : ∀ (c : Bool) (v : Fin source.val.1.val.variableCount), BoolParityRow.Satisfied
      (labelRow source.val.1.val.variableCount c v
        ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v [])
        ((pinTable source.val.1.val.variableCount source.val.2).getD v none)) (List.ofFn a) ↔
      if v ∈ pinnedSet source then
        (if c then (labelOfWord a v).2 else (labelOfWord a v).1) =
          (if c then (pinLabelBits twistDecode (pinColours source) v).2
            else (pinLabelBits twistDecode (pinColours source) v).1)
      else (if c then (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).2
        else (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).1) = 0 := by
    intro c v
    rw [pinTable_getD source hnodup v]
    by_cases hv : v ∈ pinnedSet source
    · rw [ite_eq_left hv, ite_eq_left hv]
      unfold labelRow BoolParityRow.Satisfied
      have hs := stateLabel_eq (pinState (by norm_num) source v)
      simp only [pinLabelBits, pinColours, hs]
      cases c
      · simp only [Bool.false_eq_true, ite_false]
        rw [bool_eq_iff_boolToF2, boolDot_unitWord a ⟨v, by omega⟩]
        rfl
      · simp only [ite_true]
        rw [bool_eq_iff_boolToF2, boolDot_unitWord a ⟨source.val.1.val.variableCount + v, by omega⟩]
        rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
      unfold labelRow BoolParityRow.Satisfied
      rw [ofFn_split, bool_false_iff]
      cases c
      · simp only [Bool.false_eq_true, ite_false]
        rw [boolDot_append _ _ _ _ (by rw [adjacencyRow_length]; simp), boolDot_replicate_false',
          Bool.xor_false, neighbourSum_labelOfWord_fst]
      · simp only [ite_true]
        rw [boolDot_append _ _ _ _ (by simp), boolDot_replicate_false', Bool.false_xor,
          neighbourSum_labelOfWord_snd]
  constructor
  · intro h
    have hall : ∀ (c : Bool) (v : Fin source.val.1.val.variableCount), _ := fun c v =>
      (hrow c v).mp (h _ (by
        simp only [labelRows, List.mem_append, List.mem_map, List.mem_range]
        cases c <;> first
          | exact Or.inl ⟨v, v.isLt, rfl⟩
          | exact Or.inr ⟨v, v.isLt, rfl⟩))
    refine ⟨fun v hv => Prod.ext ?_ ?_, fun v hv => Prod.ext ?_ ?_⟩
    · simpa [hv] using hall false v
    · simpa [hv] using hall true v
    · simpa [hv] using hall false v
    · simpa [hv] using hall true v
  · rintro ⟨hpin, hfree⟩ row hmem
    simp only [labelRows, List.mem_append, List.mem_map, List.mem_range] at hmem
    have key : ∀ (c : Bool) (v : Fin source.val.1.val.variableCount), BoolParityRow.Satisfied
        (labelRow source.val.1.val.variableCount c v
          ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v [])
          ((pinTable source.val.1.val.variableCount source.val.2).getD v none)) (List.ofFn a) := by
      intro c v
      rw [hrow]
      by_cases hv : v ∈ pinnedSet source
      · rw [ite_eq_left hv, hpin v hv]
      · rw [ite_eq_right hv, hfree v hv]
        cases c <;> rfl
    rcases hmem with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact key false ⟨v, hv⟩
    · exact key true ⟨v, hv⟩

/-! ## The phase at a label word -/

theorem boolToF2_foldl_xor {α : Type} (g : α → Bool) : ∀ (l : List α) (b : Bool),
    boolToF2 (l.foldl (fun acc e => acc ^^ g e) b) = boolToF2 b +
        (l.map fun e => boolToF2 (g e)).sum
  | [], b => by simp
  | e :: l, b => by
    rw [List.foldl_cons, boolToF2_foldl_xor g l, List.map_cons, List.sum_cons, boolToF2_xor]
    ring

theorem boolToF2_phaseEdgeTerm : ∀ x₁ x₂ k₁ k₂ y₁ y₂ l₁ l₂ : Bool,
    boolToF2 (phaseEdgeTerm (x₁, x₂) (k₁, k₂) (y₁, y₂) (l₁, l₂)) =
      quadQ (boolToF2 x₁, boolToF2 x₂) * quadQ (boolToF2 y₁, boolToF2 y₂) +
        dot (boolToF2 k₁, boolToF2 k₂) (boolToF2 y₁, boolToF2 y₂) +
          dot (boolToF2 l₁, boolToF2 l₂) (boolToF2 x₁, boolToF2 x₂) := by
  decide

theorem getD_ofFn_false {n : ℕ} (a : Fin n → Bool) (i : Fin n) :
    (List.ofFn a).getD i false = a i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The frequency bits at a vertex, as read from the pin table. -/
theorem pinFrequencyBits_getD (hnodup : (source.pins.map Prod.fst).Nodup)
    (v : Fin source.val.1.val.variableCount) :
    (pinFrequencyBits (pinTable source.val.1.val.variableCount source.val.2)).getD v
        (false, false) =
      if v ∈ pinnedSet source then
        ((pinState (by norm_num) source v).val.testBit 4,
            (pinState (by norm_num) source v).val.testBit 3)
      else (false, false) := by
  unfold pinFrequencyBits
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, pinTable_length]; exact v.isLt),
    List.getElem_map]
  have h := pinTable_getD source hnodup v
  rw [List.getD_eq_getElem _ _ (by rw [pinTable_length]; exact v.isLt)] at h
  rw [h]
  split_ifs <;> rfl

/-- **The phase at a label word is the phase of its labelling.** -/
theorem cofacialPhaseAt_eq (hnodup : (source.pins.map Prod.fst).Nodup)
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) :
    boolToF2 (cofacialPhaseAt source.val.1.val.variableCount (codeEdges source)
        (pinFrequencyBits (pinTable source.val.1.val.variableCount source.val.2)) (List.ofFn a)) =
      pinPhase (codeGraph source.val.1) (pinnedSet source)
        (pinIndexBits twistDecode (pinColours source)) (labelOfWord a) := by
  classical
  let k₀ : Fin source.val.1.val.variableCount → ZMod 2 × ZMod 2 := fun v =>
    if v ∈ pinnedSet source then pinIndexBits twistDecode (pinColours source) v else 0
  have hlin : pinLinear (codeGraph source.val.1) (pinnedSet source)
      (pinIndexBits twistDecode (pinColours source))
      (labelOfWord a) = ∑ v, dot (k₀ v) (neighbourSum (codeGraph source.val.1)
          (labelOfWord a) v) := by
    simp only [pinLinear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, k₀]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ pinnedSet source)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ v ∈ Finset.univ.filter (fun v => v ∉ pinnedSet source),
        dot (if v ∈ pinnedSet source then pinIndexBits twistDecode (pinColours source) v else 0)
          (neighbourSum (codeGraph source.val.1) (labelOfWord a) v) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [Finset.mem_filter] at hv
      simp [hv.2, dot]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun v hv => by rw [ite_eq_left hv]
  unfold cofacialPhaseAt pinPhase
  rw [hlin, sum_dot_neighbourSum, quarticPhase, ← Finset.sum_add_distrib, boolToF2_foldl_xor,
    boolToF2_false, zero_add, codeEdges_eq_ofFn, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Function.comp_apply, phaseLabel]
  have hl : ∀ w : Fin source.val.1.val.variableCount,
      ((List.ofFn a).getD w false, (List.ofFn a).getD (source.val.1.val.variableCount + w) false) =
      (a ⟨w, by omega⟩, a ⟨source.val.1.val.variableCount + w, by omega⟩) := by
    intro w
    rw [getD_ofFn_false a ⟨w, by omega⟩, getD_ofFn_false a
        ⟨source.val.1.val.variableCount + w, by omega⟩]
  rw [hl, hl, pinFrequencyBits_getD source hnodup, pinFrequencyBits_getD source hnodup]
  have hk : ∀ w : Fin source.val.1.val.variableCount, k₀ w = if w ∈ pinnedSet source then
      (boolToF2 ((pinState (by norm_num) source w).val.testBit 4),
        boolToF2 ((pinState (by norm_num) source w).val.testBit 3)) else (0, 0) := by
    intro w
    simp only [k₀, pinIndexBits, pinColours, stateFrequency_eq]
    rfl
  rw [hk, hk]
  have hif : ∀ (p : Prop) [Decidable p] (b c : Bool),
      (if p then ((boolToF2 b, boolToF2 c) : ZMod 2 × ZMod 2) else (0, 0)) =
        (boolToF2 (if p then b else false), boolToF2 (if p then c else false)) := by
    intro p _ b c
    split_ifs <;> rfl
  have hpair : ∀ (p : Prop) [Decidable p] (b c : Bool),
      (if p then (b, c) else (false, false)) =
          (if p then b else false, if p then c else false) := by
    intro p _ b c
    split_ifs <;> rfl
  rw [hif, hif, hpair, hpair, boolToF2_phaseEdgeTerm]
  simp only [labelOfWord]
  ring

end SymPlGH.Paper.RealHadamard
