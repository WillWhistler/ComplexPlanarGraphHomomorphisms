module

public import SymPlGH.Paper.RealHadamard.CofacialPinsFacesSpec

/-!
# The group rows of a sector

The row of a group and bit is the sum of the block adjacency rows of the pins of
the group, so a label word satisfies it exactly when the group total of its
labelling has the prescribed bit.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured

theorem pinState_val {d : ℕ} (hd : 0 < d) (source : PinnedGraphCode d)
    (v : Fin source.val.1.val.variableCount) :
    (pinState hd source v).val = ((source.val.2.find? fun p => p.1 = v.val).map Prod.snd).getD
        0 := by
  have hraw := pinnedGraphCode_pins_raw source
  rw [← hraw, List.find?_map]
  have hpred : ((fun p : ℕ × ℕ => decide (p.1 = v.val)) ∘
      fun pin : Fin source.val.1.val.variableCount × Fin d => (pin.1.val, pin.2.val)) =
      fun pin => decide (pin.1 = v) := by
    funext pin
    simp [Fin.val_inj]
  rw [hpred]
  unfold pinState
  cases source.pins.find? (fun pin => decide (pin.1 = v)) <;> rfl

theorem pinTable_getD_gen {d : ℕ} (hd : 0 < d) (source : PinnedGraphCode d)
    (hnodup : (source.pins.map Prod.fst).Nodup) (v : Fin source.val.1.val.variableCount) :
    (pinTable source.val.1.val.variableCount source.val.2).getD v none =
      if v ∈ pinnedSet source then some (pinState hd source v).val else none := by
  have hnodup' : (source.val.2.map Prod.fst).Nodup := (nodup_pins_iff source).mp hnodup
  rw [pinTable, getD_foldl_set _ _ _ hnodup', pinState_val]
  simp only [List.length_replicate, v.isLt, ite_true]
  cases hf : source.val.2.find? (fun p => decide (p.1 = v.val)) with
  | some pin =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpv := of_decide_eq_true (List.find?_some (p := fun p : ℕ × ℕ => decide (p.1 = v.val)) hf)
    have hv : v ∈ pinnedSet source := (mem_pinnedSet_iff source v).mpr ⟨pin.2, by
      rw [← hpv]; exact hmem⟩
    simp [hv]
  | none =>
    have hv : v ∉ pinnedSet source := fun hv => by
      obtain ⟨s, hs⟩ := (mem_pinnedSet_iff source v).mp hv
      have := List.find?_eq_none.mp hf _ hs
      simp at this
    simp [hv]

variable {k : ℕ}

theorem colourOnlyCode_pinState (source : PinnedGraphCode (64 * k)) (hk : 0 < k)
    (v : Fin source.val.1.val.variableCount) :
    (pinState (by norm_num) (colourOnlyCode source) v).val =
        (pinState (by omega) source v).val % 64 := by
  rw [pinState_val (by omega) source v]
  refine (pinState_val (by norm_num) (colourOnlyCode source) v).trans ?_
  change ((colourPins source.val.2).find? _ |>.map Prod.snd).getD 0 = _
  unfold colourPins
  rw [List.find?_map]
  have hpred : ((fun p : ℕ × ℕ => decide (p.1 = v.val)) ∘ fun pin : ℕ × ℕ => (pin.1, pin.2 % 64)) =
      fun p => decide (p.1 = v.val) := rfl
  rw [hpred]
  cases source.val.2.find? (fun p => decide (p.1 = v.val)) <;> rfl

theorem boolToF2_boolDot_foldl_xor {α : Type} (R : α → List Bool) (w : List Bool) (m : ℕ) :
    ∀ (L : List α) (init : List Bool), init.length = m → (∀ v ∈ L, (R v).length = m) →
      boolToF2 (boolDot (L.foldl (fun acc v => boolRowXor acc (R v)) init) w) =
        boolToF2 (boolDot init w) + (L.map fun v => boolToF2 (boolDot (R v) w)).sum
  | [], init, _, _ => by simp
  | v :: L, init, hinit, hR => by
    rw [List.foldl_cons, boolToF2_boolDot_foldl_xor R w m L _ (by
        simp [boolRowXor, hinit, hR v (List.mem_cons_self ..)])
            (fun u hu => hR u (List.mem_cons_of_mem _ hu)),
      boolDot_rowXor _ _ _ (by rw [hinit, hR v (List.mem_cons_self ..)]), boolToF2_xor,
      List.map_cons, List.sum_cons]
    ring

theorem sum_filter_range {M : Type} [AddCommMonoid M] (q : ℕ → Bool) (g : ℕ → M) : ∀ n : ℕ,
    (((List.range n).filter q).map g).sum = ∑ v : Fin n, if q v then g v else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append,
        sum_filter_range q g n,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases h : q n <;> simp [h]

theorem shore_bit_eq : ∀ s : Fin 64, (twistColour s).1 = s.val.testBit 5 := by decide

theorem testBit_mod_64 (s i : ℕ) (hi : i < 6) : (s % 64).testBit i = s.testBit i := by
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, Nat.testBit_mod_two_pow]
  simp [hi]

theorem boolDot_blockRow (source : PinnedGraphCode 64)
    (a : Fin (2 * source.val.1.val.variableCount) → Bool)
    (c : Bool) (v : Fin source.val.1.val.variableCount) :
    boolToF2 (boolDot (blockRow source.val.1.val.variableCount c
        ((adjacencyRows source.val.1.val.variableCount (codeEdges source)).getD v []))
            (List.ofFn a)) =
      if c then (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).2
      else (neighbourSum (codeGraph source.val.1) (labelOfWord a) v).1 := by
  unfold blockRow
  rw [ofFn_split]
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    rw [boolDot_append _ _ _ _ (by rw [adjacencyRow_length]; simp), boolDot_replicate_false',
      Bool.xor_false, neighbourSum_labelOfWord_fst]
  · simp only [ite_true]
    rw [boolDot_append _ _ _ _ (by simp), boolDot_replicate_false', Bool.false_xor,
      neighbourSum_labelOfWord_snd]

theorem bitsToF2_eq_iff (x y : Bool) (l : Bool × Bool) :
    ((boolToF2 x, boolToF2 y) : ZMod 2 × ZMod 2) = bitsToF2 l ↔ x = l.1 ∧ y = l.2 := by
  obtain ⟨l1, l2⟩ := l
  simp only [bitsToF2, Prod.mk.injEq]
  rw [← bool_eq_iff_boolToF2, ← bool_eq_iff_boolToF2]

theorem groupRow_dot (n : ℕ) (adjacency : List (List Bool)) (table : List (Option ℕ))
    (key : ℕ × Bool × (Bool × Bool)) (c target : Bool) (w : List Bool)
    (hlen : ∀ v < n, (adjacency.getD v []).length = n) :
    boolToF2 (boolDot (groupRow n adjacency table key c target).1 w) =
      (((List.range n).filter fun v => match table.getD v none with
        | none => false
        | some s => stateInGroup key s).map fun v =>
          boolToF2 (boolDot (blockRow n c (adjacency.getD v [])) w)).sum := by
  unfold groupRow
  rw [boolToF2_boolDot_foldl_xor _ _ (2 * n) _ _ (by simp) (fun v hv => by
      have hvn : v < n := List.mem_range.mp (List.mem_of_mem_filter hv)
      unfold blockRow
      split <;> rw [List.length_append, List.length_replicate, hlen v hvn] <;> omega),
    boolDot_replicate_false', boolToF2_false, zero_add]
  rfl

theorem if_congr' {M : Type} {b c : Prop} {_ : Decidable b} {_ : Decidable c} {x y u w : M}
    (h : b ↔ c) (h1 : x = u) (h2 : y = w) : ite b x y = ite c u w := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left (h.mp hb), h1]
  · rw [ite_eq_right hb, ite_eq_right fun hc => hb (h.mpr hc), h2]

theorem ite_and_zero {M : Type} [Zero M] (P Q : Prop) {_ : Decidable P} {_ : Decidable Q} (x : M) :
    (if P ∧ Q then x else 0) = if P then (if Q then x else 0) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- **A group row holds exactly when the group total has the prescribed bit.** -/
theorem groupRow_satisfied_iff (hk : 0 < k) (source : PinnedGraphCode (64 * k))
    (hnodup : (source.pins.map Prod.fst).Nodup)
    (a : Fin (2 * source.val.1.val.variableCount) → Bool) (j : ℕ) (hj : j < k) (b : Bool)
    (l : Bool × Bool) (c target : Bool) :
    BoolParityRow.Satisfied (groupRow source.val.1.val.variableCount
        (adjacencyRows source.val.1.val.variableCount (codeEdges source))
        (pinTable source.val.1.val.variableCount source.val.2) (j, b, l) c target) (List.ofFn a) ↔
      boolToF2 target = (fun t : ZMod 2 × ZMod 2 => if c then t.2 else t.1)
        (groupTotal (codeGraph (colourOnlyCode source).val.1) (pinnedSet (colourOnlyCode source))
          (pinFace hk source) (fun v => (pinColours (colourOnlyCode source) v).1)
          (pinLabelBits twistDecode (pinColours (colourOnlyCode source))) (⟨j, hj⟩, b, bitsToF2 l)
          (labelOfWord a)) := by
  unfold BoolParityRow.Satisfied
  rw [bool_eq_iff_boolToF2]
  change boolToF2 (boolDot _ _) = boolToF2 target ↔ _
  rw [groupRow_dot source.val.1.val.variableCount
      (adjacencyRows source.val.1.val.variableCount (codeEdges source)) _ _ _ _ _
      (fun v hv => by exact adjacencyRow_length (colourOnlyCode source) ⟨v, hv⟩), sum_filter_range]
  rw [eq_comm]
  refine Iff.of_eq (congrArg (fun x => boolToF2 target = x) ?_)
  unfold groupTotal
  have hcomp : ∀ {ι : Type} (T : Finset ι) (F : ι → ZMod 2 × ZMod 2),
      (fun t : ZMod 2 × ZMod 2 => if c then t.2 else t.1) (∑ v ∈ T, F v) =
        ∑ v ∈ T, (fun t : ZMod 2 × ZMod 2 => if c then t.2 else t.1) (F v) := by
    intro T F
    cases c
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hcomp, Finset.sum_filter, ← Finset.univ_inter (pinnedSet (colourOnlyCode source)),
    ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdot := boolDot_blockRow (colourOnlyCode source) a c v
  have htab := pinTable_getD_gen (by omega) source hnodup v
  have hstate := colourOnlyCode_pinState source hk v
  have hmemc := colourOnlyCode_pinnedSet source v
  refine (if_congr' ?_ hdot rfl).trans (ite_and_zero _ _ _)
  rw [htab]
  by_cases hv : v ∈ pinnedSet source
  · rw [ite_eq_left hv]
    set st := (pinState (by omega) source v).val
    have hcond : (stateInGroup (j, b, l) st = true) ↔
        (v ∈ pinnedSet (colourOnlyCode source) ∧ pinFace hk source v = ⟨j, hj⟩ ∧
          (pinColours (colourOnlyCode source) v).1 = b ∧
          pinLabelBits twistDecode (pinColours (colourOnlyCode source)) v = bitsToF2 l) := by
      have hface : pinFace hk source v = ⟨j, hj⟩ ↔ st / 64 = j := by
        simp [pinFace, Fin.ext_iff, st]
      have hshore : (pinColours (colourOnlyCode source) v).1 = st.testBit 5 := by
        simp only [pinColours]
        rw [shore_bit_eq, hstate, testBit_mod_64 _ _ (by norm_num)]
      have hlab : pinLabelBits twistDecode (pinColours (colourOnlyCode source)) v =
          (boolToF2 (st.testBit 2), boolToF2 (st.testBit 1)) := by
        simp only [pinLabelBits, pinColours]
        rw [stateLabel_eq, hstate, testBit_mod_64 _ _ (by norm_num), testBit_mod_64 _ _
            (by norm_num)]
      rw [hface, hshore, hlab, bitsToF2_eq_iff]
      simp only [stateInGroup, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨hmemc.mpr hv, h1, h2, h3, h4⟩
      · rintro ⟨-, h1, h2, h3, h4⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact hcond
  · rw [ite_eq_right hv]
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => hv (hmemc.mp h.1)

end SymPlGH.Paper.RealHadamard
