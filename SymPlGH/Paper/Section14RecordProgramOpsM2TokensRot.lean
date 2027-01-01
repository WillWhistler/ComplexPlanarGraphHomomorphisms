module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensNf
public import SymPlGH.Paper.Section14RecordMoveM2Bounds

/-!
# The numbers written by the rotation stage of the contraction (proof of Lemma 14.23)

The string of a list of items (`pushAll`) writes nodes of numbers below the nodes of the items and the length of the
program (`pushAll_allLe`); the rotation stage (`m2RotStage`) then rotates a content across it, so it writes numbers
below the old numbers, the length of a string of the program and the bounds of the kit (`m2RotStage_allLe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem node_allLe {Q : ℕ} (w : WordNode ℕ ℕ) (h1 : (SymPlGH.Record.Direct.wordNodeCode w).2.1 ≤ Q)
    (h2 : (SymPlGH.Record.Direct.wordNodeCode w).2.2 ≤ Q) : AllLe (Q + 3) (wordNodeCode w) :=
  nodeOK_allLe ⟨h1, h2⟩

/-- **The string of a list of items writes nodes below the items and the length.** -/
theorem pushAll_allLe {P Q : ℕ} (ws : WordProgram) : ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 ≤ P) →
    P + ws.length + 2 * l.length + 3 ≤ Q → (∀ n ∈ ws, AllLe Q (wordNodeCode n)) →
    (∀ n ∈ (pushAll ws l).2, AllLe Q (wordNodeCode n)) ∧
      (∀ v ∈ (pushAll ws l).1, v ≤ P + ws.length + 2 * l.length) ∧
      (pushAll ws l).2.length ≤ ws.length + 2 * l.length
  | [], _, _, hw => ⟨by simpa [pushAll] using hw, by simp [pushAll], by simp [pushAll]⟩
  | x :: xs, hl, hQ, hw => by
      have hx := hl x List.mem_cons_self
      simp only [List.length_cons] at hQ
      obtain ⟨a, b, c⟩ := pushAll_allLe ws xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by omega) hw
      simp only [pushAll, List.length_cons]
      generalize pushAll ws xs = st at a b c
      obtain ⟨acc, w⟩ := st
      simp only at a b c
      have hnode : ∀ n : WordNode ℕ ℕ, (SymPlGH.Record.Direct.wordNodeCode n).2.1 ≤ Q - 3 →
          (SymPlGH.Record.Direct.wordNodeCode n).2.2 ≤ Q - 3 → AllLe Q (wordNodeCode n) :=
        fun n h1 h2 => (node_allLe n h1 h2).mono (by omega)
      rcases acc with _ | P'
      · rcases hb : x.2 with _ | _
        · simp only [pushNodeS, hb]
          exact ⟨a, fun v hv => by simp at hv; omega, by omega⟩
        · simp only [pushNodeS, hb]
          refine ⟨fun n hn => ?_, fun v hv => by simp at hv; omega, by simp; omega⟩
          rcases List.mem_append.1 hn with hn | hn
          · exact a n hn
          · simp only [List.mem_singleton] at hn; subst hn
            exact hnode _ (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)
              (by simp [SymPlGH.Record.Direct.wordNodeCode])
      · have hP' : P' ≤ P + ws.length + 2 * xs.length := b P' rfl
        rcases hb : x.2 with _ | _
        · simp only [pushNodeS, hb]
          refine ⟨fun n hn => ?_, fun v hv => by simp at hv; omega, by simp; omega⟩
          rcases List.mem_append.1 hn with hn | hn
          · exact a n hn
          · simp only [List.mem_singleton] at hn; subst hn
            exact hnode _ (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)
              (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)
        · simp only [pushNodeS, hb]
          refine ⟨fun n hn => ?_, fun v hv => by simp at hv; omega, by simp; omega⟩
          rcases List.mem_append.1 hn with hn | hn
          · exact a n hn
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
            rcases hn with rfl | rfl
            · exact hnode _ (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)
                (by simp [SymPlGH.Record.Direct.wordNodeCode])
            · exact hnode _ (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)
                (by simp [SymPlGH.Record.Direct.wordNodeCode]; omega)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem m2RotItems_nodes_le {Y : ℕ} {r : Record} (h : r.Old Y) (d : ℕ) : ∀ x ∈ r.m2RotItems d, x.1 ≤ Y := by
  intro x hx
  unfold Record.m2RotItems at hx
  obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
  have hit₁ : it ∈ (r.m2White d).2.1.flatten := by
    have h₁ := (List.reverse_perm _).flatten.subset hit
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
    exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop hl, hil⟩
  unfold Record.m2White at hit₁
  rw [List.getD_eq_getElem?_getD] at hit₁
  rcases e : r.faces[r.m2WhiteIdx d]? with _ | f
  · rw [e] at hit₁; simp at hit₁
  · rw [e, Option.getD_some] at hit₁
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit₁
    exact (((h.face f (List.mem_of_getElem? e)).2.2.2.1 l hl).2 it hil).2

/-- **The rotation stage writes numbers below the old numbers, a string of the program and the kit.** -/
theorem m2RotStage_allLe (ops : KitFormOps K Kt letters bank Gen) {Wb : ℕ} (hW : ∀ s Q b, ops.rotWire s Q b ≤ Wb)
    (hR : ∀ R L Q, ops.rotConst R L Q ≤ Wb) {Y : ℕ} (hY : 4 ≤ Y) (r : Record) (d : ℕ) (ht : AllLe Y r.tokens) :
    AllLe (4 * Y + 4 * (r.m2RotItems d).length + 2 ^ (r.program.length + 2 * (r.m2RotItems d).length) + Wb + 30)
      (m2RotStage ops r d).tokens := by
  have h := old_of_tokens ht
  have hpow : ∀ n, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  unfold m2RotStage
  split_ifs
  · set l := (r.m2RotItems d).reverse.map fun x => (x.1, !x.2) with hl
    have hll : l.length = (r.m2RotItems d).length := by simp [hl]
    have hlx : ∀ x ∈ l, x.1 ≤ Y := by
      intro x hx
      simp only [hl, List.mem_map, List.mem_reverse] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact m2RotItems_nodes_le h d y hy
    have hp0 := h.plen
    obtain ⟨pa, pb, pc⟩ := pushAll_allLe (P := Y) (Q := 2 * Y + 2 * l.length + 3) r.program l hlx (by omega)
      (fun n hn => (h.prog n hn).mono (by omega))
    have hp := h.plen
    have ht' : AllLe (2 * Y + 2 * l.length + 3) ({ r with program := (r.m2RotDual d).2 } : Record).tokens := by
      rw [tokens_allLe_iff] at ht ⊢
      obtain ⟨hg, hv, hs, hf, -, he, hb, hq⟩ := ht
      refine ⟨hg.mono (by omega), hv.mono (by omega), hs.mono (by omega), hf.mono (by omega), ?_,
        he.mono (by omega), hb.mono (by omega), by show r.q ≤ _; omega⟩
      rw [allLe_listCode]
      exact ⟨by show (pushAll r.program l).2.length ≤ _; omega,
        fun n hn => (pa n hn).mono (by omega)⟩
    have hk : ((r.m2RotDual d).2.word (r.m2RotDual d).1).length ≤ 2 ^ (r.program.length + 2 * l.length) := by
      rw [SymPlGH.Record.Direct.CoreProg.word_length]
      exact (wordLens_le _ _).trans (Nat.pow_le_pow_right (by norm_num) (by show (pushAll r.program l).2.length ≤ _; omega))
    have hp1 : (r.m2RotDual d).1 ≤ 2 * Y + 2 * l.length := by
      show ((pushAll r.program l).1.getD 0) ≤ _
      rcases e : (pushAll r.program l).1 with _ | v
      · simp
      · have := pb v (by rw [e]; rfl); simp; omega
    have := rotFace_allLe ops hW hR (by omega) _ (r.m2WhiteIdx d) (r.m2RotDual d).1
      ((r.m2RotDual d).2.word (r.m2RotDual d).1).length ht'
    rw [hll] at this hk hp1
    exact this.mono (by omega)
  · exact ht.mono (by have := Nat.zero_le (2 ^ (r.program.length + 2 * (r.m2RotItems d).length)); omega)

end SymPlGH.Paper.Section14Record
