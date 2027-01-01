module

public import SymPlGH.Paper.Section14RecordPlusRunsChainOcc
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

/-!
# The letters outside the spellings (Section 14.10, Lemma 14.47; Lemma 14.23)

Below a bound `n0` (the flattened prefix of the program of `D⁺`) every letter of the word of a node lies in an
occurrence of a letter node; above it, the nodes are the few concatenations and duals of the catalogue, and the
places of their words that come from letter nodes above `n0` are listed by one recursion along those nodes
(`resPos`). So every letter of a port of an expression is an occurrence letter of a letter node below `n0`, or one of
the listed places of its port (`port_cover`); with the letters of the readers and the selections this gives an
explicit list of the residual letters of the expression (`resLetters`, `mem_resLetters`), whose length bounds every
list of distinct residual letters (`length_le_resLetters`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Residual

variable (ws : WordProgram) (n0 : ℕ)

/-- **The places of the word of the node `P` that come from letter nodes from `n0` on** (`fuel` steps). -/
def resPos : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, P =>
      if P < n0 then [] else
        match ws.getD P .empty with
        | .letter _ _ => [0]
        | .cat a b => (if a < P then resPos fuel a else []) ++
            (if b < P then (resPos fuel b).map (· + (if a < P then (ws.word a).length else 0)) else [])
        | .dual a => if a < P then (resPos fuel a).map fun q => (ws.word a).length - 1 - q else []
        | .empty => []

theorem resPos_fuel : ∀ P f g, P + 1 ≤ f → P + 1 ≤ g → resPos ws n0 f P = resPos ws n0 g P := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    intro f g hf hg
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hc : ∀ c, c < P → resPos ws n0 f c = resPos ws n0 g c := fun c hc => ih c hc f g (by omega) (by omega)
    simp only [resPos]
    split
    · rfl
    · split
      · rfl
      · rename_i a b _
        by_cases ha : a < P <;> by_cases hb : b < P <;> simp [ha, hb, hc]
      · rename_i a _
        by_cases ha : a < P <;> simp [ha, hc]
      · rfl

theorem resPos_low {P : ℕ} (hP : P < n0) (f : ℕ) : resPos ws n0 f P = [] := by
  cases f with
  | zero => rfl
  | succ f => simp [resPos, hP]

theorem word_letter_len {L c : ℕ} {o : Bool} (h : ws.getD L .empty = .letter c o) : (ws.word L).length = 1 := by
  rw [word_eq_readBefore, h]; rfl

/-- **Every letter of the word of a node comes from a letter node**: below `n0` through an occurrence, from `n0` on
at a listed place. -/
theorem word_cover : ∀ (P q : ℕ), q < (ws.word P).length →
    (∃ L < n0, (∃ (c : ℕ) (o : Bool), ws.getD L .empty = .letter c o) ∧ ∃ b, (q, b) ∈ subOcc ws L (P + 1) P) ∨
      q ∈ resPos ws n0 (P + 1) P := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro q hq
  cases hn : ws.getD P .empty with
  | empty => rw [word_eq_readBefore, hn] at hq; simp [WordNode.read] at hq
  | letter c o =>
      have hq0 : q = 0 := by rw [word_letter_len ws hn] at hq; omega
      subst hq0
      by_cases hP : P < n0
      · left
        exact ⟨P, hP, ⟨c, o, hn⟩, false, by simp [subOcc]⟩
      · right
        unfold resPos; rw [if_neg hP, hn]; simp
  | cat a b =>
      rw [cat_facts hn, List.length_append] at hq
      have hlen : (if a < P then ws.word a else []).length = if a < P then (ws.word a).length else 0 := by
        split <;> rfl
      rw [hlen] at hq
      by_cases hqa : q < (if a < P then (ws.word a).length else 0)
      · have ha : a < P := by by_contra h; simp [h] at hqa
        rw [if_pos ha] at hqa
        rcases ih a ha q hqa with ⟨L, hL, hl, bb, hm⟩ | hr
        · left
          refine ⟨L, hL, hl, bb, ?_⟩
          unfold subOcc
          simp only [hn, ha, ↓reduceIte, List.mem_append]
          right; left
          rw [subOcc_fuel ws L a P (a + 1) (by omega) le_rfl]; exact hm
        · right
          have hPn : ¬ P < n0 := by
            intro h; rw [resPos_low ws n0 (show a < n0 by omega)] at hr; simp at hr
          unfold resPos
          simp only [hPn, hn, ha, ↓reduceIte, List.mem_append]
          left
          rw [resPos_fuel ws n0 a P (a + 1) (by omega) le_rfl]; exact hr
      · have hb : b < P := by by_contra h; simp [h] at hq; omega
        rw [if_pos hb] at hq
        obtain ⟨la, hla⟩ : ∃ la, (if a < P then (ws.word a).length else 0) = la := ⟨_, rfl⟩
        rw [hla] at hq hqa
        have hq' : q - la < (ws.word b).length := by omega
        rcases ih b hb (q - la) hq' with ⟨L, hL, hl, bb, hm⟩ | hr
        · left
          refine ⟨L, hL, hl, bb, ?_⟩
          unfold subOcc
          simp only [hn, hb, hla, ↓reduceIte, List.mem_append, List.mem_map]
          right; right
          refine ⟨(q - la, bb), by rw [subOcc_fuel ws L b P (b + 1) (by omega) le_rfl]; exact hm, ?_⟩
          simp only [Prod.mk.injEq, and_true]
          omega
        · right
          have hPn : ¬ P < n0 := by
            intro h; rw [resPos_low ws n0 (show b < n0 by omega)] at hr; simp at hr
          unfold resPos
          simp only [hPn, hn, hb, hla, ↓reduceIte, List.mem_append, List.mem_map]
          right
          refine ⟨q - la, by rw [resPos_fuel ws n0 b P (b + 1) (by omega) le_rfl]; exact hr, ?_⟩
          omega
  | dual a =>
      rw [dual_facts hn, length_dualWord] at hq
      have ha : a < P := by by_contra h; simp [h] at hq
      rw [if_pos ha] at hq
      have hq' : (ws.word a).length - 1 - q < (ws.word a).length := by omega
      rcases ih a ha _ hq' with ⟨L, hL, ⟨c, o, hl⟩, bb, hm⟩ | hr
      · left
        refine ⟨L, hL, ⟨c, o, hl⟩, !bb, ?_⟩
        unfold subOcc
        simp only [hn, ha, ↓reduceIte, List.mem_append, List.mem_map]
        right
        refine ⟨(_, bb), by rw [subOcc_fuel ws L a P (a + 1) (by omega) le_rfl]; exact hm, ?_⟩
        simp only [Prod.mk.injEq, and_true, word_letter_len ws hl]
        omega
      · right
        have hPn : ¬ P < n0 := by
          intro h; rw [resPos_low ws n0 (show a < n0 by omega)] at hr; simp at hr
        unfold resPos
        simp only [hPn, hn, ha, ↓reduceIte, List.mem_map]
        exact ⟨_, by rw [resPos_fuel ws n0 a P (a + 1) (by omega) le_rfl]; exact hr, by omega⟩

/-- **The listed places of a port.** -/
def portRes (p : ℕ × Bool) : List ℕ :=
  (resPos ws n0 (p.1 + 1) p.1).map fun q => if p.2 then (ws.word p.1).length - 1 - q else q

/-- **Every letter of a port is an occurrence letter of a letter node below `n0`, or a listed place.** -/
theorem port_cover (p : ℕ × Bool) {j : ℕ} (hj : j < (portWordAt ws p).length) :
    (∃ L < n0, (∃ (c : ℕ) (o : Bool), ws.getD L .empty = .letter c o) ∧ ∃ b, (j, b) ∈ portOccs ws L p) ∨
      j ∈ portRes ws n0 p := by
  rw [length_portWordAt] at hj
  obtain ⟨A, rev⟩ := p
  simp only at hj
  cases rev with
  | false =>
      rcases word_cover ws n0 A j hj with ⟨L, hL, hl, b, hm⟩ | hr
      · left; exact ⟨L, hL, hl, b, by simp only [portOccs, List.mem_map]; exact ⟨_, hm, by simp⟩⟩
      · right; simp only [portRes, List.mem_map]; exact ⟨j, hr, by simp⟩
  | true =>
      rcases word_cover ws n0 A ((ws.word A).length - 1 - j) (by omega) with ⟨L, hL, ⟨c, o, hl⟩, b, hm⟩ | hr
      · left
        refine ⟨L, hL, ⟨c, o, hl⟩, !b, ?_⟩
        simp only [portOccs, List.mem_map]
        refine ⟨_, hm, ?_⟩
        simp only [↓reduceIte, Prod.mk.injEq, and_true, word_letter_len ws hl]
        omega
      · right; simp only [portRes, List.mem_map]; exact ⟨_, hr, by simp; omega⟩

/-! ## The residual letters of an expression -/

variable {n : ℕ} {S : CouponSignature n}

/-- **The residual letters of an expression**: the letters of its readers and its selections, and the listed places
of its ports. -/
def resLetters (c : CExpr S) : List (ℕ × ℕ) :=
  (leavesFrom c 0).flatMap fun e => match e.2 with
    | .read _ => [(e.1, 0), (e.1, 1)]
    | .select ls => (List.range (ls.length + ls.length)).map fun j => (e.1, j)
    | d => (leafPorts ws d).flatMap fun bp => (portRes ws n0 bp.2).map fun j => (e.1, bp.1 + j)

theorem leaf_not_comp : ∀ (c : CExpr S) (o : ℕ) (e : ℕ × CExpr S), e ∈ leavesFrom c o →
    (∀ f g, e.2 ≠ .comp f g) ∧ (∀ f g, e.2 ≠ .tensor f g)
  | .comp f g, o, e, h | .tensor f g, o, e, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact leaf_not_comp f _ e h
      · exact leaf_not_comp g _ e h
  | .occ _, _, e, h | .read _, _, e, h | .select _, _, e, h | .table _ _ _, _, e, h | .identity _, _, e, h
  | .cup _, _, e, h | .cap _, _, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h
      subst h
      refine ⟨?_, ?_⟩ <;> intro f g h <;> simp at h

/-- **A letter of a leaf that is no occurrence letter of a letter node below `n0`**, and no letter of a local tensor,
is a residual letter. -/
theorem mem_resLetters {c : CExpr S} {e : ℕ × CExpr S} (he : e ∈ leavesFrom c 0) (hocc : ∀ k, e.2 ≠ .occ k)
    {x : ℕ × ℕ} (hx : x ∈ (runSrc ws e.2 e.1).map Prod.fst ∨ x ∈ (runTgt ws e.2 e.1).map Prod.fst)
    (hno : ∀ L < n0, (∃ (c : ℕ) (o : Bool), ws.getD L .empty = .letter c o) →
      ∀ bp ∈ leafPorts ws e.2, ∀ kd ∈ portOccs ws L bp.2, x ≠ (e.1, bp.1 + kd.1)) :
    x ∈ resLetters ws n0 c := by
  unfold resLetters
  rw [List.mem_flatMap]
  refine ⟨e, he, ?_⟩
  obtain ⟨o, d⟩ := e
  simp only at hx hno hocc ⊢
  have port : ∀ bp ∈ leafPorts ws d, ∀ j < (portWordAt ws bp.2).length, x = (o, bp.1 + j) →
      x ∈ (leafPorts ws d).flatMap fun bp => (portRes ws n0 bp.2).map fun j => (o, bp.1 + j) := by
    intro bp hbp j hj hxj
    rcases port_cover ws n0 bp.2 hj with ⟨L, hL, hl, b, hm⟩ | hr
    · exact absurd hxj (hno L hL hl bp hbp (j, b) hm)
    · exact List.mem_flatMap.mpr ⟨bp, hbp, List.mem_map.mpr ⟨j, hr, hxj.symm⟩⟩
  cases d with
  | occ k => exact absurd rfl (hocc k)
  | read a =>
      simp only [runSrc, runTgt, lettersAt, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
  | select ls =>
      simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
      simp only [List.mem_map, List.mem_range]
      rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨ls.length + j, by omega, rfl⟩
  | table l s t =>
      simp only [runSrc, runTgt, lettersAt, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
      rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact port (0, s) (by simp [leafPorts]) j hj (by simp)
      · exact port ((portWordAt ws s).length, t) (by simp [leafPorts]) j hj rfl
  | identity w =>
      have : ∃ j < (portWordAt ws w).length, x = (o, j) := by
        simp [runSrc, runTgt, lettersAt] at hx; aesop
      obtain ⟨j, hj, rfl⟩ := this
      exact port (0, w) (by simp [leafPorts]) j hj (by simp)
  | cup w =>
      have : ∃ j < (portWordAt ws w).length, x = (o, j) := by
        simp [runSrc, runTgt, lettersAt] at hx; aesop
      obtain ⟨j, hj, rfl⟩ := this
      exact port (0, w) (by simp [leafPorts]) j hj (by simp)
  | cap w =>
      have : ∃ j < (portWordAt ws w).length, x = (o, j) := by
        simp [runSrc, runTgt, lettersAt] at hx; aesop
      obtain ⟨j, hj, rfl⟩ := this
      exact port (0, w) (by simp [leafPorts]) j hj (by simp)
  | comp f g => exact absurd rfl ((leaf_not_comp c 0 _ he).1 f g)
  | tensor f g => exact absurd rfl ((leaf_not_comp c 0 _ he).2 f g)

/-- **A list of distinct residual letters is not longer than the list of the residual letters.** -/
theorem length_le_resLetters {c : CExpr S} {l : List (ℕ × ℕ)} (hl : l.Nodup) (h : ∀ x ∈ l, x ∈ resLetters ws n0 c) :
    l.length ≤ (resLetters ws n0 c).length := by
  classical
  rw [← List.toFinset_card_of_nodup hl]
  refine (Finset.card_le_card ?_).trans (List.toFinset_card_le _)
  intro x hx
  rw [List.mem_toFinset] at hx ⊢
  exact h x hx

end Residual

end SymPlGH.Paper.Section14Record
