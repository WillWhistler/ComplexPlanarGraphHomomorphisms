module

public import SymPlGH.Paper.Section14RecordPlusDecoRunChainStep
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsFuel

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ends of the ribbons are small numbers (Section 14.10, 'Runs and ribbons')

The ends of the chains of the descending pass are occurrences whose leaf, port and offset are bounded by numbers of
the size of the input: an end of a spliced chain is an end of one of its pieces (`spliceChains_ends`); a direct root
has its offset below three times the sum `L` of the lengths of the words (`directRoots_bound`), and a child slot moves
the ends of its parent by at most `2 L` (`subBlock_off_le`). So every end of the ribbon of `X` has its offset below
`3 L + 2 (n0 - X) L` and all its numbers below `ribbonBound` (`chainOfF_bound`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CoreProg (wordLens word_length)

/-! ## Ends of spliced chains -/

section Ends

variable (adj : OccBlock → OccBlock → Bool) (Pr : OccBlock → Prop)

/-- Both ends of a chain have the property. -/
def EndsP (C : Chain) : Prop := Pr C.2.1 ∧ Pr C.2.2

theorem spliceTwo_ends (C D E : Chain) (hC : EndsP Pr C) (hD : EndsP Pr D) (h : spliceTwo adj C D = some E) :
    EndsP Pr E := by
  unfold spliceTwo at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
    first
    | exact ⟨hC.1, hD.2⟩
    | exact ⟨hC.1, hD.1⟩
    | exact ⟨hC.2, hD.2⟩
    | exact ⟨hC.2, hD.1⟩

theorem spliceFirst_ends (C : Chain) (hC : EndsP Pr C) :
    ∀ (l cs : List Chain), (∀ D ∈ l, EndsP Pr D) → spliceFirst adj C l = some cs → ∀ D ∈ cs, EndsP Pr D
  | [], cs, _, h => by simp [spliceFirst] at h
  | D :: rest, cs, hl, h => by
      simp only [spliceFirst] at h
      cases hE : spliceTwo adj C D with
      | some E =>
          rw [hE] at h
          simp only [Option.some.injEq] at h
          subst h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact spliceTwo_ends adj Pr C D x hC (hl D (by simp)) hE
          · exact hl x (by simp [hx])
      | none =>
          rw [hE] at h
          obtain ⟨cs', h', rfl⟩ := Option.map_eq_some_iff.mp h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hl x (by simp)
          · exact spliceFirst_ends C hC rest cs' (fun y hy => hl y (by simp [hy])) h' x hx

/-- **The ends of spliced chains are ends of the pieces.** -/
theorem spliceChains_ends : ∀ (fuel : ℕ) (cs : List Chain), (∀ C ∈ cs, EndsP Pr C) →
    ∀ C ∈ spliceChains adj fuel cs, EndsP Pr C
  | 0, cs, h => h
  | _ + 1, [], _ => by simp [spliceChains]
  | fuel + 1, C :: rest, h => by
      simp only [spliceChains]
      cases hs : spliceFirst adj C rest with
      | some cs' =>
          exact spliceChains_ends fuel cs'
            (spliceFirst_ends adj Pr C (h C (by simp)) rest cs' (fun y hy => h y (by simp [hy])) hs)
      | none =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h x (by simp)
          · exact spliceChains_ends fuel rest (fun y hy => h y (by simp [hy])) x hx

end Ends

/-! ## Bounds on the roots and the slots -/

section Roots

variable (ws : WordProgram)

/-- The sum of the lengths of the words of a program. -/
def lensSum : ℕ := (wordLens ws).sum

theorem getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp only [List.getD_cons_succ, List.sum_cons]; have := ih i; omega

theorem len_le_lensSum (a : ℕ) : (ws.word a).length ≤ lensSum ws := by
  rw [word_length]; exact getD_le_sum _ _

theorem flatRoots_off_le (n0 : ℕ) : ∀ (k P : ℕ), ∀ x ∈ flatRoots ws n0 k P, x.2.1 ≤ k * lensSum ws
  | 0, P, x, h => by simp [flatRoots] at h
  | k + 1, P, x, h => by
      have ih := flatRoots_off_le n0 k
      have hL := len_le_lensSum ws
      simp only [flatRoots] at h
      by_cases h0 : P < n0
      · simp only [h0, ↓reduceIte, List.mem_singleton] at h; subst h; simp
      · simp only [h0, ↓reduceIte] at h
        cases hn : ws.getD P .empty with
        | cat a b =>
            rw [hn] at h
            rcases List.mem_append.mp h with h | h
            · by_cases ha : a < P
              · simp only [ha, ↓reduceIte] at h; have := ih a x h; rw [Nat.succ_mul]; omega
              · simp [ha] at h
            · by_cases hb : b < P
              · simp only [hb, ↓reduceIte] at h
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                have := ih b y hy
                have := hL a
                rw [Nat.succ_mul]
                dsimp only
                split <;> omega
              · simp [hb] at h
        | dual a =>
            rw [hn] at h
            by_cases ha : a < P
            · simp only [ha, ↓reduceIte] at h
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
              have := hL a
              rw [Nat.succ_mul]
              dsimp only
              omega
            · simp [ha] at h
        | empty => rw [hn] at h; simp at h
        | letter c o => rw [hn] at h; simp at h

variable {n : ℕ} {S : CouponSignature n}

theorem leaf_lt (c : CExpr S) : ∀ e ∈ leavesFrom c 0, e.1 < (c.tokens.filter isLeafTok).length := by
  intro e he
  have hl := congrArg List.length (leavesFrom_tokens c 0)
  simp only [List.length_map, List.length_mapIdx] at hl
  have hm : e.1 ∈ (leavesFrom c 0).map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
  rw [leaves_fst c, List.mem_range'] at hm
  omega

/-- **The numbers of the direct roots** (with three levels): the leaf is a leaf of the expression, the port and the
offset are at most `L` and `3 L`. -/
theorem directRoots_bound (c : CExpr S) (n0 X : ℕ) : ∀ B ∈ directRootsW ws c n0 (some 3) X,
    B.leaf < (c.tokens.filter isLeafTok).length ∧ B.port ≤ lensSum ws ∧ B.off ≤ 3 * lensSum ws := by
  intro B hB
  unfold directRootsW at hB
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Option.getD_some] at hB
  obtain ⟨e, he, bp, hbp, x, ⟨hx, -⟩, rfl⟩ := hB
  have hleaf := leaf_lt c e he
  have hport : bp.1 ≤ lensSum ws := by
    rw [leafPorts_eq ws c 0 e he] at hbp
    unfold portsOfTok at hbp
    split_ifs at hbp <;> simp at hbp
    · rw [hbp]; simp
    · rcases hbp with h | h <;> rw [h]
      · simp
      · exact getD_le_sum _ _
  have hoff := flatRoots_off_le ws n0 3 bp.2.1 x hx
  have hP := len_le_lensSum ws bp.2.1
  split <;> simp only <;> refine ⟨hleaf, hport, ?_⟩ <;> omega

theorem slotOfW_off_le (i c : ℕ) (s : ℕ × ℕ × Bool) (h : slotOfW ws i c = some s) : s.2.1 ≤ lensSum ws := by
  unfold slotOfW at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    first | (simp only; omega) | (simp only; split <;> first | exact len_le_lensSum ws _ | omega)

theorem subBlock_off_le (n d m : ℕ) (b : Bool) (B : OccBlock) :
    (subBlock n d m b B).off ≤ B.off + n + d ∧ (subBlock n d m b B).leaf = B.leaf ∧
      (subBlock n d m b B).port = B.port := by
  unfold subBlock
  refine ⟨?_, rfl, rfl⟩
  split <;> simp only <;> omega

end Roots

/-! ## The ends of the ribbons -/

section Chains

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The bound on the numbers of the ends of the ribbons. -/
def Record.ribbonBound : ℕ :=
  ((Record.plusTagged Cat K r).2.tokens.filter isLeafTok).length +
    (2 * Cat.n0 r.program + 3) * lensSum (Record.tws Cat K r)

/-- An end of the ribbon of `X` with small numbers. -/
def Record.SmallEnd (X : ℕ) (B : OccBlock) : Prop :=
  B.leaf < ((Record.plusTagged Cat K r).2.tokens.filter isLeafTok).length ∧
    B.port ≤ lensSum (Record.tws Cat K r) ∧
    B.off ≤ 3 * lensSum (Record.tws Cat K r) + 2 * (Cat.n0 r.program - X) * lensSum (Record.tws Cat K r)

/-- **The ends of the ribbons have small numbers.** -/
theorem chainOfF_small : ∀ (k X : ℕ) (C : Chain), Cat.n0 r.program - X ≤ k → Record.chainOfF Cat K r X = some C →
    EndsP (Record.SmallEnd Cat K r X) C
  | k, X, C, hk, h => by
      rw [chainOfF_eq, slotChains_eq] at h
      split at h
      · rename_i C' hC'
        simp only [Option.some.injEq] at h
        subst h
        refine spliceChains_ends _ _ _ _ ?_ C' (by rw [hC']; simp)
        intro D hD
        rcases List.mem_append.mp hD with hD | hD
        · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hD
          rw [directRoots_three] at hB
          have := directRoots_bound _ _ _ _ B hB
          exact ⟨⟨this.1, this.2.1, by dsimp only; omega⟩, ⟨this.1, this.2.1, by dsimp only; omega⟩⟩
        · obtain ⟨ic, hic, hD⟩ := List.mem_filterMap.mp hD
          obtain ⟨h1, h2, -⟩ := mem_flatSlots Cat K r hic
          obtain ⟨Ci, hCi, hD⟩ := Option.bind_eq_some_iff.mp hD
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hD
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have ih := chainOfF_small k' ic.1 Ci (by omega) hCi
          have hs' := slotOfW_off_le _ _ _ _ hs
          have hn : Record.flen Cat K r ic.1 ≤ lensSum (Record.tws Cat K r) := len_le_lensSum _ ic.1
          have hd2 : 2 * (Cat.n0 r.program - ic.1) * lensSum (Record.tws Cat K r) + 2 * lensSum (Record.tws Cat K r) ≤
              2 * (Cat.n0 r.program - X) * lensSum (Record.tws Cat K r) := by
            have : Cat.n0 r.program - ic.1 + 1 ≤ Cat.n0 r.program - X := by omega
            nlinarith
          obtain ⟨a1, a2, a3⟩ := subBlock_off_le (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.1
          obtain ⟨b1, b2, b3⟩ := subBlock_off_le (Record.flen Cat K r ic.1) s.2.1 (Record.flen Cat K r X) s.2.2 Ci.2.2
          refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
          · rw [a2]; exact ih.1.1
          · rw [a3]; exact ih.1.2.1
          · have := ih.1.2.2; dsimp only; omega
          · rw [b2]; exact ih.2.1
          · rw [b3]; exact ih.2.2.1
          · have := ih.2.2.2; dsimp only; omega
      · simp at h

theorem smallEnd_le (X : ℕ) (B : OccBlock) (h : Record.SmallEnd Cat K r X B) :
    B.leaf ≤ Record.ribbonBound Cat K r ∧ B.port ≤ Record.ribbonBound Cat K r ∧ B.off ≤ Record.ribbonBound Cat K r := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold Record.ribbonBound
  have : 2 * (Cat.n0 r.program - X) * lensSum (Record.tws Cat K r) ≤
      2 * Cat.n0 r.program * lensSum (Record.tws Cat K r) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨by omega, ?_, ?_⟩ <;> nlinarith

/-- **The numbers of the ends of the ribbons are at most `ribbonBound`.** -/
theorem chainOfF_bound (X : ℕ) (C : Chain) (h : Record.chainOfF Cat K r X = some C) :
    (C.2.1.leaf ≤ Record.ribbonBound Cat K r ∧ C.2.1.port ≤ Record.ribbonBound Cat K r ∧
      C.2.1.off ≤ Record.ribbonBound Cat K r) ∧
    (C.2.2.leaf ≤ Record.ribbonBound Cat K r ∧ C.2.2.port ≤ Record.ribbonBound Cat K r ∧
      C.2.2.off ≤ Record.ribbonBound Cat K r) := by
  have := chainOfF_small Cat K r _ X C le_rfl h
  exact ⟨smallEnd_le Cat K r X _ this.1, smallEnd_le Cat K r X _ this.2⟩

end Chains

end SymPlGH.Paper.Section14Record
