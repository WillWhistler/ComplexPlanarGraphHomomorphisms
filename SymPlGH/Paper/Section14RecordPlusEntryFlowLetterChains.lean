module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetters

/-!
# The flow of the turn slots along chains of letters (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

At a reading compatible at a right lift the positions at the letters of the leaves (`letterVals`) obey the facts of
their leaves (`LettersOK`): a reader layer carries the slots of the text tuple at its target, a read cup the turn
slots at its target and a read cap at its source, both on the diagonal, a table passes the letters it continues
(`passes`) and carries its turn slots at its read letters (`tabTurns`). Then every letter carries one position
(`letterVal_unique`), and the positions move along the steps of a chain of letters (`FlowStep`):

* a band, the letter `k` of the target of the first arm of the composite `i` of `compPairs` and the letter `k` of
  the source of its second arm: by `movesPerm (bandMoves i k)` (`band_mem`);
* a crossing, a letter of the target of a table and the letter of its source that it continues: unchanged
  (`cross_mem`).

The letter and its dual at a bend are one letter. A chain from the letter of a reader of a text variable to a letter
carrying a turn coordinate (`ChainsOK`) gives that turn slot as the slot of the variable moved along the chain
(`chainTransport`), so every compatible turn tuple is `flowTurnsC Ch y` (`eq_flowTurnsC`), and `flowTurnsC Ch` is the
flow of the turn slots (`flowTurns_of_chains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

theorem getD_lettersAt (o m : ℕ) (b : Bool) {k : ℕ} (hk : k < m) :
    (lettersAt o m b).getD k letDflt = ((o, k), b) := by
  simp [lettersAt, List.getD_eq_getElem?_getD, hk]

theorem getD_cupTgt (o n : ℕ) {k : ℕ} (hk : k < n + n) :
    (lettersAt o n false ++ (lettersAt o n true).reverse).getD k letDflt =
      if k < n then ((o, k), false) else ((o, n + n - 1 - k), true) := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa [lettersAt] using h)]
    simp [lettersAt, h]
  · rw [List.getElem?_append_right (by simp [lettersAt]; omega), List.getElem?_reverse (by simp [lettersAt]; omega)]
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, Prod.mk.injEq, and_true, true_and]
    omega

theorem getD_capSrc (o n : ℕ) {k : ℕ} (hk : k < n + n) :
    ((lettersAt o n true).reverse ++ lettersAt o n false).getD k letDflt =
      if k < n then ((o, n - 1 - k), true) else ((o, k - n), false) := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa [lettersAt] using h), List.getElem?_reverse (by simp [lettersAt]; omega)]
    simp only [lettersAt, List.length_map, List.length_range, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    rfl
  · rw [List.getElem?_append_right (by simp [lettersAt]; omega)]
    simp only [lettersAt, List.length_reverse, List.length_map, List.length_range, List.getElem?_map]
    rw [List.getElem?_range (by omega)]
    rfl

/-- **A reader layer of a local tensor**: the selection right after an occurrence, alone or beside an identity. -/
def selAfterOcc {n : ℕ} {S : CouponSignature n} : CExpr S → CExpr S → Bool
  | .occ _, .select _ => true
  | .occ _, .tensor (.select _) (.identity _) => true
  | _, _ => false

/-- **The free selections of an expression** whose first leaf is `o`: its selections that are not reader layers of
a local tensor, with their leaves. -/
def freeSelects {n : ℕ} {S : CouponSignature n} : CExpr S → ℕ → List (ℕ × CExpr S)
  | .comp f g, o => freeSelects f o ++ (if selAfterOcc f g then [] else freeSelects g (o + leafCount f))
  | .tensor f g, o => freeSelects f o ++ freeSelects g (o + leafCount f)
  | .select ls, o => [(o, .select ls)]
  | _, _ => []

section Facts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The facts of a leaf at a reading**: a reader or a reader layer carries the slots of the text tuple at its
target; a read cup carries its turn slots at its target and a read cap at its source, both on the diagonal; a table
passes the letters it continues (`passes`) and carries its turn slots at its read letters (`tabTurns`). -/
def LeafFacts (ρ : H) (c : CExpr R₀.signature) (vb tb : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount) : Prop :=
  match c with
  | .read _ => (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos 0 = slotVal y vb ∧
      σ.pos 0 = slotVal y vb
  | .select ls => ∀ j < ls.length,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos j = slotVal y (vb + j)
  | .cup q => ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos i = slotVal t (tb + i) ∧
        slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
  | .cap q => ∀ i < (portWordAt ws q).length + (portWordAt ws q).length,
      σ.pos i = slotVal t (tb + i) ∧
        slotVal t (tb + i) = slotVal t (tb + ((portWordAt ws q).length + (portWordAt ws q).length - 1 - i))
  | .table l s t' =>
      (∀ j < (portWordAt ws t').length, passes l s t' j →
        tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos j =
          σ.pos (tableCont ws s (portWordAt ws s).length j)) ∧
      ∀ p ∈ tabTurns l s t', p.1 < (portWordAt ws t').length ∧
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos p.1 =
          slotVal t (tb + p.2)
  | _ => True

/-- **The facts of the leaves of an expression at a reading**, with the inputs of the second arms of its composites
carrying their letters and the outputs of the first arms of its tensor products as long as their targets. -/
def LettersOK : H → CExpr R₀.signature → ℕ → ℕ → ℕ → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | ρ, .comp f g, vb, tb, o, y, t, σ =>
      TSel.letters ((flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ).take
        (inLen ws g)) = inLettersC X ws g ∧
      LettersOK ρ f vb tb o y t σ ∧
      LettersOK ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  | ρ, .tensor f g, vb, tb, o, y, t, σ =>
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))).length = (runTgt ws f o).length ∧
      LettersOK (permLift (outP g) ρ) f vb tb o y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
      LettersOK ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t (σ.drop (inLen ws f))
  | ρ, c, vb, tb, _, y, t, σ =>
      LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb y t σ

/-- **The free selections of an expression copy their slots at a reading**: the input of every selection that is
not a reader layer of a local tensor carries the slots of the text tuple at its variables. -/
def SelsOK : H → CExpr R₀.signature → ℕ → ℕ → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | ρ, .comp f g, vb, tb, y, t, σ =>
      SelsOK ρ f vb tb y t σ ∧
      (selAfterOcc f g = false →
        SelsOK ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y t
          (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ))
  | ρ, .tensor f g, vb, tb, y, t, σ =>
      SelsOK (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
      SelsOK ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f))
  | _, .select ls, vb, _, y, _, σ => ∀ j < ls.length, σ.pos j = slotVal y (vb + j)
  | _, _, _, _, _, _, _ => True

end Facts

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

theorem pos_append_of (s₁ s₂ : TSel R₀.readerCount) {m : ℕ} (hm : s₁.length = m) (k : ℕ) :
    TSel.pos (s₁ ++ s₂) k = if k < m then TSel.pos s₁ k else TSel.pos s₂ (k - m) := by
  rw [← posOf_eq_pos, posOf_append_of _ _ hm, posOf_eq_pos, posOf_eq_pos]

/-- **The position at a letter of the target** is the position of the output at its place. -/
theorem tgtVal_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ k < (runTgt ws c o).length,
    (((runTgt ws c o).getD k letDflt).1,
      (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos k) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, k, hk => by
      rw [flowAt_comp]
      exact List.mem_append_right _ (tgtVal_mem ρ g _ _ _ y t _ h.2.2 k hk)
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, k, hk => by
      obtain ⟨hlen, hf, hg⟩ := h
      rw [flowAt_tensor, pos_append_of _ _ hlen]
      have hk' : k < (runTgt ws f o).length + (runTgt ws g (o + leafCount f)).length := by
        simpa [runTgt] using hk
      by_cases h1 : k < (runTgt ws f o).length
      · have hgd : (runTgt ws (.tensor f g) o).getD k letDflt = (runTgt ws f o).getD k letDflt := by
          simp only [runTgt, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left h1]
        rw [hgd, if_pos h1]
        exact List.mem_append_left _ (tgtVal_mem _ f vb tb o y t _ hf k h1)
      · have hgd : (runTgt ws (.tensor f g) o).getD k letDflt =
            (runTgt ws g (o + leafCount f)).getD (k - (runTgt ws f o).length) letDflt := by
          simp only [runTgt, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega)]
        rw [hgd, if_neg h1]
        exact List.mem_append_right _ (tgtVal_mem ρ g _ _ _ y t _ hg _ (by omega))
  | ρ, .occ k', vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.occ k') vb tb o y t σ k hk
  | ρ, .read a, vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.read a) vb tb o y t σ k hk
  | ρ, .select ls, vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.select ls) vb tb o y t σ k hk
  | ρ, .identity q, vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.identity q) vb tb o y t σ k hk
  | ρ, .cup q, vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.cup q) vb tb o y t σ k hk
  | ρ, .cap q, vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.cap q) vb tb o y t σ k hk
  | ρ, .table l s t', vb, tb, o, y, t, σ, _, k, hk => mem_leafVals_tgt ρ (.table l s t') vb tb o y t σ k hk

theorem mem_leafVals {ρ : H} {c : CExpr R₀.signature} {vb tb o : ℕ} {y t : List (Fin d)} {σ : TSel R₀.readerCount}
    {x : ℕ × ℕ} {v : ℕ}
    (h : (x, v) ∈ leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ) :
    (∃ k < (runSrc ws c o).length, x = ((runSrc ws c o).getD k letDflt).1 ∧ v = σ.pos k) ∨
      (∃ k < (runTgt ws c o).length, x = ((runTgt ws c o).getD k letDflt).1 ∧
        v = (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ).pos k) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inl ⟨k, List.mem_range.mp hk, rfl, rfl⟩
  · obtain ⟨k, hk, e⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact Or.inr ⟨k, List.mem_range.mp hk, rfl, rfl⟩

/-- **The letters of an expression lie in its leaves.** -/
theorem letterVals_range : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (x : ℕ × ℕ) (v : ℕ),
    (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ →
    o ≤ x.1 ∧ x.1 < o + leafCount c
  | ρ, .comp f g, vb, tb, o, y, t, σ, x, v, h => by
      simp only [letterVals, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := letterVals_range ρ f vb tb o y t σ x v h; omega
      · have := letterVals_range ρ g _ _ _ y t _ x v h; omega
  | ρ, .tensor f g, vb, tb, o, y, t, σ, x, v, h => by
      simp only [letterVals, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := letterVals_range _ f vb tb o y t _ x v h; omega
      · have := letterVals_range ρ g _ _ _ y t _ x v h; omega
  | ρ, .occ k', vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .read a, vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .select ls, vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .identity q, vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .cup q, vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .cap q, vb, tb, o, y, t, σ, x, v, h => leaf_range h
  | ρ, .table l s t', vb, tb, o, y, t, σ, x, v, h => leaf_range h
where
  leaf_range {ρ : H} {c : CExpr R₀.signature} {vb tb o : ℕ} {y t : List (Fin d)} {σ : TSel R₀.readerCount}
      {x : ℕ × ℕ} {v : ℕ}
      (h : (x, v) ∈ leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ) :
      o ≤ x.1 ∧ x.1 < o + leafCount c := by
    rcases mem_leafVals h with ⟨k, hk, rfl, -⟩ | ⟨k, hk, rfl, -⟩
    · have hm : (runSrc ws c o).getD k letDflt ∈ runSrc ws c o := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      exact runSrc_range (R := R₀) ws c o _ hm
    · have hm : (runTgt ws c o).getD k letDflt ∈ runTgt ws c o := by
        rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
      exact runTgt_range (R := R₀) ws c o _ hm

end Values

theorem getD_shift (o m n : ℕ) {j : ℕ} (hj : j < n) :
    ((List.range n).map fun j => ((o, m + j), false)).getD j letDflt = ((o, m + j), false) := by
  simp [List.getD_eq_getElem?_getD, hj]

section Unique

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- Source letters `(o, k)` for `k < m` and target letters `(o, m + j)`: one position per letter. -/
theorem unique_of_shift {o m n : ℕ} {src tgt : List ((ℕ × ℕ) × Bool)} (hs : src = lettersAt o m false)
    (ht : tgt = (List.range n).map fun j => ((o, m + j), false)) (P Q : ℕ → ℕ) {x : ℕ × ℕ} {v v' : ℕ}
    (h1 : (∃ k < src.length, x = (src.getD k letDflt).1 ∧ v = P k) ∨
      (∃ k < tgt.length, x = (tgt.getD k letDflt).1 ∧ v = Q k))
    (h2 : (∃ k < src.length, x = (src.getD k letDflt).1 ∧ v' = P k) ∨
      (∃ k < tgt.length, x = (tgt.getD k letDflt).1 ∧ v' = Q k)) : v = v' := by
  subst hs ht
  have ls : (lettersAt o m false).length = m := by simp [lettersAt]
  have lt : ((List.range n).map fun j => ((o, m + j), false)).length = n := by simp
  rw [ls, lt] at h1 h2
  rcases h1 with ⟨k, hk, e1, rfl⟩ | ⟨k, hk, e1, rfl⟩ <;> rcases h2 with ⟨k', hk', e2, rfl⟩ | ⟨k', hk', e2, rfl⟩
  · rw [getD_lettersAt o m false hk] at e1
    rw [getD_lettersAt o m false hk', e1] at e2
    simp only [Prod.mk.injEq, true_and] at e2
    rw [e2]
  · rw [getD_lettersAt o m false hk] at e1
    rw [getD_shift o m n hk', e1] at e2
    simp only [Prod.mk.injEq, true_and] at e2
    omega
  · rw [getD_shift o m n hk] at e1
    rw [getD_lettersAt o m false hk', e1] at e2
    simp only [Prod.mk.injEq, true_and] at e2
    omega
  · rw [getD_shift o m n hk] at e1
    rw [getD_shift o m n hk', e1] at e2
    simp only [Prod.mk.injEq, true_and] at e2
    rw [show k = k' by omega]

theorem leafVals_unique (ρ : H) (c : CExpr R₀.signature) (hc1 : ∀ f g, c ≠ .comp f g)
    (hc2 : ∀ f g, c ≠ .tensor f g) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount)
    (hF : LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb y t σ)
    {x : ℕ × ℕ} {v v' : ℕ}
    (h1 : (x, v) ∈ leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ)
    (h2 : (x, v') ∈ leafVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ) :
    v = v' := by
  have m1 := mem_leafVals h1
  have m2 := mem_leafVals h2
  cases c with
  | comp f g => exact absurd rfl (hc1 f g)
  | tensor f g => exact absurd rfl (hc2 f g)
  | occ k => exact unique_of_shift rfl rfl _ _ m1 m2
  | read a => exact unique_of_shift (m := 1) (n := 1) rfl rfl _ _ m1 m2
  | select ls => exact unique_of_shift rfl rfl _ _ m1 m2
  | table l s t' => exact unique_of_shift rfl rfl _ _ m1 m2
  | identity q =>
      have hF' : flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.identity q) vb tb y t σ = σ := rfl
      rw [hF'] at m1 m2
      simp only [runSrc, runTgt, lettersAt, List.length_map, List.length_range, or_self] at m1 m2
      obtain ⟨k, hk, e1, rfl⟩ := m1
      obtain ⟨k', hk', e2, rfl⟩ := m2
      have e1' := getD_lettersAt o (portWordAt ws q).length false hk
      have e2' := getD_lettersAt o (portWordAt ws q).length false hk'
      simp only [lettersAt] at e1' e2'
      rw [e1'] at e1
      rw [e2', e1] at e2
      simp only [Prod.mk.injEq, true_and] at e2
      rw [e2]
  | cup q =>
      simp only [runSrc, runTgt, List.length_nil, Nat.not_lt_zero, false_and, exists_false, false_or] at m1 m2
      obtain ⟨k, hk, e1, rfl⟩ := m1
      obtain ⟨k', hk', e2, rfl⟩ := m2
      simp only [List.length_append, List.length_reverse, lettersAt, List.length_map, List.length_range] at hk hk'
      have g1 := getD_cupTgt o (portWordAt ws q).length hk
      have g2 := getD_cupTgt o (portWordAt ws q).length hk'
      have f1 := hF k hk
      have f2 := hF k' hk'
      have f3 := hF ((portWordAt ws q).length + (portWordAt ws q).length - 1 - k) (by omega)
      rw [g1] at e1
      rw [g2, e1] at e2
      rw [f1.1, f2.1]
      split_ifs at e2 with ha hb hb <;> simp only [Prod.mk.injEq, true_and] at e2
      · rw [e2]
      · rw [f1.2]; congr 2; omega
      · rw [f2.2]; congr 2; omega
      · congr 2; omega
  | cap q =>
      simp only [runSrc, runTgt, List.length_nil, Nat.not_lt_zero, false_and, exists_false, or_false] at m1 m2
      obtain ⟨k, hk, e1, rfl⟩ := m1
      obtain ⟨k', hk', e2, rfl⟩ := m2
      simp only [List.length_append, List.length_reverse, lettersAt, List.length_map, List.length_range] at hk hk'
      have g1 := getD_capSrc o (portWordAt ws q).length hk
      have g2 := getD_capSrc o (portWordAt ws q).length hk'
      have f1 := hF k hk
      have f2 := hF k' hk'
      rw [g1] at e1
      rw [g2, e1] at e2
      rw [f1.1, f2.1]
      split_ifs at e2 with ha hb hb <;> simp only [Prod.mk.injEq, true_and] at e2
      · congr 2; omega
      · rw [f1.2]; congr 2; omega
      · rw [f2.2]; congr 2; omega
      · congr 2; omega

/-- **Every letter carries one position** at a reading whose leaves have their facts. -/
theorem letterVal_unique : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (x : ℕ × ℕ) (v v' : ℕ),
    (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ →
    (x, v') ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ → v = v'
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 => by
      simp only [letterVals, List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact letterVal_unique ρ f vb tb o y t σ h.2.1 x v v' h1 h2
      · have := letterVals_range ρ f vb tb o y t σ x v h1
        have := letterVals_range ρ g _ _ _ y t _ x v' h2
        omega
      · have := letterVals_range ρ f vb tb o y t σ x v' h2
        have := letterVals_range ρ g _ _ _ y t _ x v h1
        omega
      · exact letterVal_unique ρ g _ _ _ y t _ h.2.2 x v v' h1 h2
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 => by
      simp only [letterVals, List.mem_append] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact letterVal_unique _ f vb tb o y t _ h.2.1 x v v' h1 h2
      · have := letterVals_range _ f vb tb o y t _ x v h1
        have := letterVals_range ρ g _ _ _ y t _ x v' h2
        omega
      · have := letterVals_range _ f vb tb o y t _ x v' h2
        have := letterVals_range ρ g _ _ _ y t _ x v h1
        omega
      · exact letterVal_unique ρ g _ _ _ y t _ h.2.2 x v v' h1 h2
  | ρ, .occ k, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.occ k) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .read a, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.read a) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .select ls, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.select ls) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .identity q, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.identity q) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .cup q, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.cup q) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .cap q, vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.cap q) (by simp) (by simp) vb tb o y t σ h h1 h2
  | ρ, .table l s t', vb, tb, o, y, t, σ, h, x, v, v', h1, h2 =>
      leafVals_unique ρ (.table l s t') (by simp) (by simp) vb tb o y t σ h h1 h2

end Unique

/-! ## Bands, crossings and the ends of a chain -/

/-- **The letters of the readers of the text variables**: the target letter of a reader or of a reader layer, with
its variable. -/
def varLetters {n : ℕ} {S : CouponSignature n} : CExpr S → ℕ → ℕ → List ((ℕ × ℕ) × ℕ)
  | .comp f g, vb, o => varLetters f vb o ++ varLetters g (vb + nVars f) (o + leafCount f)
  | .tensor f g, vb, o => varLetters f vb o ++ varLetters g (vb + nVars f) (o + leafCount f)
  | .read _, vb, o => [((o, 1), vb)]
  | .select ls, vb, o => (List.range ls.length).map fun j => ((o, ls.length + j), vb + j)
  | _, _, _ => []

/-- **The letters carrying turn coordinates**: the letters of a read cup and of a read cap at their turn slots (a
letter and its dual are one letter), and the read letters of a table at its turn slots. -/
def turnLetters {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)) : CExpr R.signature → ℕ → ℕ → List ((ℕ × ℕ) × ℕ)
  | .comp f g, tb, o => turnLetters X ws letterCup tabTurns f tb o ++
      turnLetters X ws letterCup tabTurns g (tb + nTurns X ws letterCup f) (o + leafCount f)
  | .tensor f g, tb, o => turnLetters X ws letterCup tabTurns f tb o ++
      turnLetters X ws letterCup tabTurns g (tb + nTurns X ws letterCup f) (o + leafCount f)
  | .cup q, tb, o => (List.range (runTgt ws (.cup (S := R.signature) q) o).length).map fun k =>
      (((runTgt ws (.cup (S := R.signature) q) o).getD k letDflt).1, tb + k)
  | .cap q, tb, o => (List.range (runSrc ws (.cap (S := R.signature) q) o).length).map fun k =>
      (((runSrc ws (.cap (S := R.signature) q) o).getD k letDflt).1, tb + k)
  | .table l s t, tb, o => (tabTurns l s t).map fun p => ((o, (portWordAt ws s).length + p.1), tb + p.2)
  | _, _, _ => []

section Steps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

theorem getElem?_map_fst {α β : Type} {l : List (α × β)} {k : ℕ} {x : α} (h : (l.map Prod.fst)[k]? = some x) :
    ∃ hk : k < l.length, (l[k]'hk).1 = x := by
  rw [List.getElem?_map] at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp hp
  exact ⟨hk, by rw [e]⟩

/-- **The positions along a band** (Lemma 14.47): the letter `k` of the target of the first arm of the
composite `i` and the letter `k` of the source of its second arm carry positions related by `movesPerm` of the moves
of the composite `i` at `k`. -/
theorem band_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (i : ℕ) (Tl Sr : List (ℕ × ℕ)), (compPairs ws c o)[i]? = some (Tl, Sr) → ∀ (k : ℕ) (x x' : ℕ × ℕ),
    Tl[k]? = some x → Sr[k]? = some x' → ∃ v,
      (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ ∧
      (x', movesPerm (((compMoves T code act inProgram outP X ws ρ c vb y).getD i fun _ => []) k) v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, i, Tl, Sr, hi, k, x, x', hx, hx' => by
      obtain ⟨hin, hf, hg⟩ := h
      cases i with
      | zero =>
          simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨hk, ex⟩ := getElem?_map_fst hx
          obtain ⟨hk', ex'⟩ := getElem?_map_fst hx'
          have hkg : k < inLen ws g := by rwa [length_runSrc] at hk'
          refine ⟨(flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ).pos k,
            List.mem_append_left _ ?_, List.mem_append_right _ ?_⟩
          · have := tgtVal_mem ρ f vb tb o y t σ hf k hk
            rwa [List.getD_eq_getElem _ _ hk, ex] at this
          · have := srcVal_mem (hreaders := hreaders) (letterCup := letterCup) (couponOutL := couponOutL) (code := code)
              (act := act) (inProgram := inProgram) (outP := outP)
              (tabF := tabF) ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) (o + leafCount f) y t _ hin k hkg
            rw [List.getD_eq_getElem _ _ hk', ex'] at this
            exact this
      | succ i =>
          simp only [compPairs, List.getElem?_cons_succ] at hi
          have hl := length_compMoves T code act inProgram outP X ws ρ f vb y o
          by_cases h1 : i < (compPairs ws f o).length
          · rw [List.getElem?_append_left h1] at hi
            obtain ⟨v, h2, h3⟩ := band_mem ρ f vb tb o y t σ hf i Tl Sr hi k x x' hx hx'
            have hm : ((compMoves T code act inProgram outP X ws ρ (.comp f g) vb y).getD (i + 1) fun _ => []) =
                ((compMoves T code act inProgram outP X ws ρ f vb y).getD i fun _ => []) := by
              simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              rw [List.getElem?_append_left (by omega)]
            rw [hm]
            exact ⟨v, List.mem_append_left _ h2, List.mem_append_left _ h3⟩
          · rw [List.getElem?_append_right (by omega)] at hi
            obtain ⟨v, h2, h3⟩ := band_mem ρ g _ _ _ y t _ hg _ Tl Sr hi k x x' hx hx'
            have hm : ((compMoves T code act inProgram outP X ws ρ (.comp f g) vb y).getD (i + 1) fun _ => []) =
                ((compMoves T code act inProgram outP X ws ρ g (vb + nVars f) y).getD (i - (compPairs ws f o).length)
                  fun _ => []) := by
              simp only [compMoves, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
              rw [List.getElem?_append_right (by omega), hl]
            rw [hm]
            exact ⟨v, List.mem_append_right _ h2, List.mem_append_right _ h3⟩
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, i, Tl, Sr, hi, k, x, x', hx, hx' => by
      obtain ⟨-, hf, hg⟩ := h
      simp only [compPairs] at hi
      have hl := length_compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y o
      by_cases h1 : i < (compPairs ws f o).length
      · rw [List.getElem?_append_left h1] at hi
        obtain ⟨v, h2, h3⟩ := band_mem _ f vb tb o y t _ hf i Tl Sr hi k x x' hx hx'
        have hm : ((compMoves T code act inProgram outP X ws ρ (.tensor f g) vb y).getD i fun _ => []) =
            ((compMoves T code act inProgram outP X ws (permLift (outP g) ρ) f vb y).getD i fun _ => []) := by
          simp only [compMoves, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hm]
        exact ⟨v, List.mem_append_left _ h2, List.mem_append_left _ h3⟩
      · rw [List.getElem?_append_right (by omega)] at hi
        obtain ⟨v, h2, h3⟩ := band_mem ρ g _ _ _ y t _ hg _ Tl Sr hi k x x' hx hx'
        have hm : ((compMoves T code act inProgram outP X ws ρ (.tensor f g) vb y).getD i fun _ => []) =
            ((compMoves T code act inProgram outP X ws ρ g (vb + nVars f) y).getD (i - (compPairs ws f o).length)
              fun _ => []) := by
          simp only [compMoves, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), hl]
        rw [hm]
        exact ⟨v, List.mem_append_right _ h2, List.mem_append_right _ h3⟩
  | _, .occ _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .read _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .select _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .identity _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .cup _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .cap _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi
  | _, .table _ _ _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _, _, _ => by simp [compPairs] at hi

/-- **The positions along a crossing**: a letter of the target of a table that it passes carries the position of the
letter of its source that it continues. -/
theorem cross_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (o' l : ℕ) (s t' : ℕ × Bool), (o', CExpr.table l s t') ∈ leavesFrom c o → ∀ j < (portWordAt ws t').length,
    passes l s t' j → ∃ v,
      ((o', tableCont ws s (portWordAt ws s).length j), v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ ∧
      ((o', (portWordAt ws s).length + j), v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, o', l, s, t', hm, j, hj, hp => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := cross_mem ρ f vb tb o y t σ h.2.1 o' l s t' hm j hj hp
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨v, h1, h2⟩ := cross_mem ρ g _ _ _ y t _ h.2.2 o' l s t' hm j hj hp
        exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, o', l, s, t', hm, j, hj, hp => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := cross_mem _ f vb tb o y t _ h.2.1 o' l s t' hm j hj hp
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨v, h1, h2⟩ := cross_mem ρ g _ _ _ y t _ h.2.2 o' l s t' hm j hj hp
        exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .table l₀ s₀ t₀, vb, tb, o, y, t, σ, h, o', l, s, t', hm, j, hj, hp => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
      obtain ⟨hlt, hpos⟩ := h.1 j hj hp
      refine ⟨σ.pos (tableCont ws s (portWordAt ws s).length j), ?_, ?_⟩
      · have := mem_leafVals_src (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.table l s t') vb tb o'
          y t σ (tableCont ws s (portWordAt ws s).length j) (by simpa [runSrc, lettersAt] using hlt)
        rwa [show runSrc ws (.table (S := R₀.signature) l s t') o' = lettersAt o' (portWordAt ws s).length false from rfl,
          getD_lettersAt _ _ _ hlt] at this
      · have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.table l s t') vb tb o'
          y t σ j (by simpa [runTgt] using hj)
        rw [show runTgt ws (.table (S := R₀.signature) l s t') o' = (List.range (portWordAt ws t').length).map
          (fun j => ((o', (portWordAt ws s).length + j), false)) from rfl, getD_shift _ _ _ hj, hpos] at this
        exact this
  | _, .occ _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm
  | _, .read _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm
  | _, .select _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm
  | _, .identity _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm
  | _, .cup _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm
  | _, .cap _, _, _, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by simp [leavesFrom] at hm

/-- **The positions along a reader**: the letters of the source and of the target of a reader carry one position. -/
theorem read_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (o' : ℕ) (a : Fin R₀.letters), (o', CExpr.read a) ∈ leavesFrom c o → ∃ v,
      ((o', 1), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ ∧
      ((o', 0), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, o', a, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := read_mem ρ f vb tb o y t σ h.2.1 o' a hm
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨v, h1, h2⟩ := read_mem ρ g _ _ _ y t _ h.2.2 o' a hm
        exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, o', a, hm => by
      simp only [leavesFrom, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := read_mem _ f vb tb o y t _ h.2.1 o' a hm
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨v, h1, h2⟩ := read_mem ρ g _ _ _ y t _ h.2.2 o' a hm
        exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .read a₀, vb, tb, o, y, t, σ, h, o', a, hm => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.read.injEq] at hm
      obtain ⟨ho, ha⟩ := hm
      subst ho
      subst ha
      refine ⟨slotVal y vb, ?_, ?_⟩
      · have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.read a) vb tb
          o' y t σ 0 (by simp [runTgt])
        have h0 : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a) vb tb y t σ).pos 0 =
            slotVal y vb := h.1
        rw [h0] at this
        exact this
      · have := mem_leafVals_src (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.read a) vb tb
          o' y t σ 0 (by simp [runSrc, lettersAt])
        have h0 : σ.pos 0 = slotVal y vb := h.2
        rw [h0] at this
        exact this
  | _, .occ _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm
  | _, .select _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm
  | _, .identity _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm
  | _, .cup _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm
  | _, .cap _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm
  | _, .table _ _ _, _, _, _, _, _, _, _, _, _, hm => by simp [leavesFrom] at hm

/-- **The positions along a free selection of one letter**: its source and target letters carry one position. -/
theorem sel_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb y t σ →
    ∀ (o' : ℕ) (a : Fin R₀.letters), (o', CExpr.select [a]) ∈ freeSelects c o → ∃ v,
      ((o', 1), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ ∧
      ((o', 0), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, hS, o', a, hm => by
      simp only [freeSelects, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := sel_mem ρ f vb tb o y t σ h.2.1 hS.1 o' a hm
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · cases hx : selAfterOcc f g with
        | true => simp [hx] at hm
        | false =>
            simp only [hx, Bool.false_eq_true, ↓reduceIte] at hm
            obtain ⟨v, h1, h2⟩ := sel_mem ρ g _ _ _ y t _ h.2.2 (hS.2 hx) o' a hm
            exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, hS, o', a, hm => by
      simp only [freeSelects, List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨v, h1, h2⟩ := sel_mem _ f vb tb o y t _ h.2.1 hS.1 o' a hm
        exact ⟨v, List.mem_append_left _ h1, List.mem_append_left _ h2⟩
      · obtain ⟨v, h1, h2⟩ := sel_mem ρ g _ _ _ y t _ h.2.2 hS.2 o' a hm
        exact ⟨v, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  | ρ, .select ls, vb, tb, o, y, t, σ, h, hS, o', a, hm => by
      simp only [freeSelects, List.mem_singleton, Prod.mk.injEq, CExpr.select.injEq] at hm
      obtain ⟨ho, hl⟩ := hm
      subst ho
      subst hl
      refine ⟨slotVal y (vb + 0), ?_, ?_⟩
      · have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ
          (.select [a]) vb tb o' y t σ 0 (by simp [runTgt])
        have h0 : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select [a]) vb tb y t σ).pos 0 =
            slotVal y (vb + 0) := (show LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes
              tabTurns ρ (.select [a]) vb tb y t σ from h) 0 (by simp)
        rw [h0] at this
        simp only [runTgt] at this
        exact this
      · have := mem_leafVals_src (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ
          (.select [a]) vb tb o' y t σ 0 (by simp [runSrc, lettersAt])
        have h0 : σ.pos 0 = slotVal y (vb + 0) := hS 0 (by simp)
        rw [h0] at this
        simp only [runSrc, getD_lettersAt _ _ _ (show 0 < 1 by omega)] at this
        exact this
  | _, .occ _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm
  | _, .read _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm
  | _, .identity _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm
  | _, .cup _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm
  | _, .cap _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm
  | _, .table _ _ _, _, _, _, _, _, _, _, _, _, _, hm => by simp [freeSelects] at hm

/-- **The positions along a reader or a free selection of one letter.** -/
theorem readStep_mem {ρ : H} {c : CExpr R₀.signature} {y t : List (Fin d)}
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) {o : ℕ}
    (hm : ∃ a, (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ freeSelects c 0) : ∃ v,
      ((o, 1), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] ∧
      ((o, 0), v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] := by
  obtain ⟨a, hm | hm⟩ := hm
  · exact read_mem ρ c 0 0 0 y t [] h o a hm
  · exact sel_mem ρ c 0 0 0 y t [] h hS o a hm

/-- **A reader carries the slot of its variable** at its target letter. -/
theorem var_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (x : ℕ × ℕ) (i : ℕ), (x, i) ∈ varLetters c vb o →
      (x, slotVal y i) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, x, i, hm => by
      simp only [varLetters, List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_append_left _ (var_mem ρ f vb tb o y t σ h.2.1 x i hm)
      · exact List.mem_append_right _ (var_mem ρ g _ _ _ y t _ h.2.2 x i hm)
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, x, i, hm => by
      simp only [varLetters, List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_append_left _ (var_mem _ f vb tb o y t _ h.2.1 x i hm)
      · exact List.mem_append_right _ (var_mem ρ g _ _ _ y t _ h.2.2 x i hm)
  | ρ, .read a, vb, tb, o, y, t, σ, h, x, i, hm => by
      simp only [varLetters, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨hx, hi⟩ := hm
      rw [hx, hi]
      have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.read a) vb tb o
          y t σ 0 (by simp [runTgt])
      have h0 : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.read a) vb tb y t σ).pos 0 =
          slotVal y vb := h.1
      rw [h0] at this
      exact this
  | ρ, .select ls, vb, tb, o, y, t, σ, h, x, i, hm => by
      simp only [varLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨j, hj, rfl, rfl⟩ := hm
      have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.select ls) vb tb o
          y t σ j (by simpa [runTgt] using hj)
      have h0 : (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.select ls) vb tb y t σ).pos j =
          slotVal y (vb + j) := (show LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes
            tabTurns ρ (.select ls) vb tb y t σ from h) j hj
      rw [h0, show runTgt ws (.select (S := R₀.signature) ls) o = (List.range ls.length).map
          (fun j => ((o, ls.length + j), false)) from rfl, getD_shift _ _ _ hj] at this
      exact this
  | _, .occ _, _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm
  | _, .identity _, _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm
  | _, .cup _, _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm
  | _, .cap _, _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm
  | _, .table _ _ _, _, _, _, _, _, _, _, _, _, hm => by simp [varLetters] at hm

/-- **A letter carrying a turn coordinate carries its turn slot.** -/
theorem turn_mem : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d)) (σ : TSel R₀.readerCount),
    LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb o y t σ →
    ∀ (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      (x, slotVal t k) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, x, k, hm => by
      simp only [turnLetters, List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_append_left _ (turn_mem ρ f vb tb o y t σ h.2.1 x k hm)
      · exact List.mem_append_right _ (turn_mem ρ g _ _ _ y t _ h.2.2 x k hm)
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, x, k, hm => by
      simp only [turnLetters, List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_append_left _ (turn_mem _ f vb tb o y t _ h.2.1 x k hm)
      · exact List.mem_append_right _ (turn_mem ρ g _ _ _ y t _ h.2.2 x k hm)
  | ρ, .cup q, vb, tb, o, y, t, σ, h, x, k, hm => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.cup q) vb tb o
          y t σ i hi
      have hi' : i < (portWordAt ws q).length + (portWordAt ws q).length := by
        simpa [runTgt, lettersAt] using hi
      rw [(show LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.cup q) vb tb
        y t σ from h) i hi' |>.1] at this
      exact this
  | ρ, .cap q, vb, tb, o, y, t, σ, h, x, k, hm => by
      simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨i, hi, rfl, rfl⟩ := hm
      have := mem_leafVals_src (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.cap q) vb tb o
          y t σ i hi
      have hi' : i < (portWordAt ws q).length + (portWordAt ws q).length := by
        simpa [runSrc, lettersAt] using hi
      rw [(show LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.cap q) vb tb
        y t σ from h) i hi' |>.1] at this
      exact this
  | ρ, .table l s t', vb, tb, o, y, t, σ, h, x, k, hm => by
      simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hm
      obtain ⟨p, hp, rfl, rfl⟩ := hm
      obtain ⟨hlt, hpos⟩ := h.2 p hp
      have := mem_leafVals_tgt (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram)
          (outP := outP) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) (ws := ws) ρ (.table l s t') vb tb o
          y t σ p.1 (by simpa [runTgt] using hlt)
      rw [show runTgt ws (.table (S := R₀.signature) l s t') o = (List.range (portWordAt ws t').length).map
          (fun j => ((o, (portWordAt ws s).length + j), false)) from rfl, getD_shift _ _ _ hlt, hpos] at this
      exact this
  | _, .occ _, _, _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | _, .read _, _, _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | _, .select _, _, _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm
  | _, .identity _, _, _, _, _, _, _, _, _, _, hm => by simp [turnLetters] at hm

end Steps

/-! ## Chains of letters -/

/-- **A step of a chain of letters**: the band at the place `k` of the composite `i` of `compPairs`, the crossing
of the table at the leaf `o` continuing the letter `j` of its target, or the reader at the leaf `o`. -/
inductive FlowStep where
  | band (i k : ℕ)
  | cross (o j : ℕ)
  | read (o : ℕ)
  deriving DecidableEq

section Chains

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The moves of a step** at the right lift `ρ` and the text tuple `y`: the moves of the band (`bandMoves`: the top
labels of the tensor products whose first arms the letter enters, each with the typed letter of the letter at its own
lift), none at a crossing. -/
def stepMoves (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) : FlowStep → List (RT.Perms × Option (Fin RT.letters))
  | .band i k => bandMoves T code act inProgram outP X ws ρ c y i k
  | .cross _ _ => []
  | .read _ => []

/-- **The move of a step** in its direction: `movesPerm` of its moves forwards, the inverse backwards. -/
def stepPerm (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) (st : FlowStep) (dir : Bool) : Equiv.Perm ℕ :=
  if dir then movesPerm (stepMoves T code act inProgram outP X ws ρ c y st)
  else (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))⁻¹

/-- **The move along a chain**, its first step applied first. -/
def chainTransport (ρ : H) (c : CExpr R₀.signature) (y : List (Fin d)) : List (FlowStep × Bool) → Equiv.Perm ℕ
  | [] => 1
  | (st, dir) :: rest => chainTransport ρ c y rest * stepPerm T code act inProgram outP X ws ρ c y st dir

/-- **The letters joined by a step**, forwards: from the letter of the target of the first arm to the letter of the
source of the second arm at a band; from the letter of the source of a table to the letter of its target that
continues it at a crossing. -/
def StepJoins (c : CExpr R₀.signature) : FlowStep → ℕ × ℕ → ℕ × ℕ → Prop
  | .band i k, x, x' => ∃ Tl Sr, (compPairs ws c 0)[i]? = some (Tl, Sr) ∧ Tl[k]? = some x ∧ Sr[k]? = some x'
  | .cross o j, x, x' => ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom c 0 ∧ j < (portWordAt ws t).length ∧
      passes l s t j ∧ x = (o, tableCont ws s (portWordAt ws s).length j) ∧ x' = (o, (portWordAt ws s).length + j)
  | .read o, x, x' => (∃ a, (o, CExpr.read a) ∈ leavesFrom c 0 ∨ (o, CExpr.select [a]) ∈ freeSelects c 0) ∧
      x = (o, 1) ∧ x' = (o, 0)

/-- **A chain of letters** from `x` to `x'`: its steps, each forwards (`true`) or backwards. -/
def LetterChainOK (c : CExpr R₀.signature) : ℕ × ℕ → List (FlowStep × Bool) → ℕ × ℕ → Prop
  | x, [], x' => x = x'
  | x, (st, true) :: rest, x' => ∃ z, StepJoins ws passes c st x z ∧ LetterChainOK c z rest x'
  | x, (st, false) :: rest, x' => ∃ z, StepJoins ws passes c st z x ∧ LetterChainOK c z rest x'

/-- **The turn tuple of a family of chains** at the right lift `ρ` and the text tuple `y`: at the turn coordinate
`k`, whose chain `(Ch k).2` starts at the reader of the text variable `(Ch k).1`, the slot of that variable moved along
the chain. -/
def flowTurnsC (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool)) (y : List (Fin d)) :
    List (Fin d) :=
  if hd : 0 < d then
    (List.range (nTurns X ws letterCup c)).map fun k =>
      ⟨chainTransport T code act inProgram outP X ws ρ c y (Ch k).2 (slotVal y (Ch k).1) % d, Nat.mod_lt _ hd⟩
  else []

/-- **A family of chains of the turn coordinates**: for every turn coordinate `k`, `(Ch k).2` is a chain from the
letter of a reader of the text variable `(Ch k).1` to a letter carrying `k`. -/
def ChainsOK (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool)) : Prop :=
  ∀ k < nTurns X ws letterCup c, ∃ x₀ x₁, (x₀, (Ch k).1) ∈ varLetters c 0 0 ∧ LetterChainOK ws passes c x₀ (Ch k).2 x₁ ∧
    (x₁, k) ∈ turnLetters X ws letterCup tabTurns c 0 0

end Chains

section ChainValues

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The position moves along a step** (Lemma 14.47): along a band by `movesPerm (bandMoves i k)`, along a
crossing or a reader not at all. -/
theorem step_val (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t [])
    (st : FlowStep) (x x' : ℕ × ℕ) (hs : StepJoins ws passes c st x x') (v : ℕ)
    (hv : (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []) :
    (x', movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] ∧
    ∀ v', (x', v') ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] →
      v' = movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v := by
  have key : (x', movesPerm (stepMoves T code act inProgram outP X ws ρ c y st) v) ∈
      letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] := by
    cases st with
    | band i k =>
        obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
        obtain ⟨w, h1, h2⟩ := band_mem ρ c 0 0 0 y t [] h i Tl Sr hi k x x' hx hx'
        rw [letterVal_unique ρ c 0 0 0 y t [] h x v w hv h1]
        exact h2
    | cross o j =>
        obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
        obtain ⟨w, h1, h2⟩ := cross_mem ρ c 0 0 0 y t [] h o l s t' hm j hj hp
        rw [letterVal_unique ρ c 0 0 0 y t [] h _ v w hv h1]
        exact h2
    | read o =>
        obtain ⟨hm, rfl, rfl⟩ := hs
        obtain ⟨w, h1, h2⟩ := readStep_mem h hS hm
        rw [letterVal_unique ρ c 0 0 0 y t [] h _ v w hv h1]
        exact h2
  exact ⟨key, fun v' hv' => letterVal_unique ρ c 0 0 0 y t [] h x' v' _ hv' key⟩

/-- **The position moves along a chain.** -/
theorem chain_val (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d))
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) :
    ∀ (steps : List (FlowStep × Bool)) (x x' : ℕ × ℕ) (v : ℕ), LetterChainOK ws passes c x steps x' →
      (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t [] →
      (x', chainTransport T code act inProgram outP X ws ρ c y steps v) ∈
        letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []
  | [], x, x', v, hc, hv => by
      have e : x = x' := hc
      subst e
      exact hv
  | (st, true) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      have := (step_val ρ c y t h hS st x z hs v hv).1
      exact chain_val ρ c y t h hS rest z x' _ hr this
  | (st, false) :: rest, x, x', v, hc, hv => by
      obtain ⟨z, hs, hr⟩ := hc
      obtain ⟨w, hw⟩ : ∃ w, (z, w) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0
          y t [] := by
        cases st with
        | band i k =>
            obtain ⟨Tl, Sr, hi, hx, hx'⟩ := hs
            obtain ⟨w, h1, -⟩ := band_mem ρ c 0 0 0 y t [] h i Tl Sr hi k z x hx hx'
            exact ⟨w, h1⟩
        | cross o j =>
            obtain ⟨l, s, t', hm, hj, hp, rfl, rfl⟩ := hs
            obtain ⟨w, h1, -⟩ := cross_mem ρ c 0 0 0 y t [] h o l s t' hm j hj hp
            exact ⟨w, h1⟩
        | read o =>
            obtain ⟨hm, rfl, rfl⟩ := hs
            obtain ⟨w, h1, -⟩ := readStep_mem h hS hm
            exact ⟨w, h1⟩
      have e := (step_val ρ c y t h hS st z x hs w hw).2 v hv
      have hw' : w = (movesPerm (stepMoves T code act inProgram outP X ws ρ c y st))⁻¹ v := by
        rw [e]; exact (Equiv.symm_apply_apply _ _).symm
      rw [hw'] at hw
      exact chain_val ρ c y t h hS rest z x' _ hr hw

/-- **Every turn tuple whose reading has the facts of its leaves is the flow of the chains.** -/
theorem eq_flowTurnsC_of_lettersOK (ρ : H) (c : CExpr R₀.signature) (Ch : ℕ → ℕ × List (FlowStep × Bool))
    (hCh : ChainsOK X ws letterCup passes tabTurns c Ch) (y t : List (Fin d))
    (ht : t.length = nTurns X ws letterCup c)
    (h : LettersOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c 0 0 0 y t [])
    (hS : SelsOK T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 y t []) :
    flowTurnsC T code act inProgram outP X ws letterCup ρ c Ch y = t := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rcases t with _ | ⟨a, _⟩
    · simp [flowTurnsC]
    · exact a.elim0
  simp only [flowTurnsC, hd, ↓reduceDIte]
  refine List.ext_get (by rw [List.length_map, List.length_range, ht]) fun k h₁ h₂ => Fin.ext ?_
  have hk : k < nTurns X ws letterCup c := by simpa using h₁
  obtain ⟨x₀, x₁, h0, hc, h1⟩ := hCh k hk
  have hv0 := var_mem ρ c 0 0 0 y t [] h x₀ (Ch k).1 h0
  have hv1 := chain_val ρ c y t h hS (Ch k).2 x₀ x₁ _ hc hv0
  have hv2 := turn_mem ρ c 0 0 0 y t [] h x₁ k h1
  have e := letterVal_unique ρ c 0 0 0 y t [] h x₁ _ _ hv1 hv2
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [e]
  have hv : slotVal t k = (t[k]).val := by simp [slotVal, List.getElem?_eq_getElem h₂]
  rw [hv]
  exact Nat.mod_eq_of_lt (t[k]).isLt

end ChainValues

/-! ## The facts of the leaves at a compatible reading -/

theorem length_runTgt_out {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature)
    (ws : WordProgram) : ∀ (c : CExpr R.signature) (o : ℕ), (runTgt ws c o).length = (outLettersC X ws c).length
  | .occ _, _ => by simp [runTgt, outLettersC]
  | .read _, _ => rfl
  | .select _, _ => by simp [runTgt, outLettersC]
  | .table _ _ _, _ => by simp [runTgt, outLettersC]
  | .identity _, _ => by simp [runTgt, outLettersC, lettersAt]
  | .cup _, _ => by simp [runTgt, outLettersC, lettersAt, length_dualWord]
  | .cap _, _ => rfl
  | .comp f g, o => length_runTgt_out X ws g _
  | .tensor f g, o => by
      simp only [runTgt, outLettersC, List.length_append]
      rw [length_runTgt_out X ws f o, length_runTgt_out X ws g _]

section Hyps

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **A table passes the letters it continues and carries its turn slots** at every reading compatible at a lift. -/
def TablePassL (l : ℕ) (s t : ℕ × Bool) : Prop :=
  ∀ (ρ : H) (τ : List (Fin d)) (σ : TSel R₀.readerCount),
    TSel.letters σ = (portWordAt ws s).map X.letterOf → τ.length = nTurns X ws letterCup (.table l s t) →
    tabC l s t ρ τ σ →
    (∀ j < (portWordAt ws t).length, passes l s t j →
      tableCont ws s (portWordAt ws s).length j < (portWordAt ws s).length ∧
      (tabF l s t ρ τ σ).pos j = σ.pos (tableCont ws s (portWordAt ws s).length j)) ∧
    ∀ p ∈ tabTurns l s t, p.1 < (portWordAt ws t).length ∧ p.2 < nTurns X ws letterCup (.table l s t) ∧
      (tabF l s t ρ τ σ).pos p.1 = slotVal τ p.2

/-- **The tables of a compressed expression pass their letters and carry their turn slots.** -/
def TablesPassL : CExpr R₀.signature → Prop
  | .table l s t => TablePassL X ws letterCup tabC tabF passes tabTurns l s t
  | .comp f g => TablesPassL f ∧ TablesPassL g
  | .tensor f g => TablesPassL f ∧ TablesPassL g
  | _ => True

end Hyps

end SymPlGH.Paper.Section14Record
