module

public import SymPlGH.Paper.Section14PlusC1CupShapeExt

/-!
# The letters of `D⁺` of the rows of the cups (Lemma 14.36)

A row of a cup of a string `X` names, for the letter number `g` of `X`, a letter of `D⁺` (`cupLetter`): the letter
`st + g` of the cup at the leaf of the row, or, for the nested cups of the ports of a bending, the letter with the group
index `g` (`cupGroupInv`). `RowT c X`: the kind of the row covers the letters of `X` (the letter map reads them), and
each of these letters of `D⁺` is a letter of a cup of `D⁺` whose word has the letter `g` of `X` there.

* `leaf_of_compressedSub`: a leaf at a path of a compressed expression stands at the first leaf of the path;
* `cupGroupInv_spec`: the letter with a group index in the nested cups of ports `cupPorts`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

/-- **The letter with the group index `g`** in the nested cups of ports of the letter counts `ls` from the leaf `o`. -/
def cupGroupInv : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], o, g => (o, g)
  | [_], o, g => (o, g)
  | n :: m :: ns, o, g => if g < n then (o, g) else cupGroupInv (m :: ns) (o + 2) (g - n)

/-- **The letter of `D⁺` of the letter number `g` of the cup of a row.** -/
def cupLetter (c : CupRow) (g : ℕ) : ℕ × ℕ :=
  match c.2.2.2.2 with
  | .cup _ st => (c.2.2.1, st + g)
  | .cups ls => cupGroupInv ls c.2.2.1 g
  | _ => (c.2.2.1, g)

section Leaves

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

/-- **A leaf at a path of a compressed expression** stands at the first leaf of the path. -/
theorem leaf_of_compressedSub : ∀ (c : CExpr S) (p : List Step) (o : ℕ) (e : CExpr S),
    compressedSub c p = some e → (∀ f g, e ≠ .comp f g) → (∀ f g, e ≠ .tensor f g) →
    (compressedBase c p o, e) ∈ leavesFrom c o
  | c, [], o, e, h, h1, h2 => by
      simp only [compressedSub, Option.some.injEq] at h
      subst h
      cases c with
      | comp f g => exact absurd rfl (h1 f g)
      | tensor f g => exact absurd rfl (h2 f g)
      | _ => simp [leavesFrom, compressedBase]
  | .comp f g, Step.compL :: p, o, e, h, h1, h2 => by
      simp only [compressedSub] at h
      simp only [compressedBase, leavesFrom]
      exact List.mem_append_left _ (leaf_of_compressedSub f p o e h h1 h2)
  | .comp f g, Step.compR :: p, o, e, h, h1, h2 => by
      simp only [compressedSub] at h
      simp only [compressedBase, leavesFrom]
      exact List.mem_append_right _ (leaf_of_compressedSub g p _ e h h1 h2)
  | .tensor f g, Step.tens_l :: p, o, e, h, h1, h2 => by
      simp only [compressedSub] at h
      simp only [compressedBase, leavesFrom]
      exact List.mem_append_left _ (leaf_of_compressedSub f p o e h h1 h2)
  | .tensor f g, Step.tens_r :: p, o, e, h, h1, h2 => by
      simp only [compressedSub] at h
      simp only [compressedBase, leavesFrom]
      exact List.mem_append_right _ (leaf_of_compressedSub g p _ e h h1 h2)
  | .comp _ _, Step.tens_l :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .comp _ _, Step.tens_r :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .tensor _ _, Step.compL :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .tensor _ _, Step.compR :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .occ _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .read _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .select _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .table _ _ _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .identity _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .cup _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .cap _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h

/-- **The leaves of a subexpression at a path** are leaves of the expression, from the first leaf of the path. -/
theorem leaves_of_compressedSub : ∀ (c : CExpr S) (p : List Step) (o : ℕ) (e : CExpr S),
    compressedSub c p = some e → ∀ y ∈ leavesFrom e (compressedBase c p o), y ∈ leavesFrom c o
  | c, [], o, e, h, y, hy => by
      simp only [compressedSub, Option.some.injEq] at h
      subst h; simpa [compressedBase] using hy
  | .comp f g, Step.compL :: p, o, e, h, y, hy => by
      simp only [compressedSub] at h
      simp only [compressedBase] at hy
      simp only [leavesFrom]
      exact List.mem_append_left _ (leaves_of_compressedSub f p o e h y hy)
  | .comp f g, Step.compR :: p, o, e, h, y, hy => by
      simp only [compressedSub] at h
      simp only [compressedBase] at hy
      simp only [leavesFrom]
      exact List.mem_append_right _ (leaves_of_compressedSub g p _ e h y hy)
  | .tensor f g, Step.tens_l :: p, o, e, h, y, hy => by
      simp only [compressedSub] at h
      simp only [compressedBase] at hy
      simp only [leavesFrom]
      exact List.mem_append_left _ (leaves_of_compressedSub f p o e h y hy)
  | .tensor f g, Step.tens_r :: p, o, e, h, y, hy => by
      simp only [compressedSub] at h
      simp only [compressedBase] at hy
      simp only [leavesFrom]
      exact List.mem_append_right _ (leaves_of_compressedSub g p _ e h y hy)
  | .comp _ _, Step.tens_l :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .comp _ _, Step.tens_r :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .tensor _ _, Step.compL :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .tensor _ _, Step.compR :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .occ _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .read _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .select _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .table _ _ _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .identity _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .cup _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h
  | .cap _, _ :: _, _, _, h, _, _ => by simp [compressedSub] at h

end Leaves

section Cups

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The cup leaves of nested cups of ports, with the lengths of their words. -/
theorem cupPorts_cupLens (W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (leavesFrom (Cat.cupPorts ws ps) o).filterMap (fun e => match e.2 with
      | .cup q => some (portWordAt W q).length
      | _ => none) = cupGroupLens W ps
  | [], o => by simp [PlusCatalogue.cupPorts, leavesFrom, cupGroupLens]
  | [p], o => by simp [PlusCatalogue.cupPorts, leavesFrom, cupGroupLens]
  | p :: q :: qs, o => by
      simp only [PlusCatalogue.cupPorts, leavesFrom, List.filterMap_append, cupGroupLens, List.map_cons]
      rw [cupPorts_cupLens W (q :: qs)]
      simp [cupGroupLens]

/-- **The letter with a group index in nested cups of ports**: a letter of a cup leaf of a port whose word has the
letter of the words of the ports there, and the group index of that letter is the index. -/
theorem cupGroupInv_spec (W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o g : ℕ),
    g < (ps.flatMap (portWordAt W)).length →
    (o ≤ (cupGroupInv (cupGroupLens W ps) o g).1 ∧
      (cupGroupInv (cupGroupLens W ps) o g).1 < o + leafCount (Cat.cupPorts ws ps)) ∧
    cupGroupIndex (cupGroupLens W ps) o (cupGroupInv (cupGroupLens W ps) o g) = some g ∧
      ∃ q, q ∈ ps ∧ ((cupGroupInv (cupGroupLens W ps) o g).1, CExpr.cup q) ∈ leavesFrom (Cat.cupPorts ws ps) o ∧
        (portWordAt W q)[(cupGroupInv (cupGroupLens W ps) o g).2]? = (ps.flatMap (portWordAt W))[g]?
  | [], o, g, h => by simp at h
  | [p], o, g, h => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
      refine ⟨by simp [cupGroupLens, cupGroupInv, PlusCatalogue.cupPorts, leafCount],
        by simp [cupGroupLens, cupGroupInv, cupGroupIndex, h], p, List.mem_singleton_self _, ?_, ?_⟩
      · simp [cupGroupLens, cupGroupInv, PlusCatalogue.cupPorts, leavesFrom]
      · simp [cupGroupLens, cupGroupInv]
  | p :: q :: qs, o, g, h => by
      have hc := cupGroup_count Cat ws q qs
      by_cases hg : g < (portWordAt W p).length
      · refine ⟨?_, ?_, p, List.mem_cons_self, ?_, ?_⟩
        · simp [cupGroupLens, cupGroupInv, hg, PlusCatalogue.cupPorts, leafCount]
        · simp [cupGroupLens, cupGroupInv, cupGroupIndex, hg]
        · simp [cupGroupLens, cupGroupInv, hg, PlusCatalogue.cupPorts, leavesFrom]
        · simp only [cupGroupLens, List.map_cons, cupGroupInv, hg, ite_true, List.flatMap_cons]
          rw [List.getElem?_append_left hg]
      · have h' : g - (portWordAt W p).length < ((q :: qs).flatMap (portWordAt W)).length := by
          simp only [List.flatMap_cons, List.length_append] at h ⊢; omega
        obtain ⟨⟨r1, r2⟩, h1, q', hq', h2, h3⟩ := cupGroupInv_spec W (q :: qs) (o + 2) _ h'
        have e : cupGroupInv (cupGroupLens W (p :: q :: qs)) o g =
            cupGroupInv (cupGroupLens W (q :: qs)) (o + 2) (g - (portWordAt W p).length) := by
          simp [cupGroupLens, cupGroupInv, hg]
        rw [e]
        refine ⟨⟨by omega, ?_⟩, ?_, q', List.mem_cons_of_mem _ hq', ?_, ?_⟩
        · simp only [PlusCatalogue.cupPorts, leafCount]; omega
        · rw [cupGroup_inner Cat ws W p q qs o _ r1 r2, h1]
          simp only [Option.map_some]
          congr 1; omega
        · simp only [PlusCatalogue.cupPorts, leavesFrom, leafCount]
          apply List.mem_append_right
          apply List.mem_append_right
          apply List.mem_append_left
          simpa [Nat.add_assoc] using h2
        · rw [h3]
          conv => rhs; rw [List.flatMap_cons]
          rw [List.getElem?_append_right (l₁ := portWordAt W p) (by omega)]

end Cups

end SymPlGH.Paper.Section14Composite
