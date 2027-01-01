module

public import SymPlGH.Evaluation.Odd.Record.ReadingFibres
public import SymPlGH.Evaluation.Summation.FoldDenote

/-!
# The definitions before the nodes of the support fold, part by part

Lemma 12.9 with the quotient lemma (Lemma 12.4: every definition names earlier
definitions, the unions are preserved and the fibres are fibres of label congruences).

The definitions before the nodes come in parts: the fibres of the readings of the labels, the word tables and the island
cores. The facts asked of them by the fold (`PreFacts`: every piece names earlier definitions and no base relation,
every fibre an earlier definition, the relation of every union is preserved and every fibre is a fibre of a label
congruence, all read in the whole list) are proved part by part and glued (`PreFacts.append`). The fibres of the
readings satisfy them on a preserved domain when the labels of the readings are label congruences there
(`preFacts_fibreDefs`); a part denoting relations equal to those of the whole list gets them from the preservation of
its unions and the congruences at its fibres (`PreFacts.of_denotesAt`). On the whole list they are the facts of the
definitions before the nodes (`PreFacts.fields`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs DenotesAt FoldRel)

section PreFacts

variable {n q r : ℕ} (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop)
  (lab : ℕ → (Fin n → Fin q) → Fin r) (pre : FoldDefs r)

/-- **The facts of the fold on a part of the definitions before the nodes** placed at the index `b` of the list `pre`
(Lemma 12.4): every piece names earlier definitions and no base relation, every fibre an earlier definition, the
relation of every union is preserved and every fibre is a fibre of a label congruence, the relations being those of
`pre`. -/
structure PreFacts (b : ℕ) (seg : FoldDefs r) : Prop where
  refs : ∀ j (h : j < seg.length), ∀ pc ∈ seg[j].1, pc.1 = [] ∧ ∀ i ∈ pc.2, i < b + j
  fibreEarlier : ∀ j (h : j < seg.length), ∀ ref ∈ seg[j].2, ref.1 < b + j
  closed : ∀ j (h : j < seg.length), seg[j].2 = none →
    PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (b + j))
  cong : ∀ j (h : j < seg.length), ∀ ref ∈ seg[j].2,
    LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre ref.1) (lab ref.2.1)

variable {op dom lab pre}

/-- **A part denoting the relations of the whole list has the facts of the fold** when the relations of its unions are
preserved and its fibres are fibres of label congruences. -/
theorem PreFacts.of_denotesAt {b : ℕ} {seg : FoldDefs r}
    (H : DenotesAt dom lab b seg (FoldRel dom (fun _ _ => False) lab pre))
    (hclosed : ∀ j (h : j < seg.length), seg[j].2 = none →
      PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (b + j)))
    (hcong : ∀ j (h : j < seg.length), ∀ ref ∈ seg[j].2,
      LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre ref.1) (lab ref.2.1)) :
    PreFacts op dom lab pre b seg :=
  ⟨H.refs, H.fibreEarlier, hclosed, hcong⟩

/-- **Two consecutive parts with the facts of the fold give their concatenation the facts.** -/
theorem PreFacts.append {b : ℕ} {l₁ l₂ : FoldDefs r} (h₁ : PreFacts op dom lab pre b l₁)
    (h₂ : PreFacts op dom lab pre (b + l₁.length) l₂) : PreFacts op dom lab pre b (l₁ ++ l₂) := by
  have split : ∀ j (h : j < (l₁ ++ l₂).length), (∃ h₁ : j < l₁.length, (l₁ ++ l₂)[j] = l₁[j]) ∨
      (∃ h₂ : j - l₁.length < l₂.length, l₁.length ≤ j ∧ (l₁ ++ l₂)[j] = l₂[j - l₁.length]) := by
    intro j h
    by_cases hj : j < l₁.length
    · exact Or.inl ⟨hj, List.getElem_append_left hj⟩
    · rw [List.length_append] at h
      exact Or.inr ⟨by omega, by omega, List.getElem_append_right (by omega)⟩
  have hidx : ∀ j, l₁.length ≤ j → b + l₁.length + (j - l₁.length) = b + j := by
    intro j hj
    omega
  refine ⟨fun j h pc hpc => ?_, fun j h ref href => ?_, fun j h hn => ?_, fun j h ref href => ?_⟩
  · rcases split j h with ⟨hj, e⟩ | ⟨hj, hle, e⟩
    · rw [e] at hpc
      exact h₁.refs j hj pc hpc
    · rw [e] at hpc
      obtain ⟨h1, h2⟩ := h₂.refs _ hj pc hpc
      exact ⟨h1, fun i hi => by have := h2 i hi; omega⟩
  · rcases split j h with ⟨hj, e⟩ | ⟨hj, hle, e⟩
    · rw [e] at href
      exact h₁.fibreEarlier j hj ref href
    · rw [e] at href
      have := h₂.fibreEarlier _ hj ref href
      omega
  · rcases split j h with ⟨hj, e⟩ | ⟨hj, hle, e⟩
    · rw [e] at hn
      exact h₁.closed j hj hn
    · rw [e] at hn
      rw [← hidx j hle]
      exact h₂.closed _ hj hn
  · rcases split j h with ⟨hj, e⟩ | ⟨hj, hle, e⟩
    · rw [e] at href
      exact h₁.cong j hj ref href
    · rw [e] at href
      exact h₂.cong _ hj ref href

/-- **The fibres of the readings have the facts of the fold** at the start of the definitions, on a preserved domain
where the labels of the readings are label congruences: the domain, the empty union and fibres of the domain. -/
theorem preFacts_fibreDefs (rds : List (ℕ × List (Fin r))) (rest : FoldDefs r) (hdom : PreservesRelation op dom)
    (hcong : ∀ lv ∈ rds, LabelCongruence op dom (lab lv.1)) :
    PreFacts op dom lab (fibreDefs id rds ++ rest) 0 (fibreDefs id rds) := by
  have hpos : ∀ i (h : i < (fibreDefs id rds).length), 2 ≤ i →
      ∃ lv ∈ rds, ∃ a ∈ lv.2, (fibreDefs id rds)[i] = ([], some (0, lv.1, id a)) := by
    intro i h hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have e : (fibreDefs id rds)[k + 2] =
        (rds.flatMap fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, id a)))[k]'(by
          simp only [fibreDefs, List.length_cons] at h; omega) := rfl
    rw [e]
    exact mem_fibreDefs_tail id (List.getElem_mem _)
  have hcases : ∀ i, i = 0 ∨ i = 1 ∨ 2 ≤ i := fun i => by omega
  have hdomEq : FoldRel dom (fun _ _ => False) lab (fibreDefs id rds ++ rest) 0 = dom := by
    funext z
    rw [foldRel_append_of_lt dom _ lab _ rest (by simp [fibreDefs])]
    exact propext (foldRel_fibreDefs_dom id dom _ lab rds z)
  refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hnone => ?_, fun i h ref href => ?_⟩
  · rcases hcases i with rfl | rfl | hi
    · simp only [fibreDefs, List.getElem_cons_zero, List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun j hj => absurd hj List.not_mem_nil⟩
    · simp only [fibreDefs, List.getElem_cons_succ, List.getElem_cons_zero] at hpc
      exact absurd hpc List.not_mem_nil
    · obtain ⟨lv, -, a, -, e⟩ := hpos i h hi
      rw [e] at hpc
      exact absurd hpc List.not_mem_nil
  · rcases hcases i with rfl | rfl | hi
    · simp [fibreDefs] at href
    · simp [fibreDefs] at href
    · obtain ⟨lv, -, a, -, e⟩ := hpos i h hi
      rw [e, Option.mem_def, Option.some.injEq] at href
      rw [← href]
      omega
  · rcases hcases i with rfl | rfl | hi
    · rw [Nat.zero_add, hdomEq]
      exact hdom
    · intro z₁ _ _ h₁
      rw [Nat.zero_add, foldRel_append_of_lt dom _ lab _ rest (by simp [fibreDefs])] at h₁
      exact absurd h₁ (foldRel_fibreDefs_empty id dom _ lab rds z₁)
    · obtain ⟨lv, -, a, -, e⟩ := hpos i h hi
      rw [e] at hnone
      simp at hnone
  · rcases hcases i with rfl | rfl | hi
    · simp [fibreDefs] at href
    · simp [fibreDefs] at href
    · obtain ⟨lv, hlv, a, -, e⟩ := hpos i h hi
      rw [e, Option.mem_def, Option.some.injEq] at href
      subst href
      simp only
      rw [hdomEq]
      exact hcong lv hlv

/-- **The facts of the fold on the whole list** are the facts asked of the definitions before the nodes: every piece
names earlier definitions, every fibre an earlier definition, the unions are preserved and the fibres are fibres of
label congruences. -/
theorem PreFacts.fields (h : PreFacts op dom lab pre 0 pre) :
    (∀ i (hi : i < pre.length), ∀ pc ∈ pre[i].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < i) ∧
      (∀ i (hi : i < pre.length), ∀ ref ∈ pre[i].2, ref.1 < i) ∧
      (∀ i (hi : i < pre.length), pre[i].2 = none →
        PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre i)) ∧
      ∀ i (hi : i < pre.length), ∀ ref ∈ pre[i].2,
        LabelCongruence op (FoldRel dom (fun _ _ => False) lab pre ref.1) (lab ref.2.1) := by
  refine ⟨fun i hi pc hpc => ?_, fun i hi ref href => ?_, fun i hi hn => ?_, h.cong⟩
  · obtain ⟨h1, h2⟩ := h.refs i hi pc hpc
    exact ⟨h1, fun j hj => by simpa using h2 j hj⟩
  · simpa using h.fibreEarlier i hi ref href
  · simpa using h.closed i hi hn

end PreFacts

end SymPlGH.Evaluation.Odd.Record
