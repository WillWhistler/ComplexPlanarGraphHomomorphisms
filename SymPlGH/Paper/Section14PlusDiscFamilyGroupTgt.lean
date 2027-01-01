module

public import SymPlGH.Paper.Section14PlusDiscFamilyGroupIndex
public import SymPlGH.Paper.Section14PlusDiscFamilyWireCup

/-!
# Index of a target letter of a nested cup (Lemma 14.47)

The port lengths may vary and may vanish. The two outside blocks read the
first port in opposite orders, with the tail of the word between them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "𝑊" => Cat.plusProgram ws

theorem cupGroup_tgt_cons (p q : ℕ × Bool) (qs : List (ℕ × Bool)) (o : ℕ) :
    runTgt (𝑊) (Cat.cupPorts ws (p :: q :: qs)) o =
      lettersAt (o+1) (portWordAt (𝑊) p).length false ++
        (runTgt (𝑊) (Cat.cupPorts ws (q::qs)) (o+2) ++
          lettersAt (o + 3 * (q::qs).length) (portWordAt (𝑊) p).length false) := by
  have hd : (portWordAt (𝑊) (p.1,!p.2)).length = (portWordAt (𝑊) p).length := by
    cases p with | mk a b => cases b <;> simp [portWordAt, WordNode.dualWord]
  have he : o+1+1+leafCount (Cat.cupPorts ws (q::qs)) = o + 3 * (q::qs).length := by
    rw [cupGroup_count, List.length_cons]
    omega
  simp only [PlusCatalogue.cupPorts, runTgt, leafCount, hd, he]

theorem cupGroup_tgt_length : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    (runTgt (𝑊) (Cat.cupPorts ws ps) o).length = 2 * (cupGroupLens (𝑊) ps).sum
  | [], o => by
    simp [PlusCatalogue.cupPorts, runTgt, lettersAt, portWordAt, Cat.word_emptyAddr ws, cupGroupLens]
  | [p], o => by
    simp [PlusCatalogue.cupPorts, runTgt, lettersAt, cupGroupLens, two_mul]
  | p :: q :: qs, o => by
    rw [cupGroup_tgt_cons, List.length_append, List.length_append, cupGroup_tgt_length (q::qs) (o+2)]
    simp only [lettersAt, List.length_map, List.length_range, cupGroupLens, List.map_cons, List.sum_cons]
    omega

private theorem cupGroup_tgt_letters {k o m : ℕ} {x : (ℕ × ℕ) × Bool}
    (hx : (lettersAt o m false)[k]? = some x) :
    k < m ∧ x.1 = (o,k) := by
  have hk : k < m := by simpa [lettersAt] using (List.getElem?_eq_some_iff.mp hx).1
  simp only [lettersAt, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hx
  exact ⟨hk,by rw [← hx]⟩

/-- At each output slot the index is either the slot itself or its reflection. -/
theorem cupGroup_tgt : ∀ (ps : List (ℕ × Bool)) (o k : ℕ) (x : (ℕ × ℕ) × Bool),
    (runTgt (𝑊) (Cat.cupPorts ws ps) o)[k]? = some x →
    ∃ i < (cupGroupLens (𝑊) ps).sum, cupGroupIndex (cupGroupLens (𝑊) ps) o x.1 = some i ∧
      (k = i ∨ k = (cupGroupLens (𝑊) ps).sum + ((cupGroupLens (𝑊) ps).sum - 1 - i))
  | [], o, k, x, hx => by
    have hk := (List.getElem?_eq_some_iff.mp hx).1
    simp [cupGroup_tgt_length, cupGroupLens] at hk
  | [p], o, k, x, hx => by
    rw [PlusCatalogue.cupPorts] at hx
    obtain ⟨i,hi,hi',hk⟩ := wireCupIndex rfl hx
    simp only [cupGroupLens, List.map_singleton, List.sum_singleton]
    exact ⟨i,hi,by simp [cupGroupIndex, hi', hi],hk⟩
  | p::q::qs, o, k, x, hx => by
    let n := (portWordAt (𝑊) p).length
    let m := (cupGroupLens (𝑊) (q::qs)).sum
    have hs : (cupGroupLens (𝑊) (p::q::qs)).sum = n + m := rfl
    rw [hs]
    rw [cupGroup_tgt_cons] at hx
    have hl : (lettersAt (o+1) n false).length = n := by simp [lettersAt]
    have hm : (runTgt (𝑊) (Cat.cupPorts ws (q::qs)) (o+2)).length = 2 * m :=
      cupGroup_tgt_length Cat ws _ _
    rcases Nat.lt_or_ge k n with h₁ | h₂
    · rw [List.getElem?_append_left (by rw [hl]; exact h₁)] at hx
      obtain ⟨hk,he⟩ := cupGroup_tgt_letters hx
      refine ⟨k,by omega,?_,Or.inl rfl⟩
      simp [cupGroupLens, cupGroupIndex, he, hk]
    · rw [List.getElem?_append_right (by rw [hl]; exact h₂), hl] at hx
      rcases Nat.lt_or_ge (k - n) (2 * m) with h₃|h₄
      · rw [List.getElem?_append_left (by rw [hm]; exact h₃)] at hx
        obtain ⟨hlo,hhi⟩ := runTgt_range (𝑊) _ _ x (List.mem_of_getElem? hx)
        obtain ⟨i,hi,he,hk⟩ := cupGroup_tgt (q::qs) (o+2) (k-n) x hx
        change i < m at hi
        change k - n = i ∨ k - n = m + (m - 1 - i) at hk
        refine ⟨n + i, by omega, ?_, by omega⟩
        rw [cupGroup_inner Cat ws (𝑊) p q qs o x.1 hlo hhi, he]
        rfl
      · rw [List.getElem?_append_right (by rw [hm]; exact h₄), hm] at hx
        obtain ⟨hk,he⟩ := cupGroup_tgt_letters hx
        change k - n - 2 * m < n at hk
        refine ⟨n - 1 - (k - n - 2*m), by omega, ?_, Or.inr (by omega)⟩
        rw [he]
        simp only [cupGroupLens, List.map_cons, cupGroupIndex, List.length_cons, List.length_map]
        rw [ite_eq_right (by omega), ite_eq_left trivial, ite_eq_left hk]

end SymPlGH.Paper.Section14Record
