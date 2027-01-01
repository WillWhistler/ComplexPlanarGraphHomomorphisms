module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelNodes
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFold

/-!
# The labels of the leaf letters on the expansions of the entrance

A letter of a port of a node of the program carries the leaf letter it reads (`traceN`: the node of the flattened
address, traced down the program; read dual the letters run backwards, `symPortLab`), and a marker the leaf letter
of its leg (`Record.legLeaf`). The letters of the boxes of the record read the leaf letters of their words
(`portLetters_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- The node of the program at a flattened address. -/
def flatInv (Q : ℕ) : Option ℕ := (List.range ws.length).find? fun i => Cat.flatAddr ws i = Q

/-- **The leaf letter at the letter `j` of the flattened address `Q`.** -/
def traceN (Q j : ℕ) : Option (ℕ × ℕ) := (flatInv Cat ws Q).bind fun i => Cat.traceLeaf ws (i + 1) i j

variable {Cat ws}

theorem flatInv_flatAddr (hinj : ∀ i < ws.length, ∀ j < ws.length, Cat.flatAddr ws i = Cat.flatAddr ws j → i = j)
    {q : ℕ} (hq : q < ws.length) : flatInv Cat ws (Cat.flatAddr ws q) = some q := by
  unfold flatInv
  rw [List.find?_range_eq_some]
  refine ⟨by simp, List.mem_range.mpr hq, fun j hj => ?_⟩
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun h => absurd (hinj j (by omega) q hq h) (by omega)

theorem traceN_flatAddr (hinj : ∀ i < ws.length, ∀ j < ws.length, Cat.flatAddr ws i = Cat.flatAddr ws j → i = j)
    {q : ℕ} (hq : q < ws.length) (j : ℕ) : traceN Cat ws (Cat.flatAddr ws q) j = Cat.traceLeaf ws (q + 1) q j := by
  simp [traceN, flatInv_flatAddr hinj hq]

/-- **The letters of the ports of the nodes of a box word carry the leaf letters of the word.** -/
theorem portLetters_nodes (hinj : ∀ i < ws.length, ∀ j < ws.length, Cat.flatAddr ws i = Cat.flatAddr ws j → i = j) :
    ∀ g : List ℕ, (∀ q ∈ g, q < ws.length) →
      portLetters (symPortLab (Cat.plusProgram ws) (traceN Cat ws)) (Cat.plusProgram ws)
        (Cat.ports ws (g.map (Item.node · false))) =
      (List.range (Cat.flatW (legWord ws g)).length).map (Cat.traceList ws g)
  | [], _ => by simp [portLetters, PlusCatalogue.ports, legWord, PlusCatalogue.flatW]
  | q :: g, hg => by
    have hq := hg q (by simp)
    have ih := portLetters_nodes hinj g (fun q' h => hg q' (by simp [h]))
    have hL : (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q, false)).length = Cat.flatLen ws q := by
      simp [portWordAt, Cat.word_flatAddr ws q hq, PlusCatalogue.flatLen, PlusCatalogue.flatW]
    have hw : (Cat.flatW (legWord ws (q :: g))).length = Cat.flatLen ws q + (Cat.flatW (legWord ws g)).length := by
      simp [legWord, PlusCatalogue.flatW, PlusCatalogue.flatLen]
    simp only [List.map_cons, PlusCatalogue.ports, List.flatMap_cons, PlusCatalogue.itemPorts] at ih ⊢
    rw [show [(Cat.flatAddr ws q, false)] ++ List.flatMap (Cat.itemPorts ws) (g.map (Item.node · false)) =
      [(Cat.flatAddr ws q, false)] ++ Cat.ports ws (g.map (Item.node · false)) from rfl, portLetters_append,
      portLetters_single]
    simp only [PlusCatalogue.ports] at ih ⊢
    rw [ih, hw, List.range_add, List.map_append, List.map_map, hL]
    congr 1
    · apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      simp only [symPortLab, Bool.false_eq_true, if_false, PlusCatalogue.traceList, if_pos hj']
      exact traceN_flatAddr hinj hq j
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, PlusCatalogue.traceList, show ¬ (Cat.flatLen ws q + j < Cat.flatLen ws q) by omega,
        if_false, Nat.add_sub_cancel_left]

end SymPlGH.Paper.Section14Record
