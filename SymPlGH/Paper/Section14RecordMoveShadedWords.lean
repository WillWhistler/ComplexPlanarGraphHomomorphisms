module

public import SymPlGH.Paper.Section14RecordMoveShadedExtends
public import SymPlGH.Paper.Section14RecordNormRecWords

/-!
# The words of the program after the shaded bigon (proof of Lemma 14.23)

The nodes that the shaded bigon writes (the strings of the hanging trees, their concatenation, and the nodes of the
normal forms) are concatenations and duals of earlier nodes, so a property of words kept by concatenations and duals
that holds for every node of the program before the move holds after it (`Record.sb_progOn`): the words are
nonempty, and they are words of the listed letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Q : Word → Prop}

theorem NProgOn.pushNodeS (hQ : WordClosed Q) {ws : WordProgram} (h : NProgOn Q ws) (acc : Option ℕ) {p : ℕ}
    (inv : Bool) (hp : p < ws.length) (hacc : ∀ P, acc = some P → P < ws.length) :
    NProgOn Q (pushNodeS ws acc p inv).2 := by
  rcases acc with _ | P <;> cases inv
  · exact h
  · exact h.snoc_dual hQ hp
  · exact h.snoc_cat hQ hp (hacc P rfl)
  · have h₁ := h.snoc_dual hQ hp
    show NProgOn Q (ws ++ [WordNode.dual p, WordNode.cat ws.length P])
    have h₂ := h₁.snoc_cat hQ (a := ws.length) (b := P) (by simp) (by have := hacc P rfl; simp; omega)
    simpa [List.append_assoc] using h₂

theorem NProgOn.pushAll (hQ : WordClosed Q) {ws : WordProgram} (hB : Backward ws) (h : NProgOn Q ws) :
    ∀ l : List (ℕ × Bool), (∀ x ∈ l, x.1 < ws.length) → NProgOn Q (SymPlGH.Paper.Section14Record.pushAll ws l).2
  | [], _ => h
  | x :: xs, hl => by
    obtain ⟨⟨more, hm⟩, -, hacc, -, -⟩ := pushAll_spec hB xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have ih := NProgOn.pushAll hQ hB h xs fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx : x.1 < (SymPlGH.Paper.Section14Record.pushAll ws xs).2.length := by
      rw [hm, List.length_append]; have := hl x List.mem_cons_self; omega
    exact ih.pushNodeS hQ _ x.2 hx hacc

theorem NProgOn.leftNodes (hQ : WordClosed Q) : ∀ (ws : WordProgram) (fs : List (Bool × RTree)), Backward ws →
    NProgOn Q ws → (∀ f ∈ fs, f.2.NodesBelow ws.length) →
    NProgOn Q (SymPlGH.Paper.Section14Record.leftNodes ws fs).2
  | ws, [], _, h, _ => h
  | ws, f :: fs, hB, h, hf => by
    by_cases h1 : f.1 = true
    · simp only [SymPlGH.Paper.Section14Record.leftNodes, h1, ite_true]
      exact NProgOn.leftNodes hQ ws fs hB h fun g hg => hf g (List.mem_cons_of_mem _ hg)
    · have h1' : f.1 = false := by simpa using h1
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour (RTree.contour_below f.2 (hf f List.mem_cons_self))
      have h₁ := h.pushAll hQ hB f.2.contour (RTree.contour_below f.2 (hf f List.mem_cons_self))
      have hf' : ∀ g ∈ fs, g.2.NodesBelow (stringNode ws f.2.contour).2.length := fun g hg =>
        RTree.nodesBelow_le (by simp [stringNode, e₁]) g.2 (hf g (List.mem_cons_of_mem _ hg))
      simp only [SymPlGH.Paper.Section14Record.leftNodes, h1', Bool.false_eq_true, ite_false]
      exact NProgOn.leftNodes hQ (stringNode ws f.2.contour).2 fs hB₁ h₁ hf'

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **Every node of the program after the shaded bigon has a word with the property `Q`**, when every node before
does and `Q` is kept by concatenations and duals. -/
theorem Record.sb_progOn (hQ : WordClosed Q) (h : NProgOn Q r.program) : NProgOn Q (r.sb d).program := by
  obtain ⟨⟨m₁, e₁⟩, hBI, -⟩ := Record.sb_sI_spec hI d
  have hI' : NProgOn Q (r.sbParts d).sI.2 :=
    h.pushAll hQ hI.backward (stretchContour (r.sbParts d).I) (by
      intro x hx
      obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
      exact RTree.contour_below f.2 (Record.fine_stretch hI _ f hf).1 x hx)
  have hL : NProgOn Q (r.sbParts d).sL.2 :=
    NProgOn.leftNodes hQ _ _ hBI hI' fun f hf => RTree.nodesBelow_le (by
      show r.program.length ≤ (r.sbParts d).sI.2.length; rw [e₁]; simp) f.2
      (Record.sb_JI_fine hI d f hf).1
  obtain ⟨-, hBL, hLn⟩ := Record.sb_sL_spec hI d
  have hLL : NProgOn Q (r.sbParts d).sLL.2 :=
    hL.pushAll hQ hBL _ (by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨o, ho, ho'⟩ := List.mem_filterMap.mp hp
      simp only [id] at ho'
      subst ho'
      exact hLn p ho)
  have hx := Record.sb_pre_x hI d
  have hnx : NProgOn Q (r.sbParts d).nx.2.1.1 :=
    RTree.norm_progOn shadedKit₀ hQ _ _ (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1 hx.2.2 hLL
  have hy := Record.sb_pre_y hI d
  exact RTree.norm_progOn shadedKit₀ hQ _ _ (Record.sb_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1 hy.2.2 hnx

end SymPlGH.Paper.Section14Record
