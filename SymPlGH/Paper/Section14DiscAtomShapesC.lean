module

public import SymPlGH.Paper.Section14DiscLinkedRot

/-!
# The shapes of the parts of the composites, the regroupings and the bendings (Section 14.10, Lemma 14.55)

The parts of a map applied to a node, of a composite of two maps and of a bending of the first source letters of a map
into the front have their blocks and their shapes (`NodeFacts`) when those of the earlier nodes do: a composite is
(C1) with the local tensor in the port of the first node followed by the discs and legs of the second, a regrouping
keeps the disc of the first node or is that composite, and a bending puts the cup of the dual letters beside the
identity of the rest of the port, with the dual letters as a leg before the disc of the map, the letters being those
of ports of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Ports -/

/-- **The letters of the ports of the program of the expansion are listed** when its words are. -/
theorem listed_discLetters (hL : Cat.WordsListed ws) (l : List Item) : Cat.Listed (discLetters Cat ws l) := by
  intro a ha
  simp only [discLetters, PlusCatalogue.pws, List.mem_flatMap] at ha
  obtain ⟨p, -, hp⟩ := ha
  unfold portWordAt at hp
  split_ifs at hp
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hp
    obtain ⟨⟨b, f⟩, hb, rfl⟩ := hp
    simpa using Cat.letters_dual _ (hL _ _ hb)
  · exact hL _ _ hp

/-! ## Discs as parts of nodes -/

/-- **The parts of a disc that is no local tensor in a port have their blocks and shapes** when the disc has. -/
theorem nodeFacts_discParts {Δ : Disc Letter (Piece P)} (hb : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) Δ))
    (hs : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) Δ)) : NodeFacts Cat ws (discParts Δ) := by
  refine ⟨nodeBlocks_discParts Cat ws hb, fun Δ' h' => ?_, fun b h' => ?_, fun t h' => ?_⟩
  · simp only [discParts, Option.some.injEq] at h'; subst h'; exact hs
  · simp only [discParts, Option.some.injEq] at h'; subst h'
    simp only [Body.term]
    exact atomShapes_tensor Cat ws hs (atomShapes_ident Cat ws Cat.listed_nil)
  · simp [discParts] at h'

/-- **A composite of two nodes** (C1), the local tensor in the port of the first followed by the discs and legs of the
second, has its blocks and shapes when both nodes have. -/
theorem nodeFacts_compParts {na nm : NodeParts P} (ha : NodeFacts Cat ws na) (hm : NodeFacts Cat ws nm) :
    NodeFacts Cat ws (compParts Cat ws na nm) := by
  unfold compParts
  split
  · rename_i l b hl hb
    split_ifs
    · refine nodeFacts_discParts Cat ws ?_ ?_
      · simp only [Disc.term]
        exact termBlocks_comp Cat ws (ha.1.2.2 l hl) (hm.1.2.1 b hb)
      · simp only [Disc.term]
        exact atomShapes_comp Cat ws (ha.2.2.2 l hl) (hm.2.2.1 b hb)
    · exact nodeFacts_none Cat ws
  · exact nodeFacts_none Cat ws

/-- **A disc followed by a regrouping of its front** has its blocks and shapes when both nodes have. -/
theorem nodeFacts_regroupParts {na nb : NodeParts P} (T : Option (List Item)) (ha : NodeFacts Cat ws na)
    (hb : NodeFacts Cat ws nb) : NodeFacts Cat ws (regroupParts Cat ws na nb T) := by
  rcases hΔ : na.disc with _ | Δ
  · unfold regroupParts; rw [hΔ]; exact nodeFacts_compParts Cat ws ha hb
  rcases ht : nb.port with _ | t
  · unfold regroupParts; rw [hΔ, ht]; exact nodeFacts_compParts Cat ws ha hb
  rcases T with _ | T'
  · unfold regroupParts; rw [hΔ, ht]; exact nodeFacts_compParts Cat ws ha hb
  unfold regroupParts; rw [hΔ, ht]; dsimp only
  split_ifs
  · exact nodeFacts_discParts Cat ws (ha.1.1 Δ hΔ) (ha.2.1 Δ hΔ)
  · exact nodeFacts_compParts Cat ws ha hb

/-! ## The nodes -/

section Nodes

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) (i : ℕ)

/-- **The parts of a map applied to a node have their blocks and shapes** when those of the earlier nodes have. -/
theorem nodeFacts_apply (_hL : Cat.WordsListed ws) (hE : ∀ j, NodeFacts Cat ws (env j)) (m a : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.apply m a)) := by
  simp only [nodeParts]
  exact nodeFacts_compParts Cat ws (hE a) (hE m)

/-- **The parts of a composite of two maps have their blocks and shapes** when those of the earlier nodes have. -/
theorem nodeFacts_mcomp (_hL : Cat.WordsListed ws) (hE : ∀ j, NodeFacts Cat ws (env j)) (a b : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.mcomp a b)) := by
  simp only [nodeParts]
  exact nodeFacts_regroupParts Cat ws _ (hE a) (hE b)

/-- **The parts of a bending of the first source letters of a map into the front have their blocks and shapes** when
those of the earlier nodes have: the cup of the dual letters beside the identity of the rest of the port, then the
dual letters as a leg before the disc of the map, all letters of ports of the program. -/
theorem nodeFacts_bend (hL : Cat.WordsListed ws) (hE : ∀ j, NodeFacts Cat ws (env j)) (a n : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.bend a n)) := by
  simp only [nodeParts]
  split
  · rename_i da c hda hc
    refine nodeFacts_discParts Cat ws ?_ ?_
    · simp only [Disc.term, Body.term]
      exact termBlocks_comp Cat ws
        (termBlocks_tensor Cat ws (termBlocks_cup Cat ws _) (termBlocks_ident Cat ws _))
        (termBlocks_tensor Cat ws (termBlocks_ident Cat ws _)
          (termBlocks_tensor Cat ws ((hE a).1.1 da hda) (termBlocks_ident Cat ws _)))
    · simp only [Disc.term, Body.term]
      exact atomShapes_comp Cat ws
        (atomShapes_tensor Cat ws (atomShapes_atom Cat ws (pieceShape_cup Cat ws (listed_discLetters Cat ws hL _)))
          (atomShapes_ident Cat ws (listed_discLetters Cat ws hL _)))
        (atomShapes_tensor Cat ws (atomShapes_ident Cat ws (listed_discLetters Cat ws hL _))
          (atomShapes_tensor Cat ws ((hE a).2.1 da hda) (atomShapes_ident Cat ws Cat.listed_nil)))
  · exact nodeFacts_none Cat ws

end Nodes

end SymPlGH.Paper.Section14Composite
