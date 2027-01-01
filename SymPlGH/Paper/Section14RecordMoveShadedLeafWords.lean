module

public import SymPlGH.Paper.Section14RecordMoveShadedWords
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends

/-!
# The words of the program of the normal forms of the shaded doubled leaf (proof of Lemma 14.23)

The nodes that the shaded doubled leaf writes before its pipeline (the strings of the hanging trees, their
concatenation, and the nodes of the normal forms of the closed tree of the leaf and of the tree of the hub) are
concatenations and duals of earlier nodes, so a property of words kept by concatenations and duals that holds for
every node of the program before the move holds for the program of the normal forms (`Record.sl_progOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Q : Word → Prop} {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **Every node of the program of the normal forms of the shaded doubled leaf has a word with the property `Q`**,
when every node before does and `Q` is kept by concatenations and duals. -/
theorem Record.sl_progOn (hQ : WordClosed Q) (h : NProgOn Q r.program) : NProgOn Q (r.slProgram d) := by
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
  have hx := Record.sl_pre_x hI d
  have hnx : NProgOn Q (r.slParts d).nx.2.1.1 := by
    rw [Record.slParts_nx]
    exact RTree.norm_progOn shadedKit₀ hQ _ _ (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1 hx.2.2 hLL
  have hy := Record.sl_pre_y hI d
  show NProgOn Q (r.slParts d).ny.2.1.1
  rw [Record.slParts_ny]
  exact RTree.norm_progOn shadedKit₀ hQ _ _ (Record.sl_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1 hy.2.2 hnx

end SymPlGH.Paper.Section14Record
