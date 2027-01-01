module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesFringes

/-!
# The readout words after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`)

The pass does not touch the readout leaves: the vertex trees keep them (`RTree.setNode_readoutLeaves`,
`RTree.substCorner_readoutLeaves`), the hanging trees are moved whole, the program only grows, and the naming after the
pass reads the strings of the readout leaves with the old letters, a renamed leg `yf` carrying the letter of the old
leg it renames (`ltr_renameTo_pass`). So every readout leaf of the record after the pass reads the string of its node on
the state after the pass (`PassAt.next_readoutWords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem RTree.setNode_readoutLeaves (κ p' : ℕ) : ∀ t : RTree, (t.setNode κ p').readoutLeaves = t.readoutLeaves
  | .equality cs => by simp only [RTree.setNode, RTree.readoutLeaves, RForest.setNode_readoutLeaves κ p' cs]
  | .crossing key p inv c => by simp only [RTree.setNode, RTree.readoutLeaves, RTree.setNode_readoutLeaves κ p' c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.setNode_readoutLeaves (κ p' : ℕ) : ∀ cs : RForest,
    (cs.setNode κ p').readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.setNode, RForest.readoutLeaves, RTree.setNode_readoutLeaves κ p' t,
        RForest.setNode_readoutLeaves κ p' rest]
end

mutual
theorem RTree.substCorner_readoutLeaves (cn κ p' : ℕ) (inv : Bool) : ∀ t : RTree,
    (RTree.substCorner cn (.crossing κ p' inv (.corner cn)) t).readoutLeaves = t.readoutLeaves
  | .equality cs => by
      simp only [RTree.substCorner, RTree.readoutLeaves, RForest.substCorner_readoutLeaves cn κ p' inv cs]
  | .crossing key p i c => by
      simp only [RTree.substCorner, RTree.readoutLeaves, RTree.substCorner_readoutLeaves cn κ p' inv c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
      simp only [RTree.substCorner]
      split <;> rfl

theorem RForest.substCorner_readoutLeaves (cn κ p' : ℕ) (inv : Bool) : ∀ cs : RForest,
    (RForest.substCorner cn (.crossing κ p' inv (.corner cn)) cs).readoutLeaves = cs.readoutLeaves
  | .nil => rfl
  | .cons t rest => by
      simp only [RForest.substCorner, RForest.readoutLeaves, RTree.substCorner_readoutLeaves cn κ p' inv t,
        RForest.substCorner_readoutLeaves cn κ p' inv rest]
end

mutual
/-- The node of a readout leaf of a tree lies below the bound of its nodes. -/
theorem RTree.readout_node_lt {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ o ∈ t.readoutLeaves, o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readout_node_lt cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readout_node_lt c h.2 o ho
  | .readout _ _ p _, h, o, ho => by
      simp only [RTree.readoutLeaves, List.mem_singleton] at ho
      subst ho
      exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readout_node_lt {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ o ∈ cs.readoutLeaves, o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
      simp only [RForest.readoutLeaves, List.mem_append] at ho
      rcases ho with ho | ho
      · exact RTree.readout_node_lt t h.1 o ho
      · exact RForest.readout_node_lt rest h.2 o ho
end

/-- **A renamed leg carries the letter of the leg it renames**, when the new names carry the letters of the old. -/
theorem ltr_renameTo_pass (ltr : ℕ → Letter) : ∀ {y y' : List ℕ}, y'.map ltr = y.map ltr → ∀ n,
    ltr (renameTo y y' n) = ltr n
  | [], _, _, n => by simp [renameTo]
  | _ :: _, [], h, _ => by simp at h
  | a :: y, b :: y', h, n => by
      simp only [List.map_cons, List.cons.injEq] at h
      by_cases hn : n = a
      · subst hn
        simp only [renameTo, List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.getD_some]
        exact h.1
      · rw [renameTo_cons_ne y y' hn]
        exact ltr_renameTo_pass ltr h.2 n

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

/-- The new names of the moved legs carry their letters. -/
theorem yf_letters : yf.map st.ltr = (intervalLegs (st.fringes (st.S.left k))).map st.ltr := by
  refine (P.names.1 : yf.map st.ltr = intervalWord Kt (st.fringes (st.S.left k))).trans ?_
  unfold intervalWord intervalLegs
  rw [List.map_flatMap]
  exact List.flatMap_congr fun f hf => (P.fringe_ok f hf).2

/-- **The naming after the pass reads the strings of the readout leaves with the old letters.** -/
theorem ltr_nm'_read (κ i : ℕ) : st.ltr (P.nm' κ readSide i) = st.ltr (nm κ readSide i) := by
  have hn : ¬ (readSide = nearSide) := by decide
  have hf : ¬ (readSide = farSide) := by decide
  unfold nm' passNaming
  by_cases h₁ : κ = r.passKey (e k).val
  · simp [h₁, hn, hf]
  · by_cases h₂ : κ ∈ intervalKeys (r.passFz (e k).val)
    · simp only [h₁, h₂, ↓reduceIte]
      exact ltr_renameTo_pass st.ltr P.yf_letters _
    · simp [h₁, h₂]

/-- The trees of the record after the pass have the readout leaves of the trees before it. -/
theorem rtrees_readouts {t : RTree} (ht : t ∈ (r.passRec (e k).val).rtrees) :
    ∃ t₀ ∈ r.rtrees, t.readoutLeaves = t₀.readoutLeaves := by
  have hp := passRec_trees_perm P.stage P.spot
  have ht' : t ∈ (r.vertexTrees.map Prod.snd).map (r.passTree (e k).val) ++ r.stretchTrees := hp.subset ht
  rcases List.mem_append.mp ht' with h | h
  · obtain ⟨t₀, h₀, rfl⟩ := List.mem_map.mp h
    refine ⟨t₀, List.mem_append_left _ h₀, ?_⟩
    unfold Record.passTree
    split
    · exact RTree.substCorner_readoutLeaves _ _ _ _ t₀
    · exact RTree.setNode_readoutLeaves _ _ t₀
  · exact ⟨t, List.mem_append_right _ h, rfl⟩

/-- **The readout leaves of the record after the pass read the strings of their nodes on the state after the pass.** -/
theorem next_readoutWords {ltr' : ℕ → Letter} (hltr : ltr' = st.ltr) : ∀ t ∈ (r.passRec (e k).val).rtrees, ∀ o ∈ t.readoutLeaves,
    (SymPlGH.Paper.Section14Record.names P.nm' o.1 readSide 0 ((r.passWs (e k).val).word o.2.2.1).length).map
      ltr' = (r.passWs (e k).val).word o.2.2.1 := by
  subst hltr
  intro t ht o ho
  obtain ⟨t₀, ht₀, he⟩ := P.rtrees_readouts ht
  rw [he] at ho
  obtain ⟨more, hmore⟩ := P.ws_ext
  have hlt := RTree.readout_node_lt t₀ (P.stage.treesBelow t₀ ht₀) o ho
  have hw : (r.passWs (e k).val).word o.2.2.1 = r.program.word o.2.2.1 := by
    rw [hmore, WordProgram.word_append _ _ hlt]
  rw [hw]
  conv_rhs => rw [← P.den.2.2.2.1 t₀ ht₀ o ho]
  simp only [SymPlGH.Paper.Section14Record.names, List.map_map, Function.comp_def]
  exact List.map_congr_left fun i _ => P.ltr_nm'_read o.1 (0 + i)

end PassAt

end SymPlGH.Paper.Section14Record
