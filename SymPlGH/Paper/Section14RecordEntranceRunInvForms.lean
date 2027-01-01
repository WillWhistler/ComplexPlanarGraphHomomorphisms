module

public import SymPlGH.Paper.Section14RecordEntranceFormsFaces
public import SymPlGH.Paper.Section14RecordEntranceRunInvFaces
public import SymPlGH.Paper.Section14RecordEntranceRunInvSteps

/-!
# The invariants of the run at the record of `D₀` with forms: the drawing, the trees, the readings, the program

The record `entranceWithForms` of `D₀` has the drawing, the trees, the stretches and the readings of `entranceAt`, and
its program is the program of `entranceAt` followed by one leaf for each bank wire. So it keeps the invariants of the
run that do not read the expressions: the program consists of leaves and duals of earlier nodes, the trees are
in normal form, refer to the program and have readout leaves that fit, the items are keyed and are items of the
trees, the keys of the trees are distinct, the darts of the faces are distinct darts of the drawing with one entry
each, and there are no stretches.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

theorem Record.pushExprs_fields (r : Record) : ∀ es : List ENode,
    (r.pushExprs es).graph = r.graph ∧ (r.pushExprs es).vertexTrees = r.vertexTrees ∧
      (r.pushExprs es).stretches = r.stretches ∧ (r.pushExprs es).program = r.program
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | e :: es => Record.pushExprs_fields (r.pushExpr e) es

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit)
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

/-- **The record of `D₀` with forms has the drawing, trees and stretches of `entranceAt`, and its faces are listed
along the walks of the unshaded faces.** -/
theorem entranceWithForms_shape :
    (entranceWithForms C x wt ops B banks).graph = dartCode x ∧
      (entranceWithForms C x wt ops B banks).vertexTrees = (entranceAt C x wt).vertexTrees ∧
      (entranceWithForms C x wt ops B banks).stretches = [] ∧
      List.Forall₂ (fun (f : List ℕ × List (List RItem) × ℕ) d =>
        f.1 = (faceWalk x d).map Fin.val ∧ f.2.1 = (faceWalk x d).map (dartItems x))
        (entranceWithForms C x wt ops B banks).faces (faceStarts x) := by
  obtain ⟨d₀, ds, hS⟩ := faceStarts_cons x
  obtain ⟨hext, root, rest₀, hf, -, -, hrest⟩ :=
    facesStep_first_val C x wt K ops B banks d₀ ds (entranceBase C x wt K banks)
  obtain ⟨es, hes⟩ := hext
  obtain ⟨g1, g2, g3, -⟩ := Record.pushExprs_fields (entranceBase C x wt K banks) es
  unfold entranceWithForms
  rw [hS]
  simp only
  rw [hes]
  refine ⟨g1, g2, g3, ?_⟩
  rw [hf]
  exact .cons ⟨rfl, rfl⟩ (hrest.imp fun f e h => ⟨h.1, h.2.1⟩)

theorem entranceWithForms_items :
    (entranceWithForms C x wt ops B banks).allItems = ((faceStarts x).flatMap (faceWalk x)).flatMap (dartItems x) := by
  have h := (entranceWithForms_shape C x wt K ops B banks).2.2.2
  unfold Record.allItems
  generalize (entranceWithForms C x wt ops B banks).faces = fs at h
  generalize faceStarts x = S at h ⊢
  induction h with
  | nil => rfl
  | cons hfd _ ih =>
    rw [List.flatMap_cons, ih, hfd.2, List.flatMap_cons, List.flatMap_append]
    simp [List.flatMap_def, Function.comp_def]

theorem entranceWithForms_trees :
    (entranceWithForms C x wt ops B banks).trees = (entranceAt C x wt).trees := by
  obtain ⟨_, h2, h3, _⟩ := entranceWithForms_shape C x wt K ops B banks
  unfold Record.trees
  rw [h2, h3, entrance_stretches]

theorem entranceWithForms_rtrees :
    (entranceWithForms C x wt ops B banks).rtrees = (entranceAt C x wt).rtrees := by
  obtain ⟨_, h2, h3, _⟩ := entranceWithForms_shape C x wt K ops B banks
  unfold Record.rtrees
  rw [h2, h3, entrance_stretches]

/-- **The program of `D₀` with forms consists of leaves and duals of earlier nodes.** -/
theorem entranceWithForms_programOfLeaves : ProgramOfLeaves (entranceWithForms C x wt ops B banks).program := by
  rw [entranceWithForms_program C x wt K ops B banks]
  have h1 : LeavesFrom 0 (entranceAt C x wt).program := by
    intro i hi
    rcases entrance_programOfLeaves C x wt i hi with h | ⟨q, hq, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, h⟩
  have h2 : LeavesFrom (0 + (entranceAt C x wt).program.length)
      (banks.map fun b => WordNode.letter (K.wire b).1 (K.wire b).2) := by
    intro i hi
    exact Or.inl ⟨_, _, List.getElem_map ..⟩
  have h := leavesFrom_append 0 _ _ h1 h2
  intro i hi
  rcases h i hi with h | ⟨q, hq, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, by omega, h⟩

theorem entranceWithForms_program_length :
    (entranceAt C x wt).program.length ≤ (entranceWithForms C x wt ops B banks).program.length := by
  rw [entranceWithForms_program C x wt K ops B banks, List.length_append]; omega

theorem nodesBelow_map {α : Type} (l : List α) (f g : α → ℕ) (h : α → List ℕ) (b : ℕ)
    (hl : ∀ a ∈ l, 1 ≤ (h a).length ∧ f a + (h a).length ≤ b) :
    ∀ t ∈ l.map (fun v => siteTree (f v) (g v) (h v)), t.NodesBelow b := by
  intro t ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  exact siteTree_nodesBelow _ _ _ _ (hl v hv).1 (hl v hv).2

/-- **The invariants of the run of `D₀` with forms that do not read the expressions.** -/
theorem entranceWithForms_static :
    Backward (entranceWithForms C x wt ops B banks).program ∧
    (∀ t ∈ (entranceWithForms C x wt ops B banks).trees,
      t.NodesBelow (entranceWithForms C x wt ops B banks).program.length) ∧
    (∀ t ∈ (entranceWithForms C x wt ops B banks).trees,
      t.ReadoutsFit (entranceWithForms C x wt ops B banks).program) ∧
    (entranceWithForms C x wt ops B banks).ItemsKeyed ∧
    (((entranceWithForms C x wt ops B banks).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (entranceWithForms C x wt ops B banks).stretches, s.1 < (entranceWithForms C x wt ops B banks).graph.count) ∧
    (((entranceWithForms C x wt ops B banks).faces.flatMap Prod.fst).Nodup ∧
      (∀ f ∈ (entranceWithForms C x wt ops B banks).faces, ∀ i ∈ f.1,
        i < (entranceWithForms C x wt ops B banks).graph.count) ∧
      ∀ f ∈ (entranceWithForms C x wt ops B banks).faces, f.2.1.length = f.1.length) ∧
    ((entranceWithForms C x wt ops B banks).rtrees.flatMap RTree.keys).Nodup ∧
    (∀ p < (entranceWithForms C x wt ops B banks).program.length,
      (entranceWithForms C x wt ops B banks).program.word p ≠ []) ∧
    (entranceWithForms C x wt ops B banks).EntriesStart ∧
    (∀ it ∈ (entranceWithForms C x wt ops B banks).allItems,
      it ∈ (entranceWithForms C x wt ops B banks).rtrees.flatMap RTree.ritems) ∧
    (∀ s ∈ (entranceWithForms C x wt ops B banks).stretches,
      (entranceWithForms C x wt ops B banks).graph.shaded.getD s.1 false = true) := by
  obtain ⟨hg, hv, hs, hf⟩ := entranceWithForms_shape C x wt K ops B banks
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hlen := entranceWithForms_program_length C x wt K ops B banks
  refine ⟨backward_of_leaves _ hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [entranceWithForms_trees, entrance_trees]
    refine nodesBelow_map _ _ _ _ _ fun v _ => ⟨by rw [length_siteDarts]; exact halfDegree_pos x v, ?_⟩
    have := siteOffset_add_le x v
    have := entrance_program_length x C wt
    unfold nodesPerSite at *
    rw [length_siteDarts]; omega
  · rw [entranceWithForms_trees, entrance_trees]
    exact readoutsFit_map _ _ _ _ _
  · have k := entrance_itemsKeyed x C wt
    unfold Record.ItemsKeyed Record.crossingKeys Record.readoutKeys at k ⊢
    rw [entranceWithForms_items, entranceWithForms_trees]
    rw [entrance_allItems] at k
    exact k
  · rw [hs]; simp
  · refine ⟨?_, fun f hf' i hi => ?_, fun f hf' => ?_⟩
    · suffices e : (entranceWithForms C x wt ops B banks).faces.flatMap Prod.fst =
          ((faceStarts x).flatMap (faceWalk x)).map Fin.val by
        rw [e]; exact (nodup_flatten_faceWalks x).map Fin.val_injective
      generalize (entranceWithForms C x wt ops B banks).faces = fs at hf
      generalize faceStarts x = S at hf ⊢
      induction hf with
      | nil => rfl
      | cons hfd _ ih => rw [List.flatMap_cons, ih, hfd.1, List.flatMap_cons, List.map_append]
    · obtain ⟨d, -, h1, -⟩ : ∃ d ∈ faceStarts x, f.1 = (faceWalk x d).map Fin.val ∧
          f.2.1 = (faceWalk x d).map (dartItems x) := by
        generalize (entranceWithForms C x wt ops B banks).faces = fs at hf hf'
        generalize faceStarts x = S at hf ⊢
        induction hf with
        | nil => simp at hf'
        | cons hfd _ ih =>
          rcases List.mem_cons.mp hf' with rfl | h
          · exact ⟨_, List.mem_cons_self, hfd⟩
          · obtain ⟨d, hd, e⟩ := ih h
            exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
      rw [h1] at hi
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hi
      rw [hg]
      exact a.isLt
    · obtain ⟨d, -, h1, h2⟩ : ∃ d ∈ faceStarts x, f.1 = (faceWalk x d).map Fin.val ∧
          f.2.1 = (faceWalk x d).map (dartItems x) := by
        generalize (entranceWithForms C x wt ops B banks).faces = fs at hf hf'
        generalize faceStarts x = S at hf ⊢
        induction hf with
        | nil => simp at hf'
        | cons hfd _ ih =>
          rcases List.mem_cons.mp hf' with rfl | h
          · exact ⟨_, List.mem_cons_self, hfd⟩
          · obtain ⟨d, hd, e⟩ := ih h
            exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
      rw [h1, h2]; simp
  · rw [entranceWithForms_rtrees]; exact entrance_keysNodup x C wt
  · intro p hp h
    have := length_word_of_leaves _ hP p hp
    rw [h] at this; simp at this
  · intro f _ a _
    simp [Record.stretchItems, hs]
  · rw [entranceWithForms_items, entranceWithForms_rtrees]
    have := entrance_itemsOfTrees x C wt
    rw [entrance_allItems] at this
    exact this
  · rw [hs]; simp

end Instance

end SymPlGH.Paper.Section14Record
