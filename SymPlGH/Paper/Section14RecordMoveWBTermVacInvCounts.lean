module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvForms

/-!
# The unshaded bigon on records: the counts of the vacuum step (Theorem 14.10, `The content`)

The vacuum step keeps the dart code, the exponent, the corner and readout leaves, the leaves, the vertex trees and the
hanging trees; it adds at most one crossing (the joined crossing on a bare leaf); it writes at most
`9 + 2|Y₁| + 2|Y₂|` program nodes, where `Y₁ Y₂` is the reading of the face beyond, so at most `9 + 2(2c + ρ)`
(`Record.items_le`), and with three for the crossing it may add at most `12 + 2(2c + ρ)`; and at most thirty
expression nodes (`vacFull_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem vac_sum_split {φ : ℕ} (f : RTree → ℕ) (P Q : List (ℕ × RTree)) (S : List RTree) (a : RTree) :
    (((P ++ (φ, a) :: Q).map Prod.snd ++ S).map f).sum = ((P.map Prod.snd ++ Q.map Prod.snd ++ S).map f).sum + f a := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem vacWrap_counts (o : Option RForest) {T : RTree} {kb : ℕ} (κQ pQ : ℕ)
    (hT : T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) :
    (vacWrap o (vacTop κQ pQ kb)).corners = (vacWrap o T).corners ∧
      (vacWrap o (vacTop κQ pQ kb)).readouts = (vacWrap o T).readouts ∧
      (vacWrap o (vacTop κQ pQ kb)).leaves = (vacWrap o T).leaves ∧
      (vacWrap o (vacTop κQ pQ kb)).crossings ≤ (vacWrap o T).crossings + 1 := by
  rcases hT with rfl | ⟨κ, p, rfl⟩ <;> cases o <;>
    simp [vacWrap, vacTop, RTree.corners, RForest.corners, RTree.readouts, RTree.readoutKeys, RForest.readoutKeys,
      RTree.leaves, RForest.leaves, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]

theorem vac_map_split' (F : ℕ × RTree → ℕ × RTree) (P Q : List (ℕ × RTree)) (x : ℕ × RTree)
    (hP : ∀ w ∈ P, F w = w) (hQ : ∀ w ∈ Q, F w = w) : (P ++ x :: Q).map F = P ++ F x :: Q := by
  rw [List.map_append, List.map_cons, (List.map_congr_left hP).trans (List.map_id _),
    (List.map_congr_left hQ).trans (List.map_id _)]

section Counts

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}

/-- **The trees after the joined crossing**: the vertex trees split at `φ i`, whose tree gets the joined crossing. -/
theorem vac_trees_split (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    ∃ P Q o T, r.vertexTrees = P ++ (r.graph.vacPhi i, vacWrap o T) :: Q ∧
      (r.vacTrees i M).vertexTrees = P ++ (r.graph.vacPhi i,
        vacWrap o (vacTop r.vacFreshKey (vacNode r.program.length (r.vacCross i)) kb)) :: Q ∧
      (∀ w ∈ P, w.1 ≠ r.graph.vacPhi i) ∧ (∀ w ∈ Q, w.1 ≠ r.graph.vacPhi i) ∧
      r.wbTreeAt (r.graph.vacPhi i) = vacWrap o T ∧ (∀ rest ∈ o, kb ∉ rest.cornerNames) ∧ StackTop r kb ps T ∧
      (T = .corner kb ∨ ∃ κ p, T = .crossing κ p false (.corner kb)) ∧ r.vacCross i = T.crossAt kb := by
  obtain ⟨o, T, hw, ho, hST, hT⟩ := vac_root_shape C.shape C.corners
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := vac_vertexTrees_split C.root C.roots
  have hc : r.vacCross i = T.crossAt kb := by
    rw [Record.vacCross, hw, ← C.kb_eq]; exact crossAt_wrap o T kb hT ho
  refine ⟨P, Q, o, T, by rw [hPQ, hw], ?_, hP, hQ, hw, ho, hST, hT, hc⟩
  show r.vertexTrees.map _ = _
  rw [hPQ, vac_map_split' _ P Q _ (fun w hw => if_neg (hP w hw)) (fun w hw => if_neg (hQ w hw)), if_pos rfl]
  dsimp only
  rw [hw, ← C.kb_eq, vacAt_wrap o T kb _ _ hT ho]

/-- **The counts of the trees after the joined crossing.** -/
theorem vacTrees_counts (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    (r.vacTrees i M).treeCorners = r.treeCorners ∧ (r.vacTrees i M).treeReadouts = r.treeReadouts ∧
      (r.vacTrees i M).treeLeaves = r.treeLeaves ∧ (r.vacTrees i M).treeCrossings ≤ r.treeCrossings + 1 ∧
      (r.vacTrees i M).vertexTrees.length = r.vertexTrees.length := by
  obtain ⟨P, Q, o, T, h₀, h₁, -, -, -, -, -, hT, -⟩ := vac_trees_split C M
  obtain ⟨e₁, e₂, e₃, e₄⟩ := vacWrap_counts o r.vacFreshKey (vacNode r.program.length (r.vacCross i)) hT
  have hs : (r.vacTrees i M).stretches = r.stretches := rfl
  simp only [Record.treeCorners, Record.treeReadouts, Record.treeLeaves, Record.treeCrossings, Record.trees, hs, h₀, h₁,
    vac_sum_split]
  refine ⟨by rw [e₁], by rw [e₂], by rw [e₃], by omega, by simp⟩

/-- **The counts of the vacuum step.** -/
theorem vacFull_counts (C : VacCtx K letters r i kb kz ps) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a) :
    (r.vacFull ops i).graph = r.graph ∧ (r.vacFull ops i).q = r.q ∧
      (r.vacFull ops i).treeCorners = r.treeCorners ∧ (r.vacFull ops i).treeReadouts = r.treeReadouts ∧
      (r.vacFull ops i).vertexTrees.length = r.vertexTrees.length ∧
      (r.vacFull ops i).treeLeaves = r.treeLeaves ∧ (r.vacFull ops i).hangCount = r.hangCount ∧
      (r.vacFull ops i).programNodes + 3 * (r.vacFull ops i).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 12 + 2 * (2 * r.treeCrossings + r.treeReadouts) ∧
      (r.vacFull ops i).treeCrossings ≤ r.treeCrossings + 1 ∧
      (r.vacFull ops i).exprNodes ≤ r.exprNodes + 30 := by
  have hS := C.stage
  obtain ⟨hP, hcr, ⟨fm, hfm, hmem, hnode⟩, ⟨fm₂, hfm₂, hmem₂, hnode₂⟩⟩ := vac_inputs C hF
  rcases hL : fm.left with _ | N
  · rw [vacFull_eq_none ops hfm hL]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩
  obtain ⟨hf, hR, hLb, hg⟩ := vac_formParts hS hF hmem
  have hN : K.bank false (K.wire N) := hLb N (by rw [hL]; rfl)
  obtain ⟨hf₂, hR₂, hL₂, hg₂⟩ := vac_formParts hS hF hmem₂
  obtain ⟨hYn, hon₁, hon₂, hv₂, hJ₂⟩ := vac_split_inputs C hF (K.wire N) hmem₂ hnode₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPl, hEl⟩ :=
    vacFull_facts hK hdim PL ops M hbl hvac hP hcr hfm hL hfm₂ hf hR hN hg hf₂ hR₂ hL₂ hg₂ hYn hon₁ hon₂ hv₂ hJ₂
  have hsame := vacSame_full ops hfm hL
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := vacTrees_counts C (K.wire N)
  have tr : (r.vacFull ops i).trees = (r.vacTrees i (K.wire N)).trees := by
    simp only [Record.trees, hsame.vertexTrees, hsame.stretches]
  have hcnt : ∀ g : RTree → ℕ, ((r.vacFull ops i).trees.map g).sum = ((r.vacTrees i (K.wire N)).trees.map g).sum :=
    fun g => by rw [tr]
  have eC : (r.vacFull ops i).treeCorners = r.treeCorners := (hcnt _).trans c₁
  have eR : (r.vacFull ops i).treeReadouts = r.treeReadouts := (hcnt _).trans c₂
  have eL : (r.vacFull ops i).treeLeaves = r.treeLeaves := (hcnt _).trans c₃
  have eX : (r.vacFull ops i).treeCrossings ≤ r.treeCrossings + 1 := by
    have := hcnt RTree.crossings; unfold Record.treeCrossings at c₄ ⊢; omega
  -- the reading of the face beyond is at most the items
  obtain ⟨-, -, -, -, ⟨B, hB₂, hrd, -, -⟩⟩ := vac_readings C (K.wire N)
  have hYlen : (r.vacSplit i (K.wire N)).1.length + (r.vacSplit i (K.wire N)).2.length ≤ r.items := by
    have hfj := C.site.fj_lt
    have h₁ : (r.vacSplit i (K.wire N)).1.length + (r.vacSplit i (K.wire N)).2.length =
        (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.1.flatten.length := by
      rw [← (faceReading_perm _).length_eq, hrd, hB₂]; simp only [List.length_append]; omega
    rw [h₁, Record.items]
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hfj]; exact List.getElem_mem _, rfl⟩
  have hit := r.items_le hS.keyed
  refine ⟨hsame.graph, hsame.q, eC, eR, (congrArg List.length hsame.vertexTrees).trans c₅, eL, ?_, ?_, eX, ?_⟩
  · simp only [Record.hangCount, hsame.stretches]; rfl
  · unfold Record.programNodes; omega
  · unfold Record.exprNodes; omega

end Counts

end SymPlGH.Paper.Section14Record
