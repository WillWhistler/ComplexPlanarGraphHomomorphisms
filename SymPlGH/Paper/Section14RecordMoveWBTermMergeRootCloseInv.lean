module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRootCloseValue
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeInvForms

/-!
# The unshaded bigon on records: the forms and counts after closing the dead root (Theorem 14.10)

After the merge with the dead root closed (`Record.mergeCloseRoot`) the forms are sound and every face has a form
(`Record.mergeCloseRoot_formsSound`); the code is `wbCode`, the exponent one less, two corner leaves less, the same
readout leaves and vertex trees, at most the crossings of the record before the merge, at most two program nodes for
each item of the two faces and seven more counted with three for each crossing, and at most twenty-four more
expression nodes (`Record.mergeCloseRoot_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The faces after the merge other than the face beyond** keep a content of the record before the merge, at a
face other than the face beyond and the disk. -/
theorem Record.mergeOp_content_old (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (j : ℕ) (hj : j < (r.mergeOp i vis ops).faces.length)
    (hjB : j ≠ (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
      else r.faceIdx (r.graph.mgKz i))) :
    ∃ j' : ℕ, ∃ hj' : j' < r.faces.length, j' ≠ r.faceIdx (r.graph.mgKz i) ∧ j' ≠ r.faceIdx i ∧
      ((r.mergeOp i vis ops).faces[j]'hj).2.2 = (r.faces[j']'hj').2.2 := by
  obtain ⟨fm, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, -, -, -, -, -, cD, hfa⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  have hfe := Record.mergeOp_faces_eq ops hfa hg
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set fD := r.faceIdx i with hfD
  have hBD := hsh.fB_ne
  set j' := if j < fD then j else j + 1 with hj'
  have hlen : (r.mergeOp i vis ops).faces.length + 1 = r.faces.length := by
    rw [hfe, List.length_map, List.length_eraseIdx_of_lt (by simpa using hsh.fD_lt)]
    simp only [List.length_modify]
    have := hsh.fD_lt; omega
  have hj'lt : j' < r.faces.length := by rw [hj']; split <;> omega
  have hj'D : j' ≠ fD := by rw [hj']; split <;> omega
  have hj'B : j' ≠ fB := by
    rw [hj']
    intro h
    apply hjB
    split at h <;> split <;> omega
  refine ⟨j', hj'lt, hj'B, hj'D, ?_⟩
  obtain ⟨x, e1, hx⟩ : ∃ x, (r.mergeOp i vis ops).faces[j]? = some x ∧ (r.mergeOp i vis ops).faces[j]'hj = x :=
    ⟨_, List.getElem?_eq_getElem hj, rfl⟩
  rw [hx]
  rw [hfe, List.getElem?_map, List.getElem?_eraseIdx] at e1
  have e2 : (if j < fD then ((((r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB
      (fun f => (f.1, f.2.1, fm.node))).modify fB ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis)))[j]?)
      else ((((r.faces.modify fD (fun f => (f.1, f.2.1, cD))).modify fB
      (fun f => (f.1, f.2.1, fm.node))).modify fB ((r.mgContent i vis ops).mgFaceB i (r.mgRoot i vis)))[j + 1]?)) =
      r.faces[j']? := by
    rw [hj']
    split
    · simp only [List.getElem?_modify, if_neg (Ne.symm (show j ≠ fB from fun h => hj'B (by rw [hj', if_pos ‹_›]; exact h))),
        if_neg (Ne.symm (show j ≠ fD from fun h => hj'D (by rw [hj', if_pos ‹_›]; exact h)))]
      simp
    · simp only [List.getElem?_modify, if_neg (Ne.symm (show j + 1 ≠ fB from fun h => hj'B (by rw [hj', if_neg ‹_›]; exact h))),
        if_neg (Ne.symm (show j + 1 ≠ fD from fun h => hj'D (by rw [hj', if_neg ‹_›]; exact h)))]
      simp
  rw [e2, List.getElem?_eq_getElem hj'lt] at e1
  simp only [Option.map_some, Option.some.injEq] at e1
  rw [← e1]
  rfl

/-- **The forms after the merge with the dead root closed are sound** (`Record.mergeCloseRoot`). -/
theorem Record.mergeCloseRoot_formsSound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) : (r.mergeCloseRoot ops i vis).FormsSound K Kt := by
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨-, -, fm, more, es, hfrM, hn, hshc, hsnd, -, -, -, -, -, -⟩ :=
      Record.mergeCloseRoot_content hK hdim PL ops M hbl hS hF hsh ht hρ hd
    obtain ⟨fm', -, -, -, -, -, -, -, hn', -, -, -, -, -, -, -, -, -, -, -, hfo, hnew, -, -⟩ :=
      Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
    have hMF := (formsSound_iff K Kt _).mp (Record.mergeOp_formsSound hK hdim PL ops M hbl hS hF hsh)
    have hF' := (formsSound_iff K Kt r).mp hF
    set Mr := r.mergeOp i vis ops with hMr
    have hext : Mr.Extends (r.mergeCloseRoot ops i vis) := ⟨⟨more, by rw [hshc]⟩, ⟨es, by rw [hshc]⟩⟩
    rw [formsSound_iff]
    refine ⟨fun h hh => ?_, fun f hf => ?_⟩
    · have hh' := hh
      rw [hshc] at hh'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hh'
      split
      · exact hsnd
      · exact (hMF.1 g hg).extend_mg hK hext hfrM.backward hfrM.below
    · rw [hshc] at hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have hjM : j < Mr.faces.length := by simpa using hj
      rw [hshc]
      by_cases hjB : j = (if r.faceIdx i < r.faceIdx (r.graph.mgKz i) then r.faceIdx (r.graph.mgKz i) - 1
          else r.faceIdx (r.graph.mgKz i))
      · refine ⟨mgCForm Mr fm, List.mem_map.mpr ⟨fm, hfrM.mem, by simp⟩, ?_⟩
        simp only [List.getElem_modify, hjB, if_true]; rfl
      · obtain ⟨j', hj', hj'B, hj'D, hc⟩ := Record.mergeOp_content_old hK hdim PL ops M hbl hS hF hsh j hjM hjB
        obtain ⟨h, hh, hhn⟩ := hF'.2 _ (List.getElem_mem hj')
        have hnd := hS.contentsFree.1
        have hne : ∀ k (hk : k < r.faces.length), k ≠ j' → h.node ≠ r.contentOf k := by
          intro k hk hkj e
          apply hkj
          have e' : (r.faces.map fun f => f.2.2)[k]'(by simpa using hk) =
              (r.faces.map fun f => f.2.2)[j']'(by simpa using hj') := by
            simp only [List.getElem_map]
            rw [← hhn, e]; simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hk]
          exact (List.Nodup.getElem_inj_iff hnd).mp e'
        have hlt : h.node < r.exprs.length := (hF'.1 h hh).1
        have hhM : h ∈ Mr.forms := by
          rw [hMr, Record.mergeOp_forms, hfo]
          refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh, ?_⟩, ?_⟩
          · simpa using hne _ hsh.fD_lt (Ne.symm hj'D)
          · rw [if_neg (hne _ hsh.fB_lt (Ne.symm hj'B))]
        have hfmn : fm.node ≠ h.node := by
          rw [hn]
          intro e
          have h1 : r.exprs.length ≤ (r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)) := by
            rw [← hn']; exact hnew
          omega
        refine ⟨h, List.mem_map.mpr ⟨h, hhM, by rw [if_neg (Ne.symm hfmn)]⟩, ?_⟩
        simp only [List.getElem_modify, hjB, if_false]
        rw [hhn, ← hc]
        simp [Ne.symm hjB]
        rfl
  · have hl : r.mergeCloseRoot ops i vis = r.mergeOp i vis ops :=
      Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    exact Record.mergeOp_formsSound hK hdim PL ops M hbl hS hF hsh

/-! ## The counts -/

/-- **The roots of the vertex trees after the merge are distinct.** -/
theorem Record.mergeOp_roots_nodup (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) : ((r.mergeOp i vis ops).vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
    Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
  obtain ⟨hV, -, -⟩ := Record.mergeOp_trees_eq ops hg hvt hst
  obtain ⟨kz, kb, kzb, -, -, hot⟩ := ht.roots_kept
  rw [hV, List.map_map]
  have hnd : r.vertexTrees.Nodup := List.Nodup.of_map _ ht.roots_nodup
  have hkept : ∀ w ∈ r.vertexTrees, ubKeep r.graph i (r.mgVertex i (r.mgRoot i vis) w).1 = true := by
    intro w hw
    simp only [Record.mgVertex]
    split
    · exact kz
    · split
      · exact kb
      · next h₁ h₂ => exact (hot w hw h₁ h₂).1
  refine List.Nodup.map_on (fun w₁ h₁ w₂ h₂ e => ?_) hnd
  simp only [Function.comp_apply] at e
  have e' := rankBelow_injective _ (hkept w₁ h₁) (hkept w₂ h₂) e
  refine List.inj_on_of_nodup_map ht.roots_nodup h₁ h₂ ?_
  simp only [Record.mgVertex] at e'
  by_cases a₁ : w₁.1 = i <;> by_cases a₂ : w₂.1 = i
  · rw [a₁, a₂]
  · simp only [a₁, a₂, if_true, if_false] at e'
    by_cases b₂ : w₂.1 = r.graph.F i
    · simp only [b₂, if_true] at e'; exact absurd e' kzb
    · simp only [b₂, if_false] at e'; exact absurd e'.symm (hot w₂ h₂ a₂ b₂).2.2.1
  · simp only [a₁, a₂, if_true, if_false] at e'
    by_cases b₁ : w₁.1 = r.graph.F i
    · simp only [b₁, if_true] at e'; exact absurd e'.symm kzb
    · simp only [b₁, if_false] at e'; exact absurd e' (hot w₁ h₁ a₁ b₁).2.2.1
  · simp only [a₁, a₂, if_false] at e'
    by_cases b₁ : w₁.1 = r.graph.F i <;> by_cases b₂ : w₂.1 = r.graph.F i
    · rw [b₁, b₂]
    · simp only [b₁, b₂, if_true, if_false] at e'; exact absurd e'.symm (hot w₂ h₂ a₂ b₂).2.2.2
    · simp only [b₁, b₂, if_true, if_false] at e'; exact absurd e' (hot w₁ h₁ a₁ b₁).2.2.2
    · simp only [b₁, b₂, if_false] at e'; exact e'

theorem sum_replace_one {α : Type} (f : RTree → α) [AddCommMonoid α] (v : ℕ) (T₀ T₁ : RTree) :
    ∀ L : List (ℕ × RTree), (L.map Prod.fst).Nodup → (v, T₀) ∈ L →
      ((L.map fun w => if w.1 = v then (w.1, T₁) else w).map (fun w => f w.2)).sum + f T₀ =
        (L.map fun w => f w.2).sum + f T₁
  | [], _, h => by simp at h
  | w :: L, hnd, h => by
    simp only [List.map_cons, List.sum_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    rcases List.mem_cons.mp h with h | h
    · subst h
      have hL : ∀ w' ∈ L, w'.1 ≠ v := fun w' hw' e => hnd.1 ⟨w', hw', e⟩
      have e2 : (L.map fun w => if w.1 = v then (w.1, T₁) else w) = L := by
        conv_rhs => rw [← List.map_id L]
        exact List.map_congr_left fun w' hw' => by simp [hL w' hw']
      simp only [if_true, e2]
      rw [add_comm (f T₁), add_assoc, add_comm (f T₁), ← add_assoc, add_comm _ (f T₀)]
    · have hw : w.1 ≠ v := fun e => hnd.1 ⟨(v, T₀), h, e.symm⟩
      simp only [hw, if_false]
      rw [add_assoc, sum_replace_one f v T₀ T₁ L hnd.2 h, add_assoc]

/-- **The counts of the merge with the dead root closed** (`Record.mergeCloseRoot`). -/
theorem Record.mergeCloseRoot_counts (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {r : Record} {i : ℕ} {vis : Bool}
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
    (ht : MergeTreeShape r i vis) (hq : 0 < r.q) :
    (r.mergeCloseRoot ops i vis).graph = wbCode r.graph i ∧ (r.mergeCloseRoot ops i vis).q + 1 = r.q ∧
      (r.mergeCloseRoot ops i vis).treeCorners + 2 = r.treeCorners ∧
      (r.mergeCloseRoot ops i vis).treeReadouts = r.treeReadouts ∧
      (r.mergeCloseRoot ops i vis).vertexTrees.length = r.vertexTrees.length ∧
      (r.mergeCloseRoot ops i vis).treeCrossings ≤ r.treeCrossings ∧
      (r.mergeCloseRoot ops i vis).programNodes + 3 * (r.mergeCloseRoot ops i vis).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 7 + 2 * (2 * r.treeCrossings + r.treeReadouts) ∧
      (r.mergeCloseRoot ops i vis).exprNodes ≤ r.exprNodes + 24 ∧
      (r.mergeCloseRoot ops i vis).exprNodes ≤ r.exprNodes + mergeExprBound r.treeLeaves := by
  obtain ⟨hgM, hqM, hcoM, hroM, hvlM, hcrM, hPM, hxM, -⟩ :=
    Record.mergeOp_counts hK hdim PL ops M hbl hS hF hsh ht hq
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨-, -, fm, more, es, -, -, hshc, -, -, -, hm, he, -, -⟩ :=
      Record.mergeCloseRoot_content hK hdim PL ops M hbl hS hF hsh ht hρ hd
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, hvt, hst, -, -, -, -, -⟩ :=
      Record.mgContent_spec hK hdim PL ops M hbl hS hF hsh
    obtain ⟨hV, -, -⟩ := Record.mergeOp_trees_eq ops hg hvt hst
    set Mr := r.mergeOp i vis ops with hMr
    set v := rankBelow (ubKeep r.graph i) (r.graph.mgKz i) with hv
    -- the tree of the vertex of `i`
    obtain ⟨w, hw, hwi, hwX⟩ : ∃ w ∈ r.vertexTrees, w.1 = i ∧ r.mgTreeX i = w.2 := by
      cases hf : r.vertexTrees.find? (fun v => decide (v.1 = i)) with
      | none =>
        exfalso
        rw [List.find?_eq_none] at hf
        obtain ⟨w, hw, hwi⟩ := List.mem_map.mp ht.mem_i
        exact hf w hw (by simpa using hwi)
      | some w =>
        refine ⟨w, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ?_⟩
        simp [Record.mgTreeX, hf]
    set T₀ := (r.mgTreeX i).dropAt true (r.mgKzN i) with hT₀
    have hmemT : (v, T₀) ∈ Mr.vertexTrees := by
      rw [hV]
      refine List.mem_map.mpr ⟨w, hw, ?_⟩
      have hsome : (r.mgRoot i vis).isSome = true := by rw [hρ]; rfl
      simp only [Record.mgVertex, hwi, if_true, hsome, hT₀, hwX, hv]
    have hndM := Record.mergeOp_roots_nodup hK hdim PL ops M hbl hS hF hsh ht
    have hle := RTree.leaves_eq T₀
    have hc0 : T₀.corners = 0 := by omega
    have hr0 : T₀.readoutKeys.length = 0 := by omega
    have hx1 : 1 ≤ T₀.crossingKeys.length := by
      have hX : (r.mgTreeX i).rootCross? = some ρ := by
        unfold Record.mgRoot at hρ; split at hρ
        · exact hρ
        · simp at hρ
      rw [hT₀]
      revert hX
      cases r.mgTreeX i with
      | crossing κ p inv c => intro _; simp [RTree.dropAt, RTree.crossingKeys]
      | _ => intro hX; cases hX
    have htr : (r.mergeCloseRoot ops i vis).trees =
        (Mr.vertexTrees.map fun w => if w.1 = v then (w.1, RTree.equality .nil) else w).map Prod.snd ++
          Mr.stretches.flatMap (fun s => s.2.map Prod.snd) := by rw [hshc]; rfl
    have htrM : Mr.trees = Mr.vertexTrees.map Prod.snd ++ Mr.stretches.flatMap (fun s => s.2.map Prod.snd) := rfl
    have hsum : ∀ f : RTree → ℕ, (((r.mergeCloseRoot ops i vis).trees.map f).sum + f T₀ =
        (Mr.trees.map f).sum + f (.equality .nil)) := by
      intro f
      rw [htr, htrM, List.map_append, List.map_append, List.sum_append, List.sum_append]
      have := sum_replace_one f v T₀ (.equality .nil) Mr.vertexTrees hndM hmemT
      simp only [List.map_map, Function.comp_def] at this ⊢
      omega
    have hco := hsum RTree.corners
    have hro := hsum RTree.readouts
    have hcr := hsum RTree.crossings
    have e1 : RTree.corners (.equality .nil) = 0 := rfl
    have e2 : RTree.readouts (.equality .nil) = 0 := rfl
    have e3 : RTree.crossings (.equality .nil) = 0 := rfl
    have e4 : RTree.readouts T₀ = 0 := hr0
    have e5 : 1 ≤ RTree.crossings T₀ := hx1
    have hcoMC : (r.mergeCloseRoot ops i vis).treeCorners = Mr.treeCorners := by
      unfold Record.treeCorners; omega
    have hroMC : (r.mergeCloseRoot ops i vis).treeReadouts = Mr.treeReadouts := by
      unfold Record.treeReadouts; omega
    have hcrMC : (r.mergeCloseRoot ops i vis).treeCrossings + 1 ≤ Mr.treeCrossings := by
      unfold Record.treeCrossings; omega
    have hpn : (r.mergeCloseRoot ops i vis).programNodes = Mr.programNodes + more.length := by
      rw [hshc]; show (Mr.program ++ more).length = Mr.program.length + more.length; simp
    have hen : (r.mergeCloseRoot ops i vis).exprNodes = Mr.exprNodes + 2 := by
      rw [hshc]; show (Mr.exprs ++ es).length = Mr.exprs.length + 2; simp [he]
    refine ⟨by rw [hshc]; exact hgM, by rw [hshc]; exact hqM, by rw [hcoMC]; exact hcoM, by rw [hroMC]; exact hroM,
      by rw [hshc]; simp only [List.length_map]; exact hvlM, by omega, by omega, by omega,
      by unfold mergeExprBound; omega⟩
  · have hl : r.mergeCloseRoot ops i vis = r.mergeOp i vis ops :=
      Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    exact ⟨hgM, hqM, hcoM, hroM, hvlM, hcrM, hPM, by omega, by unfold mergeExprBound; omega⟩

end SymPlGH.Paper.Section14Record
