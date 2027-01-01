module

public import SymPlGH.Paper.Section14RecordMoveWBClearRelistDenotes

/-!
# Appended nodes keep the diagram (proof of Theorem 14.10, `Clearing`)

A record whose program and expressions only have nodes appended, its dart code, trees and faces kept and its forms
changed, describes the same state with the same enumeration (`denotesE_of_grow`): the trees of the diagram, the legs
of the items and the contents of the faces are those of the old nodes. In particular after nodes appended to the
program (`pushWords_denotesE`) and after the rotated content gets its form (`wrapFix_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
theorem RTree.readout_lt_wb {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ o ∈ t.readoutLeaves, o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readout_lt_wb cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readout_lt_wb c h.2 o ho
  | .readout key k p d, h, o, ho => by
    simp only [RTree.readoutLeaves, List.mem_singleton] at ho; subst ho; exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readout_lt_wb {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ o ∈ cs.readoutLeaves, o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readout_lt_wb t h.1 o ho
    · exact RForest.readout_lt_wb rest h.2 o ho
end

theorem forall₂_imp_mem_wb' {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ x y, y ∈ l' → R x y → S x y) → List.Forall₂ S l l'
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hRS => .cons (hRS _ _ List.mem_cons_self h)
      (forall₂_imp_mem_wb' t fun x y hy => hRS x y (List.mem_cons_of_mem _ hy))

/-- A face whose items keep their legs and whose content keeps its value matches as before. -/
theorem FaceMatch.of_grow {K : RecordKit} {r r' : Record} {nm : Naming} {Dt : Type} {m : ℕ}
    {e : Dt ≃ Fin m} {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ}
    {reading : List SymPlGH.Decision.Even.Open.Item} (h : FaceMatch K r nm e entry ltr f ds R reading)
    (hitems : ∀ its ∈ f.2.1, readingLegs r'.program nm its = readingLegs r.program nm its)
    (hc : contentMap K r' f.2.2 = contentMap K r f.2.2) : FaceMatch K r' nm e entry ltr f ds R reading := by
  have hrd : readingLegs r'.program nm (Record.faceReading f) = readingLegs r.program nm (Record.faceReading f) := by
    unfold Record.faceReading
    rw [readingLegs_flatten, readingLegs_flatten]
    congr 1
    exact List.map_congr_left fun its hits => hitems its (List.mem_reverse.mp hits)
  obtain ⟨hent, j, t, hj, hr, hR⟩ := h
  refine ⟨?_, j, t, hj, by rw [hrd]; exact hr, fun l hl => ?_⟩
  · rw [List.forall₂_iff_zip] at hent ⊢
    refine ⟨hent.1, fun {a b} hab => ?_⟩
    rw [hent.2 hab, hitems b (List.of_mem_zip hab).2]
  · rw [hc]; exact hR l (by rw [← hrd]; exact hl)

section Grow

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {r : Record}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **Appended nodes keep the diagram.** -/
theorem denotesE_of_grow (hS : StageInv K letters r) (hK : K.DetachedLocal) {ws : WordProgram} {es : List ENode}
    {fs : List BVForm} (hws : ∃ more, ws = r.program ++ more) (hes : ∃ new, es = r.exprs ++ new)
    {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hD : DenotesE Kt K r nm e st) :
    DenotesE Kt K { r with program := ws, exprs := es, forms := fs } nm e st := by
  obtain ⟨more, rfl⟩ := hws
  set r' : Record := { r with program := r.program ++ more, exprs := es, forms := fs } with hr'
  have hext : r.Extends r' := ⟨⟨more, rfl⟩, hes⟩
  have hval : ∀ i < r.exprs.length, nodeValue K r' i = nodeValue K r i := fun i hi =>
    nodeValue_extend hK hext hS.backward hS.exprsBelow i hi
  have htree : ∀ t ∈ r.trees, t.toCTree r'.program nm = t.toCTree r.program nm := fun t ht =>
    RTree.toCTree_append r.program more hS.backward nm nm t (hS.treesBelow t ht) fun _ _ _ _ => rfl
  have hvt : ∀ v ∈ r.vertexTrees, v.2 ∈ r.trees := fun v hv =>
    List.mem_append_left _ (List.mem_map_of_mem hv)
  have hst : ∀ s ∈ r.stretches, ∀ t ∈ s.2, t.2 ∈ r.trees := fun s hs t ht =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem ht⟩)
  have hstrand : r'.strandTrees nm = r.strandTrees nm := by
    unfold Record.strandTrees
    congr 1
    · exact List.map_congr_left fun v hv => by rw [htree _ (hvt v hv)]
    · refine List.flatMap_congr fun s hs => List.map_congr_left fun t ht => ?_
      rw [htree _ (hst s hs t ht)]
  have hctrees : r'.ctrees nm = r.ctrees nm := by rw [Record.ctrees_eq, Record.ctrees_eq, hstrand]
  have hcont : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hface : ∀ f ∈ r.faces, ∀ {ds : List Dt} {R : List ℕ → ℂ} {rd : List SymPlGH.Decision.Even.Open.Item},
      FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd →
      FaceMatch K r' nm e st.frame.dc.entry st.ltr f ds R rd := by
    intro f hf ds R rd h
    refine FaceMatch.of_grow h (fun its hits => ?_) (funext fun l => by simp only [contentMap, hval _ (hcont f hf)])
    unfold readingLegs
    refine List.flatMap_congr fun it hit => ?_
    exact RItem.legs_append r.program more nm nm it
      (stage_item_node_lt hS it (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩))
      fun _ _ => rfl
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, ho⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlg, hcor⟩ := hD
  have hmem0 : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, ?_⟩, fun d => ?_, ⟨outer, inner, hfaces, ⟨ds₀, hp, hface _ hmem0 ho⟩,
    ws, hwp, forall₂_imp_mem_wb hwf fun x hx _ h => hface _ (by rw [hfaces]; exact List.mem_cons_of_mem _ hx) h⟩⟩,
    by rw [hstrand]; exact hlet, fun t ht o ho' => ?_, by rw [hctrees]; exact hlg, by rw [hctrees]; exact hcor⟩
  · refine forall₂_imp_mem_wb' hvf fun v w hw h => ?_
    rw [htree _ (hvt w hw)]; exact h
  · refine forall₂_imp_mem_wb' (hfr d) fun f g hg h => ⟨h.1, ?_⟩
    have hgm : g ∈ r.stretches.flatMap (fun s => s.2) := by
      rcases hls : r.stretches.lookup (e d).val with _ | l
      · rw [hls] at hg; simp at hg
      · rw [hls] at hg
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.mp hls
        exact List.mem_flatMap.mpr ⟨((e d).val, l), by rw [e']; simp, hg⟩
    obtain ⟨s, hs, hgs⟩ := List.mem_flatMap.mp hgm
    rw [htree _ (hst s hs g hgs)]; exact h.2
  · have hb : o.2.2.1 < r.program.length := by
      have ht' : t ∈ r.trees := ht
      exact RTree.readout_lt_wb t (hS.treesBelow t ht') o ho'
    show (names nm o.1 readSide 0 ((r.program ++ more).word o.2.2.1).length).map st.ltr =
      (r.program ++ more).word o.2.2.1
    rw [WordProgram.word_append _ _ hb]
    exact hro t ht o ho'

theorem pushWords_denotesE (hS : StageInv K letters r) (hK : K.DetachedLocal) (more : WordProgram) {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hD : DenotesE Kt K r nm e st) :
    DenotesE Kt K (r.pushWords more) nm e st :=
  denotesE_of_grow (fs := r.forms) hS hK ⟨more, rfl⟩ ⟨[], (List.append_nil _).symm⟩ hD

theorem wrapFix_denotesE
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hS : StageInv K letters r) (hK : K.DetachedLocal) (fm : BVForm) (n p : ℕ) {nm : Naming}
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hD : DenotesE Kt K r nm e st) :
    DenotesE Kt K (r.wrapFix ops fm n p) nm e st :=
  denotesE_of_grow hS hK ⟨[], (List.append_nil _).symm⟩ ⟨_, rfl⟩ hD

end Grow

end SymPlGH.Paper.Section14Record
