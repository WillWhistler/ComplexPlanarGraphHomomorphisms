module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalLayout

/-!
# The final digon: the record before the last retirement (Lemma 14.9(b), proof of Lemma 14.23)

After the first retirement of the final digon (`Record.slFin₁`), the closed tree of the hub is put into a box and its
fresh crossings are re-noded, giving the record before the last retirement (`Record.slHubDone`): the two vertex trees
emptied, the stretches emptied, the fresh crossings `psH` (by the nodes with the dual strings of the entries of the
contour of the closed tree of the hub, with the inverse passage) as trees of their own, `W` holding the content left
by the leaf and reading the far sides of `psH`, and the box face holding the box of the hub and reading their near
sides backwards. In the final digon its only items are the fresh crossings (`slHubDone_trees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

variable (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

/-- The nodes of the contour of the closed tree of the hub on its box, with the program that holds them. -/
abbrev slNVH : List ℕ × WordProgram :=
  slRetNV ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour none
    (r.slRf₃ ops scale d N)

/-- The box of the closed tree of the hub. -/
abbrev slBoxH : Record × BVForm :=
  slRetBox ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour none
    (r.slRf₃ ops scale d N)

/-- **The fresh crossings of the contour of the closed tree of the hub** (key, node): fresh keys above those of the
record after the first retirement, by the nodes with the dual strings of the entries of the contour. -/
def slPsH : List (ℕ × ℕ) :=
  ((List.range (r.slNVH ops scale d N N').1.length).map ((r.slFin₁ ops scale R d N).sbKeyBound + ·)).zip
    (r.slNVH ops scale d N N').1

/-- The vertex trees before the last retirement: the two vertex trees emptied. -/
def slHubV : List (ℕ × RTree) :=
  ((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set (r.sbParts d).ix
    ((r.sbParts d).vx.1.1, .equality .nil)

/-- The stretches before the last retirement: the stretches of the bigon emptied. -/
def slHubS₂ : List (ℕ × List (Bool × RTree)) :=
  (r.slBoxStretches d).map fun s =>
    if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then (s.1, s.2.filter fun _ => false) else s

/-- **The record before the last retirement of the final digon** (see the head of the file). -/
def slHubDone : Record :=
  { r.slFin₁ ops scale R d N with
    vertexTrees := r.slHubV d ++
      (r.slPsH ops scale R d N N').map fun x => (0, RTree.crossing x.1 x.2 true (.equality .nil))
    stretches := r.slHubS₂ d
    faces := [((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [slFarIts (r.slPsH ops scale R d N N')], (r.slRf₃ ops scale d N).2.node),
      ([], [(slNearIts (r.slPsH ops scale R d N N')).reverse], (r.slBoxH ops scale d N N').2.node)] }

theorem slHubDone_program : (r.slHubDone ops scale R d N N').program = R.program := rfl
theorem slHubDone_exprs : (r.slHubDone ops scale R d N N').exprs = R.exprs := rfl

theorem slPsH_snd : (r.slPsH ops scale R d N N').map Prod.snd = (r.slNVH ops scale d N N').1 := by
  unfold slPsH; rw [List.map_snd_zip]; simp

theorem slPsH_fst : (r.slPsH ops scale R d N N').map Prod.fst =
    (List.range (r.slNVH ops scale d N N').1.length).map ((r.slFin₁ ops scale R d N).sbKeyBound + ·) := by
  unfold slPsH; rw [List.map_fst_zip]; simp

theorem slPsH_keys : ((r.slPsH ops scale R d N N').map Prod.fst).Nodup := by
  rw [slPsH_fst]
  exact List.nodup_range.map fun a b h => by simpa using h

end Record

/-! ## The items before the last retirement -/

section Items

variable (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N N' : ℕ)

/-- In the final digon, every vertex tree before the last retirement is empty. -/
theorem slHubV_nil (h2 : r.vertexTrees.length = 2) (hix : (r.sbParts d).ix < r.vertexTrees.length)
    (hiy : (r.sbParts d).iy < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy) :
    ∀ v ∈ r.slHubV d, v.2 = .equality .nil := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hl : (r.slHubV d).length = 2 := by simp [Record.slHubV, Record.sbRrTrees, h2]
  have hk2 : k < 2 := by rw [← hl]; exact hk
  simp only [Record.slHubV, List.getElem_set]
  split_ifs with h1 h2'
  · rfl
  · rfl
  · exfalso; omega

/-- In the final digon, every stretch before the last retirement is empty. -/
theorem slHubS₂_nil (hst : ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d) :
    ∀ s ∈ r.slHubS₂ d, s.2 = [] := by
  intro s hs
  unfold Record.slHubS₂ Record.slBoxStretches at hs
  obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.mp hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs₁
  have hk := hst s₀ hs₀
  simp [hk]

theorem slHubDone_trees (hst : ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d) :
    (r.slHubDone ops scale R d N N').trees = (r.slHubV d).map Prod.snd ++
      (r.slPsH ops scale R d N N').map fun x => RTree.crossing x.1 x.2 true (.equality .nil) := by
  show (r.slHubV d ++ _).map Prod.snd ++ (r.slHubS₂ d).flatMap (fun s => s.2.map Prod.snd) = _
  rw [List.flatMap_eq_nil_iff.mpr (fun s hs => by rw [slHubS₂_nil r d hst s hs]; rfl), List.append_nil,
    List.map_append, List.map_map]
  rfl

theorem flatMap_nil_trees {α : Type} (g : RTree → List α) (hg : g (.equality .nil) = []) :
    ∀ L : List (ℕ × RTree), (∀ v ∈ L, v.2 = .equality .nil) → (L.map Prod.snd).flatMap g = []
  | [], _ => rfl
  | v :: L, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h v List.mem_cons_self, hg, flatMap_nil_trees g hg L (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    rfl

end Items

/-! ## The last retirement -/

section Last

variable (Cat K)

/-- **The facts of the two faces of the record before the last retirement**: the content left by the leaf and the
box of the hub are nodes of their records, the nodes of the fresh crossings lie in the program and are reached from
the expressions, `W` and the box face are tracked by the far sides and the near sides backwards, and the record keeps
the cover of its faces. -/
structure SLHubFacts (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r r' : Record) (d N N' : ℕ) :
    Prop where
  n₂ : (r.slRf₃ ops scale d N).2.node < (r.slRf₃ ops scale d N).1.exprs.length
  nD : (r.slBoxH ops scale d N N').2.node < (r.slBoxH ops scale d N N').1.exprs.length
  nVp : ∀ x ∈ r.slPsH ops scale r' d N N', x.2 < (r.slNVH ops scale d N N').2.length
  crl : ∀ x ∈ r.slPsH ops scale r' d N N', x.2 < r'.program.length
  trackW : ∃ tB, Record.FaceTrack K (r.slHubDone ops scale r' d N N') 0 (slFarIts (r.slPsH ops scale r' d N N')) tB
  trackD : ∃ tD, Record.FaceTrack K (r.slHubDone ops scale r' d N N') 1
    (slNearIts (r.slPsH ops scale r' d N N')).reverse tD
  cover : FaceCover Cat K (r.slHubDone ops scale r' d N N')
  roots : ∀ x ∈ r.slPsH ops scale r' d N N', ∃ p₀ ∈ r'.exprs.flatMap ENode.portRoots, ProgReach r'.program p₀ x.2

variable {Cat K}

theorem snd_eq_of_nodup_fst_sl {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) {κ p p' : ℕ} (h₁ : (κ, p) ∈ l)
    (h₂ : (κ, p') ∈ l) : p = p' := by
  have := List.inj_on_of_nodup_map hnd h₁ h₂ rfl
  simp only [Prod.mk.injEq] at this; exact this.2

theorem vacPair_far_near_nodup {l : List (ℕ × ℕ)} (hnd : (l.map Prod.fst).Nodup) :
    ((slFarIts l ++ (slNearIts l).reverse).map RItem.vacPair).Nodup := by
  have e1 : (slFarIts l).map RItem.vacPair = l.map fun x => (x.1, some true) := by
    unfold slFarIts; rw [List.map_map]; rfl
  have e2 : ((slNearIts l).reverse).map RItem.vacPair = (l.map fun x => (x.1, some false)).reverse := by
    unfold slNearIts; rw [List.map_reverse, List.map_map]; rfl
  rw [List.map_append, e1, e2, List.nodup_append]
  have hm : ∀ (b : Option Bool), (l.map fun x => (x.1, b)).Nodup := fun b => by
    have : (l.map fun x => (x.1, b)) = (l.map Prod.fst).map fun k => (k, b) := by rw [List.map_map]; rfl
    rw [this]; exact hnd.map fun a a' h => by simpa using h
  refine ⟨hm _, List.nodup_reverse.mpr (hm _), fun a ha b hb hab => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  simp at hab

set_option maxHeartbeats 1000000 in
/-- **The last retirement of the final digon**, from the record before it. -/
theorem SLHubFacts.lastMerge {ops : KitFormOps K Kt letters bank Gen} {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} {r r' : Record} {d N N' : ℕ} (H : SLHubFacts Cat K ops scale r r' d N N')
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hwt : r'.WellTyped K) (hcov : r'.Covered Cat K) (hB : Backward r'.program)
    (h2 : r.vertexTrees.length = 2) (hix : (r.sbParts d).ix < r.vertexTrees.length)
    (hiy : (r.sbParts d).iy < r.vertexTrees.length) (hne : (r.sbParts d).ix ≠ (r.sbParts d).iy)
    (hst : ∀ s ∈ r.stretches, s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d)
    (hr : PlusRunInvW Cat K (r.slHubDone ops scale r' d N N')) : PlusRunInvW Cat K r' := by
  set s := r.slHubDone ops scale r' d N N' with hs
  set ps := r.slPsH ops scale r' d N N' with hps
  have hT := slHubDone_trees ops scale r r' d N N' hst
  have hV := slHubV_nil r d h2 hix hiy hne
  have hcrS : Record.crossingItems s = ps := by
    unfold Record.crossingItems
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, crossingsKN_fresh]; rfl
  have hrdS : Record.readoutItems s = [] := by
    unfold Record.readoutItems
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, readoutsKND_fresh]; rfl
  have hinvS : Record.crossingInvs s = ps.map fun x => (x.1, true) := by
    unfold Record.crossingInvs
    rw [hT, List.flatMap_append, flatMap_nil_trees _ rfl _ hV, crossingsKI_fresh]; rfl
  have hkeys := Record.slPsH_keys ops scale r r' d N N'
  have hall : ∀ x ∈ ps.map (fun x => (x.1, true)), x.2 = true := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨tB, htB⟩ := H.trackW
  obtain ⟨tD, htD⟩ := H.trackD
  have hp : s.program = r'.program := rfl
  have he : s.exprs = r'.exprs := rfl
  have hlen : s.faces.length = 2 := rfl
  refine Record.slFinal_lastMerge ops test scale hop hf hN hN' (s := s) (ps := ps) htr hp he hlen (hWL _) (hOW _)
    (wellTyped_congr_wlp hp he hwt) (by unfold Record.Covered; rw [he, hp]; exact hcov) hF hB rfl rfl H.n₂ H.nD
    (Record.slPsH_snd ops scale r r' d N N') H.nVp (fun x hx => by rw [hcrS]; exact hx) htB htD
    (fun κ p p' h₁ h₂ => by rw [hcrS] at h₁ h₂; exact snd_eq_of_nodup_fst_sl hkeys h₁ h₂)
    (fun κ p h₁ => by rw [hcrS] at h₁; rw [hinvS]; exact ⟨true, lookup_all_true_sl hall
      (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) h₁)⟩)
    (fun κ p h₁ => by rw [hcrS] at h₁; exact H.crl _ h₁) hkeys
    (fun x hx => by rw [hinvS]; exact lookup_all_true_sl hall (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hx))
    (vacPair_far_near_nodup hkeys) H.cover ?keyed ?tgt
    (fun κ p h₁ => by rw [hcrS] at h₁; exact List.mem_map_of_mem (f := Prod.fst) h₁)
    (fun κ v h₁ => by
      rw [hinvS] at h₁
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp h₁
      simp only [Prod.mk.injEq] at ex
      rw [← ex.1]; exact List.mem_map_of_mem hx)
    hrdS ?codes ?roots hr
  case keyed =>
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots, htB.reading]; exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [readingSlots_eq_itemSlots, htD.reading]; exact itemSlots_keyed_nd _ _ htD.keyed κ c
  case tgt =>
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]
      exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) (wellTyped_congr_wlp hp he hwt)
        (by unfold Record.Covered; rw [he, hp]; exact hcov) hq _ htB.legs
    · rw [if_neg (by decide)]
      exact Record.tgtCover_nodeTagged Cat K (hWL _) (hOW _) (wellTyped_congr_wlp hp he hwt)
        (by unfold Record.Covered; rw [he, hp]; exact hcov) hq _ htD.legs
  case codes =>
    intro fx fx' hfx hfx' e he' e' he'' hc
    have lt : ∀ g, (g = 0 ∨ g = 1) → g < s.faces.length := by
      rintro g (rfl | rfl) <;> rw [hlen] <;> decide
    exact hr.codes fx fx' e e' he' he'' (lt fx hfx) (lt fx' hfx') hc
  case roots =>
    intro p hp'
    have hnode : ∃ x ∈ ps, p = x.2 := by
      rcases mem_itemNodes.mp hp' with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
        have hit' : it ∈ slFarIts ps ++ (slNearIts ps).reverse := by
          simpa [Record.allItems, s, Record.slHubDone] using hit
        rcases List.mem_append.mp hit' with h | h
        · unfold slFarIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
        · unfold slNearIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h); exact ⟨x, hx, rfl⟩
      · rw [hcrS] at h₁; exact ⟨_, h₁, rfl⟩
      · rw [hrdS] at h₁; cases h₁
    obtain ⟨x, hx, rfl⟩ := hnode
    exact H.roots x hx

end Last

/-! ## The hub stage -/

section Stage

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} (D : FramedProductData Pr Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)

/-- **The row from the record after the first retirement to the record before the last one** in the final digon:
the closed tree of the hub as one tree, put into a box, its fresh crossings re-noded. -/
def SLHubRow : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → r.ReadoutsSplit → r.ReadoutsNodeShape → FaceCover Cat K (r.slGrow d) →
    shadedLeafOpAt ops test scale r d = some r' → Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' →
    r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slFin₁ ops scale r' d N :: rs) ∧
        rs.getLastD (r.slFin₁ ops scale r' d N) = r.slHubDone ops scale r' d N N'

/-- **The facts of the record before the last retirement**, at the records of the run in the final digon. -/
def SLHubFactsFinal : Prop :=
  ∀ (x : Input D) (r r' : Record) (d N N' : ℕ), Holds D K Kt letters decs PM x r → Applies r .shadedLeaf d →
    PlusInv Cat K (r.slGrow d) → FaceCover Cat K (r.slGrow d) → shadedLeafOpAt ops test scale r d = some r' →
    Holds D K Kt letters decs PM x r' → Record.Covered Cat K r' → r.graph.slFinal d = true →
    r.graph.slSide d = true → test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N →
    test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' →
      SLHubFacts Cat K ops scale r r' d N N'

variable {D Cat K Kt letters decs PM ops test scale}

/-- **The box and the retirement of the closed tree of the hub keep the runs of the diagram**, from the row to the
record before the last retirement and its facts. -/
theorem slHubStage_of (htr : Cat.TransColour) (hF : Cat.FlatCat) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hRow : SLHubRow D Cat K Kt letters decs PM ops test scale)
    (hFacts : SLHubFactsFinal D Cat K Kt letters decs PM ops test scale) :
    SLHubStage D Cat K Kt letters decs PM ops test scale := by
  intro x r r' d N hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN h₁
  obtain ⟨-, -, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  obtain ⟨N', hN'⟩ : ∃ N', test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' := by
    rcases hcase with ⟨-, h, -⟩ | ⟨hf', -⟩
    · exact h
    · rw [hfin] at hf'; cases hf'
  obtain ⟨rs, hch, hl⟩ := hRow x r r' d N N' hH ha hPG hR hNS hFCG hop hH' hcov' hfin hside hN hN'
  have h₂ := plusRunInvW_of_links h₁ hch
  rw [hl] at h₂
  have hI := hH.1
  have hI' := hH'.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  obtain ⟨hflen, -⟩ := sl_final_shape ops test scale hH ha hop hH' hfin
  have h4 : r.graph.count = 4 := by
    obtain ⟨-, hg, -, -, hcase'⟩ := shadedLeafOp_some ops test scale hop
    have hvt : r'.vertexTrees = [] := by
      rcases hcase' with ⟨-, -, hv, -, -⟩ | ⟨hf', -⟩
      · exact hv
      · rw [hfin] at hf'; cases hf'
    obtain ⟨-, -, -, -, -, -, -, -, -, nm', Dt', _, _, st', hden', hu', -, -, -, -⟩ := hH'
    have h0 := count_zero_of_denotes hden' hu' hvt
    have := slCode_count hde ha
    rw [← hg, h0] at this; omega
  obtain ⟨h2, hst⟩ := sl_final_layout hde hu hI ha hfin h4
  exact (hFacts x r r' d N N' hH ha hPG hFCG hop hH' hcov' hfin hside hN hN').lastMerge hop hfin hN hN' htr hF hWL hOW
    hI'.typed hcov' hI'.backward h2 hS.ix_lt hS.iy_lt hS.ix_ne hst h₂

end Stage

end SymPlGH.Paper.Section14Record
