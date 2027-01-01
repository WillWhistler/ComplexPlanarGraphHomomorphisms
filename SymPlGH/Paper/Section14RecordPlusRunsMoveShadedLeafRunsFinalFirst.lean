module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFlip
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePre
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexJoinBack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexOccLetters

/-!
# The runs of the shaded doubled leaf in the final digon: the first retirement (Lemma 14.9(b), proof of Lemma 14.23)

In the final digon the record has one face, `W`. After the box of the closed tree of the leaf (`Record.slBoxRec`) the
face `W` reads the far sides of the fresh crossings `ps` of the block `V`, then `S_h M'`, and the box face reads `C_r`
and the near sides of the fresh crossings backwards. Retiring the closed tree of the leaf into `W` merges the two
faces into one, holding the content left by the leaf (`Record.slRf₃`) and reading `S_h M' C_r`, with the fresh
crossings taken out of the trees (`Record.slFin₁`); the record after the first retirement keeps the runs of the
diagram (`Record.slFinal_firstMerge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem lookup_append_sl (l₁ l₂ : List (ℕ × Bool)) (κ : ℕ) :
    (l₁ ++ l₂).lookup κ = match l₁.lookup κ with
      | some v => some v
      | none => l₂.lookup κ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨k, w⟩ := a
    simp only [List.cons_append, List.lookup_cons]
    cases κ == k
    · exact ih
    · rfl

theorem lookup_all_true_sl {l : List (ℕ × Bool)} (hl : ∀ x ∈ l, x.2 = true) {κ : ℕ} {v : Bool} (h : (κ, v) ∈ l) :
    l.lookup κ = some true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, w⟩ := a
    simp only [List.lookup_cons]
    by_cases hk : κ = k
    · subst hk
      simp only [beq_self_eq_true]
      have := hl _ List.mem_cons_self
      simp only at this; rw [this]
    · rw [show (κ == k) = false from by simpa using hk]
      rcases List.mem_cons.mp h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1 hk
      · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h

theorem eq_pair_of_length_two {α : Type} {l : List α} (h : l.length = 2) (x : α) :
    l = [l.getD 0 x, l.getD 1 x] := by
  match l, h with
  | [a, b], _ => rfl

namespace Record

/-- **The trees after the box other than the fresh crossings.** -/
def slBoxTrees₀ (r : Record) (d : ℕ) : List (ℕ × RTree) :=
  ((r.sbRrTrees d).set (if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix)
      ((if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.1, .equality .nil)) ++
    (if r.graph.slSide d then
      (match (r.sbParts d).sI.1 with
        | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
        | none => [])
    else sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)

theorem slBoxTrees_split (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ) :
    r.slBoxTrees ops scale R d N = r.slBoxTrees₀ d ++
      (r.slBoxPs ops scale R d N).map fun x => (0, RTree.crossing x.1 x.2 true (.equality .nil)) := rfl

/-- **The record after the first retirement of the final digon** (see the head of the file). -/
def slFin₁ (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ) : Record :=
  { r.slBoxRec ops scale R d N with
    vertexTrees := r.slBoxTrees₀ d
    faces := [((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
      [r.slBoxSg d ++ r.slBoxM d ++ r.slBoxCr d], (r.slRf₃ ops scale d N).2.node)] }

end Record

section Trees

variable (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem slBoxRec_trees_fin : (r.slBoxRec ops scale R d N).trees =
    (r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd) := by
  show (r.slBoxTrees ops scale R d N).map Prod.snd ++ _ = _
  rw [Record.slBoxTrees_split, List.map_append, List.map_map]; rfl

theorem slFin₁_trees : (r.slFin₁ ops scale R d N).trees =
    (r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd) := rfl

theorem crossingsKN_fresh (ps : List (ℕ × ℕ)) :
    (ps.map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))).flatMap RTree.crossingsKN = ps := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [RTree.crossingsKN, RForest.crossingsKN]

theorem readoutsKND_fresh (ps : List (ℕ × ℕ)) :
    (ps.map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))).flatMap RTree.readoutsKND = [] := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [RTree.readoutsKND, RForest.readoutsKND]

theorem crossingsKI_fresh (ps : List (ℕ × ℕ)) :
    (ps.map (fun x => RTree.crossing x.1 x.2 true (.equality .nil))).flatMap RTree.crossingsKI =
      ps.map fun x => (x.1, true) := by
  induction ps with
  | nil => rfl
  | cons x ps ih =>
    simp only [List.map_cons, List.flatMap_cons, ih]
    simp [RTree.crossingsKI, RForest.crossingsKI]

theorem slBoxRec_cross_iff (x : ℕ × ℕ) : x ∈ Record.crossingItems (r.slBoxRec ops scale R d N) ↔
    x ∈ Record.crossingItems (r.slFin₁ ops scale R d N) ∨ x ∈ r.slBoxPs ops scale R d N := by
  unfold Record.crossingItems
  rw [slBoxRec_trees_fin, slFin₁_trees, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    crossingsKN_fresh]
  simp only [List.mem_append]; tauto

theorem slBoxRec_read_fin : Record.readoutItems (r.slBoxRec ops scale R d N) =
    Record.readoutItems (r.slFin₁ ops scale R d N) := by
  unfold Record.readoutItems
  rw [slBoxRec_trees_fin, slFin₁_trees, List.flatMap_append, List.flatMap_append, List.flatMap_append,
    readoutsKND_fresh, List.append_nil]

theorem slBoxRec_invs : Record.crossingInvs (r.slBoxRec ops scale R d N) =
    ((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI ++
      ((r.slBoxPs ops scale R d N).map (fun x => (x.1, true)) ++
      ((r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.crossingsKI) := by
  unfold Record.crossingInvs
  rw [slBoxRec_trees_fin, List.flatMap_append, List.flatMap_append, crossingsKI_fresh, List.append_assoc]

theorem slFin₁_invs : Record.crossingInvs (r.slFin₁ ops scale R d N) =
    ((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI ++
      ((r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs
  rw [slFin₁_trees, List.flatMap_append]

end Trees

theorem crossingsKI_key_sl {t : RTree} {κ : ℕ} {v : Bool} (h : (κ, v) ∈ t.crossingsKI) : κ ∈ t.keys :=
  (RTree.cv_crossingsKI_keys_sub t).subset (List.mem_map_of_mem (f := Prod.fst) h)

set_option hygiene false in
local notation "BOX" => slRetBox ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "NV" => slRetNV ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
  (r.slV d) (some (r.slCfine d)) (r.slRf₂ ops d)
set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale r' d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale r' d N
set_option hygiene false in
local notation "R1" => r.slFin₁ ops scale r' d N

set_option maxHeartbeats 2000000 in
/-- **The first retirement of the final digon keeps the runs of the diagram** (see the head of the file). -/
theorem Record.slFinal_firstMerge (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r r' : Record}
    {d N : ℕ} (hflen : r.faces.length = 1) (hW0 : Section14Record.faceOf r (r.graph.L d) = 0)
    (htr : Cat.TransColour) (hext : (r.slRf₃ ops scale d N).1.Extends (SB))
    (hWL : Cat.WordsListed (SB).program) (hOW : Cat.OldWords (SB).program) (hwt : (SB).WellTyped K)
    (hcov : (SB).Covered Cat K) (hF : Cat.FlatCat) (hB : Backward (SB).program)
    (hn₂ : (r.slRf₂ ops d).2.node < (r.slRf₂ ops d).1.exprs.length) (hnD : (BOX).2.node < (BOX).1.exprs.length)
    (hnVp : ∀ x ∈ PS, x.2 < (NV).2.length)
    (hZn : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.node < (r.slRf₂ ops d).1.program.length)
    (hZk : ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.key ∉ (PS).map Prod.fst)
    (hi₀ : sbItemsLen (r.slRf₂ ops d).1.program ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d) =
      slRetI₀ (r.slTu₀ d) (r.slV d) (r.slNX d) (r.slRf₂ ops d))
    {tB tD : List Item}
    (htB : Record.FaceTrack K (SB) 0 (slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) tB)
    (htD : Record.FaceTrack K (SB) 1 (r.slBoxCr d ++ (slNearIts (PS)).reverse) tD)
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (SB) → (κ, p') ∈ Record.crossingItems (SB) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → p < (SB).program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (SB) → (κ, p', d') ∈ Record.readoutItems (SB) → False)
    (hkeys : ((PS).map Prod.fst).Nodup)
    (hnd : (((slFarIts (PS) ++ (r.slBoxSg d ++ r.slBoxM d)) ++ (r.slBoxCr d ++ (slNearIts (PS)).reverse)).map
      RItem.vacPair).Nodup)
    (hfc : FaceCover Cat K (SB))
    (hfresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ (((r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys))
    (hroots : ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2)
    (hr : PlusRunInvW Cat K (SB)) : PlusRunInvW Cat K (R1) := by
  have hWlt : Section14Record.faceOf r (r.graph.L d) < r.faces.length := by rw [hW0, hflen]; decide
  have hlenS : (SB).faces.length = 2 := by rw [Record.slBoxRec_faces_length, hflen]
  have hRp : (R1).program = (SB).program := rfl
  have hRe : (R1).exprs = (SB).exprs := rfl
  have hmemS := slBoxRec_cross_iff ops scale r r' d N
  have hrd := slBoxRec_read_fin ops scale r r' d N
  -- the fresh keys lie in no other tree
  have hTk : ∀ κ p, (κ, p) ∈ Record.crossingItems (R1) → κ ∉ (PS).map Prod.fst := by
    intro κ p h hκ
    apply hfresh κ hκ
    unfold Record.crossingItems at h
    rw [slFin₁_trees] at h
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, ht, crossingsKN_key hm⟩
  have hTr : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems (R1) → κ ∉ (PS).map Prod.fst := by
    intro κ p d' h hκ
    apply hfresh κ hκ
    unfold Record.readoutItems at h
    rw [slFin₁_trees] at h
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨t, ht, readoutsKND_key hm⟩
  have hA0 : ∀ κ ∈ (PS).map Prod.fst,
      (((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none := by
    intro κ hκ
    refine lookup_none_of_keys fun v hv => hfresh κ hκ ?_
    obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hv
    exact List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, crossingsKI_key_sl hm⟩
  have hcr : ∀ x ∈ PS, (x.1, x.2) ∈ Record.crossingItems (SB) := fun x hx => (hmemS _).mpr (.inr hx)
  have hinvC : ∀ x ∈ PS, (Record.crossingInvs (SB)).lookup x.1 = some true := by
    intro x hx
    rw [slBoxRec_invs, lookup_append_sl, hA0 x.1 (List.mem_map_of_mem hx)]
    simp only
    rw [lookup_append_sl, lookup_all_true_sl (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy; rfl)
      (List.mem_map_of_mem (f := fun x : ℕ × ℕ => (x.1, true)) hx)]
  have hinv : ∀ κ p, (κ, p) ∈ Record.crossingItems (SB) → ∃ v, (Record.crossingInvs (SB)).lookup κ = some v :=
    fun κ p hc => Record.lookup_of_crossing _ hc
  have keyed : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (SB) fx)[j]? = some (κ, c, k) → j = b + k := by
    rintro fx (rfl | rfl) κ c
    · rw [readingSlots_eq_itemSlots, htB.reading]; exact itemSlots_keyed_nd _ _ htB.keyed κ c
    · rw [readingSlots_eq_itemSlots, htD.reading]; exact itemSlots_keyed_nd _ _ htD.keyed κ c
  have tgtCov : ∀ fx, (fx = 0 ∨ fx = 1) → ∀ q < (SB).program.length,
      TgtCover Cat (SB).program (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx))
        (if fx = 0 then Cat.ports (SB).program tB else Cat.ports (SB).program tD)
        (Cat.flatAddr (SB).program q) := by
    rintro fx (rfl | rfl) q hq
    · rw [if_pos rfl]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htB.legs
    · rw [if_neg (by decide)]; exact Record.tgtCover_nodeTagged Cat K hWL hOW hwt hcov hq _ htD.legs
  have hcodes : ∀ fx fx', (fx = 0 ∨ fx = 1) → (fx' = 0 ∨ fx' = 1) →
      ∀ e ∈ markers (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K (SB) (Record.faceContent (SB) fx')), e.2.1 = e'.2.1 →
        fx = fx' ∧ e = e' := by
    intro fx fx' hfx hfx' e he e' he' hc
    have lt : ∀ g, (g = 0 ∨ g = 1) → g < (SB).faces.length := by
      rintro g (rfl | rfl) <;> rw [hlenS] <;> decide
    exact hr.codes fx fx' e e' he he' (lt fx hfx) (lt fx' hfx') hc
  have hcB : Record.faceContent (SB) 0 = (r.slRf₂ ops d).2.node := by
    rw [← hW0]; exact Record.slBoxRec_content_W ops scale r r' d N hWlt
  have hcD : Record.faceContent (SB) 1 = (BOX).2.node := by
    have := Record.slBoxRec_content_box ops scale r r' d N
    rw [hflen] at this; exact this
  -- the items of the record after the box
  have hfacesS : (SB).faces = [(SB).faces.getD 0 ([], [], 0), (SB).faces.getD 1 ([], [], 0)] :=
    eq_pair_of_length_two hlenS _
  have hallS : ∀ it ∈ (SB).allItems, it ∈ slFarIts (PS) ∨ it ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d ∨
      it ∈ slNearIts (PS) := by
    intro it hit
    unfold Record.allItems at hit
    rw [hfacesS] at hit
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hit
    rcases hit with h | h
    · have := (faceReading_mem_iff _ it).mpr h
      rw [htB.reading] at this
      simp only [List.mem_append] at this ⊢
      tauto
    · have := (faceReading_mem_iff _ it).mpr h
      rw [htD.reading] at this
      simp only [List.mem_append, List.mem_reverse] at this ⊢
      tauto
  have hall1 : (R1).allItems = (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d := by
    show ([_] : List (List ℕ × List (List RItem) × ℕ)).flatMap _ = _
    simp [List.append_assoc]
  have hZS : ∀ it ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, it ∈ (SB).allItems := by
    intro it hit
    unfold Record.allItems
    rw [hfacesS]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    rcases List.mem_append.mp hit with h | h
    · left; rw [← faceReading_mem_iff, htB.reading]; exact List.mem_append_right _ h
    · right; rw [← faceReading_mem_iff, htD.reading]; exact List.mem_append_left _ h
  have hpsN : ∀ it ∈ slFarIts (PS) ++ slNearIts (PS), ∃ x ∈ PS, it.node = x.2 := by
    intro it hit
    rcases List.mem_append.mp hit with h | h
    · unfold slFarIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
    · unfold slNearIts at h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨x, hx, rfl⟩
  refine Record.slRetire_plusRunInvW (fB := 0) (fD := 1) (mF := 0) (φ := id) (R := R1)
    (ZW := r.slBoxSg d ++ r.slBoxM d) (ZD := r.slBoxCr d) ops scale (r.graph.slSide d)
    (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d) (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d) htr
    hext hWL hOW hwt hcov hF hB hcB hcD hn₂ hnD (Record.slBoxPs_snd ops scale r r' d N) hnVp hcr hZn hZk hi₀
    htB htD Nat.zero_ne_one hcu hinv hcrl hdisj hkeys hinvC hnd hfc keyed tgtCov hRp hRe Nat.zero_lt_one rfl
    (faceReading_single _ _ _) ?kept
    (fun f hf₁ => by change f < 1 at hf₁; show f < (SB).faces.length; rw [hlenS]; omega) rfl (fun f _ f' _ h => h)
    (fun f hf₁ => by change f < 1 at hf₁; show f ≠ 1; omega)
    (fun g hg hg1 => ⟨0, Nat.zero_lt_one, by rw [hlenS] at hg; show 0 = g; omega⟩)
    (fun f hf₁ hf0 => by change f < 1 at hf₁; omega) (fun f hf₁ hf0 => by change f < 1 at hf₁; omega)
    (fun κ hκ => ⟨fun p h => hTk κ p h hκ, fun p d' h => hTr κ p d' h hκ⟩)
    (fun κ hκ p d' h => by rw [hrd] at h; exact hTr κ p d' h hκ)
    (fun f hf₁ j κ c k _ _ => by rw [hlenS] at hf₁; omega) hcodes
    (fun f _ e _ => ⟨congrFun (markerLeaf_congr_sw (Cat := Cat) hRp hRe) e,
      congrFun (markerAux_congr_sw (Cat := Cat) (K := K) hRp hRe) e,
      by rw [runStarts_congr_sw (Cat := Cat) (K := K) hRp hRe]⟩)
    ?shared hr
  case kept =>
    intro κ hκ
    refine ⟨hRp, fun p => ?_, fun p d' => ?_, fun c => ?_⟩
    · rw [hmemS]
      constructor
      · exact fun h => .inl h
      · rintro (h | h)
        · exact h
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hκ
    · rw [hrd]
    · have e : (Record.crossingInvs (R1)).lookup κ = (Record.crossingInvs (SB)).lookup κ := by
        rw [slBoxRec_invs, slFin₁_invs, lookup_append_sl, lookup_append_sl]
        cases (((r.slBoxTrees₀ d).map Prod.snd).flatMap RTree.crossingsKI).lookup κ with
        | some v => rfl
        | none =>
          simp only
          rw [lookup_append_sl ((PS).map fun x => (x.1, true)), lookup_none_of_keys (l := (PS).map fun x => (x.1, true)) (fun v hv => by
            obtain ⟨x, hx, ex⟩ := List.mem_map.mp hv
            simp only [Prod.mk.injEq] at ex
            exact hκ (by rw [← ex.1]; exact List.mem_map_of_mem hx))]
      unfold Record.sideDual; rw [e]
  case shared =>
    intro q _ _
    refine sharedLeaf_congr_roots (by rw [hRp]) fun _ => ?_
    rw [hRp]
    constructor
    · rintro ⟨p, hp₀, hr₀⟩
      refine ⟨p, ?_, hr₀⟩
      unfold Record.roots at hp₀ ⊢
      rcases List.mem_append.mp hp₀ with hi | hi
      · refine List.mem_append_left _ ?_
        rcases mem_itemNodes.mp hi with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
        · rw [hall1] at h₁
          obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
          exact mem_itemNodes.mpr (.inl (List.mem_map_of_mem (hZS it hit)))
        · exact mem_itemNodes.mpr (.inr (.inl ⟨κ, (hmemS _).mpr (.inl h₁)⟩))
        · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d', by rw [hrd]; exact h₁⟩))
      · exact List.mem_append_right _ hi
    · rintro ⟨p, hp₀, hr₀⟩
      unfold Record.roots at hp₀
      have hroot : ∀ x ∈ PS, ∃ p' ∈ Record.roots (R1), ProgReach (SB).program p' x.2 := by
        intro x hx
        obtain ⟨p₀, hp₀', hr₁⟩ := hroots x hx
        exact ⟨p₀, List.mem_append_right _ hp₀', hr₁⟩
      rcases List.mem_append.mp hp₀ with hi | hi
      · rcases mem_itemNodes.mp hi with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
        · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
          rcases hallS it hit with h | h | h
          · obtain ⟨x, hx, ex⟩ := hpsN it (List.mem_append_left _ h)
            obtain ⟨p', hp', hr'⟩ := hroot x hx
            exact ⟨p', hp', ProgReach.trans (by rw [ex]; exact hr') hr₀⟩
          · refine ⟨it.node, ?_, hr₀⟩
            unfold Record.roots
            exact List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map_of_mem (by rw [hall1]; exact h))))
          · obtain ⟨x, hx, ex⟩ := hpsN it (List.mem_append_right _ h)
            obtain ⟨p', hp', hr'⟩ := hroot x hx
            exact ⟨p', hp', ProgReach.trans (by rw [ex]; exact hr') hr₀⟩
        · rcases (hmemS _).mp h₁ with h | h
          · exact ⟨p, List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨κ, h⟩))), hr₀⟩
          · obtain ⟨p', hp', hr'⟩ := hroot _ h
            exact ⟨p', hp', ProgReach.trans hr' hr₀⟩
        · exact ⟨p, List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d', by rw [← hrd]; exact h₁⟩))), hr₀⟩
      · exact ⟨p, List.mem_append_right _ hi, hr₀⟩

end SymPlGH.Paper.Section14Record
