module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsLeftForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsTail
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStart
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapIFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapRec

/-!
# The record before the juxtaposition with the sides of the new crossings exchanged (proof of Lemma 14.23)

The record `Record.sbPreFlip` is the record before the juxtaposition (`Record.sbPreMerge`) with the sides of the new
keys `2b, 2b + 1, …` exchanged: its new crossings have the passage and its two faces across the bigon read the
other side of each new crossing. Exchanging the sides of the new keys back gives the record before the
juxtaposition (`Record.sbPreFlip_flip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {P : PlusData}

theorem lookup_append_of_not_mem {β : Type} {κ : ℕ} :
    ∀ (A B : List (ℕ × β)), κ ∉ A.map Prod.fst → (A ++ B).lookup κ = B.lookup κ
  | [], _, _ => rfl
  | (k, v) :: A, B, h => by
    have hk : κ ≠ k := fun e => h (by simp [e])
    have e : (κ == k) = false := by simpa using hk
    simp only [List.cons_append, List.lookup, e]
    exact lookup_append_of_not_mem A B (fun hm => h (List.mem_cons_of_mem _ hm))

theorem lookup_append_of_some {β : Type} {κ : ℕ} {v : β} :
    ∀ (A B : List (ℕ × β)), A.lookup κ = some v → (A ++ B).lookup κ = some v
  | [], _, h => by simp [List.lookup] at h
  | (k, w) :: A, B, h => by
    simp only [List.cons_append, List.lookup] at h ⊢
    split
    · next he => rw [he] at h; exact h
    · next he => rw [he] at h; exact lookup_append_of_some A B h

theorem lookup_none_of_not_mem_fst {β : Type} {κ : ℕ} : ∀ (A : List (ℕ × β)), κ ∉ A.map Prod.fst → A.lookup κ = none
  | [], _ => rfl
  | (k, v) :: A, h => by
    have hk : κ ≠ k := fun e => h (by simp [e])
    have e : (κ == k) = false := by simpa using hk
    simp only [List.lookup, e]
    exact lookup_none_of_not_mem_fst A (fun hm => h (List.mem_cons_of_mem _ hm))

theorem lookup_append_or {β : Type} {κ : ℕ} :
    ∀ (A B : List (ℕ × β)), (A ++ B).lookup κ = (A.lookup κ).or (B.lookup κ)
  | [], _ => by simp [List.lookup]
  | (k, w) :: A, B => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append_or A B

theorem lookup_map_not {κ : ℕ} : ∀ (A : List (ℕ × Bool)),
    (A.map fun x => (x.1, !x.2)).lookup κ = (A.lookup κ).map (!·)
  | [] => rfl
  | (k, v) :: A => by
    simp only [List.map_cons, List.lookup]
    split <;> simp [lookup_map_not A]

/-- The crossings of the new crossings with the passage are those with the inverse passage. -/
theorem crossCup_kn : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ((crossCup fs keys nodes).map Prod.snd).flatMap RTree.crossingsKN =
      ((sbStretchCross fs keys nodes).map Prod.snd).flatMap RTree.crossingsKN ∧
    ((crossCup fs keys nodes).map Prod.snd).flatMap RTree.readoutsKND = [] ∧
    ((sbStretchCross fs keys nodes).map Prod.snd).flatMap RTree.readoutsKND = [] ∧
    ((sbStretchCross fs keys nodes).map Prod.snd).flatMap RTree.crossingsKI =
      ((((crossCup fs keys nodes).map Prod.snd).flatMap RTree.crossingsKI).map fun x => (x.1, !x.2)) ∧
    (((crossCup fs keys nodes).map Prod.snd).flatMap RTree.crossingsKI).map Prod.fst ⊆ leftTaken fs keys
  | [], _, _ => by simp [crossCup, sbStretchCross]
  | f :: fs, keys, nodes => by
    unfold crossCup sbStretchCross
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := crossCup_kn fs keys nodes
      exact ⟨h1, h2, h3, h4, fun x hx => by simpa [leftTaken, hf] using h5 hx⟩
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5⟩ := crossCup_kn fs keys.tail nodes.tail
      cases nodes.headD none with
      | none =>
        exact ⟨h1, h2, h3, h4, fun x hx => by simp [leftTaken, hf]; exact .inr (h5 hx)⟩
      | some p =>
        simp only [List.map_cons, List.flatMap_cons, RTree.crossingsKN, RTree.readoutsKND, RTree.crossingsKI,
          RForest.crossingsKN, RForest.readoutsKND, RForest.crossingsKI, List.nil_append, List.cons_append,
          List.singleton_append]
        refine ⟨by rw [h1], h2, h3, by rw [h4]; simp, ?_⟩
        intro x hx
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [leftTaken, hf]
        · simp [leftTaken, hf]; exact .inr (h5 hx)

namespace Record

variable (r : Record) (d : ℕ)

/-- The crossing `2b`, with the passage, when the string of `I` has a node. -/
def sbSideCross : List (ℕ × RTree) :=
  match (r.sbParts d).sI.1 with
  | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p false (.equality .nil))]
  | none => []

/-- The new keys. -/
def sbNewKeys : List ℕ := 2 * r.sbKeyBound :: r.sbLeftKeys d

/-- An entry of a face with the sides of the new keys exchanged. -/
def flipFace (S : List ℕ) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (f.1, f.2.1.map (List.map (flipItem S)), f.2.2)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The record before the juxtaposition with the sides of the new keys exchanged.** -/
def sbPreFlip : Record :=
  { r.sbPreMerge d ops with
    vertexTrees := r.sbRrTrees d ++ (r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
    faces := (r.sbPreMerge d ops).faces.map (flipFace (r.sbNewKeys d)) }

end Record

section Flip

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **Exchanging the sides of the new keys back gives the record before the juxtaposition**, provided the keys of
the old trees lie below `2b` and the trees of the left side take keys only among the new ones. -/
theorem Record.sbPreFlip_flip
    (hX : ∀ x ∈ (r.sbRrTrees d).map Prod.snd |>.flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound)
    (hZ : ∀ x ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound)
    (hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d) :
    Record.FlipItems (r.sbNewKeys d) (r.sbPreFlip d ops) (r.sbPreMerge d ops) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := crossCup_kn (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1
  have htrF : (r.sbPreFlip d ops).trees = (r.sbRrTrees d).map Prod.snd ++
      ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map Prod.snd) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd) := by
    rw [Record.trees_split]; simp [Record.sbPreFlip, Record.sbPreMerge, Record.stretchTrees, List.map_append]; rfl
  have htrM : (r.sbPreMerge d ops).trees = (r.sbRrTrees d).map Prod.snd ++
      ((r.sbNewCross d).map Prod.snd) ++ (r.stretches.flatMap fun s => s.2.map Prod.snd) := by
    rw [Record.trees_split]; simp [Record.sbPreMerge, Record.stretchTrees, List.map_append]; rfl
  have hside : ∀ (g : RTree → List (ℕ × ℕ)), (∀ key p inv, g (.crossing key p inv (.equality .nil)) =
      g (.crossing key p true (.equality .nil))) →
      ((r.sbSideCross d).map Prod.snd).flatMap g =
        ((match (r.sbParts d).sI.1 with
          | some p => [(0, RTree.crossing (2 * r.sbKeyBound) p true (.equality .nil))]
          | none => []).map Prod.snd).flatMap g := by
    intro g hg
    unfold Record.sbSideCross
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p => simp [hg]
  refine ⟨rfl, rfl, rfl, ?_, fun x => ?_, fun x => ?_, fun κ => ?_⟩
  · show (r.sbPreMerge d ops).faces = ((r.sbPreMerge d ops).faces.map (Record.flipFace (r.sbNewKeys d))).map _
    rw [List.map_map]
    conv_lhs => rw [← List.map_id (r.sbPreMerge d ops).faces]
    refine List.map_congr_left fun f _ => ?_
    simp [Record.flipFace, List.map_map, Function.comp_def, flipItem_flipItem]
  · unfold Record.crossingItems
    rw [htrF, htrM]
    simp only [List.flatMap_append, List.map_append]
    rw [hside RTree.crossingsKN (fun _ _ _ => rfl), h1]
    unfold Record.sbNewCross
    simp only [List.map_append, List.flatMap_append, List.append_assoc]
    exact Iff.rfl
  · unfold Record.readoutItems
    rw [htrF, htrM]
    simp only [List.flatMap_append, List.map_append]
    unfold Record.sbNewCross Record.sbSideCross
    cases (r.sbParts d).sI.1 <;>
      simp [List.flatMap_append, h2, h3, RTree.readoutsKND, RForest.readoutsKND]
  · have hS2 : ∀ κ' ∈ r.sbNewKeys d, 2 * r.sbKeyBound ≤ κ' := by
      intro κ' hκ'
      simp only [Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
      rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
    set X := ((r.sbRrTrees d).map Prod.snd).flatMap RTree.crossingsKI with hXd
    set Z := (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI with hZd
    set MF := ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map Prod.snd).flatMap
      RTree.crossingsKI with hMF
    have hMM : ((r.sbNewCross d).map Prod.snd).flatMap RTree.crossingsKI = MF.map fun x => (x.1, !x.2) := by
      rw [hMF]
      unfold Record.sbNewCross Record.sbSideCross
      cases (r.sbParts d).sI.1 <;>
        simp [List.flatMap_append, h4, RTree.crossingsKI, RForest.crossingsKI]
    have hiF : Record.crossingInvs (r.sbPreFlip d ops) = X ++ (MF ++ Z) := by
      unfold Record.crossingInvs; rw [htrF]; simp only [List.flatMap_append, List.append_assoc]; rfl
    have hiM : Record.crossingInvs (r.sbPreMerge d ops) = X ++ ((MF.map fun x => (x.1, !x.2)) ++ Z) := by
      unfold Record.crossingInvs; rw [htrM]; simp only [List.flatMap_append, List.append_assoc, hMM]; rfl
    have hMFk : ∀ x ∈ MF, x.1 ∈ r.sbNewKeys d := by
      intro x hx
      rw [hMF, List.map_append, List.flatMap_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · unfold Record.sbSideCross at hx
        cases hs : (r.sbParts d).sI.1 with
        | none => rw [hs] at hx; simp at hx
        | some p =>
          rw [hs] at hx
          simp [RTree.crossingsKI, RForest.crossingsKI] at hx
          rw [hx]; simp [Record.sbNewKeys]
      · have := hT _ (h5 (List.mem_map_of_mem hx))
        simp [Record.sbNewKeys, this]
    have none_of : ∀ (A : List (ℕ × Bool)), (∀ x ∈ A, x.1 < 2 * r.sbKeyBound) → 2 * r.sbKeyBound ≤ κ →
        A.lookup κ = none := fun A hA hκ => lookup_none_of_not_mem_fst A (fun hm => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; have := hA x hx; omega)
    rw [hiF, hiM, lookup_append_or, lookup_append_or, lookup_append_or, lookup_append_or, lookup_map_not]
    by_cases hκ : κ ∈ r.sbNewKeys d
    · have hκ2 := hS2 κ hκ
      rw [none_of X hX hκ2, none_of Z hZ hκ2]
      cases MF.lookup κ <;> simp [hκ]
    · have hn : MF.lookup κ = none := lookup_none_of_not_mem_fst MF (fun hm => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm; exact hκ (hMFk x hx))
      rw [hn]
      cases X.lookup κ <;> cases Z.lookup κ <;> simp [hκ]

end Flip

theorem sbStretchFar_keys : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ sbStretchFar fs keys nodes, it.key ∈ leftTaken fs keys
  | [], _, _ => by simp [sbStretchFar]
  | f :: fs, keys, nodes => by
    unfold sbStretchFar leftTaken
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]; exact sbStretchFar_keys fs keys nodes
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      intro it hit
      cases hn : nodes.headD none with
      | none =>
        rw [hn] at hit; exact List.mem_cons_of_mem _ (sbStretchFar_keys fs keys.tail nodes.tail it hit)
      | some p =>
        rw [hn] at hit
        rcases List.mem_append.mp hit with h' | h'
        · exact List.mem_cons_of_mem _ (sbStretchFar_keys fs keys.tail nodes.tail it h')
        · simp only [List.mem_singleton] at h'; rw [h']; exact List.mem_cons_self

theorem relabel_new {B : ℕ} {N : List ℕ} (hN : ∀ x ∈ N, x < 2 * B) {it : RItem} (h : B ≤ it.key) :
    relabel B N it = it := by
  unfold relabel
  rw [if_neg (fun hm => by have := hN _ hm; omega)]

section Same

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

theorem Record.sbPreMerge_getD₁ (hFS : SBFaceShape r d) :
    (r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) := by
  have h₁ : r.sbI₁ d < (r.sbRrE d ops).faces.length := by rw [Record.sbRrE_faces, List.length_map]; exact hFS.i₁_lt
  show ((((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD (r.sbI₁ d) _) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hFS.ne.symm, List.getElem?_set_self h₁]; rfl

theorem Record.sbPreMerge_getD₂ (hFS : SBFaceShape r d) :
    (r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₂ d) ([], [], 0)).1, [r.sbRead₂ d], (r.sbPr₄ d ops).contentOf 1) := by
  have h₂ : r.sbI₂ d < ((r.sbRrE d ops).faces.set (r.sbI₁ d)
      ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0)).length := by
    rw [List.length_set, Record.sbRrE_faces, List.length_map]; exact hFS.i₂_lt
  show ((((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD (r.sbI₂ d) _) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self h₂]; rfl

theorem Record.sbPreMerge_getD_O {f : ℕ} (h₁ : f ≠ r.sbI₁ d) (h₂ : f ≠ r.sbI₂ d) :
    (r.sbPreMerge d ops).faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0) := by
  show ((((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD f _) = _
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h₂),
    List.getElem?_set_ne (Ne.symm h₁)]
  rw [List.getD_eq_getElem?_getD]

/-- **A record with the trees, the readings and the contents of `Record.sbPreFlip` has its diagram.** -/
theorem Record.sbPreFlip_same {Cat : PlusCatalogue P} (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hFS : SBFaceShape r d)
    {s : Record} (hshape : s = { r.sbRrE d ops with vertexTrees := s.vertexTrees, faces := s.faces })
    (hvt : s.vertexTrees = r.sbRrTrees d ++ (r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1))
    (hlen : s.faces.length = r.faces.length)
    (hr₁ : Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0)) =
      (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++
        ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)) ++ (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
    (hc₁ : Record.faceContent s (r.sbI₁ d) = (r.sbPr₄ d ops).contentOf 0)
    (hr₂ : Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) =
      (r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
        nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
    (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₄ d ops).contentOf 1)
    (hoth : ∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d →
      s.faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0))
    (hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d) :
    Record.SameDiagram Cat K s (r.sbPreFlip d ops) ∧
      (∀ f, Record.faceReading ((r.sbPreFlip d ops).faces.getD f ([], [], 0)) =
        Record.faceReading (s.faces.getD f ([], [], 0))) ∧
      (∀ f, Record.faceContent (r.sbPreFlip d ops) f = Record.faceContent s f) := by
  set S := r.sbNewKeys d with hS
  have hS2 : ∀ κ' ∈ S, 2 * r.sbKeyBound ≤ κ' := by
    intro κ' hκ'
    simp only [hS, Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
    rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
  have hN : ∀ x ∈ r.sbRrKeys d, x < 2 * r.sbKeyBound := by
    intro x hx
    unfold Record.sbRrKeys at hx
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hx
    have := sb_path_lt hI h κ hκ; omega
  have hold : ∀ it ∈ r.allItems, flipItem S ((relabel r.sbKeyBound (r.sbRrKeys d)) it) = (relabel r.sbKeyBound (r.sbRrKeys d)) it := fun it hit =>
    flipItem_of_not_mem (fun hm => by
      have h1 := hS2 _ hm
      have h2 := relabel_key_lt (B := r.sbKeyBound) (N := r.sbRrKeys d) (key_lt_of_allItems' hit)
      omega)
  have hTS : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ S := fun κ hκ => List.mem_cons_of_mem _ (hT κ hκ)
  have hm₁ : ∀ it ∈ r.sbY₁ d ++ r.sbRotO₁ d ++ r.sbLeftItems d, it ∈ r.allItems := by
    have e : Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRot₁ d ++ r.sbY₁ d :=
      Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₁_mem hFS)) hFS.q_mem
        (stretchItemsOf (r.sbParts d).I).length
    have inF : ∀ it ∈ Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)), it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨_, sbF₁_mem hFS, (faceReading_mem_iff _ _).mp hit⟩
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | hit
    · exact inF it (by rw [e]; exact List.mem_append_right _ hit)
    · exact inF it (by rw [e, Record.sbRot₁_split hI hFS hR.1]; exact List.mem_append_left _ (List.mem_append_left _ hit))
    · refine Record.sbJI_items_mem hI hFS hR.1 hR.2 it ?_
      unfold Record.sbLeftItems at hit
      obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
      exact List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hit⟩
  have hm₂ : ∀ it ∈ r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d, it ∈ r.allItems := by
    have e : Record.faceReading (r.faces.getD (r.sbI₂ d) ([], [], 0)) = r.sbRot₂ d ++ (r.sbRest₂ d ++ r.sbZ₂ d) :=
      Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₂_mem hFS)) hFS.p_mem
        (stretchItemsOf (r.sbParts d).J).length
    have inF : ∀ it ∈ Record.faceReading (r.faces.getD (r.sbI₂ d) ([], [], 0)), it ∈ r.allItems := fun it hit =>
      List.mem_flatMap.mpr ⟨_, sbF₂_mem hFS, (faceReading_mem_iff _ _).mp hit⟩
    intro it hit
    refine inF it ?_
    rw [e, Record.sbRot₂_split hI hFS hR.2]
    simp only [List.mem_append] at hit ⊢
    tauto
  have hside : ∀ c, (r.sbSide2b d c).map (relabel r.sbKeyBound (r.sbRrKeys d)) = r.sbSide2b d c := by
    intro c; unfold Record.sbSide2b
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p => simp only [List.map_cons, List.map_nil]; rw [relabel_new hN (by simp only; omega)]
  have hsideF : ∀ c, (r.sbSide2b d c).map (flipItem S) = r.sbSide2b d (!c) := by
    intro c; unfold Record.sbSide2b
    cases (r.sbParts d).sI.1 with
    | none => rfl
    | some p => simp [flipItem_of_mem (show 2 * r.sbKeyBound ∈ S from List.mem_cons_self)]
  have hfarRL : (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (relabel r.sbKeyBound (r.sbRrKeys d)) =
      sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
    conv_rhs => rw [← List.map_id (sbStretchFar _ _ _)]
    refine List.map_congr_left fun it hit => relabel_new hN ?_
    have := hS2 _ (hTS _ (sbStretchFar_keys _ _ _ it hit)); omega
  have hfarF : (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (flipItem S) =
      farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
    rw [← farCup_flip _ _ _ hTS, List.map_map]
    conv_rhs => rw [← List.map_id (farCup _ _ _)]
    exact List.map_congr_left fun it _ => flipItem_flipItem S it
  have hnearF : ((sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) =
      nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
    rw [← nearCup_flip (relabel r.sbKeyBound (r.sbRrKeys d)) (fun κ hκ b p => relabel_new hN (by have := hS2 κ hκ; simp only; omega)) _ _ _ hTS
      (fun g hg _ it hit => fun hm => by
        have h1 := hS2 _ hm
        have hit' : it ∈ r.allItems := Record.sbJI_items_mem hI hFS hR.1 hR.2 it (List.mem_flatMap.mpr ⟨g, hg, hit⟩)
        have h2 := relabel_key_lt (B := r.sbKeyBound) (N := r.sbRrKeys d) (key_lt_of_allItems' hit')
        omega), List.map_map]
    conv_rhs => rw [← List.map_id (nearCup _ _ _ _)]
    exact List.map_congr_left fun it _ => flipItem_flipItem S it
  have hpm : (r.sbPreMerge d ops).faces.length = r.faces.length := by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).length = _
    rw [List.length_set, List.length_set, Record.sbRrE_faces, List.length_map]
  have hgetF : ∀ f, (r.sbPreFlip d ops).faces.getD f ([], [], 0) =
      Record.flipFace S ((r.sbPreMerge d ops).faces.getD f ([], [], 0)) := by
    intro f
    show ((r.sbPreMerge d ops).faces.map _).getD f _ = _
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (r.sbPreMerge d ops).faces[f]? <;> rfl
  have hreadFlip : ∀ g, Record.faceReading (Record.flipFace S g) = (Record.faceReading g).map (flipItem S) := by
    intro g; simp [Record.flipFace, Record.faceReading, List.map_flatten, List.map_reverse]
  have hc' : ∀ f, Record.faceContent (r.sbPreFlip d ops) f = Record.faceContent s f := by
    intro f
    unfold Record.faceContent
    rw [hgetF]
    by_cases h₁ : f = r.sbI₁ d
    · subst h₁; rw [Record.sbPreMerge_getD₁ ops hFS]; exact hc₁.symm
    · by_cases h₂ : f = r.sbI₂ d
      · subst h₂; rw [Record.sbPreMerge_getD₂ ops hFS]; exact hc₂.symm
      · rw [Record.sbPreMerge_getD_O ops h₁ h₂, hoth f h₁ h₂]; rfl
  have hr' : ∀ f, Record.faceReading ((r.sbPreFlip d ops).faces.getD f ([], [], 0)) =
      Record.faceReading (s.faces.getD f ([], [], 0)) := by
    intro f
    rw [hgetF, hreadFlip]
    by_cases h₁ : f = r.sbI₁ d
    · subst h₁
      rw [Record.sbPreMerge_getD₁ ops hFS, faceReading_single, hr₁]
      have hYF : ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) = (r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]
        exact List.map_congr_left fun it hit => hold it (hm₁ it (List.mem_append_left _ hit))
      have hLF : ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) = (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
        rw [List.map_map]
        exact List.map_congr_left fun it hit => hold it (hm₁ it (List.mem_append_right _ hit))
      calc (r.sbRead₁ d).map (flipItem S) =
          ((sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) ++
            (((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) ++
              ((r.sbSide2b d false).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S)) ++ ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) := by
            unfold Record.sbRead₁; simp only [List.map_append, List.append_assoc]
        _ = _ := by rw [hfarRL, hfarF, hside, hsideF, hYF, hLF]; rfl
    · by_cases h₂ : f = r.sbI₂ d
      · subst h₂
        rw [Record.sbPreMerge_getD₂ ops hFS, faceReading_single, hr₂]
        have hRF' : ((r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) =
            (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
          rw [List.map_map]
          exact List.map_congr_left fun it hit => hold it (hm₂ it hit)
        calc (r.sbRead₂ d).map (flipItem S) = ((r.sbSide2b d true).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) ++
            ((r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) ++
            ((sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map (relabel r.sbKeyBound (r.sbRrKeys d))).map (flipItem S) := by
              unfold Record.sbRead₂; simp only [List.map_append, List.append_assoc]
          _ = _ := by rw [hside, hsideF, hRF', hnearF]; rfl
      · rw [Record.sbPreMerge_getD_O ops h₁ h₂, hoth f h₁ h₂]
        by_cases hf : f < r.faces.length
        · rw [Record.sbRrE_getD ops hf, faceReading_mapItems, List.map_map]
          refine List.map_congr_left fun it hit => hold it ?_
          exact List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _,
            (faceReading_mem_iff _ _).mp hit⟩
        · rw [List.getD_eq_default _ _ (by rw [Record.sbRrE_faces, List.length_map]; omega)]
          simp [Record.faceReading]
  
  refine ⟨Record.sameDiagram_of_faces (by rw [hshape]; rfl) (by rw [hshape]; rfl)
    (by show _ = s.vertexTrees; rw [hvt]; rfl) (by rw [hshape]; rfl)
    (by show ((r.sbPreMerge d ops).faces.map _).length = _; rw [List.length_map, hpm, hlen]) hc' hr', hr', hc'⟩

end Same

end SymPlGH.Paper.Section14Record
