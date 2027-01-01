module

public import SymPlGH.Paper.Section14RecordSeedDenotesTrees

/-!
# The vertices, letters, legs and corners of the open state of the entrance (Lemma 14.21)

The trees of the record of `D₀`, read through the naming `entNaming`, match the root trees of the open state
(`entrance_verts`): at a site of half-degree at least two the tree of the record is the root tree, and at a site of
half-degree one it is the decoder, the root tree cleaned. The letters of the legs of the trees are the letters of the
state (`entrance_letters`), the readout leaves read the strings of their nodes (`entrance_readoutWords`), and the
legs and the corner names are those of the state (`entrance_legs`, `entrance_corners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {Kt : OpenKit} {EK : EntKit Kt} {vcp : PublicExteriorSite (seedGraph x) → VCoupon}

attribute [local irreducible] halfDegree siteBlacks

/-! ## Cleaned trees -/

theorem CTree.agrees_of_clean (Kt : OpenKit) (s : Bool) {T t : CTree} (h : T.clean = t) : CTree.Agrees Kt s T t :=
  ⟨by rw [← h, CTree.items_clean], by rw [← h, CTree.word_clean], fun p hp κ ℓ => by
    rw [← h, CTree.val_clean]; exact hp⟩

theorem CForest.ofList_ne_nil : ∀ {L : List CTree}, L ≠ [] → CForest.ofList L ≠ .nil
  | [], h => absurd rfl h
  | _ :: _, _ => fun h => CForest.noConfusion h

theorem CForest.collapse_cons_of_ne (t : CTree) {rest : CForest} (h : rest ≠ .nil) :
    (CForest.cons t rest).collapse = .copy (.cons t rest) := by
  cases rest with
  | nil => exact absurd rfl h
  | cons u rest => rfl

theorem CForest.clean_ofList_self : ∀ L : List CTree, (∀ t ∈ L, t.clean = t ∧ t.isEmptyCopy = false) →
    (CForest.ofList L).clean = CForest.ofList L
  | [], _ => rfl
  | t :: L, h => by
    have ht := h t List.mem_cons_self
    have hL := CForest.clean_ofList_self L fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [CForest.ofList, CForest.clean, ht.1, ht.2, hL, Bool.false_eq_true, ↓reduceIte]

theorem CForest.mergedF_ofList_refl : ∀ L : List CTree, (∀ t ∈ L, CTree.Merged t t) →
    CForest.MergedF (CForest.ofList L) (CForest.ofList L)
  | [], _ => .nil
  | t :: L, h => .cons t t _ _ (h t List.mem_cons_self) (CForest.mergedF_ofList_refl L fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem CTree.merged_strip_leaf (W : Word) (a b : List ℕ) (k : ℕ) (ha : a.length = W.length) (hb : b.length = W.length) :
    CTree.Merged (.strip W a b (.leaf k)) (.strip W a b (.leaf k)) := by
  have h := CTree.Merged.strip [(W, a, b)] (.leaf k) (.leaf k) (List.cons_ne_nil _ _)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact ⟨ha, hb⟩) (.leaf k)
  simpa [stackWord, stackA, stackB, stackOn] using h

/-! ## The tree of a site -/

variable (C x wt EK vcp)

/-- The tree of the record at a site, read in the diagram. -/
def recTree (v : PublicExteriorSite (seedGraph x)) : CTree :=
  (siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v)).toCTree (entranceAt C x wt).program
    (entNaming x EK vcp)

variable {C x wt EK vcp}

theorem siteDarts_cons2 (v : PublicExteriorSite (seedGraph x)) (hm : 2 ≤ halfDegree x v) :
    ∃ b c cs, siteDarts x v = b :: c :: cs := by
  have hl := length_siteDarts x v
  match h : siteDarts x v with
  | [] => rw [h] at hl; simp at hl; omega
  | [_] => rw [h] at hl; simp at hl; omega
  | b :: c :: cs => exact ⟨b, c, cs, rfl⟩

theorem siteDarts_one (v : PublicExteriorSite (seedGraph x)) (hm : halfDegree x v = 1) :
    ∃ b, siteDarts x v = [b] := by
  have hl := length_siteDarts x v
  match h : siteDarts x v with
  | [] => rw [h] at hl; simp at hl; omega
  | [b] => exact ⟨b, rfl⟩
  | _ :: _ :: _ => rw [h] at hl; simp at hl; omega

/-- **At a site of half-degree at least two the tree of the record is the root tree of the state.** -/
theorem recTree_ge (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x))
    (hm : 2 ≤ halfDegree x v) : recTree C x wt EK vcp v = (instSeedMap x).utree EK vcp (instCn x) v := by
  obtain ⟨b, c, cs, hbs⟩ := siteDarts_cons2 v hm
  have hlen : cs.length + 2 = halfDegree x v := by have := length_siteDarts x v; rw [hbs] at this; simpa using this
  have key : (((c :: cs).zipIdx 1).map fun p => RTree.crossing (siteOffset x v + p.2) (siteOffset x v + p.2) true
      (.corner (p.1 + 2))).map (fun t => t.toCTree (entranceAt C x wt).program (entNaming x EK vcp)) =
      (List.range ((instSeedMap x).half v - 1)).map fun i =>
        CTree.strip (WordNode.dualWord ((instSeedMap x).stripWord EK vcp v (i + 1)))
          ((instSeedMap x).stripA EK vcp v (i + 1)) ((instSeedMap x).stripB EK vcp v (i + 1))
          (.leaf (instCn x ((instSeedMap x).stripDart v (i + 1)))) := by
    rw [instSeedMap_half]
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range]
    have hi : i + 1 < halfDegree x v := by simp at h2; omega
    have := toCTree_crossing hT v (j := i + 1) (by omega) hi
    simp only [hbs, List.getElem_cons_succ] at this
    rw [show 1 + i = i + 1 by omega]
    exact this
  unfold recTree
  rw [hbs]
  simp only [siteTree]
  rw [show ∀ cs' : RForest, RTree.toCTree (entranceAt C x wt).program (entNaming x EK vcp) (.equality cs') =
    .copy (cs'.toCForest (entranceAt C x wt).program (entNaming x EK vcp)) from fun _ => rfl,
    RForest.toCForest_ofList, List.map_append, List.map_singleton, toCTree_readout hT v, key]
  rfl

/-- At a site of half-degree one the tree of the record is the decoder. -/
theorem recTree_one (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x))
    (hm : halfDegree x v = 1) :
    recTree C x wt EK vcp v = CTree.decoder (vcp v).dec ((instSeedMap x).decLegs Kt vcp v) := by
  obtain ⟨b, hb⟩ := siteDarts_one v hm
  unfold recTree
  rw [hb]
  exact toCTree_readout hT v

theorem utree_one (v : PublicExteriorSite (seedGraph x)) (hm : halfDegree x v = 1) :
    (instSeedMap x).utree EK vcp (instCn x) v =
      .copy (.cons (CTree.decoder (vcp v).dec ((instSeedMap x).decLegs Kt vcp v)) .nil) := by
  unfold SeedMap.utree
  rw [instSeedMap_half, hm]
  rfl

theorem utree_clean_ge (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x))
    (hm : 2 ≤ halfDegree x v) :
    ((instSeedMap x).utree EK vcp (instCn x) v).clean = (instSeedMap x).utree EK vcp (instCn x) v := by
  unfold SeedMap.utree
  rw [CTree.clean_copy, CForest.clean_ofList_self]
  · rw [instSeedMap_half]
    obtain ⟨k, hk⟩ : ∃ k, halfDegree x v - 1 = k + 1 := ⟨halfDegree x v - 2, by omega⟩
    rw [hk, List.range_succ_eq_map, List.map_cons, List.cons_append, CForest.ofList]
    exact CForest.collapse_cons_of_ne _ (CForest.ofList_ne_nil (by intro h; simpa using congrArg List.length h))
  · intro t ht
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
    rcases ht with ⟨i, hi, rfl⟩ | rfl
    · rw [instSeedMap_half] at hi
      have hw := hT.str_eq v (i + 1) (by omega) (by omega)
      have hne : ¬ (WordNode.dualWord ((instSeedMap x).stripWord EK vcp v (i + 1)) = [] ∧
          (instSeedMap x).stripA EK vcp v (i + 1) = [] ∧ (instSeedMap x).stripB EK vcp v (i + 1) = []) := by
        rw [hw]
        intro h
        simp [WordNode.dualWord] at h
      exact ⟨by rw [CTree.clean_strip _ hne]; rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **The tree of the record matches the root tree of the state.** -/
theorem matches_site (hT : EntranceTreeKit C x wt EK vcp) (s : Bool) (v : PublicExteriorSite (seedGraph x)) :
    CTree.Matches Kt s ((instSeedMap x).utree EK vcp (instCn x) v) (recTree C x wt EK vcp v) := by
  by_cases hm : halfDegree x v = 1
  · have hc : ((instSeedMap x).utree EK vcp (instCn x) v).clean = recTree C x wt EK vcp v := by
      rw [recTree_one hT v hm, utree_one v hm]; rfl
    refine ⟨CTree.agrees_of_clean Kt s hc, ?_⟩
    rw [hc, recTree_one hT v hm]
    exact .decoder _ _
  · have hm2 : 2 ≤ halfDegree x v := by have := halfDegree_pos x v; omega
    have hc : ((instSeedMap x).utree EK vcp (instCn x) v).clean = recTree C x wt EK vcp v := by
      rw [utree_clean_ge hT v hm2, recTree_ge hT v hm2]
    refine ⟨CTree.agrees_of_clean Kt s hc, ?_⟩
    rw [hc, recTree_ge hT v hm2]
    unfold SeedMap.utree
    refine .copy _ _ (CForest.mergedF_ofList_refl _ fun t ht => ?_)
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ht
    rcases ht with ⟨i, _, rfl⟩ | rfl
    · refine CTree.merged_strip_leaf _ _ _ _ ?_ ?_
      · rw [SeedMap.length_stripA, dualWord_length]
      · rw [SeedMap.length_stripB, dualWord_length]
    · exact .decoder _ _

theorem recTree_legs (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x)) :
    (recTree C x wt EK vcp v).legs = ((instSeedMap x).utree EK vcp (instCn x) v).legs :=
  ((matches_site hT false v).1.legs).symm

theorem recTree_leaves (hT : EntranceTreeKit C x wt EK vcp) (v : PublicExteriorSite (seedGraph x)) :
    (recTree C x wt EK vcp v).leaves = ((instSeedMap x).utree EK vcp (instCn x) v).leaves :=
  ((matches_site hT false v).1.leaves).symm

theorem recTree_word (hT : EntranceTreeKit C x wt EK vcp) (s : Bool) (v : PublicExteriorSite (seedGraph x)) :
    (recTree C x wt EK vcp v).word (Kt.strand s) = ((instSeedMap x).utree EK vcp (instCn x) v).word (Kt.strand s) :=
  ((matches_site hT s v).1.2.1).symm

/-! ## The parts of `Denotes` read on the trees -/

variable (K : RecordKit)

theorem seedSites_perm : (seedSites x).Perm (Finset.univ.toList : List (PublicExteriorSite (seedGraph x))) :=
  (List.perm_ext_iff_of_nodup (seedSites_nodup x) (Finset.nodup_toList _)).mpr fun v => by simp [mem_seedSites]

theorem entranceState_verts :
    (entranceState C x wt EK vcp K).verts = (Finset.univ.toList : List (PublicExteriorSite (seedGraph x))).map
      fun v => ⟨(instSeedMap x).root v, (instSeedMap x).rest v, (instSeedMap x).utree EK vcp (instCn x) v⟩ := rfl

theorem shore_siteRoot (v : PublicExteriorSite (seedGraph x)) :
    (dartCode x).shore.getD (siteRoot x v) false = shoreSide v := by
  rw [siteRoot_eq]
  simp only [dartCode]
  rw [getD_ofFn _ _ (iroot x v).isLt]
  have h := iroot_host x v
  show (publicBlockFaceHost (seedGraph x) (iroot x v)).isRight = _
  have e : publicBlockFaceHost (seedGraph x) (iroot x v) = v := h
  rw [e]
  cases v <;> rfl

/-- **The vertices of the state are those of the record.** -/
theorem entrance_verts (hT : EntranceTreeKit C x wt EK vcp) :
    ∃ vs : List (VRec (instSeedMap x).D), vs.Perm (entranceState C x wt EK vcp K).verts ∧
      List.Forall₂ (fun (v : VRec (instSeedMap x).D) (w : ℕ × RTree) => (sdart x v.root).val = w.1 ∧
        CTree.Matches Kt ((entranceState C x wt EK vcp K).C.shore v.root) v.tree
          (w.2.toCTree (entranceAt C x wt).program (entNaming x EK vcp))) vs (entranceAt C x wt).vertexTrees := by
  refine ⟨(seedSites x).map fun v => ⟨(instSeedMap x).root v, (instSeedMap x).rest v,
    (instSeedMap x).utree EK vcp (instCn x) v⟩, ?_, ?_⟩
  · rw [entranceState_verts]
    exact (seedSites_perm).map _
  · rw [entrance_vertexTrees, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun v _ => ⟨?_, matches_site hT _ v⟩
    rw [sdart_root, siteRoot_eq]

theorem mem_zip_map {α β : Type} (f : α → β) : ∀ (l : List α) (a : α × β), a ∈ l.zip (l.map f) → a.2 = f a.1
  | [], _, h => by simp at h
  | b :: l, a, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_map f l a h

/-- **The letters of the legs of the trees are the letters of the state.** -/
theorem entrance_letters (hT : EntranceTreeKit C x wt EK vcp) :
    ∀ t ∈ (entranceAt C x wt).strandTrees (entNaming x EK vcp), ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)),
      (entranceState C x wt EK vcp K).ltr a.1 = a.2 := by
  intro t ht a ha
  simp only [Record.strandTrees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
    List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨v, _, rfl⟩ := ht
  rw [entrance_graph, shore_siteRoot] at ha
  change a ∈ (recTree C x wt EK vcp v).legs.zip ((recTree C x wt EK vcp v).word (Kt.strand (shoreSide v))) at ha
  rw [recTree_legs hT, recTree_word hT, ← instSeedMap_shore, SeedMap.utree_word] at ha
  exact (mem_zip_map _ _ a ha).symm

theorem RForest.readoutLeaves_ofList : ∀ L : List RTree,
    (RForest.ofList L).readoutLeaves = L.flatMap RTree.readoutLeaves
  | [] => rfl
  | t :: L => by simp [RForest.ofList, RForest.readoutLeaves, RForest.readoutLeaves_ofList L]

theorem siteTree_readoutLeaves (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).readoutLeaves = [(o, k, o, 0)] := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | b :: c :: cs =>
    simp [siteTree, RTree.readoutLeaves, RForest.readoutLeaves_ofList]
    all_goals (intro t a b _ h; subst h; rfl)

/-- **The readout leaves read the strings of their nodes.** -/
theorem entrance_readoutWords (hT : EntranceTreeKit C x wt EK vcp) :
    ∀ t ∈ (entranceAt C x wt).rtrees, ∀ o ∈ t.readoutLeaves,
      (names (entNaming x EK vcp) o.1 readSide 0 ((entranceAt C x wt).program.word o.2.2.1).length).map
        (entranceState C x wt EK vcp K).ltr = (entranceAt C x wt).program.word o.2.2.1 := by
  intro t ht o ho
  simp only [Record.rtrees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
    List.map_map, List.mem_map, Function.comp] at ht
  obtain ⟨v, _, rfl⟩ := ht
  rw [siteTree_readoutLeaves, List.mem_singleton] at ho
  subst ho
  simp only [word_site_readout]
  have e := entNaming_at x EK vcp v (j := 0) (by unfold nodesPerSite; omega) readSide 0
  rw [Nat.add_zero] at e
  simp only [names, List.length_singleton, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, e, nameAt,
    if_pos rfl]
  show [(instSeedMap x).ltr EK vcp ((instSeedMap x).nm ((instSeedMap x).root v) 0)] = _
  rw [SeedMap.ltr_nm]
  unfold SeedMap.letterAt
  rw [if_pos (show ((instSeedMap x).root v).2.val = 0 from rfl)]
  show [(Kt.decWord ((instSeedMap x).shore v) (vcp v).dec).getD 0 default] = _
  rw [instSeedMap_shore, hT.dec_eq v]
  rfl

/-- **The legs of the state are the legs of the trees.** -/
theorem entrance_legs (hT : EntranceTreeKit C x wt EK vcp) :
    (entranceState C x wt EK vcp K).legs.Perm (((entranceAt C x wt).ctrees (entNaming x EK vcp)).flatMap CTree.legs) := by
  simp only [Record.ctrees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil, List.map_map,
    List.flatMap_map]
  change ((Finset.univ.toList : List (PublicExteriorSite (seedGraph x))).flatMap fun v =>
    ((instSeedMap x).utree EK vcp (instCn x) v).legs).Perm ((seedSites x).flatMap fun v => (recTree C x wt EK vcp v).legs)
  simp only [recTree_legs hT]
  exact (seedSites_perm.flatMap_right _).symm

/-- **The corners of the state are the corner leaves and the root corners.** -/
theorem entrance_corners (hT : EntranceTreeKit C x wt EK vcp) :
    (entranceState C x wt EK vcp K).corners.Perm (((entranceAt C x wt).ctrees (entNaming x EK vcp)).flatMap
      CTree.leaves ++ (entranceState C x wt EK vcp K).verts.map fun v => (entranceState C x wt EK vcp K).cname v.root) := by
  have h1 := (instSeedMap x).ucorners_perm (cn := instCn x) (instSeedMap_ugood x) (instCn_naming x).inj
  have hA : ((seedSites x).flatMap fun v => (recTree C x wt EK vcp v).leaves).Perm
      ((instSeedMap x).uleafNames (instCn x)) := by
    simp only [recTree_leaves hT, SeedMap.uleafNames, SeedMap.utree_leaves]
    exact seedSites_perm.flatMap_right _
  have hB : ((entranceAt C x wt).ctrees (entNaming x EK vcp)).flatMap CTree.leaves =
      (seedSites x).flatMap fun v => (recTree C x wt EK vcp v).leaves := by
    simp only [Record.ctrees, entrance_vertexTrees, entrance_stretches, List.flatMap_nil, List.append_nil,
      List.map_map, List.flatMap_map]
    rfl
  have hC : ((entranceState C x wt EK vcp K).verts.map fun v => (entranceState C x wt EK vcp K).cname v.root) =
      (instSeedMap x).urootNames (instCn x) := by
    rw [entranceState_verts, List.map_map]
    rfl
  rw [hB, hC]
  exact h1.trans (List.perm_append_comm.trans (hA.symm.append_right _))

end Instance

end SymPlGH.Paper.Section14Record
