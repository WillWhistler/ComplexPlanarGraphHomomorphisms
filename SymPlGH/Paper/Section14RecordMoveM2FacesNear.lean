module

public import SymPlGH.Paper.Section14RecordMoveM2FacesTx
public import SymPlGH.Paper.Section14RecordMoveM2FacesKeep

/-!
# The entries read at the corners of a neighbour (Lemma 14.8)

An entry of a face of the record whose white corner is a corner of a vertex reads, after the items of its stretch,
items of the tree of that vertex, with the legs of the contents of the corner (`M2Run.entry_at_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}


section Cycle

variable {E : Type} {p : Equiv.Perm E}

theorem IsCycleList.consec {A B : List E} {x y : E} (h : IsCycleList p (A ++ x :: y :: B)) : p x = y := by
  have h1 := h.2.2 A.length (by simp)
  have hlt : A.length + 1 < (A ++ x :: y :: B).length := by simp
  simp only [Nat.mod_eq_of_lt hlt] at h1
  simpa [List.getElem_append_right] using h1

theorem IsCycleList.wrap {A : List E} {x y : E} (h : IsCycleList p (x :: (A ++ [y]))) : p y = x := by
  have h1 := h.2.2 (A.length + 1) (by simp)
  have he : (A.length + 1 + 1) % (x :: (A ++ [y])).length = 0 := by simp
  simp only [he] at h1
  simpa [List.getElem_append_right] using h1

/-- **The corners of a cycle from `a`**: the second is `p a`, the one after it `p (p a)`, the last `p⁻¹ a`, and the
one before the last is sent to it. -/
theorem IsCycleList.contour {a : E} {ds : List E} (h : IsCycleList p (a :: ds)) (hne : p a ≠ a) :
    ∃ rest, ds = p a :: rest ∧ (∀ h₂ rest', rest = h₂ :: rest' → p (p a) = h₂) ∧
      ∃ pre, ds = pre ++ [p⁻¹ a] ∧ ∀ pre' g, pre = pre' ++ [g] → p g = p⁻¹ a := by
  cases ds with
  | nil =>
    have h1 := h.2.2 0 (by simp)
    simp at h1
    exact absurd h1 hne
  | cons b rest =>
    have hb : p a = b := IsCycleList.consec (A := []) (B := rest) h
    refine ⟨rest, by rw [hb], fun h₂ rest' hr => ?_, ?_⟩
    · subst hr
      rw [hb]
      exact IsCycleList.consec (A := [a]) (B := rest') h
    · obtain ⟨pre, g, hpg⟩ : ∃ pre g, b :: rest = pre ++ [g] := by
        rcases List.eq_nil_or_concat (b :: rest) with h' | ⟨L, g, h'⟩
        · simp at h'
        · exact ⟨L, g, by simpa using h'⟩
      have hg : p g = a := by rw [hpg] at h; exact IsCycleList.wrap h
      have hg' : g = p⁻¹ a := by rw [← hg]; simp
      refine ⟨pre, by rw [hpg, hg'], fun pre' g' hpre => ?_⟩
      rw [hpg, hpre] at h
      rw [← hg']
      exact IsCycleList.consec (A := a :: pre') (B := []) (by simpa using h)

end Cycle

/-- The legs of a stretch are the legs of the fringe of the state on its edge. -/
theorem M2Run.stretch_legs (hI : RunInvCore K r) (R : M2Run Kt K letters decs PM r nm d st) (w : Dt) :
    readingLegs r.program nm (r.stretchItems (r.graph.R (R.e w).val)) = st.deco.fringeLegs (st.S.right w) := by
  have eR : r.graph.R (R.e w).val = (R.e (st.S.right w)).val := (R.hR w).symm
  rw [eR, stretchItems_eq, readingLegs_intervalItems r.program nm _
    (fun g hg => hI.fit _ (stretchOf_mem_rtrees r _ g hg))]
  exact (fringeLegs_of_matches r.program nm (R.hFr (st.S.right w))).symm

/-- **The entry of a dart whose white corner is a corner of a vertex**: after the items of its stretch it reads
items of the tree of the vertex, with the legs of the contents of the corner. -/
theorem M2Run.entry_at_corner (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt}
    (hw : (R.e w).val ∈ f.1) {v : VRec Dt} (hv : v ∈ st.verts)
    (hcv : st.S.right ((facePerm st.S)⁻¹ w) ∈ v.ds) (hwhite : st.black (st.S.right ((facePerm st.S)⁻¹ w)) = false)
    {tr : RTree} (hA : CTree.Agrees Kt (st.C.shore v.root) v.tree (tr.toCTree r.program nm)) (htr : tr ∈ r.rtrees) :
    readingLegs r.program nm ((faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length) =
        itemLegs (st.seg (st.S.right ((facePerm st.S)⁻¹ w))) ∧
      ∀ it ∈ (faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length, it ∈ tr.ritems := by
  obtain ⟨hN, -, hlen⟩ := hI.facesNodup
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hN).1 f hf
  obtain ⟨hTnd, hTL, hTw⟩ := treeItems_facts hu hI hD
  set c := st.S.right ((facePerm st.S)⁻¹ w) with hc
  have e₁ := R.old_entry hu hI hf hw
  have l₁ := congrArg itemLegs e₁
  rw [itemLegs_map_inl, itemLegs_entry] at l₁
  have hpre := entry_starts hI.entriesStart hf hw hnd (hlen f hf)
  have hsplit : faceItems f (R.e w).val = r.stretchItems (r.graph.R (R.e w).val) ++
      (faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.drop_left]
  have hlegs : readingLegs r.program nm ((faceItems f (R.e w).val).drop
      (r.stretchItems (r.graph.R (R.e w).val)).length) = itemLegs (st.seg c) := by
    have h2 : readingLegs r.program nm (faceItems f (R.e w).val) =
        readingLegs r.program nm (r.stretchItems (r.graph.R (R.e w).val)) ++ readingLegs r.program nm
          ((faceItems f (R.e w).val).drop (r.stretchItems (r.graph.R (R.e w).val)).length) := by
      conv_lhs => rw [hsplit]
      exact readingLegs_app_fuse _ _ _ _
    rw [h2, R.stretch_legs hI w] at l₁
    exact (List.append_cancel_left l₁).symm
  refine ⟨hlegs, fun it hit => ?_⟩
  have hit₀ : it ∈ faceItems f (R.e w).val := List.mem_of_mem_drop hit
  have hall := mem_allItems hf hw hnd (hlen f hf) hit₀
  have hT : it ∈ r.treeItems := hI.itemsOfTrees _ hall
  have hn := List.mem_of_head? (head_legs_ne r.program nm it (hTw it hT).2)
  -- the first leg of the item is a leg of the corner `c`, so of the tree
  have hnD : nm it.key it.sideCode 0 ∈ itemLegs (st.seg c) := by
    rw [← hlegs]
    exact List.mem_flatMap.mpr ⟨it, hit, hn⟩
  have hnv : nm it.key it.sideCode 0 ∈ (tr.toCTree r.program nm).legs := by
    rw [← hA.legs, CTree.legs_eq_items, hu.items v hv]
    obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hnD
    refine List.mem_filterMap.mpr ⟨x, List.mem_flatten.mpr ⟨st.cornerItems c, List.mem_map_of_mem hcv, ?_⟩, hxn⟩
    unfold OState.cornerItems
    rw [if_neg (by rw [hwhite]; decide)]
    exact hx
  rw [← RTree.readingLegs_ritems_fit r.program nm tr (hI.fit tr htr)] at hnv
  obtain ⟨g, hg, hng⟩ := List.mem_flatMap.mp hnv
  have hgT : g ∈ r.treeItems := List.mem_flatMap.mpr ⟨tr, htr, hg⟩
  rw [mem_of_leg r.program nm hTnd hTL hT hgT hn hng]
  exact hg

end SymPlGH.Paper.Section14Record
