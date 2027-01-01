module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvEntries
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWReading
public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop
public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved
public import SymPlGH.Paper.Section14RecordNormRecGaps

/-!
# The items of the leaf's tree lie in the white corner of the leaf (Lemma 14.9(b), proof of Lemma 14.23)

The leaf `u` of a shaded doubled leaf has two corners: its black corner in the bigon, at which its tree is rooted, and
its white corner in the face `W`. So the legs of the tree of `u` are the legs of the white corner (`UInv.items`), which
the entry of `L d` in `W` reads after the items of the stretch on the edge of `L d` (`face_endAt_two`). The legs of
the trees are distinct, so every item of the tree of `u` is an item of that entry (`sl_leaf_items_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Lists -/

theorem eq_of_mem_flatMap_nodup_sl {α β : Type} (g : α → List β) :
    ∀ (l : List α), (l.flatMap g).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ {x : β}, x ∈ g a → x ∈ g b → a = b
  | [], _, _, _, ha, _, _, _, _ => by simp at ha
  | c :: l, hn, a, b, ha, hb, x, hxa, hxb => by
    rw [List.flatMap_cons] at hn
    have hd := List.nodup_append.mp hn
    rcases List.mem_cons.mp ha with h1 | h1 <;> rcases List.mem_cons.mp hb with h2 | h2
    · rw [h1, h2]
    · exact absurd rfl (hd.2.2 _ (h1 ▸ hxa) _ (List.mem_flatMap.mpr ⟨b, h2, hxb⟩))
    · exact absurd rfl (hd.2.2 _ (h2 ▸ hxb) _ (List.mem_flatMap.mpr ⟨a, h1, hxa⟩))
    · exact eq_of_mem_flatMap_nodup_sl g l hd.2.1 h1 h2 hxa hxb

/-- Any rotation of a list is a rotation of a given rotation of it. -/
theorem rotate_reach_sl {α : Type} (l : List α) (a b : ℕ) : ∃ j, l.rotate b = (l.rotate a).rotate j := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0; subst h0; exact ⟨0, by simp⟩
  refine ⟨b + (l.length - a % l.length), ?_⟩
  rw [List.rotate_rotate, ← List.rotate_mod l (a + _), ← List.rotate_mod l b]
  congr 1
  have hdm := Nat.div_add_mod a l.length
  have hlt := Nat.mod_lt a hpos
  have e : a + (b + (l.length - a % l.length)) = b + l.length * (a / l.length + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e, Nat.add_mul_mod_self_left]

/-- **Enumerated darts of a list of numbers below the count**, the list rotated. -/
theorem dartsOf_rotate_sl {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l : List ℕ) (hl : ∀ i ∈ l, i < m) (k : ℕ) :
    dartsOf e (l.rotate k) = (dartsOf e l).rotate k := by
  have hinj : Function.Injective (fun x : Dt => (e x).val) := fun a b h => e.injective (Fin.ext h)
  apply List.map_injective_iff.mpr hinj
  rw [dartsOf_val_norm e _ (fun i hi => hl i (List.mem_rotate.mp hi)), List.map_rotate, dartsOf_val_norm e l hl]

theorem dartsOf_append_sl {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (l l' : List ℕ) :
    dartsOf e (l ++ l') = dartsOf e l ++ dartsOf e l' := by
  simp [dartsOf, List.filterMap_append]

theorem dartsOf_singleton_sl {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (z : Dt) : dartsOf e [(e z).val] = [z] := by
  simp [dartsOf]

/-- Two steps of a permutation of order two at a point: its cycle is the point and its image. -/
theorem sameCycle_two_sl {Dt : Type} [Fintype Dt] [DecidableEq Dt] {p : Equiv.Perm Dt} {y z : Dt}
    (h2 : p (p y) = y) (h : p.SameCycle y z) : z = y ∨ z = p y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  subst hk
  have key : ∀ k : ℕ, (p ^ k) y = y ∨ (p ^ k) y = p y := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with e | e
      · rw [e]; exact Or.inr rfl
      · rw [e, h2]; exact Or.inl rfl
  exact key k

section Walk

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **Every face of the record is matched with a face of the state.** -/
theorem face_match_of_denotes {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∃ (ds : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd := by
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀, -, hom⟩, ws, -, hF⟩, -⟩ := hd
  rw [hfaces] at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨ds₀, _, _, hom⟩
  · obtain ⟨w, -, hR⟩ := exists_forall₂_left_of_mem hF.flip f hf |>.imp fun w h => h
    exact ⟨w.ds, w.R, _, hR⟩

/-- **The legs of the trees of the record are distinct.** -/
theorem rtrees_legs_nodup {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) :
    (r.rtrees.flatMap fun t => readingLegs r.program nm t.ritems).Nodup := by
  have hl := hd.2.2.2.2.1
  have hn : ((r.ctrees nm).flatMap CTree.legs).Nodup := hl.nodup_iff.mp hu.legs_nodup
  have hc : r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
    simp [Record.ctrees, Record.rtrees, List.map_flatMap, Function.comp_def]
  rw [hc, List.flatMap_map] at hn
  have e : (r.rtrees.flatMap fun t => (t.toCTree r.program nm).legs) =
      r.rtrees.flatMap fun t => readingLegs r.program nm t.ritems :=
    List.flatMap_congr fun t ht => RTree.legs_toCTree _ _ t (hI.fit t ht)
  rw [e] at hn
  exact hn

end Walk

section Leaf

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **Every item of the tree of the leaf is an item of the entry of `L d` in `W`**, away from the final digon: the
tree of the vertex entry that the move finds at the dart `d`. -/
theorem sl_leaf_items_entry {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r) {d : ℕ}
    (ha : Applies r .shadedLeaf d) (hFS : SLFaceShape r d) :
    ∀ it ∈ (r.vertexTrees.getD (r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 d))
      (0, .equality .nil)).2.ritems, it ∈ (r.slEn d).getLastD [] := by
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  subst hyd
  set leaf := (r.vertexTrees.getD (r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (e y).val))
      (0, .equality .nil)) with hleaf
  obtain ⟨hlt, v, hv, hyv, -, hm⟩ := sb_findIdx_spec hd hu y
  rw [← hleaf] at hm
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hLL : st.S.left (st.S.left y) = y := hy.1.second_to_first
  -- the corners of the leaf
  have hbL : st.black (st.S.left y) = true := by
    show st.C.faceColour (st.S.left (st.S.left y)) = true
    rw [hLL]; exact hcol
  have hwR : st.C.faceColour (st.S.right y) = false := by rw [st.C.colourAcrossEdge, hcol]; rfl
  have hby : st.black y = false := by
    show st.C.faceColour (st.S.left y) = false
    have : SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) = st.S.left y := by
      show st.S.left (st.S.right (st.S.right y)) = st.S.left y
      rw [hpair]
    rw [← this, show SymPlGH.Decision.Even.Open.facePerm st.S (st.S.right y) =
      (st.S.left * st.S.right) (st.S.right y) from rfl, st.C.colourAtFace]
    exact hwR
  have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
    hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have hds : ∀ z ∈ v.ds, z = y ∨ z = st.S.left y := by
    intro z hz
    have hs := Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem hyv (List.mem_cons_of_mem _ hz))
    exact sameCycle_two_sl hLL hs
  -- the legs of the tree of the leaf are legs of the white corner at `y`
  have hlegs : ∀ ℓ ∈ (leaf.2.toCTree r.program nm).legs, Sum.inl ℓ ∈ st.seg y := by
    intro ℓ hℓ
    have hag := hm.1.1
    rw [CTree.legs_eq_items, ← hag, hu.items v hv] at hℓ
    obtain ⟨x, hx, hxl⟩ := List.mem_filterMap.mp hℓ
    obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    have hxl' : x = Sum.inl ℓ := by
      rcases x with x | x
      · simp only [Sum.getLeft?_inl, Option.some.injEq] at hxl; rw [hxl]
      · simp at hxl
    subst hxl'
    rcases hds z hz with rfl | rfl
    · unfold OState.cornerItems at hxc
      rw [hby] at hxc
      exact hxc
    · unfold OState.cornerItems at hxc
      rw [hbL] at hxc
      simp at hxc
  -- the entry of `L d` reads the white corner at `y`
  obtain ⟨M, hM0, hM⟩ := hFS.ends
  obtain ⟨ds₀, R₀, rd₀, hfm⟩ := face_match_of_denotes hd hFS.W_mem
  have hWlt : ∀ i ∈ (r.slW (e y).val).1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 _ hFS.W_mem i hi
  have hRd : (e (st.S.right y)).val = r.graph.R (e y).val := eR y
  have hLd : (e (st.S.left y)).val = r.graph.L (e y).val := eL y
  have hW : ∃ j, dartsOf e M ++ [st.S.right y, st.S.left y] = ds₀.rotate j := by
    obtain ⟨-, j₀, -, hds₀, -⟩ := hfm
    have h1 : dartsOf e (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).1 =
        dartsOf e M ++ [st.S.right y, st.S.left y] := by
      rw [hM, dartsOf_append_sl, ← hRd, ← hLd, show [(e (st.S.right y)).val, (e (st.S.left y)).val] =
        [(e (st.S.right y)).val] ++ [(e (st.S.left y)).val] from rfl, dartsOf_append_sl, dartsOf_singleton_sl,
        dartsOf_singleton_sl]
      rfl
    have h2 : dartsOf e (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).1 =
        (dartsOf e (r.slW (e y).val).1).rotate ((r.slW (e y).val).1.idxOf (r.graph.L (e y).val) + 1) :=
      dartsOf_rotate_sl e _ hWlt _
    obtain ⟨j, hj⟩ := rotate_reach_sl (dartsOf e (r.slW (e y).val).1) j₀
      ((r.slW (e y).val).1.idxOf (r.graph.L (e y).val) + 1)
    refine ⟨j, ?_⟩
    rw [← h1, h2, hj, ← hds₀]
  have hMne : dartsOf e M ≠ [] := by
    intro h
    have hl : (dartsOf e M).length = M.length := by
      have hMlt : ∀ i ∈ M, i < r.graph.count := fun i hi => hWlt i (by
        have : i ∈ (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).1 := by rw [hM]; simp [hi]
        exact List.mem_rotate.mp this)
      rw [← dartsOf_val_norm e M hMlt, List.length_map]
      rw [dartsOf_val_norm e M hMlt]
    rw [h] at hl
    exact hM0 (List.length_eq_zero_iff.mp hl.symm)
  obtain ⟨-, -, -, hentA, -, -, -, -, -⟩ := face_endAt_two hd hI hFS.W_mem hfm hMne hW
  have hgW : r.faces.getD (faceOf r (e (st.S.left y)).val) ([], [], 0) = r.slW (e y).val := by
    rw [hLd]; rfl
  rw [hgW, hLd] at hentA
  have hEn : (endAt r.program (r.slW (e y).val) (r.graph.L (e y).val)).2.1 = r.slEn (e y).val := rfl
  rw [hEn] at hentA
  have hentry : st.deco.entry (st.S.left y) (st.S.right y) =
      (st.deco.fringeLegs (st.S.right (st.S.left y))).map Sum.inl ++ st.seg y := by
    show _ ++ st.seg (st.S.right (st.S.right y)) = _
    rw [hpair]; rfl
  rw [hentry] at hentA
  -- the item
  have nd := rtrees_legs_nodup hd hu hI
  have hleafT : leaf.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map.mpr ⟨leaf, getD_mem_face _ _ _ hlt, rfl⟩)
  intro it hit
  obtain ⟨-, hnode⟩ := RTree.mem_ritems leaf.2 (hI.treesBelow _ hleafT) it hit
  have hw := hI.wordsNonempty _ hnode
  have hpos : 0 < (r.program.word it.node).length := List.length_pos_of_ne_nil hw
  set ℓ := nm it.key it.sideCode 0 with hℓ
  have hℓit : ℓ ∈ it.legs r.program nm := by
    unfold RItem.legs names
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, by simp [hℓ]⟩
  have hℓT : ℓ ∈ readingLegs r.program nm leaf.2.ritems := List.mem_flatMap.mpr ⟨it, hit, hℓit⟩
  have hseg : Sum.inl ℓ ∈ st.seg y := hlegs ℓ (by rw [RTree.legs_toCTree _ _ _ (hI.fit _ hleafT)]; exact hℓT)
  have hin : (Sum.inl ℓ : SymPlGH.Decision.Even.Open.Item) ∈
      (readingLegs r.program nm ((r.slEn (e y).val).getLastD [])).map Sum.inl := by
    rw [← hentA]; exact List.mem_append_right _ hseg
  obtain ⟨ℓ', hℓ', hℓe⟩ := List.mem_map.mp hin
  cases hℓe
  obtain ⟨it₂, hit₂, hℓ₂⟩ := List.mem_flatMap.mp hℓ'
  -- the item of the entry is an item of a tree, the same tree and the same item
  have hall : it₂ ∈ r.allItems := by
    obtain ⟨e₀, he₀, hx⟩ := getLastD_mem_sub hit₂
    exact List.mem_flatMap.mpr ⟨_, hFS.W_mem, List.mem_flatten.mpr ⟨e₀, List.mem_rotate.mp he₀, hx⟩⟩
  obtain ⟨t₂, ht₂, hit₂t⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it₂ hall)
  have hT : leaf.2 = t₂ := eq_of_mem_flatMap_nodup_sl (fun t => readingLegs r.program nm t.ritems) _ nd hleafT ht₂
    hℓT (List.mem_flatMap.mpr ⟨it₂, hit₂t, hℓ₂⟩)
  subst hT
  have ndT : (leaf.2.ritems.flatMap (RItem.legs r.program nm)).Nodup :=
    (List.nodup_flatMap.mp nd).1 _ hleafT
  have : it = it₂ := eq_of_mem_flatMap_nodup_sl (RItem.legs r.program nm) _ ndT hit hit₂t hℓit hℓ₂
  rw [this]; exact hit₂

end Leaf

end SymPlGH.Paper.Section14Record
