module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondRec
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv

/-!
# The unshaded bigon on records: the face beyond after the merge, from the state (Theorem 14.10)

The inner face beyond the stem of the deleted `P` matches the cleaned state after the merge
(`merge_beyond_inner`), when the record reads it, before the merge, as `U`, the second sides of the stack and `V`, and
after the merge as `U`, the first side of the root strip and `V`, the entries away from the dart of `P` keep their
legs, the entry of `P` trades the second sides for the first side, and the new content is the old one closed against
the old map of the disk. The state facts of `merge_beyond_face` (legs of no ghost, distinct legs, the reading split,
the darts by rank) are proved here.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- The legs of the cleaned fringe trees are legs of the fringe trees. -/
theorem fringeClean_legs_sup : ∀ (fs : List (Bool × CTree)), ∀ n ∈ (fringeClean fs).flatMap (fun f => f.2.legs),
    n ∈ fs.flatMap (fun f => f.2.legs)
  | [], n, hn => by simp [fringeClean] at hn
  | f :: fs, n, hn => by
    simp only [fringeClean] at hn
    split at hn
    · exact List.mem_append_right _ (fringeClean_legs_sup fs n hn)
    · rw [List.flatMap_cons, List.mem_append] at hn
      rcases hn with hn | hn
      · exact List.mem_append_left _ ((CTree.legs_perm_gclean f.2).symm.subset (List.mem_append_left _ hn))
      · exact List.mem_append_right _ (fringeClean_legs_sup fs n hn)

/-- **A leg of the cleaned reading is a leg of the reading.** -/
theorem canonBase_reading_sup (t : OState D) (L : List D) :
    ∀ n ∈ itemLegs (t.canonBase.deco.reading L), n ∈ itemLegs (t.deco.reading L) := by
  have hent : ∀ w w' : D, ∀ n ∈ itemLegs (t.canonBase.deco.entry w w'), n ∈ itemLegs (t.deco.entry w w') := by
    intro w w' n hn
    simp only [Deco.entry, SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
    rcases hn with hn | hn
    · left
      show n ∈ (t.fringes (t.S.right w)).flatMap (fun f => f.2.legs)
      have hn' : n ∈ (t.canonBase.fringes (t.S.right w)).flatMap (fun f => f.2.legs) := hn
      by_cases hb : t.S.right w ∈ t.blacks.flatten
      · have hf : t.canonBase.fringes (t.S.right w) = fringeClean (t.fringes (t.S.right w)) := if_pos hb
        rw [hf] at hn'
        exact fringeClean_legs_sup _ n hn'
      · have hf : t.canonBase.fringes (t.S.right w) = t.fringes (t.S.right w) := if_neg hb
        rwa [hf] at hn'
    · right
      have hn' : n ∈ itemLegs ((t.seg (t.S.right w')).filter (ghostKeep t.ghostLegsAll)) := hn
      unfold itemLegs at hn' ⊢
      obtain ⟨x, hx, hxn⟩ := List.mem_filterMap.mp hn'
      exact List.mem_filterMap.mpr ⟨x, List.mem_of_mem_filter hx, hxn⟩
  have hchain : ∀ (p : D) (L : List D), ∀ n ∈ itemLegs (t.canonBase.deco.chain p L),
      n ∈ itemLegs (t.deco.chain p L) := by
    intro p L
    induction L generalizing p with
    | nil => intro n hn; simp [Deco.chain, itemLegs] at hn
    | cons w ws ih =>
        intro n hn
        simp only [Deco.chain, SymPlGH.Decision.Even.Open.itemLegs_append, List.mem_append] at hn ⊢
        rcases hn with hn | hn
        · exact .inl (ih w n hn)
        · exact .inr (hent w p n hn)
  unfold Deco.reading
  cases L.getLast? with
  | none => intro n hn; simp [itemLegs] at hn
  | some g => exact hchain g L

section Inner

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- **The inner face beyond the stem after the merge**, from the readings of the record. -/
theorem merge_beyond_inner (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r r' : Record} {nm : Naming} (e : D ≃ Fin r.graph.count)
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0) (hdim : K.A.dim = Kt.dim)
    {m' : ℕ} (e' : (move.cut st.C).Dart ≃ Fin m')
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y)))
    (w : WRec D) (hw : w ∈ pl.restW) (hkw : st.mgKz pl ∈ w.ds)
    (F : List ℕ) (X : List (List RItem)) (node c : ℕ)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr (F, X, node) w.ds
      (ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds))
        (itemLegs (st.strip.canonBase.deco.reading w.ds)) w.R) (st.strip.canonBase.deco.reading w.ds))
    (hF : ∀ i ∈ F, i < r.graph.count) (g : List RItem → List RItem) (LU LV : List ℕ)
    (hRo : readingLegs r.program nm (Record.faceReading (F, X, node)) = LU ++ stackSecond pl.ps ++ LV)
    (hRn : readingLegs r'.program nm (Record.faceReading
      (F.map (rankBelow (ubKeep r.graph (e pl.d).val)), X.modify (F.idxOf (e (st.mgKz pl)).val) g, c)) =
        LU ++ pl.a ++ LV)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (st.mgKz pl)).val →
      readingLegs r'.program nm X[k] = readingLegs r.program nm X[k])
    (hon : ∀ (hk : F.idxOf (e (st.mgKz pl)).val < X.length), ∃ Rest,
      readingLegs r.program nm X[F.idxOf (e (st.mgKz pl)).val] =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm (g X[F.idxOf (e (st.mgKz pl)).val]) =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ pl.a ++ Rest)
    (hval : (LU ++ stackSecond pl.ps ++ LV ++ pl.a).Nodup → ∀ ℓ : ℕ → ℕ, (∀ n ∈ LU ++ pl.a ++ LV, ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K r' c ((LU ++ pl.a ++ LV).map ℓ) =
        sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps) (fun ℓ₁ =>
          pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            contentMap K r node ((LU ++ stackSecond pl.ps ++ LV).map ℓ₁)) ℓ) :
    FaceMatch K r' nm e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (F.map (rankBelow (ubKeep r.graph (e pl.d).val)), X.modify (F.idxOf (e (st.mgKz pl)).val) g, c)
      (pullList (move.cut st.C).flag w.ds)
      (ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
        (itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList (move.cut st.C).flag w.ds)))
        (itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)))
        (st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R))
      ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)) := by
  set fl := (move.cut st.C).flag with hfl
  set keep := ubKeep r.graph (e pl.d).val with hkeepdef
  set rank := rankBelow keep with hrankdef
  have hrank : ∀ y, (e' y).val = rank (e (fl y)) := he'
  have hkeep : ∀ x, (∃ y, fl y = x) ↔ keep (e x) = true := fun x =>
    ubKeep_flag move r.graph e hL hR (Or.inl rfl) x
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have hwc : w ∈ st.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hwL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwc)
  have hwR : w.ds ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨j, t, hds, hrd, -⟩ := hf.names
  have hmemF : ∀ x, x ∈ w.ds ↔ (e x).val ∈ F := fun x => by
    rw [hds, List.mem_rotate, mem_dartsOf_enum]
  -- the darts by rank
  have hFk : ∀ i ∈ F, i < r.graph.count ∧ keep i = true := fun i hi => by
    refine ⟨hF i hi, ?_⟩
    have hx : e.symm ⟨i, hF i hi⟩ ∈ w.ds := (hmemF _).2 (by simpa using hi)
    simpa using (hkeep _).1 (dat.surv_rest_faces inv move (Or.inr hwR) hx)
  have hDL := dartsOf_rank e e' fl rank hrank keep hkeep F hFk
  have hcyc : IsCycleList (facePerm st.S) (dartsOf e F) := by
    have h := (inv.white_face hwL).1
    rw [hds] at h
    exact IsCycleList.of_rotate h
  have hki : (e (st.mgKz pl)).val ∈ F := (hmemF _).1 hkw
  -- the legs moved by the merge are no legs of ghosts
  have hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll := fun n hn =>
    acd_not_ghost inv dat (by simp [MergePlan.acd, hn])
  have ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll := fun n hn =>
    acd_not_ghost inv dat (by simp [MergePlan.acd, hn])
  have hGnd := uinv_ghostLegs_nodup hu₀
  -- the legs of the readings
  have hps : st.strip.pieces = [.face ds₀] := hp
  have hcnd : (itemLegs (st.strip.canonBase.deco.reading w.ds)).Nodup := by
    have hu' := uinv_canonU hu₀ hps
    refine uinv_reading_legs_nodup hu' (L := w.ds) (List.mem_append_left _ ?_)
    show w.ds ∈ (st.whites.map fun w => (⟨w.ds, _⟩ : WRec D)).map (·.ds)
    rw [List.map_map]
    exact List.mem_map.mpr ⟨w, hwc, rfl⟩
  have hLold : (readingLegs r.program nm (Record.faceReading (F, X, node))).Nodup := by
    rw [hrd, itemLegs_rotate, itemLegs_map_inl] at hcnd
    exact List.nodup_rotate.mp hcnd
  obtain ⟨P, Q, hsplit₁, hsplit₂⟩ := merge_reading_split inv dat hw hkw
  -- the reading after the merge
  have hsurv : ∀ x ∈ w.ds, ∃ y, fl y = x := fun x hx => dat.surv_rest_faces inv move (Or.inr hwR) hx
  have hnew : (itemLegs ((st.mgDeco pl).reading w.ds)).Nodup := by
    have invX := StateInv.mgNext inv dat move (Kt := Kt)
    have huX := OState.uinv_strip invX hsup (merge_pieces move hp)
    have hm : pullList fl w.ds ∈ (st.mgNext Kt move).strip.whites.map (·.ds) := by
      show pullList fl w.ds ∈ ((st.mgWhitesD pl Kt).map fun w => (⟨pullList fl w.ds, w.R⟩ : WRec _)).map (·.ds)
      simp only [OState.mgWhitesD, List.map_map]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have h := uinv_reading_legs_nodup huX (List.mem_append_left _ hm)
    rw [merge_strip_reading move, pullList_map_of_surv _ hsurv, itemLegs_filter_notMark] at h
    exact h
  have hstrip : itemLegs (st.strip.deco.reading w.ds) = itemLegs (st.deco.reading w.ds) := by
    rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]
  rw [hsplit₁] at hstrip
  have hnew' := hnew
  rw [hsplit₂] at hnew'
  simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl] at hstrip hnew'
  have hsub : ∀ n ∈ LU ++ LV, n ∈ itemLegs P ∨ n ∈ itemLegs Q := by
    intro n hn
    have hnL : n ∈ readingLegs r.program nm (Record.faceReading (F, X, node)) := by
      rw [hRo]; simp only [List.mem_append] at hn ⊢; tauto
    have hnS : n ∉ stackSecond pl.ps := by
      intro hs
      rw [hRo] at hLold
      simp only [List.nodup_append, List.mem_append] at hLold
      rcases List.mem_append.mp hn with h | h
      · exact hLold.1.2.2 n h n hs rfl
      · exact hLold.2.2 n (Or.inr hs) n h rfl
    have hc : n ∈ itemLegs (st.strip.canonBase.deco.reading w.ds) := by
      rw [hrd, itemLegs_rotate, itemLegs_map_inl, List.mem_rotate]; exact hnL
    have := canonBase_reading_sup st.strip w.ds n hc
    rw [hstrip] at this
    simp only [List.mem_append] at this
    tauto
  have hLnew : (LU ++ pl.a ++ LV).Nodup := by
    rw [hRo] at hLold
    have hLU : LU.Nodup := hLold.sublist (by simp)
    have hLV : LV.Nodup := hLold.sublist (List.sublist_append_right _ _)
    have hUV : (LU ++ LV).Nodup := hLold.sublist (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _))
    have han : pl.a.Nodup :=
      hnew'.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    have hPa : ∀ x ∈ itemLegs P, x ∉ pl.a := fun x hx hxa =>
      (List.nodup_append.mp (List.nodup_append.mp hnew').1).2.2 x hx x hxa rfl
    have hQa : ∀ x ∈ itemLegs Q, x ∉ pl.a := fun x hx hxa =>
      (List.nodup_append.mp hnew').2.2 x (List.mem_append_right _ hxa) x hx rfl
    have hoff' : ∀ x ∈ LU ++ LV, x ∉ pl.a := fun x hx hxa => by
      rcases hsub x hx with h | h
      · exact hPa x h hxa
      · exact hQa x h hxa
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hLU, han, fun x hx y hy hxy => ?_⟩, hLV,
      fun x hx y hy hxy => ?_⟩
    · subst hxy; exact hoff' x (List.mem_append_left _ hx) hy
    · subst hxy
      rcases List.mem_append.mp hx with hx | hx
      · exact (List.nodup_append.mp hUV).2.2 x hx x hy rfl
      · exact hoff' x (List.mem_append_right _ hy) hx
  have hnd4 : (LU ++ stackSecond pl.ps ++ LV ++ pl.a).Nodup := by
    have hO : (LU ++ stackSecond pl.ps ++ LV).Nodup := by rw [← hRo]; exact hLold
    have hSa : ∀ x ∈ stackSecond pl.ps, x ∉ pl.a := fun x hx hxa => by
      have := (dat.acd_ok inv).1
      simp only [MergePlan.acd, List.nodup_append, List.mem_append] at this
      exact this.2.2 x hxa x (Or.inr hx) rfl
    have hUVa : ∀ x ∈ LU ++ LV, x ∉ pl.a := fun x hx hxa => by
      have := List.nodup_append.mp (List.nodup_append.mp hLnew).1
      have h2 := List.nodup_append.mp hLnew
      rcases List.mem_append.mp hx with hx | hx
      · exact this.2.2 x hx x hxa rfl
      · exact h2.2.2 x (List.mem_append_right _ hxa) x hx rfl
    refine List.nodup_append.mpr ⟨hO, (List.nodup_append.mp (List.nodup_append.mp hLnew).1).2.1, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hUVa x (List.mem_append_left _ hx) hy
      · exact hSa x hx hy
    · exact hUVa x (List.mem_append_right _ hx) hy
  have res := merge_beyond_face inv dat move hSg ha hGnd e e' hdim w F X node c hf hF rank hDL hcyc hki id g
    (fun k hk hne => hoff k hk hne) hon hLold (by rw [List.map_id, hRn]; exact hLnew)
    hnew
    (fun n hn => by
      rw [hsplit₁] at hn; rw [hsplit₂]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
      tauto)
    (fun n hn => by
      rw [hsplit₂] at hn; rw [hsplit₁]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
      tauto)
    (fun n hn => by
      rw [hsplit₂]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append]
      tauto)
    (fun n hn => by
      rw [List.map_id, hRn]; rw [hRo] at hn
      simp only [List.mem_append] at hn ⊢; tauto)
    (fun ℓ hℓ => by
      rw [List.map_id, hRn] at hℓ ⊢
      rw [hRo]
      exact hval hnd4 ℓ hℓ)
  simpa only [List.map_id] using res

include inv dat in
/-- **The outer face beyond the stem after the merge**, from the readings of the record. -/
theorem merge_beyond_outer_of (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r r' : Record} {nm : Naming} (e : D ≃ Fin r.graph.count)
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0) (hdim : K.A.dim = Kt.dim)
    {m' : ℕ} (e' : (move.cut st.C).Dart ≃ Fin m')
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d).val) (e ((move.cut st.C).flag y)))
    (hkw : st.mgKz pl ∈ ds₀)
    (F : List ℕ) (X : List (List RItem)) (node c : ℕ)
    (hf : FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr (F, X, node) ds₀ (st.strip.canonU Kt).outerMap
      (st.strip.canonU Kt).frame.outerReading)
    (hF : ∀ i ∈ F, i < r.graph.count) (g : List RItem → List RItem) (LU LV : List ℕ)
    (hRo : readingLegs r.program nm (Record.faceReading (F, X, node)) = LU ++ stackSecond pl.ps ++ LV)
    (hRn : readingLegs r'.program nm (Record.faceReading
      (F.map (rankBelow (ubKeep r.graph (e pl.d).val)), X.modify (F.idxOf (e (st.mgKz pl)).val) g, c)) =
        LU ++ pl.a ++ LV)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (st.mgKz pl)).val →
      readingLegs r'.program nm X[k] = readingLegs r.program nm X[k])
    (hon : ∀ (hk : F.idxOf (e (st.mgKz pl)).val < X.length), ∃ Rest,
      readingLegs r.program nm X[F.idxOf (e (st.mgKz pl)).val] =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm (g X[F.idxOf (e (st.mgKz pl)).val]) =
        st.strip.canonBase.deco.fringeLegs (st.S.right (st.mgKz pl)) ++ pl.a ++ Rest)
    (hval : (LU ++ stackSecond pl.ps ++ LV ++ pl.a).Nodup → ∀ ℓ : ℕ → ℕ, (∀ n ∈ LU ++ pl.a ++ LV, ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K r' c ((LU ++ pl.a ++ LV).map ℓ) =
        sumVars (fun n => Kt.dim (st.ltr n).1) (stackSecond pl.ps) (fun ℓ₁ =>
          pl.O ((stackSecond pl.ps).map ℓ₁).reverse (pl.a.map ℓ₁).reverse *
            contentMap K r node ((LU ++ stackSecond pl.ps ++ LV).map ℓ₁)) ℓ) :
    FaceMatch K r' nm e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
      (F.map (rankBelow (ubKeep r.graph (e pl.d).val)), X.modify (F.idxOf (e (st.mgKz pl)).val) g, c)
      (pullList (move.cut st.C).flag ds₀)
      ((st.mgNext Kt move).strip.canonU Kt).outerMap ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading := by
  set fl := (move.cut st.C).flag with hfl
  set keep := ubKeep r.graph (e pl.d).val with hkeepdef
  set rank := rankBelow keep with hrankdef
  have hrank : ∀ y, (e' y).val = rank (e (fl y)) := he'
  have hkeep : ∀ x, (∃ y, fl y = x) ↔ keep (e x) = true := fun x =>
    ubKeep_flag move r.graph e hL hR (Or.inl rfl) x
  have hu₀ : UInv Kt letters decs PM st.strip := OState.uinv_strip inv hsup hp
  have hwL : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hwR : ds₀ ∈ pl.restW.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  obtain ⟨j, t, hds, hrd, -⟩ := hf.names
  have hmemF : ∀ x, x ∈ ds₀ ↔ (e x).val ∈ F := fun x => by
    rw [hds, List.mem_rotate, mem_dartsOf_enum]
  -- the darts by rank
  have hFk : ∀ i ∈ F, i < r.graph.count ∧ keep i = true := fun i hi => by
    refine ⟨hF i hi, ?_⟩
    have hx : e.symm ⟨i, hF i hi⟩ ∈ ds₀ := (hmemF _).2 (by simpa using hi)
    simpa using (hkeep _).1 (dat.surv_rest_faces inv move (Or.inr hwR) hx)
  have hDL := dartsOf_rank e e' fl rank hrank keep hkeep F hFk
  have hcyc : IsCycleList (facePerm st.S) (dartsOf e F) := by
    have h := (inv.white_face hwL).1
    rw [hds] at h
    exact IsCycleList.of_rotate h
  have hki : (e (st.mgKz pl)).val ∈ F := (hmemF _).1 hkw
  -- the legs moved by the merge are no legs of ghosts
  have hSg : ∀ n ∈ stackSecond pl.ps, n ∉ st.strip.ghostLegsAll := fun n hn =>
    acd_not_ghost inv dat (by simp [MergePlan.acd, hn])
  have ha : ∀ n ∈ pl.a, n ∉ st.strip.ghostLegsAll := fun n hn =>
    acd_not_ghost inv dat (by simp [MergePlan.acd, hn])
  have hGnd := uinv_ghostLegs_nodup hu₀
  -- the legs of the readings
  have hps : st.strip.pieces = [.face ds₀] := hp
  have hcnd : (itemLegs (st.strip.canonBase.deco.reading ds₀)).Nodup := by
    have hu' := uinv_canonU hu₀ hps
    exact uinv_reading_legs_nodup hu' (L := ds₀)
      (List.mem_append_right _ (by show ds₀ ∈ facePieces st.pieces; rw [hp]; exact List.mem_singleton_self _))
  obtain ⟨kr, hor⟩ : ∃ kr, itemLegs (st.strip.canonU Kt).frame.outerReading =
      (itemLegs (st.strip.canonBase.deco.reading ds₀)).rotate kr := by
    rw [canonU_outerReading_face st.strip hps]
    unfold afterMark
    exact ⟨_, itemLegs_rotate _ _⟩
  have hLold : (readingLegs r.program nm (Record.faceReading (F, X, node))).Nodup := by
    have h := hcnd
    rw [← List.nodup_rotate (n := kr), ← hor, hrd, itemLegs_rotate, itemLegs_map_inl] at h
    exact List.nodup_rotate.mp h
  obtain ⟨P, Q, hsplit₁, hsplit₂⟩ := dat.reading_beyond inv hwL hkw
  -- the reading after the merge
  have hsurv : ∀ x ∈ ds₀, ∃ y, fl y = x := fun x hx => dat.surv_rest_faces inv move (Or.inr hwR) hx
  have hnew : (itemLegs ((st.mgDeco pl).reading ds₀)).Nodup := by
    have invX := StateInv.mgNext inv dat move (Kt := Kt)
    have huX := OState.uinv_strip invX hsup (merge_pieces move hp)
    have hm : pullList fl ds₀ ∈ facePieces (st.mgNext Kt move).strip.pieces := by
      show pullList fl ds₀ ∈ facePieces (st.mgNext Kt move).pieces
      rw [merge_pieces move hp]; exact List.mem_singleton_self _
    have h := uinv_reading_legs_nodup huX (List.mem_append_right _ hm)
    rw [merge_strip_reading move, pullList_map_of_surv _ hsurv, itemLegs_filter_notMark] at h
    exact h
  have hstrip : itemLegs (st.strip.deco.reading ds₀) = itemLegs (st.deco.reading ds₀) := by
    rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]
  rw [hsplit₁] at hstrip
  have hnew' := hnew
  rw [hsplit₂] at hnew'
  simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl] at hstrip hnew'
  have hsub : ∀ n ∈ LU ++ LV, n ∈ itemLegs P ∨ n ∈ itemLegs Q := by
    intro n hn
    have hnL : n ∈ readingLegs r.program nm (Record.faceReading (F, X, node)) := by
      rw [hRo]; simp only [List.mem_append] at hn ⊢; tauto
    have hnS : n ∉ stackSecond pl.ps := by
      intro hs
      rw [hRo] at hLold
      simp only [List.nodup_append, List.mem_append] at hLold
      rcases List.mem_append.mp hn with h | h
      · exact hLold.1.2.2 n h n hs rfl
      · exact hLold.2.2 n (Or.inr hs) n h rfl
    have hc : n ∈ itemLegs (st.strip.canonBase.deco.reading ds₀) := by
      have h : n ∈ itemLegs (st.strip.canonU Kt).frame.outerReading := by
        rw [hrd, itemLegs_rotate, itemLegs_map_inl, List.mem_rotate]; exact hnL
      rw [hor, List.mem_rotate] at h; exact h
    have := canonBase_reading_sup st.strip ds₀ n hc
    rw [hstrip] at this
    simp only [List.mem_append] at this
    tauto
  have hLnew : (LU ++ pl.a ++ LV).Nodup := by
    rw [hRo] at hLold
    have hLU : LU.Nodup := hLold.sublist (by simp)
    have hLV : LV.Nodup := hLold.sublist (List.sublist_append_right _ _)
    have hUV : (LU ++ LV).Nodup := hLold.sublist (List.Sublist.append (List.sublist_append_left _ _) (List.Sublist.refl _))
    have han : pl.a.Nodup :=
      hnew'.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    have hPa : ∀ x ∈ itemLegs P, x ∉ pl.a := fun x hx hxa =>
      (List.nodup_append.mp (List.nodup_append.mp hnew').1).2.2 x hx x hxa rfl
    have hQa : ∀ x ∈ itemLegs Q, x ∉ pl.a := fun x hx hxa =>
      (List.nodup_append.mp hnew').2.2 x (List.mem_append_right _ hxa) x hx rfl
    have hoff' : ∀ x ∈ LU ++ LV, x ∉ pl.a := fun x hx hxa => by
      rcases hsub x hx with h | h
      · exact hPa x h hxa
      · exact hQa x h hxa
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hLU, han, fun x hx y hy hxy => ?_⟩, hLV,
      fun x hx y hy hxy => ?_⟩
    · subst hxy; exact hoff' x (List.mem_append_left _ hx) hy
    · subst hxy
      rcases List.mem_append.mp hx with hx | hx
      · exact (List.nodup_append.mp hUV).2.2 x hx x hy rfl
      · exact hoff' x (List.mem_append_right _ hy) hx
  have hnd4 : (LU ++ stackSecond pl.ps ++ LV ++ pl.a).Nodup := by
    have hO : (LU ++ stackSecond pl.ps ++ LV).Nodup := by rw [← hRo]; exact hLold
    have hSa : ∀ x ∈ stackSecond pl.ps, x ∉ pl.a := fun x hx hxa => by
      have := (dat.acd_ok inv).1
      simp only [MergePlan.acd, List.nodup_append, List.mem_append] at this
      exact this.2.2 x hxa x (Or.inr hx) rfl
    have hUVa : ∀ x ∈ LU ++ LV, x ∉ pl.a := fun x hx hxa => by
      have := List.nodup_append.mp (List.nodup_append.mp hLnew).1
      have h2 := List.nodup_append.mp hLnew
      rcases List.mem_append.mp hx with hx | hx
      · exact this.2.2 x hx x hxa rfl
      · exact h2.2.2 x (List.mem_append_right _ hxa) x hx rfl
    refine List.nodup_append.mpr ⟨hO, (List.nodup_append.mp (List.nodup_append.mp hLnew).1).2.1, fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hUVa x (List.mem_append_left _ hx) hy
      · exact hSa x hx hy
    · exact hUVa x (List.mem_append_right _ hx) hy
  have res := merge_beyond_outer inv dat move hSg ha hGnd e e' hdim hp hkw F X node c hf hF rank hDL hcyc hki id g
    (fun k hk hne => hoff k hk hne) hon hLold (by rw [List.map_id, hRn]; exact hLnew)
    hnew
    (fun n hn => by
      rw [hsplit₁] at hn; rw [hsplit₂]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
      tauto)
    (fun n hn => by
      rw [hsplit₂] at hn; rw [hsplit₁]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append] at hn ⊢
      tauto)
    (fun n hn => by
      rw [hsplit₂]
      simp only [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, List.mem_append]
      tauto)
    (fun n hn => by
      rw [List.map_id, hRn]; rw [hRo] at hn
      simp only [List.mem_append] at hn ⊢; tauto)
    (fun ℓ hℓ => by
      rw [List.map_id, hRn] at hℓ ⊢
      rw [hRo]
      exact hval hnd4 ℓ hℓ)
  simpa only [List.map_id] using res

end Inner

end SymPlGH.Paper.Section14Record
