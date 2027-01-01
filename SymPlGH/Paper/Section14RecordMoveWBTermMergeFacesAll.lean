module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeFacesBeyond

/-!
# The unshaded bigon on records: the faces after the merge (Theorem 14.10)

The list bookkeeping of the faces after the merge: a pairing of two lists stays a pairing when the same position is
removed from both (`forall₂_eraseIdx`) and when every pair is mapped (`forall₂_map_both`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A pairing without the pair at one position.** -/
theorem forall₂_eraseIdx {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ k, List.Forall₂ R (l.eraseIdx k) (l'.eraseIdx k)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ t, 0 => by simpa using t
  | _ :: _, _ :: _, .cons h t, k + 1 => by
      simp only [List.eraseIdx_cons_succ]
      exact .cons h (forall₂_eraseIdx t k)

/-- **The pair at a position of a pairing.** -/
theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ k (h : k < l.length) (h' : k < l'.length),
      R l[k] l'[k]
  | _ :: _, _ :: _, .cons h _, 0, _, _ => h
  | _ :: _, _ :: _, .cons _ t, k + 1, h₁, h₂ => forall₂_getElem t k (by simpa using h₁) (by simpa using h₂)

/-- **A pairing with both sides mapped**, each pair mapped by the condition on its members. -/
theorem forall₂_map_both {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} (f : α → γ) (g : β → δ) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (∀ a ∈ l, ∀ b ∈ l', R a b → S (f a) (g b)) →
      List.Forall₂ S (l.map f) (l'.map g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h t, H => .cons (H _ List.mem_cons_self _ List.mem_cons_self h)
      (forall₂_map_both f g t fun a ha b hb hab => H a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)

/-- **The face holding a dart, changed in place**: when the faces hold disjoint darts, changing the face found by
the dart is changing every face that holds it. -/
theorem modify_findIdx_faces {β : Type} (φ : List ℕ × β → List ℕ × β) (j : ℕ) :
    ∀ l : List (List ℕ × β), (l.flatMap Prod.fst).Nodup →
      l.modify (l.findIdx fun f => decide (j ∈ f.1)) φ = l.map fun f => if j ∈ f.1 then φ f else f
  | [], _ => rfl
  | a :: l, hnd => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    by_cases ha : j ∈ a.1
    · have hl : ∀ f ∈ l, j ∉ f.1 := fun f hf hj =>
        hnd.2.2 j ha j (List.mem_flatMap.mpr ⟨f, hf, hj⟩) rfl
      simp only [List.findIdx_cons, ha, decide_true, List.map_cons, ↓reduceIte, Bool.cond_true]
      rw [List.modify_zero_cons, List.map_congr_left (fun f hf => if_neg (hl f hf)), List.map_id']
    · simp only [List.findIdx_cons, ha, decide_false, List.map_cons, ↓reduceIte, Bool.cond_false,
        Bool.false_eq_true]
      rw [List.modify_succ_cons, modify_findIdx_faces φ j l hnd.2.1]

/-- **The face holding a dart, removed**: when the faces hold disjoint darts, removing the face found by the dart is
keeping the faces without it. -/
theorem eraseIdx_findIdx_faces {β : Type} (j : ℕ) :
    ∀ l : List (List ℕ × β), (l.flatMap Prod.fst).Nodup →
      l.eraseIdx (l.findIdx fun f => decide (j ∈ f.1)) = l.filter fun f => !decide (j ∈ f.1)
  | [], _ => rfl
  | a :: l, hnd => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    by_cases ha : j ∈ a.1
    · have hl : ∀ f ∈ l, j ∉ f.1 := fun f hf hj =>
        hnd.2.2 j ha j (List.mem_flatMap.mpr ⟨f, hf, hj⟩) rfl
      simp only [List.findIdx_cons, ha, decide_true, Bool.cond_true, ↓reduceIte, List.eraseIdx_cons_zero,
        List.filter_cons, Bool.not_true, Bool.false_eq_true]
      exact (List.filter_eq_self.mpr fun f hf => by simpa using hl f hf).symm
    · simp only [List.findIdx_cons, ha, decide_false, List.filter_cons, Bool.not_false, ↓reduceIte]
      show (a :: l).eraseIdx (List.findIdx (fun f => decide (j ∈ f.1)) l + 1) = _
      rw [List.eraseIdx_cons_succ, eraseIdx_findIdx_faces j l hnd.2.1]

theorem findIdx_eq_of_fst {β γ : Type} {l : List (List ℕ × β)} {l' : List (List ℕ × γ)}
    (h : l'.map Prod.fst = l.map Prod.fst) (j : ℕ) :
    l'.findIdx (fun f => decide (j ∈ f.1)) = l.findIdx (fun f => decide (j ∈ f.1)) := by
  have e : ∀ {δ : Type} (m : List (List ℕ × δ)),
      m.findIdx (fun f => decide (j ∈ f.1)) = (m.map Prod.fst).findIdx (fun d => decide (j ∈ d)) := by
    intro δ m; rw [List.findIdx_map]; rfl
  rw [e, e, h]

theorem map_fst_modify_of {β : Type} (l : List (List ℕ × β)) (k : ℕ) (g : List ℕ × β → List ℕ × β)
    (hg : ∀ F, (g F).1 = F.1) : (l.modify k g).map Prod.fst = l.map Prod.fst := by
  apply List.ext_getElem (by simp)
  intro m h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split
  · exact hg _
  · rfl

theorem flatMap_fst_nodup_of {β γ : Type} {l : List (List ℕ × β)} {m : List (List ℕ × γ)}
    (hm : m.map Prod.fst = l.map Prod.fst) (hnd : (l.flatMap Prod.fst).Nodup) : (m.flatMap Prod.fst).Nodup := by
  have e : ∀ {δ : Type} (k : List (List ℕ × δ)), k.flatMap Prod.fst = (k.map Prod.fst).flatten := by
    intro δ k; induction k with
    | nil => rfl
    | cons a k ih => simp [List.flatMap_cons, ih]
  rw [e] at hnd ⊢
  rw [hm]; exact hnd

/-- **The faces after the merge as a map and a filter**: changing the face of `j_d`, then twice the face of `jB`, and
removing the face of `j_d`, all found in the faces before, is changing every face of `jB` and keeping the faces without
`j_d`, when the faces hold disjoint darts and the changes keep the darts. -/
theorem faces_modify_erase {β : Type} (l : List (List ℕ × β)) (hnd : (l.flatMap Prod.fst).Nodup) (jB j_d : ℕ)
    (gD gB gB' : List ℕ × β → List ℕ × β) (hD : ∀ F, (gD F).1 = F.1) (hB : ∀ F, (gB F).1 = F.1)
    (hB' : ∀ F, (gB' F).1 = F.1) :
    (((l.modify (l.findIdx fun f => decide (j_d ∈ f.1)) gD).modify (l.findIdx fun f => decide (jB ∈ f.1)) gB).modify
        (l.findIdx fun f => decide (jB ∈ f.1)) gB').eraseIdx (l.findIdx fun f => decide (j_d ∈ f.1)) =
      (l.map fun F => if jB ∈ F.1 then gB' (gB F) else F).filter fun F => !decide (j_d ∈ F.1) := by
  set l₁ := l.modify (l.findIdx fun f => decide (j_d ∈ f.1)) gD with hl₁
  have f₁ : l₁.map Prod.fst = l.map Prod.fst := map_fst_modify_of _ _ _ hD
  set l₂ := l₁.modify (l.findIdx fun f => decide (jB ∈ f.1)) gB with hl₂
  have f₂ : l₂.map Prod.fst = l.map Prod.fst := (map_fst_modify_of _ _ _ hB).trans f₁
  have f₃ : (l₂.modify (l.findIdx fun f => decide (jB ∈ f.1)) gB').map Prod.fst = l.map Prod.fst :=
    (map_fst_modify_of _ _ _ hB').trans f₂
  have e₁ : l₁ = l.map fun F => if j_d ∈ F.1 then gD F else F := modify_findIdx_faces gD j_d l hnd
  have e₂ : l₂ = l₁.map fun F => if jB ∈ F.1 then gB F else F := by
    rw [hl₂, ← findIdx_eq_of_fst f₁ jB]; exact modify_findIdx_faces gB jB l₁ (flatMap_fst_nodup_of f₁ hnd)
  have e₃ : l₂.modify (l.findIdx fun f => decide (jB ∈ f.1)) gB' =
      l₂.map fun F => if jB ∈ F.1 then gB' F else F := by
    rw [← findIdx_eq_of_fst f₂ jB]; exact modify_findIdx_faces gB' jB l₂ (flatMap_fst_nodup_of f₂ hnd)
  rw [← findIdx_eq_of_fst f₃ j_d, eraseIdx_findIdx_faces j_d _ (flatMap_fst_nodup_of f₃ hnd), e₃, e₂, e₁, List.map_map,
    List.map_map, List.filter_map, List.filter_map]
  rw [List.filter_congr (q := fun F => !decide (j_d ∈ F.1)) (fun F _ => by
      by_cases h₁ : j_d ∈ F.1 <;> by_cases h₂ : jB ∈ F.1 <;> simp [h₁, h₂, hD, hB, hB']),
    show ((fun F => !decide (j_d ∈ F.1)) ∘ fun F => if jB ∈ F.1 then gB' (gB F) else F) =
      fun F => !decide (j_d ∈ F.1) from funext fun F => by by_cases h₂ : jB ∈ F.1 <;> simp [h₂, hB, hB']]
  refine List.map_congr_left fun F hF => ?_
  have h₁ : j_d ∉ F.1 := by simpa using (List.mem_filter.mp hF).2
  by_cases h₂ : jB ∈ F.1 <;> simp [h₁, h₂, hB]

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Faces

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)
  (move : BigonAt st.S st.OuterP pl.d)

include inv dat in
/-- The dart `d` of the disk lies on no other inner white face and on no outer face. -/
theorem merge_d_not_rest {L : List D} (hL : L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces) : pl.d ∉ L := by
  intro hd
  have hall : ∀ M ∈ pl.restW.map (·.ds) ++ facePieces st.pieces,
      M ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := fun M hM =>
    List.mem_append.mpr (by
      rcases List.mem_append.mp (dat.rest_mem hM) with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h)
  have hB : [pl.d, facePerm st.S pl.d] ∈ st.blacks ++ st.whites.map (·.ds) ++ facePieces st.pieces := by
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [dat.whites]
    exact List.mem_cons_self
  have := eq_of_mem_of_flatten_nodup inv.records.faceNodup (hall L hL) hB hd List.mem_cons_self
  exact dat.disk_not_mem inv (this ▸ hL)

include inv in
/-- A face of the state off the dart of the deleted `P` does not read the corner beyond its stem. -/
theorem right_ne_beyond_of_face {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces)
    (hk : st.mgKz pl ∉ L) : ∀ x ∈ L, st.S.right x ≠ st.mgBeyond pl := by
  intro x hx h
  apply hk
  have hx' : facePerm st.S x ∈ L := (inv.white_face hL).1.apply_mem hx
  have : facePerm st.S x = st.mgKz pl := by
    show st.S.left (st.S.right x) = st.mgKz pl
    rw [h]
    show st.S.left (st.S.left⁻¹ (st.mgKz pl)) = _
    simp
  rwa [this] at hx'

include inv dat in
/-- **The faces after the merge.** The record `r'` has the faces of `r` with the face beyond the stem changed by `φ`
(darts kept), without the disk, the darts numbered by rank. When every untouched face keeps the legs of its items and
its content, and the face beyond, inner or outer, matches after the merge, the faces of `r'` match the cleaned state
after the merge. -/
theorem merge_faces {K : RecordKit} {r r' : Record} {nm nm' : Naming} (e : D ≃ Fin r.graph.count)
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0)
    (hold : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, (st.strip.canonU Kt).pieces = [.face ds₀] ∧
        FaceMatch K r nm e (st.strip.canonU Kt).frame.dc.entry (st.strip.canonU Kt).ltr outer ds₀
          (st.strip.canonU Kt).outerMap (st.strip.canonU Kt).frame.outerReading) ∧
      ∃ ws : List (WRec D), ws.Perm (st.strip.canonU Kt).whites ∧
        List.Forall₂ (fun f (w : WRec D) =>
          FaceMatch K r nm e (st.strip.canonU Kt).frame.dc.entry (st.strip.canonU Kt).ltr f w.ds w.R
            ((st.strip.canonU Kt).frame.dc.reading w.ds)) inner ws)
    {m' : ℕ} (e' : (move.cut st.C).Dart ≃ Fin m')
    (he' : ∀ y, (e' y).val = rankBelow (ubKeep r.graph (e pl.d)) (e ((move.cut st.C).flag y)))
    (φ : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ) (hφ : ∀ F, (φ F).1 = F.1)
    (hfaces : r'.faces = ((r.faces.map fun F => if (e (st.mgKz pl)).val ∈ F.1 then φ F else F).filter
        fun F => !decide ((e pl.d).val ∈ F.1)).map (renumberFace (ubKeep r.graph (e pl.d))))
    (hun : ∀ F ∈ r.faces, (e pl.d).val ∉ F.1 → (e (st.mgKz pl)).val ∉ F.1 →
      (∀ its ∈ F.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its) ∧
        contentMap K r' F.2.2 = contentMap K r F.2.2)
    (hBin : ∀ F ∈ r.faces, (e (st.mgKz pl)).val ∈ F.1 → ∀ w ∈ pl.restW, st.mgKz pl ∈ w.ds →
      FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr F w.ds
        (ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds))
          (itemLegs (st.strip.canonBase.deco.reading w.ds)) w.R) (st.strip.canonBase.deco.reading w.ds) →
      FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
        (renumberFace (ubKeep r.graph (e pl.d)) (φ F)) (pullList (move.cut st.C).flag w.ds)
        (ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
          (itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList (move.cut st.C).flag w.ds)))
          (itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)))
          (st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R))
        ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList (move.cut st.C).flag w.ds)))
    (hBout : ∀ ds₀, st.pieces = [.face ds₀] → st.mgKz pl ∈ ds₀ → ∀ F ∈ r.faces, (e (st.mgKz pl)).val ∈ F.1 →
      FaceMatch K r nm e st.strip.canonBase.deco.entry st.ltr F ds₀ (st.strip.canonU Kt).outerMap
        (st.strip.canonU Kt).frame.outerReading →
      FaceMatch K r' nm' e' (st.mgNext Kt move).strip.canonBase.deco.entry (st.mgNext Kt move).ltr
        (renumberFace (ubKeep r.graph (e pl.d)) (φ F)) (pullList (move.cut st.C).flag ds₀)
        ((st.mgNext Kt move).strip.canonU Kt).outerMap ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading)
    (hnd : (r.faces.flatMap Prod.fst).Nodup) (hlt : ∀ F ∈ r.faces, ∀ i ∈ F.1, i < r.graph.count) :
    ∃ outer inner, r'.faces = outer :: inner ∧
      (∃ ds₀, ((st.mgNext Kt move).strip.canonU Kt).pieces = [.face ds₀] ∧
        FaceMatch K r' nm' e' ((st.mgNext Kt move).strip.canonU Kt).frame.dc.entry
          ((st.mgNext Kt move).strip.canonU Kt).ltr outer ds₀ ((st.mgNext Kt move).strip.canonU Kt).outerMap
          ((st.mgNext Kt move).strip.canonU Kt).frame.outerReading) ∧
      ∃ ws : List (WRec (move.cut st.C).Dart), ws.Perm ((st.mgNext Kt move).strip.canonU Kt).whites ∧
        List.Forall₂ (fun f (w : WRec (move.cut st.C).Dart) =>
          FaceMatch K r' nm' e' ((st.mgNext Kt move).strip.canonU Kt).frame.dc.entry
            ((st.mgNext Kt move).strip.canonU Kt).ltr f w.ds w.R
            (((st.mgNext Kt move).strip.canonU Kt).frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer, inner, hrf, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩ := hold
  set fl := (move.cut st.C).flag with hfl
  set keep := ubKeep r.graph (e pl.d) with hkeepdef
  set rank := rankBelow keep with hrankdef
  set iN := (e pl.d).val with hiN
  set kN := (e (st.mgKz pl)).val with hkN
  have hrank : ∀ y, (e' y).val = rank (e (fl y)) := he'
  have hkeep : ∀ x, (∃ y, fl y = x) ↔ keep (e x) = true := fun x =>
    ubKeep_flag move r.graph e hL hR (Or.inl rfl) x
  have hp₀ : st.pieces = [.face ds₀] := hp
  have hmatch : ∀ (F : List ℕ × List (List RItem) × ℕ) (L : List D) (R : List ℕ → ℂ)
      (rd : List SymPlGH.Decision.Even.Open.Item) (en : D → D → List SymPlGH.Decision.Even.Open.Item)
      (ltr : ℕ → Letter), FaceMatch K r nm e en ltr F L R rd → ∀ x, x ∈ L ↔ (e x).val ∈ F.1 := by
    intro F L R rd en ltr hf x
    obtain ⟨-, j, t, hds, -⟩ := hf
    rw [hds, List.mem_rotate, mem_dartsOf_enum]
  have hdarts : ∀ (F : List ℕ × List (List RItem) × ℕ) (L : List D) (R : List ℕ → ℂ)
      (rd : List SymPlGH.Decision.Even.Open.Item) (en : D → D → List SymPlGH.Decision.Even.Open.Item)
      (ltr : ℕ → Letter), FaceMatch K r nm e en ltr F L R rd → L ∈ pl.restW.map (·.ds) ++ facePieces st.pieces →
      (∀ i ∈ F.1, i < r.graph.count) → ∀ i ∈ F.1, i < r.graph.count ∧ keep i = true := by
    intro F L R rd en ltr hf hL' hlt i hi
    refine ⟨hlt i hi, ?_⟩
    have hx : e.symm ⟨i, hlt i hi⟩ ∈ L := (hmatch F L R rd en ltr hf _).2 (by simpa using hi)
    have := (hkeep _).1 (dat.surv_rest_faces inv move (Or.inr hL') hx)
    simpa using this
  -- the faces after the merge, as a map and a filter
  set ψ : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
    fun F => if kN ∈ F.1 then φ F else F with hψ
  set pD : List ℕ × List (List RItem) × ℕ → Bool := fun F => !decide (iN ∈ F.1) with hpD
  have hψ1 : ∀ F, (ψ F).1 = F.1 := fun F => by
    simp only [hψ]; split
    · exact hφ F
    · rfl
  have hpDψ : (pD ∘ ψ) = pD := funext fun F => by simp only [Function.comp, hpD, hψ1]
  have hdisk_mem : [pl.d, facePerm st.S pl.d] ∈ st.whites.map (·.ds) := by
    rw [dat.whites]; exact List.mem_cons_self
  have hd₀ : pl.d ∉ ds₀ := merge_d_not_rest inv dat (List.mem_append_right _ (by rw [hp₀]; exact List.mem_singleton_self _))
  have hout_mem : outer ∈ r.faces := by rw [hrf]; exact List.mem_cons_self
  have hiout : iN ∉ outer.1 := fun h => hd₀ ((hmatch outer ds₀ _ _ _ _ hfo pl.d).2 h)
  have hr' : r'.faces = renumberFace keep (ψ outer) :: ((inner.filter pD).map (renumberFace keep ∘ ψ)) := by
    rw [hfaces, hrf, List.map_cons, List.filter_cons]
    have : pD (ψ outer) = true := by simp only [hpD, hψ1, hiout, decide_false, Bool.not_false]
    simp only [this, ite_true, List.map_cons]
    congr 1
    rw [List.filter_map, hpDψ, List.map_map]
  have hpX : (st.mgNext Kt move).pieces = [.face (pullList fl ds₀)] := merge_pieces move hp₀
  -- the inner faces of the state, uncapped
  obtain ⟨ws₀, hws₀p, hws₀⟩ := perm_lift (f := fun w : WRec D => (⟨w.ds, ghostCapMap (fun n => Kt.dim (st.strip.ltr n).1)
      st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds)) (itemLegs (st.strip.canonBase.deco.reading w.ds))
      w.R⟩ : WRec D)) (l := st.whites) (m := ws) hwp.symm
  rw [← hws₀, List.forall₂_map_right_iff] at hwf
  set q : WRec D → Bool := fun w => !decide (pl.d ∈ w.ds) with hq
  have hpq : ∀ F (w : WRec D), FaceMatch K r nm e (st.strip.canonU Kt).frame.dc.entry (st.strip.canonU Kt).ltr F
      w.ds (ghostCapMap (fun n => Kt.dim (st.strip.ltr n).1) st.strip.ghostList (itemLegs (st.strip.deco.reading w.ds))
        (itemLegs (st.strip.canonBase.deco.reading w.ds)) w.R) ((st.strip.canonU Kt).frame.dc.reading w.ds) →
      pD F = q w := fun F w hf => by
    simp only [hpD, hq, (hmatch F w.ds _ _ _ _ hf pl.d)] <;> rfl
  have hfil := forall₂_filter' hwf hpq
  have hwq : st.whites.filter q = pl.restW := by
    rw [dat.whites, List.filter_cons, if_neg (by simp [hq])]
    exact List.filter_eq_self.mpr fun w hw => by
      simpa [hq] using merge_d_not_rest inv dat (List.mem_append_left _ (List.mem_map_of_mem hw))
  have hwp' : (ws₀.filter q).Perm pl.restW := hwq ▸ hws₀p.filter q
  set newW : WRec D → WRec (move.cut st.C).Dart := fun w =>
    ⟨pullList fl w.ds, ghostCapMap (fun n => Kt.dim ((st.mgNext Kt move).ltr n).1) (st.mgNext Kt move).strip.ghostList
      (itemLegs ((st.mgNext Kt move).strip.deco.reading (pullList fl w.ds)))
      (itemLegs ((st.mgNext Kt move).strip.canonBase.deco.reading (pullList fl w.ds)))
      (if st.mgKz pl ∈ w.ds then
        st.mgCompose pl Kt (itemLegs (st.deco.reading w.ds)) (itemLegs ((st.mgDeco pl).reading w.ds)) w.R
      else w.R)⟩ with hnewW
  have hVw : ((st.mgNext Kt move).strip.canonU Kt).whites = pl.restW.map newW := by
    show ((st.mgWhitesD pl Kt).map fun w => (⟨pullList fl w.ds, w.R⟩ : WRec _)).map _ = _
    simp only [OState.mgWhitesD, List.map_map]
    rfl
  refine ⟨renumberFace keep (ψ outer), (inner.filter pD).map (renumberFace keep ∘ ψ), hr',
    ⟨pullList fl ds₀, hpX, ?_⟩, (ws₀.filter q).map newW, by rw [hVw]; exact hwp'.map newW, ?_⟩
  · -- the outer face
    have hLo : ds₀ ∈ pl.restW.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_right _ (by rw [hp₀]; exact List.mem_singleton_self _)
    by_cases hk : kN ∈ outer.1
    · have hkw : st.mgKz pl ∈ ds₀ := (hmatch outer ds₀ _ _ _ _ hfo _).2 hk
      simp only [hψ, if_pos hk]
      exact hBout ds₀ hp₀ hkw outer hout_mem hk hfo
    · have hkw : st.mgKz pl ∉ ds₀ := fun h => hk ((hmatch outer ds₀ _ _ _ _ hfo _).1 h)
      simp only [hψ, if_neg hk]
      obtain ⟨hl, hc⟩ := hun outer hout_mem hiout hk
      exact merge_outer_untouched inv dat move e e' rank hrank keep hkeep hp₀ hkw
        (right_ne_beyond_of_face inv (List.mem_append_right _ (by rw [hp₀]; exact List.mem_singleton_self _)) hkw)
        hfo (hdarts outer ds₀ _ _ _ _ hfo hLo (hlt outer hout_mem)) hl hc
  · -- the inner faces
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_mono_mem hfil fun F hF w hw hfw => ?_
    have hFin : F ∈ inner := (List.mem_filter.mp hF).1
    have hFm : F ∈ r.faces := by rw [hrf]; exact List.mem_cons_of_mem _ hFin
    have hd : iN ∉ F.1 := by simpa [hpD] using (List.mem_filter.mp hF).2
    have hwr : w ∈ pl.restW := hwp'.subset hw
    have hwc : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces := by
      refine List.mem_append_left _ (List.mem_map_of_mem ?_)
      rw [dat.whites]; exact List.mem_cons_of_mem _ hwr
    have hLw : w.ds ∈ pl.restW.map (·.ds) ++ facePieces st.pieces := List.mem_append_left _ (List.mem_map_of_mem hwr)
    by_cases hk : kN ∈ F.1
    · have hkw : st.mgKz pl ∈ w.ds := (hmatch F w.ds _ _ _ _ hfw _).2 hk
      simp only [Function.comp, hψ, if_pos hk, hnewW, if_pos hkw]
      exact hBin F hFm hk w hwr hkw hfw
    · have hkw : st.mgKz pl ∉ w.ds := fun h => hk ((hmatch F w.ds _ _ _ _ hfw _).1 h)
      simp only [Function.comp, hψ, if_neg hk, hnewW, if_neg hkw]
      obtain ⟨hl, hc⟩ := hun F hFm hd hk
      exact merge_face_untouched inv dat move e e' rank hrank keep hkeep (right_ne_beyond_of_face inv hwc hkw) hfw
        (hdarts F w.ds _ _ _ _ hfw hLw (hlt F hFm)) hl hc

end Faces

end SymPlGH.Paper.Section14Record
