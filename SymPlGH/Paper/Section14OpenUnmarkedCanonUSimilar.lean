module

public import SymPlGH.Paper.Section14OpenUnmarkedCanonClean
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeNames
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonNames

/-!
# Removing every ghost at once from similar states (proof of Theorem 14.10)

Similar states stay similar when their ghost roots are wrapped (`OState.Similar.wrapped`) and when every ghost is
removed at once (`OState.Similar.canonU`): the ghosts are the same up to order, the cleaned readings agree, and the
capping of maps that agree on the valid index lists gives maps that agree on the valid index lists. So the canonical
cleaned state after a move (`OState.canon₃`) is similar to the state with every ghost removed at once, its ghost roots
wrapped, and every ghost removed again (`canon₃_similar_canonU_wrap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem valid_map_names_of_lt (dim : ℕ → ℕ) (ltr : ℕ → Letter) (N : List ℕ) (ℓ : ℕ → ℕ)
    (h : ∀ n ∈ N, ℓ n < dim (ltr n).1) : Valid dim (N.map ltr) (N.map ℓ) := by
  unfold Valid
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact h

/-- An assignment by a valid index list reads valid indices at its distinct names. -/
theorem assign_lt_of_valid (dim : ℕ → ℕ) (ltr : ℕ → Letter) :
    ∀ (N l : List ℕ) (base : ℕ → ℕ), Valid dim (N.map ltr) l → N.Nodup → ∀ n ∈ N, assign base N l n < dim (ltr n).1
  | [], _, _, _, _, n, h => absurd h List.not_mem_nil
  | m :: N, [], _, hv, _, _, _ => by cases hv
  | m :: N, a :: l, base, hv, hnd, n, hn => by
      simp only [List.map_cons] at hv
      obtain ⟨ha, hv'⟩ := List.forall₂_cons.mp hv
      have hm : m ∉ N := (List.nodup_cons.mp hnd).1
      simp only [assign]
      by_cases hnN : n ∈ N
      · exact assign_lt_of_valid dim ltr N l _ hv' (List.nodup_cons.mp hnd).2 n hnN
      · have e : n = m := (List.mem_cons.mp hn).resolve_right hnN
        subst e
        rw [assign_of_not_mem _ N l hnN, Function.update_self]
        exact ha

/-- **Capping maps that agree on the valid index lists**, at the same ghosts listed in another order, gives maps that
agree on the valid index lists. -/
theorem ghostCapMap_congr (dim : ℕ → ℕ) (ltr : ℕ → Letter) {GA GB : List CTree} (hG : GA.Perm GB)
    (hnd : (GA.flatMap CTree.legs).Nodup) {N N' : List ℕ} (hN' : N'.Nodup)
    (hsub : ∀ n ∈ N, n ∈ N' ∨ n ∈ (readers GA N).flatMap CTree.legs) {RA RB : List ℕ → ℂ}
    (hR : ∀ ℓ : ℕ → ℕ, (∀ n ∈ N, ℓ n < dim (ltr n).1) → RA (N.map ℓ) = RB (N.map ℓ))
    {l : List ℕ} (hl : Valid dim (N'.map ltr) l) :
    ghostCapMap (fun n => dim (ltr n).1) GA N N' RA l = ghostCapMap (fun n => dim (ltr n).1) GB N N' RB l := by
  unfold ghostCapMap
  rw [ghostCapV_perm _ hG hnd]
  have hrd : ∀ n, n ∈ (readers GA N).flatMap CTree.legs → n ∈ (readers GB N).flatMap CTree.legs := fun n hn => by
    have hp : (readers GA N).Perm (readers GB N) := hG.filter _
    exact (hp.flatMap_right _).subset hn
  unfold ghostCapV
  refine sumVars_congr_on _ _ _ _ _ fun ℓ' hv => ?_
  congr 1
  refine hR ℓ' fun n hn => ?_
  by_cases hr : n ∈ (readers GB N).flatMap CTree.legs
  · exact hv.1 n hr
  · rw [hv.2 n hr]
    rcases hsub n hn with h | h
    · exact assign_lt_of_valid dim ltr N' l _ hl hN' n h
    · exact absurd (hrd n h) hr

namespace OState.Similar

variable {dim : ℕ → ℕ} {A B : OState D}

/-- **Similar states with their ghost roots wrapped are similar.** -/
theorem wrapped (h : A.Similar dim B) : A.wrapRoot.Similar dim B.wrapRoot :=
  ⟨h.base, h.verts.map _, h.blacks, h.pieces, h.cname, h.seg, h.fringes, h.ltr, h.legs, h.corners, h.white, h.outer,
    h.whites⟩

/-- The ghosts of similar states are the same up to order. -/
theorem ghostList_perm (h : A.Similar dim B) : A.ghostList.Perm B.ghostList := by
  unfold OState.ghostList
  refine (h.verts.flatMap_right _).append ?_
  rw [h.fringes]
  exact h.blacks.flatten.flatMap_right _

theorem mem_ghostLegs_iff (h : A.Similar dim B) (n : ℕ) : n ∈ A.ghostLegsAll ↔ n ∈ B.ghostLegsAll := by
  unfold OState.ghostLegsAll
  exact (h.ghostList_perm.flatMap_right _).mem_iff

/-- The cleaned readings of the faces of similar states agree. -/
theorem canonBase_reading_eq (h : A.Similar dim B) {L : List D} (hL : ∀ w ∈ L, A.C.faceColour w = false) :
    A.canonBase.deco.reading L = B.canonBase.deco.reading L := by
  refine Deco.reading_congr_seg _ _ h.right_eq ?_ fun w hw => ?_
  · show (fun e => if e ∈ A.blacks.flatten then fringeClean (A.fringes e) else A.fringes e) =
      fun e => if e ∈ B.blacks.flatten then fringeClean (B.fringes e) else B.fringes e
    funext e
    rw [h.fringes]
    by_cases he : e ∈ A.blacks.flatten
    · rw [ite_eq_left he, ite_eq_left (h.blacks.flatten.mem_iff.mp he)]
    · rw [ite_eq_right he, ite_eq_right (fun h' => he (h.blacks.flatten.mem_iff.mpr h'))]
  · show (A.seg (A.S.right w)).filter (ghostKeep A.ghostLegsAll) = (B.seg (B.S.right w)).filter (ghostKeep B.ghostLegsAll)
    have hb : A.black (A.S.right w) = false := by rw [OState.black_right]; exact hL w hw
    rw [h.seg _ hb, ← h.S_eq]
    refine List.filter_congr fun x _ => ?_
    cases x with
    | inl n => simp only [ghostKeep]; rw [decide_eq_decide.mpr (h.mem_ghostLegs_iff n)]
    | inr _ => rfl

end OState.Similar

section Canon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **Similar states with every ghost removed at once are similar.** -/
theorem OState.Similar.canonU {A B : OState D} (hA : UInv Kt letters decs PM A) {ds₀ : List D}
    (hp : A.pieces = [.face ds₀]) (h : A.Similar Kt.dim B) : (A.canonU Kt).Similar Kt.dim (B.canonU Kt) := by
  have huA := uinv_canonU hA hp
  have hnd : (A.ghostList.flatMap CTree.legs).Nodup := uinv_ghostLegs_nodup hA
  have hpB : B.pieces = [.face ds₀] := by rw [← h.pieces]; exact hp
  have hds : ds₀ ∈ A.whites.map (·.ds) ++ facePieces A.pieces :=
    List.mem_append_right _ (by rw [hp]; simp [facePieces])
  have hwA : ∀ w ∈ ds₀, A.C.faceColour w = false := uinv_face_white hA hds
  refine ⟨h.base, h.verts.map _, h.blacks, h.pieces, h.cname, fun d hd => ?_, ?_, h.ltr, ?_, h.corners, ?_,
    fun l hl => ?_, ?_⟩
  · show (A.seg d).filter (ghostKeep A.ghostLegsAll) = (B.seg d).filter (ghostKeep B.ghostLegsAll)
    rw [h.seg d hd]
    refine List.filter_congr fun x _ => ?_
    cases x with
    | inl n => simp only [ghostKeep]; rw [decide_eq_decide.mpr (h.mem_ghostLegs_iff n)]
    | inr _ => rfl
  · show (fun e => if e ∈ A.blacks.flatten then fringeClean (A.fringes e) else A.fringes e) =
      fun e => if e ∈ B.blacks.flatten then fringeClean (B.fringes e) else B.fringes e
    funext e
    rw [h.fringes]
    by_cases he : e ∈ A.blacks.flatten
    · rw [ite_eq_left he, ite_eq_left (h.blacks.flatten.mem_iff.mp he)]
    · rw [ite_eq_right he, ite_eq_right (fun h' => he (h.blacks.flatten.mem_iff.mpr h'))]
  · show (A.legs.filter fun n => !decide (n ∈ A.ghostLegsAll)).Perm (B.legs.filter fun n => !decide (n ∈ B.ghostLegsAll))
    refine (h.legs.filter _).trans (List.Perm.of_eq (List.filter_congr fun n _ => ?_))
    rw [decide_eq_decide.mpr (h.mem_ghostLegs_iff n)]
  · intro L hL w hw
    refine h.white L ?_ w hw
    have e : (A.canonU Kt).whites.map (·.ds) = A.whites.map (·.ds) := by
      simp only [OState.canonU, List.map_map, Function.comp_def]
    rw [e] at hL; exact hL
  · -- the outer maps
    show ghostCapMap (fun n => Kt.dim (A.ltr n).1) A.ghostList (itemLegs A.frame.outerReading)
        (itemLegs A.canonBase.frame.outerReading) A.outerMap l =
      ghostCapMap (fun n => Kt.dim (B.ltr n).1) B.ghostList (itemLegs B.frame.outerReading)
        (itemLegs B.canonBase.frame.outerReading) B.outerMap l
    have eN : B.frame.outerReading = A.frame.outerReading := h.outerReading_eq.symm
    have eN' : B.canonBase.frame.outerReading = A.canonBase.frame.outerReading := by
      rw [OState.outerReading_face (st := B.canonBase) hpB, OState.outerReading_face (st := A.canonBase) hp,
        h.canonBase_reading_eq hwA]
    rw [eN, eN', ← h.ltr]
    have hN' : (itemLegs A.canonBase.frame.outerReading).Nodup := by
      rw [OState.outerReading_face (st := A.canonBase) hp]
      unfold afterMark
      rw [itemLegs_rotate]
      exact List.nodup_rotate.mpr (uinv_reading_legs_nodup huA (L := ds₀)
        (List.mem_append_right _ (by show ds₀ ∈ facePieces A.pieces; rw [hp]; simp [facePieces])))
    refine ghostCapMap_congr Kt.dim A.ltr h.ghostList_perm hnd hN' (fun n hn => ?_) (fun ℓ hℓ => ?_) hl
    · have hn' : n ∈ itemLegs (A.deco.reading ds₀) := by
        rw [OState.outerReading_face hp, mem_itemLegs_afterMark] at hn; exact hn
      rcases canonBase_names_sub A ds₀ n hn' with h₁ | h₁
      · left; rw [OState.outerReading_face (st := A.canonBase) hp, mem_itemLegs_afterMark]; exact h₁
      · right
        have hr : readers A.ghostList (itemLegs A.frame.outerReading) = readers A.ghostList (itemLegs (A.deco.reading ds₀)) :=
          readers_congr_mem _ fun g _ m _ => by rw [OState.outerReading_face hp, mem_itemLegs_afterMark]
        rw [hr]; exact h₁
    · exact h.outer _ (valid_map_names_of_lt Kt.dim A.ltr _ ℓ hℓ)
  · -- the inner maps
    obtain ⟨ws, p, f⟩ := h.whites
    refine ⟨ws.map fun w => ⟨w.ds, ghostCapMap (fun n => Kt.dim (B.ltr n).1) B.ghostList
      (itemLegs (B.deco.reading w.ds)) (itemLegs (B.canonBase.deco.reading w.ds)) w.R⟩, p.map _, ?_⟩
    show List.Forall₂ _ (A.whites.map _) _
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_mem f fun w hw w' hww => ⟨hww.1, fun l hl => ?_⟩
    have hL : w.ds ∈ A.whites.map (·.ds) ++ facePieces A.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
    have hwL : ∀ x ∈ w.ds, A.C.faceColour x = false := uinv_face_white hA hL
    show ghostCapMap _ A.ghostList (itemLegs (A.deco.reading w.ds)) (itemLegs (A.canonBase.deco.reading w.ds)) w.R l =
      ghostCapMap _ B.ghostList (itemLegs (B.deco.reading w'.ds)) (itemLegs (B.canonBase.deco.reading w'.ds)) w'.R l
    rw [← hww.1, ← h.reading_eq hwL, ← h.canonBase_reading_eq hwL, ← h.ltr]
    have hN' : (itemLegs (A.canonBase.deco.reading w.ds)).Nodup :=
      uinv_reading_legs_nodup huA (L := w.ds) (by
        have e : (A.canonU Kt).whites.map (·.ds) = A.whites.map (·.ds) := by
          simp only [OState.canonU, List.map_map, Function.comp_def]
        rw [show (A.canonU Kt).pieces = A.pieces from rfl, e]; exact hL)
    refine ghostCapMap_congr Kt.dim A.ltr h.ghostList_perm hnd hN' (canonBase_names_sub A w.ds) (fun ℓ hℓ => ?_) hl
    exact hww.2 _ (valid_map_names_of_lt Kt.dim A.ltr _ ℓ hℓ)

/-- **The canonical cleaned state after a move is similar to the state with every ghost removed at once, its ghost
roots wrapped and every ghost removed again.** -/
theorem canon₃_similar_canonU_wrap {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : (st.canon₃ Kt).Similar Kt.dim ((st.canonU Kt).wrapRoot.canonU Kt) := by
  have h₁ := (dropGhosts_similar_canonU hu hp).wrapped
  have hu₁ := uinv_wrapRoot (uinv_dropGhosts' hu hp)
  have hp₁ : (st.dropGhosts Kt).wrapRoot.pieces = [.face ds₀] := by
    show (st.dropGhosts Kt).pieces = _; rw [dropGhosts_pieces]; exact hp
  exact h₁.canonU hu₁ hp₁

/-- **The cleaning after a move is similar to the state with every ghost removed at once, its ghost roots wrapped and
every ghost removed again.** -/
theorem clean₃_similar_canonU_wrap {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : (st.clean₃ Kt).Similar Kt.dim ((st.canonU Kt).wrapRoot.canonU Kt) :=
  (clean₃_similar_canon₃ hu hp).trans (canon₃_similar_canonU_wrap hu hp)

end Canon


/-! ## Host visits read by names, up to similarity -/

theorem forall₂_comp_rel {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hT : ∀ a b c, R a b → S b c → T a c) : ∀ {l : List α} {m : List β} {n : List γ},
    List.Forall₂ R l m → List.Forall₂ S m n → List.Forall₂ T l n
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hab r, .cons hbc s => .cons (hT _ _ _ hab hbc) (forall₂_comp_rel hT r s)

/-- **A host visit read by names, up to similarity**: a state similar to the state after the visit is again the visit,
read by names. -/
theorem VisitFacts.of_similar {dim : ℕ → ℕ} {t T T₂ : OState D} {pl : VisitPlan D} (vf : VisitFacts dim t T pl)
    (h : T₂.Similar dim T) : VisitFacts dim t T₂ pl := by
  have hb : T₂.base = t.base := h.base.trans vf.base
  have hblack : T₂.black = t.black := OState.black_of_base hb
  have hblack' : T.black = t.black := OState.black_of_base vf.base
  refine
  { memQ := vf.memQ, blackQ := vf.blackQ, shoreQ := vf.shoreQ, hostCycle := vf.hostCycle, hostBlack := vf.hostBlack,
    last := vf.last, fsd_len := vf.fsd_len, fsd_off := vf.fsd_off, csd_some := vf.csd_some, ne := vf.ne,
    ends := vf.ends, nodup := vf.nodup, fresh := vf.fresh, sides := vf.sides, segOld := vf.segOld,
    base := hb, cname := h.cname.trans vf.cname, ltr := h.ltr.trans vf.ltr, pieces := h.pieces.trans vf.pieces,
    verts_old := vf.verts_old, verts := h.verts.trans vf.verts,
    fringes := fun e => by rw [h.fringes]; exact vf.fringes e,
    seg := fun u hu => by rw [h.seg u (by rw [hblack]; exact hu)]; exact vf.seg u hu,
    legs := h.legs.trans vf.legs, corners := h.corners.trans vf.corners, white := h.white,
    whites := ?_, outer := fun ℓ hv => ?_ }
  · obtain ⟨ws, p, f⟩ := vf.whites
    obtain ⟨ws', p', f'⟩ := h.symm.whites
    obtain ⟨m, fm, pm⟩ := perm_forall₂ p f'
    have fm' := forall₂_imp_mem fm (S := fun w₁ w₂ => w₁ ∈ ws ∧ (w₁.ds = w₂.ds ∧
      ∀ l, Valid dim ((itemLegs (T.deco.reading w₁.ds)).map T.ltr) l → w₁.R l = w₂.R l)) fun x hx y hxy => ⟨hx, hxy⟩
    refine ⟨m, pm.trans p', forall₂_comp_rel (fun w w₁ w₂ hR hS => ?_) f fm'⟩
    obtain ⟨hmem, hds, hS⟩ := hS
    refine ⟨hR.1.trans hds, fun ℓ hv => ?_⟩
    have hwh : ∀ x ∈ w.ds, T₂.C.faceColour x = false := fun x hx => by
      rw [h.faceColour_eq]
      exact vf.white _ (List.mem_append_left _ (List.mem_map_of_mem (p.subset hmem))) x (hR.1 ▸ hx)
    rw [h.reading_eq hwh] at hv ⊢
    rw [← hS _ (by rw [← hR.1, vf.ltr]; exact hv)]
    exact hR.2 ℓ hv
  · rw [h.outerReading_eq] at hv ⊢
    rw [h.outer _ (by rw [h.outerReading_eq, h.ltr, vf.ltr]; exact hv)]
    exact vf.outer ℓ hv

end SymPlGH.Decision.Even.Open
