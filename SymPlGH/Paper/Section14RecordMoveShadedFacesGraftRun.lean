module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesEntry
public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveM2Geometry
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesShape

/-!
# The run of the graft (proof of Lemma 14.23)

In a cycle listed from a dart, the dart before an element and the dart after it are the last of the part before it
(or the first dart) and the first of the part after it (or the first dart) (`IsCycleList.pred_of_split`,
`IsCycleList.succ_of_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Cycles

variable {D : Type} {p : Equiv.Perm D}

theorem IsCycleList.step {l X Y : List D} {a b : D} (h : IsCycleList p l) (e : l = X ++ a :: b :: Y) : p a = b := by
  subst e
  have hi : X.length < (X ++ a :: b :: Y).length := by simp
  have h1 : X.length + 1 < (X ++ a :: b :: Y).length := by simp
  have h3 := h.2.2 X.length hi
  have hl : (X ++ a :: b :: Y)[X.length] = a := by simp
  have hr : (X ++ a :: b :: Y)[(X.length + 1) % (X ++ a :: b :: Y).length]'(Nat.mod_lt _ (by simp)) = b := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem, Nat.mod_eq_of_lt h1]
    simp [List.getElem?_append_right]
  rw [hl, hr] at h3
  exact h3

theorem IsCycleList.wrap_graft {x a : D} {X : List D} (h : IsCycleList p (x :: (X ++ [a]))) : p a = x := by
  have hi : X.length + 1 < (x :: (X ++ [a])).length := by simp
  have h3 := h.2.2 (X.length + 1) hi
  have hl : (x :: (X ++ [a]))[X.length + 1] = a := by simp
  have hr : (x :: (X ++ [a]))[(X.length + 1 + 1) % (x :: (X ++ [a])).length]'(Nat.mod_lt _ (by simp)) = x := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem]
    have : (X.length + 1 + 1) % (x :: (X ++ [a])).length = 0 := by simp
    rw [this]; rfl
  rw [hl, hr] at h3
  exact h3

/-- The dart before an element of a cycle listed from `x`. -/
theorem IsCycleList.pred_of_split {x y : D} {A B : List D} (h : IsCycleList p (x :: (A ++ y :: B))) :
    p ((A.getLast?).getD x) = y := by
  rcases List.eq_nil_or_concat A with rfl | ⟨A', z, rfl⟩
  · exact IsCycleList.step h (X := []) (Y := B) (by simp)
  · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.getD_some]
    exact IsCycleList.step h (X := x :: A') (Y := B) (by simp)

/-- The dart after an element of a cycle listed from `x`. -/
theorem IsCycleList.succ_of_split {x y : D} {A B : List D} (h : IsCycleList p (x :: (A ++ y :: B))) :
    p y = (B.head?).getD x := by
  cases B with
  | nil => simpa using IsCycleList.wrap_graft (X := A) h
  | cons b B => simpa using IsCycleList.step h (X := x :: A) (Y := B) (by simp)

end Cycles

/-! ## The dart before a dart of a face -/

section Rotations

variable {α : Type}

theorem rotate_getElem_pred {D : List α} (hnd : D.Nodup) {j m k : ℕ} (hm : m < D.length) (hm1 : 1 ≤ m)
    (hk : k < D.length) (h : (D.rotate j)[m]'(by simpa using hm) = D[k]) :
    (D.rotate (D.length - 1))[k]'(by simpa using hk) = (D.rotate j)[m - 1]'(by simp; omega) := by
  have hn : 0 < D.length := by omega
  rw [List.getElem_rotate] at h ⊢
  rw [List.getElem_rotate]
  have hi : (m + j) % D.length = k := (hnd.getElem_inj_iff).mp h
  congr 1
  rw [← hi]
  have e : m + j + (D.length - 1) = (m - 1 + j) + D.length := by omega
  rw [Nat.mod_add_mod, e, Nat.add_mod_right]

theorem rotate_getElem_pred_head {D : List α} (hnd : D.Nodup) {j k : ℕ} (hn : 2 ≤ D.length)
    (hk : k < D.length) (h : (D.rotate j)[0]'(by simp; omega) = D[k]) :
    (D.rotate (D.length - 1))[k]'(by simpa using hk) = (D.rotate j)[D.length - 1]'(by simp; omega) := by
  rw [List.getElem_rotate] at h ⊢
  rw [List.getElem_rotate]
  have hi : (0 + j) % D.length = k := (hnd.getElem_inj_iff).mp h
  congr 1
  rw [← hi, Nat.mod_add_mod, Nat.zero_add, Nat.add_comm]

end Rotations

/-! ## The entry of `P_x` in its old face -/

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The rest of the entry of `P_x` after the stretch of `J`** is the run of the old tree of `x` from the corner of
`P_x` to the corner of the root of `x` after the move (or the ends, when one of them is the old root). -/
theorem sb_last₂_delim (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ u ∈ st.verts, ((st.liftAt c).bbNorm e₀).bbH₂ pl ∈ u.ds ∧ ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧
      Delim (if u.root = ((st.liftAt c).bbNorm e₀).bbRe₂ pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRe₂ pl)))
        (if u.root = ((st.liftAt c).bbNorm e₀).bbRx pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRx pl)))
        (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length) tr.citems := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨-, ⟨w₂, hw₂, j₂, hW₂, -⟩⟩ := bbW_link hu hp spot e₀ dat
  have hx₂ : S₀.bbRe₂ pl = st.S.right (facePerm st.S e₀) := by
    show S₀.S.right (facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₂ pl))).val = stretchItemsOf (r.sbParts d).J := by
    rw [hx₂, hinv, hFx, he₀]; rfl
  have hxw₂ : S₀.bbRe₂ pl ∈ w₂.ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₂
  have hm₀ := hm
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hPf : r.graph.sbP d ∈ f.1 := by
    rw [← hP]; rw [hds, List.mem_rotate] at hxw₂; exact mem_face_of_dartsOf e hxw₂
  have hff : r.faces.getD (faceOf r (r.graph.sbP d)) ([], [], 0) = f := (faceOf_getD hI.facesNodup.1 hf hPf).1
  set k := f.1.idxOf (r.graph.sbP d) with hkdef
  have hk : k < f.1.length := List.idxOf_lt_length_of_mem hPf
  have hDk : (dartsOf e f.1)[k]'(by rw [hlenD]; exact hk) = S₀.bbRe₂ pl := by
    have h1 := List.getElem_of_eq hval.symm hk
    rw [List.getElem_map] at h1
    apply e.injective
    apply Fin.ext
    rw [← h1, hP]
    exact List.getElem_idxOf hk
  have hwhite : ∀ w ∈ w₂.ds, st.C.faceColour w = false :=
    uinv_face_white hu (L := w₂.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₂))
  obtain ⟨u, A, B, hu', hdsu, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm₀ hwhite k (by omega) (by omega)
  -- the dart before `P_x` in its face
  have hcyc₂ := (inv₁.records.whiteCycle _ dat.memW₂).1
  have hndW : (pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl]).Nodup := IsCycleList.nodup hcyc₂
  have hrot : pl.w₂ :: pl.L₂ ++ [S₀.bbRe₂ pl] = (dartsOf e f.1).rotate (j + j₂) := by
    rw [hW₂, hds, List.rotate_rotate]
  have hndD : (dartsOf e f.1).Nodup := by
    have := hndW; rw [hrot] at this; exact List.nodup_rotate.mp this
  set z := (pl.w₂ :: pl.L₂).getLast (List.cons_ne_nil _ _) with hz
  set m := (pl.w₂ :: pl.L₂).length with hmdef
  have hmlen : m < (dartsOf e f.1).length := by
    have := congrArg List.length hrot; simp only [List.length_append, List.length_singleton,
      List.length_rotate] at this; omega
  have hgm : ((dartsOf e f.1).rotate (j + j₂))[m]'(by simpa using hmlen) =
      (dartsOf e f.1)[k]'(by rw [hlenD]; exact hk) := by
    rw [hDk, ← List.getElem_of_eq hrot (by simp [hmdef])]
    simp [hmdef]
  have hpred := rotate_getElem_pred hndD hmlen (by simp [hmdef]) (by rw [hlenD]; exact hk) hgm
  have hgz : ((dartsOf e f.1).rotate (j + j₂))[m - 1]'(by simp; omega) = z := by
    rw [← List.getElem_of_eq hrot (by simp [hmdef]), List.getElem_append_left (by simp [hmdef]),
      hz, List.getLast_eq_getElem]
  have hrz : st.S.right z = S₀.bbH₂ pl := by
    have := hcyc₂.run_last
    show _ = st.S.left⁻¹ (S₀.bbRe₂ pl)
    rw [← this]
    show _ = st.S.left⁻¹ (st.S.left (st.S.right _))
    simp [hz]
  rw [hpred, hgz, hrz] at hdsu
  -- the entry
  have hlastE : (r.sbG₂ d).2.1.getLastD [] = f.2.1[k]'(by omega) := by
    show (endAt r.program (r.sbF₂ d) (r.graph.sbP d)).2.1.getLastD [] = _
    unfold Record.sbF₂
    rw [hff]
    exact getLastD_rotate_idx f.2.1 k (by omega) []
  rw [hDk, hJ'] at hent
  have hG : ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length = G := by
    rw [hlastE, hent, List.drop_left]
  -- the corners next to the white corner
  have hcycu := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  simp only at hcycu
  rw [hdsu] at hcycu
  have hndu := IsCycleList.nodup hcycu
  have hpr := IsCycleList.pred_of_split hcycu
  have hsc := IsCycleList.succ_of_split hcycu
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₂ pl) = S₀.bbH₂ pl := rfl
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRx pl :: (pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])) :=
    inv₁.records.vertCycle (S₀.bbRx pl, pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])
      (by rw [dat.verts]; exact List.mem_cons_self)
  have hxcyc' : IsCycleList st.S.left⁻¹ (S₀.bbRx pl :: (pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl] ++ [S₀.bbH₂ pl])) := by
    rw [List.append_assoc]; exact hxcyc
  have hwr : st.S.left⁻¹ (S₀.bbH₂ pl) = S₀.bbRx pl := IsCycleList.wrap_graft hxcyc'
  have hA : A.getLast?.map st.cname = if u.root = S₀.bbRe₂ pl then none else some (st.cname (S₀.bbRe₂ pl)) := by
    have e1 : (A.getLast?).getD u.root = S₀.bbRe₂ pl := (st.S.left⁻¹).injective (hpr.trans hc₂.symm)
    rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
    · simp only [List.getLast?_nil, Option.getD_none] at e1
      simp [e1]
    · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRe₂ pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  have hB : B.head?.map st.cname = if u.root = S₀.bbRx pl then none else some (st.cname (S₀.bbRx pl)) := by
    have e1 : (B.head?).getD u.root = S₀.bbRx pl := hsc.symm.trans hwr
    cases B with
    | nil => simp only [List.head?_nil, Option.getD_none] at e1; simp [e1]
    | cons b B =>
      simp only [List.head?_cons, Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRx pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  rw [hA, hB] at hDl
  refine ⟨u, hu', by rw [hdsu]; simp, tr, htr, ?_⟩
  rw [hG]
  exact hDl

/-- **The rest of the entry of `Q_y` after the stretch of `I`** is the run of the old tree of `y` from the corner of
`Q_y` to the corner of the root of `y` after the move (or the ends, when one of them is the old root). -/
theorem sb_last₁_delim (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ u ∈ st.verts, ((st.liftAt c).bbNorm e₀).bbH₁ pl ∈ u.ds ∧ ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧
      Delim (if u.root = ((st.liftAt c).bbNorm e₀).bbRe₁ pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRe₁ pl)))
        (if u.root = ((st.liftAt c).bbNorm e₀).bbRy pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRy pl)))
        (((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length) tr.citems := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨⟨w₂, hw₂, j₂, hW₂, -⟩, -⟩ := bbW_link hu hp spot e₀ dat
  have hx₂ : S₀.bbRe₁ pl = st.S.right e₀ := by
    show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hP : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₂, hRx, he₀]; rfl
  have hJ' : r.stretchItems (e (st.S.right (S₀.bbRe₁ pl))).val = stretchItemsOf (r.sbParts d).I := by
    rw [hx₂, hinv, he₀]; rfl
  have hxw₂ : S₀.bbRe₁ pl ∈ w₂.ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₂
  have hm₀ := hm
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hPf : r.graph.sbQ d ∈ f.1 := by
    rw [← hP]; rw [hds, List.mem_rotate] at hxw₂; exact mem_face_of_dartsOf e hxw₂
  have hff : r.faces.getD (faceOf r (r.graph.sbQ d)) ([], [], 0) = f := (faceOf_getD hI.facesNodup.1 hf hPf).1
  set k := f.1.idxOf (r.graph.sbQ d) with hkdef
  have hk : k < f.1.length := List.idxOf_lt_length_of_mem hPf
  have hDk : (dartsOf e f.1)[k]'(by rw [hlenD]; exact hk) = S₀.bbRe₁ pl := by
    have h1 := List.getElem_of_eq hval.symm hk
    rw [List.getElem_map] at h1
    apply e.injective
    apply Fin.ext
    rw [← h1, hP]
    exact List.getElem_idxOf hk
  have hwhite : ∀ w ∈ w₂.ds, st.C.faceColour w = false :=
    uinv_face_white hu (L := w₂.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₂))
  obtain ⟨u, A, B, hu', hdsu, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm₀ hwhite k (by omega) (by omega)
  -- the dart before `P_x` in its face
  have hcyc₂ := (inv₁.records.whiteCycle _ dat.memW₁).1
  have hndW : (pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl]).Nodup := IsCycleList.nodup hcyc₂
  have hrot : pl.w₁ :: pl.L₁ ++ [S₀.bbRe₁ pl] = (dartsOf e f.1).rotate (j + j₂) := by
    rw [hW₂, hds, List.rotate_rotate]
  have hndD : (dartsOf e f.1).Nodup := by
    have := hndW; rw [hrot] at this; exact List.nodup_rotate.mp this
  set z := (pl.w₁ :: pl.L₁).getLast (List.cons_ne_nil _ _) with hz
  set m := (pl.w₁ :: pl.L₁).length with hmdef
  have hmlen : m < (dartsOf e f.1).length := by
    have := congrArg List.length hrot; simp only [List.length_append, List.length_singleton,
      List.length_rotate] at this; omega
  have hgm : ((dartsOf e f.1).rotate (j + j₂))[m]'(by simpa using hmlen) =
      (dartsOf e f.1)[k]'(by rw [hlenD]; exact hk) := by
    rw [hDk, ← List.getElem_of_eq hrot (by simp [hmdef])]
    simp [hmdef]
  have hpred := rotate_getElem_pred hndD hmlen (by simp [hmdef]) (by rw [hlenD]; exact hk) hgm
  have hgz : ((dartsOf e f.1).rotate (j + j₂))[m - 1]'(by simp; omega) = z := by
    rw [← List.getElem_of_eq hrot (by simp [hmdef]), List.getElem_append_left (by simp [hmdef]),
      hz, List.getLast_eq_getElem]
  have hrz : st.S.right z = S₀.bbH₁ pl := by
    have := hcyc₂.run_last
    show _ = st.S.left⁻¹ (S₀.bbRe₁ pl)
    rw [← this]
    show _ = st.S.left⁻¹ (st.S.left (st.S.right _))
    simp [hz]
  rw [hpred, hgz, hrz] at hdsu
  -- the entry
  have hlastE : (r.sbG₁ d).2.1.getLastD [] = f.2.1[k]'(by omega) := by
    show (endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).2.1.getLastD [] = _
    unfold Record.sbF₁
    rw [hff]
    exact getLastD_rotate_idx f.2.1 k (by omega) []
  rw [hDk, hJ'] at hent
  have hG : ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length = G := by
    rw [hlastE, hent, List.drop_left]
  -- the corners next to the white corner
  have hcycu := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  simp only at hcycu
  rw [hdsu] at hcycu
  have hndu := IsCycleList.nodup hcycu
  have hpr := IsCycleList.pred_of_split hcycu
  have hsc := IsCycleList.succ_of_split hcycu
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₁ pl) = S₀.bbH₁ pl := rfl
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRy pl :: (pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])) :=
    inv₁.records.vertCycle (S₀.bbRy pl, pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hxcyc' : IsCycleList st.S.left⁻¹ (S₀.bbRy pl :: (pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl] ++ [S₀.bbH₁ pl])) := by
    rw [List.append_assoc]; exact hxcyc
  have hwr : st.S.left⁻¹ (S₀.bbH₁ pl) = S₀.bbRy pl := IsCycleList.wrap_graft hxcyc'
  have hA : A.getLast?.map st.cname = if u.root = S₀.bbRe₁ pl then none else some (st.cname (S₀.bbRe₁ pl)) := by
    have e1 : (A.getLast?).getD u.root = S₀.bbRe₁ pl := (st.S.left⁻¹).injective (hpr.trans hc₂.symm)
    rcases List.eq_nil_or_concat A with rfl | ⟨A', a, rfl⟩
    · simp only [List.getLast?_nil, Option.getD_none] at e1
      simp [e1]
    · simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRe₁ pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  have hB : B.head?.map st.cname = if u.root = S₀.bbRy pl then none else some (st.cname (S₀.bbRy pl)) := by
    have e1 : (B.head?).getD u.root = S₀.bbRy pl := hsc.symm.trans hwr
    cases B with
    | nil => simp only [List.head?_nil, Option.getD_none] at e1; simp [e1]
    | cons b B =>
      simp only [List.head?_cons, Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRy pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  rw [hA, hB] at hDl
  refine ⟨u, hu', by rw [hdsu]; simp, tr, htr, ?_⟩
  rw [hG]
  exact hDl

theorem headD_rotate_eq {α : Type} (L : List α) (i : ℕ) (hL : 0 < L.length) (dflt : α) :
    (L.rotate i).headD dflt = L[i % L.length]'(Nat.mod_lt _ hL) := by
  have hne : L.rotate i ≠ [] := by simp; exact List.ne_nil_of_length_pos hL
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem? , List.getElem?_eq_getElem (by simpa using hL)]
  simp [List.getElem_rotate]

/-- **The head entry of the face of `Q_y`, listed to end at `Q_y`**, is the stretch on the edge of `w₁`, then the run
of the old tree of `x` at its corner `e₁`, ending at the corner of `P_x` (or the end, when it is the old root). -/
theorem sb_head₁_delim (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ u ∈ st.verts, e₀ ∈ u.ds ∧ ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧ ∃ (S₁ G : List RItem) (c₁ : Option ℕ),
      (r.sbG₁ d).2.1.headD [] = S₁ ++ G ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₁ d).1 ∧ w ≠ r.graph.sbQ d) ∧
      Delim c₁ (if u.root = ((st.liftAt c).bbNorm e₀).bbRe₂ pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRe₂ pl))) G tr.citems := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, -⟩, -⟩ := bbW_link hu hp spot e₀ dat
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hxw₁ : S₀.bbRe₁ pl ∈ w₁.ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₁
  have hm₀ := hm
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hQf : r.graph.sbQ d ∈ f.1 := by
    rw [← hQ]; rw [hds, List.mem_rotate] at hxw₁; exact mem_face_of_dartsOf e hxw₁
  have hff : r.faces.getD (faceOf r (r.graph.sbQ d)) ([], [], 0) = f := (faceOf_getD hI.facesNodup.1 hf hQf).1
  set q := f.1.idxOf (r.graph.sbQ d) with hqdef
  have hq : q < f.1.length := List.idxOf_lt_length_of_mem hQf
  have hDq : (dartsOf e f.1)[q]'(by rw [hlenD]; exact hq) = S₀.bbRe₁ pl := by
    have h1 := List.getElem_of_eq hval.symm hq
    rw [List.getElem_map] at h1
    apply e.injective
    apply Fin.ext
    rw [← h1, hQ]
    exact List.getElem_idxOf hq
  have hn : 0 < f.1.length := by omega
  set k := (q + 1) % f.1.length with hkdef
  have hk : k < f.1.length := Nat.mod_lt _ hn
  have hwhite : ∀ w ∈ w₁.ds, st.C.faceColour w = false :=
    uinv_face_white hu (L := w₁.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₁))
  obtain ⟨u, A, B, hu', hdsu, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm₀ hwhite k (by omega) (by omega)
  -- the dart before the `k`-th dart is `Q_y`
  have hpq : ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))[k]'(by simp; omega) = S₀.bbRe₁ pl := by
    rw [List.getElem_rotate, ← hDq]
    congr 1
    rw [hlenD, hkdef, Nat.mod_add_mod]
    have e : q + 1 + (f.1.length - 1) = q + f.1.length := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hre : st.S.right (S₀.bbRe₁ pl) = e₀ := by rw [hx₁, hinv]
  rw [hpq, hre] at hdsu
  -- the entry
  have hheadE : (r.sbG₁ d).2.1.headD [] = f.2.1[k]'(by omega) := by
    show (endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).2.1.headD [] = _
    unfold Record.sbF₁
    rw [hff]
    show (f.2.1.rotate (q + 1)).headD [] = _
    rw [headD_rotate_eq f.2.1 (q + 1) (by omega) []]
    simp only [hlen, hkdef]
  -- the corner after `e₁`
  have hcycu := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  simp only at hcycu
  rw [hdsu] at hcycu
  have hndu := IsCycleList.nodup hcycu
  have hsc := IsCycleList.succ_of_split hcycu
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRx pl :: (pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])) :=
    inv₁.records.vertCycle (S₀.bbRx pl, pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])
      (by rw [dat.verts]; exact List.mem_cons_self)
  have hst : st.S.left⁻¹ e₀ = S₀.bbRe₂ pl := by
    rw [← he]; exact IsCycleList.step hxcyc (X := S₀.bbRx pl :: pl.dsX) (Y := [S₀.bbH₂ pl]) (by simp)
  have hB : B.head?.map st.cname = if u.root = S₀.bbRe₂ pl then none else some (st.cname (S₀.bbRe₂ pl)) := by
    have e1 : (B.head?).getD u.root = S₀.bbRe₂ pl := hsc.symm.trans hst
    cases B with
    | nil => simp only [List.head?_nil, Option.getD_none] at e1; simp [e1]
    | cons b B =>
      simp only [List.head?_cons, Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRe₂ pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  rw [hB] at hDl
  have hn2 : 2 ≤ f.1.length := by
    have h1 := congrArg List.length hW₁
    have h2 := congrArg List.length hds
    simp only [List.length_append, List.length_cons, List.length_singleton, List.length_rotate] at h1 h2
    omega
  have hkq : k ≠ q := by
    rw [hkdef]
    intro h
    by_cases hq1 : q + 1 < f.1.length
    · rw [Nat.mod_eq_of_lt hq1] at h; omega
    · have : q + 1 = f.1.length := by omega
      rw [this, Nat.mod_self] at h
      omega
  have hfk : f.1[k]'hk = (e ((dartsOf e f.1)[k]'(by rw [hlenD]; exact hk))).val := by
    have h1 := List.getElem_of_eq hval.symm hk
    rw [List.getElem_map] at h1
    exact h1
  have hnd1 : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  refine ⟨u, hu', by rw [hdsu]; simp, tr, htr, _, G, _, by rw [hheadE, hent],
    ⟨(e ((dartsOf e f.1)[k]'(by rw [hlenD]; exact hk))).val, by rw [hRx], ?_, ?_⟩, hDl⟩
  · show _ ∈ (r.faces.getD (faceOf r (r.graph.sbQ d)) ([], [], 0)).1
    rw [hff, ← hfk]; exact List.getElem_mem hk
  · intro h
    apply hkq
    have h2 : f.1[k]'hk = f.1[q]'hq := by rw [hfk, h]; exact (List.getElem_idxOf hq).symm
    exact (hnd1.getElem_inj_iff).mp h2

/-- **The head entry of the face of `P_x`, listed to end at `P_x`**, is the stretch on the edge of `w₂`, then the run
of the old tree of `y` at its corner `e₂`, ending at the corner of `Q_y` (or the end, when it is the old root). -/
theorem sb_head₂_delim (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    ∃ u ∈ st.verts, ((st.liftAt c).bbNorm e₀).bbE₂ pl ∈ u.ds ∧ ∃ tr, ((e u.root).val, tr) ∈ r.vertexTrees ∧ ∃ (S₁ G : List RItem) (c₁ : Option ℕ),
      (r.sbG₂ d).2.1.headD [] = S₁ ++ G ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₂ d).1 ∧ w ≠ r.graph.sbP d) ∧
      Delim c₁ (if u.root = ((st.liftAt c).bbNorm e₀).bbRe₁ pl then none
          else some (st.cname (((st.liftAt c).bbNorm e₀).bbRe₁ pl))) G tr.citems := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hinv : ∀ x, st.S.right (st.S.right x) = x := st.C.pairInvolutive
  obtain ⟨-, ⟨w₁, hw₁, j₁, hW₁, -⟩⟩ := bbW_link hu hp spot e₀ dat
  have hx₁ : S₀.bbRe₂ pl = st.S.right (facePerm st.S e₀) := by
    show S₀.S.right (facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hFx : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hQ : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₁, hRx, hFx, he₀]; rfl
  have hxw₁ : S₀.bbRe₂ pl ∈ w₁.ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw₁
  have hm₀ := hm
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  obtain ⟨-, j, t, hds, -, -⟩ := hm
  have hQf : r.graph.sbP d ∈ f.1 := by
    rw [← hQ]; rw [hds, List.mem_rotate] at hxw₁; exact mem_face_of_dartsOf e hxw₁
  have hff : r.faces.getD (faceOf r (r.graph.sbP d)) ([], [], 0) = f := (faceOf_getD hI.facesNodup.1 hf hQf).1
  set q := f.1.idxOf (r.graph.sbP d) with hqdef
  have hq : q < f.1.length := List.idxOf_lt_length_of_mem hQf
  have hDq : (dartsOf e f.1)[q]'(by rw [hlenD]; exact hq) = S₀.bbRe₂ pl := by
    have h1 := List.getElem_of_eq hval.symm hq
    rw [List.getElem_map] at h1
    apply e.injective
    apply Fin.ext
    rw [← h1, hQ]
    exact List.getElem_idxOf hq
  have hn : 0 < f.1.length := by omega
  set k := (q + 1) % f.1.length with hkdef
  have hk : k < f.1.length := Nat.mod_lt _ hn
  have hwhite : ∀ w ∈ w₁.ds, st.C.faceColour w = false :=
    uinv_face_white hu (L := w₁.ds) (List.mem_append_left _ (List.mem_map_of_mem hw₁))
  obtain ⟨u, A, B, hu', hdsu, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm₀ hwhite k (by omega) (by omega)
  -- the dart before the `k`-th dart is `Q_y`
  have hpq : ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))[k]'(by simp; omega) = S₀.bbRe₂ pl := by
    rw [List.getElem_rotate, ← hDq]
    congr 1
    rw [hlenD, hkdef, Nat.mod_add_mod]
    have e : q + 1 + (f.1.length - 1) = q + f.1.length := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have hre : st.S.right (S₀.bbRe₂ pl) = S₀.bbE₂ pl := by rw [hx₁, hinv, ← he]; rfl
  rw [hpq, hre] at hdsu
  -- the entry
  have hheadE : (r.sbG₂ d).2.1.headD [] = f.2.1[k]'(by omega) := by
    show (endAt r.program (r.sbF₂ d) (r.graph.sbP d)).2.1.headD [] = _
    unfold Record.sbF₂
    rw [hff]
    show (f.2.1.rotate (q + 1)).headD [] = _
    rw [headD_rotate_eq f.2.1 (q + 1) (by omega) []]
    simp only [hlen, hkdef]
  -- the corner after `e₁`
  have hcycu := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  simp only at hcycu
  rw [hdsu] at hcycu
  have hndu := IsCycleList.nodup hcycu
  have hsc := IsCycleList.succ_of_split hcycu
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRy pl :: (pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])) :=
    inv₁.records.vertCycle (S₀.bbRy pl, pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hst : st.S.left⁻¹ (S₀.bbE₂ pl) = S₀.bbRe₁ pl :=
    IsCycleList.step hxcyc (X := S₀.bbRy pl :: pl.dsY) (Y := [S₀.bbH₁ pl]) (by simp)
  have hB : B.head?.map st.cname = if u.root = S₀.bbRe₁ pl then none else some (st.cname (S₀.bbRe₁ pl)) := by
    have e1 : (B.head?).getD u.root = S₀.bbRe₁ pl := hsc.symm.trans hst
    cases B with
    | nil => simp only [List.head?_nil, Option.getD_none] at e1; simp [e1]
    | cons b B =>
      simp only [List.head?_cons, Option.getD_some] at e1 ⊢
      rw [e1] at hndu ⊢
      have hne : u.root ≠ S₀.bbRe₁ pl := fun h => by
        rw [List.nodup_cons] at hndu
        exact hndu.1 (by rw [h]; simp)
      simp [hne]
  rw [hB] at hDl
  have hn2 : 2 ≤ f.1.length := by
    have h1 := congrArg List.length hW₁
    have h2 := congrArg List.length hds
    simp only [List.length_append, List.length_cons, List.length_singleton, List.length_rotate] at h1 h2
    omega
  have hkq : k ≠ q := by
    rw [hkdef]
    intro h
    by_cases hq1 : q + 1 < f.1.length
    · rw [Nat.mod_eq_of_lt hq1] at h; omega
    · have : q + 1 = f.1.length := by omega
      rw [this, Nat.mod_self] at h
      omega
  have hfk : f.1[k]'hk = (e ((dartsOf e f.1)[k]'(by rw [hlenD]; exact hk))).val := by
    have h1 := List.getElem_of_eq hval.symm hk
    rw [List.getElem_map] at h1
    exact h1
  have hnd1 : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  refine ⟨u, hu', by rw [hdsu]; simp, tr, htr, _, G, _, by rw [hheadE, hent],
    ⟨(e ((dartsOf e f.1)[k]'(by rw [hlenD]; exact hk))).val, by rw [hRx], ?_, ?_⟩, hDl⟩
  · show _ ∈ (r.faces.getD (faceOf r (r.graph.sbP d)) ([], [], 0)).1
    rw [hff, ← hfk]; exact List.getElem_mem hk
  · intro h
    apply hkq
    have h2 : f.1[k]'hk = f.1[q]'hq := by rw [hfk, h]; exact (List.getElem_idxOf hq).symm
    exact (hnd1.getElem_inj_iff).mp h2

end Entries

/-! ## The two runs at a corner -/

/-- **Two runs on either side of a corner that occurs once** stand next to each other around it. -/
theorem delim_join {L : List (RItem ⊕ ℕ)} {c₁ : Option ℕ} {k : ℕ} {Le Re : List RItem}
    (h₁ : Delim c₁ (some k) Le L) (h₂ : Delim (some k) none Re L)
    (hk : (L.filterMap fun x => x.getRight?).count k = 1) :
    ∃ CA, L = CA ++ Le.map Sum.inl ++ .inr k :: Re.map Sum.inl ∧ LeftEnd c₁ CA := by
  obtain ⟨CA, CB, e₁, hA, ⟨CB₀, rfl⟩⟩ := h₁
  obtain ⟨CA₂, CB₂, e₂, ⟨CA₀, rfl⟩, hB₂⟩ := h₂
  simp only [RightEnd] at hB₂
  subst hB₂
  have hc : ∀ (X : List (RItem ⊕ ℕ)), (X.filterMap fun x => x.getRight?).count k = 0 → Sum.inr k ∉ X := by
    intro X hX hm
    have : k ∈ X.filterMap fun x => x.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
    exact (List.count_pos_iff.mpr this).ne' hX
  have e : (CA ++ Le.map Sum.inl) ++ Sum.inr k :: CB₀ = CA₀ ++ Sum.inr k :: Re.map Sum.inl := by
    calc (CA ++ Le.map Sum.inl) ++ Sum.inr k :: CB₀ = L := by rw [e₁]
      _ = CA₀ ++ Sum.inr k :: Re.map Sum.inl := by rw [e₂]; simp
  have hcnt := hk
  rw [e₁] at hcnt
  have hcnt₂ := hk
  rw [e₂] at hcnt₂
  simp only [List.filterMap_append, List.filterMap_cons, Sum.getRight?_inr, List.count_append,
    List.count_cons_self] at hcnt hcnt₂
  have hn₁ : Sum.inr k ∉ CA ++ Le.map Sum.inl := hc _ (by simp only [List.filterMap_append, List.count_append]; omega)
  have hn₂ : Sum.inr k ∉ CB₀ := hc _ (by omega)
  have hn₃ : Sum.inr k ∉ CA₀ := hc _ (by
    simp only [List.filterMap_map] at hcnt₂ ⊢; omega)
  have hn₄ : Sum.inr k ∉ Re.map (Sum.inl : RItem → RItem ⊕ ℕ) := by simp
  obtain ⟨-, e'⟩ := split_of_once e hn₃ hn₄
  exact ⟨CA, by rw [e₁, e'], hA⟩

/-! ## The run of the graft at `P_x` -/

section GraftX

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

theorem eq_of_fst_nodup {β : Type} {l : List (ℕ × β)} (h : (l.map Prod.fst).Nodup) {a b : ℕ × β} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map h ha hb hab

theorem forall₂_fst_sb {P : VRec D → ℕ × RTree → Prop} {f : VRec D → ℕ} (hP : ∀ v w, P v w → f v = w.1) :
    ∀ {vs : List (VRec D)} {ws : List (ℕ × RTree)}, List.Forall₂ P vs ws → ws.map Prod.fst = vs.map f
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, hP _ _ h, forall₂_fst_sb hP hs]

/-- The vertex trees of a record that describes a state have distinct roots. -/
theorem vertexTrees_fst_nodup (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) :
    (r.vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs, hvs, hF⟩, -⟩, -⟩ := hd
  have hmap : r.vertexTrees.map Prod.fst = vs.map fun v => (e v.root).val :=
    forall₂_fst_sb (fun v w h => h.1) hF
  rw [hmap]
  have flat : (st.verts.map fun v => v.root :: v.ds).flatten.Nodup := by
    have h := hu.records.vertNodup
    rw [List.flatMap_def, List.map_map] at h
    exact h
  have hsub : (st.verts.map VRec.root).Sublist (st.verts.map fun v => v.root :: v.ds).flatten := by
    clear flat
    induction st.verts with
    | nil => exact List.Sublist.slnil
    | cons w L ih =>
      simp only [List.map_cons, List.flatten_cons, List.cons_append]
      exact (ih.trans (List.sublist_append_right _ _)).cons_cons _
  have hr : (vs.map VRec.root).Nodup := ((hvs.map VRec.root).nodup_iff).mpr (flat.sublist hsub)
  rw [show (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val by rw [List.map_map]; rfl]
  exact hr.map fun a b h => e.injective (Fin.ext h)

/-- **The run of the old tree of `x` at the graft corner**: re-rooted for the move, the tree of `x` reads the run of the
head entry of the face of `Q_y` (after the stretch at its head), the corner of `P_x`, and the rest of the entry of
`P_x` after the stretch of `J`, to its end. -/
theorem sb_x_graft (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ Le : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbG₁ d).2.1.headD [] = S₁ ++ Le ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₁ d).1 ∧ w ≠ r.graph.sbQ d) ∧
      (r.sbParts d).vx.1.2.citems = CA ++ (Le.map fun it => it.reroot r.sbKeyBound (r.sbParts d).vx.2).map Sum.inl ++
        .inr (r.graph.sbCname (r.graph.sbP d)) ::
          ((((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length).map
            fun it => it.reroot r.sbKeyBound (r.sbParts d).vx.2).map Sum.inl ∧
      LeftEnd c₁ CA ∧ (∀ it ∈ Le, it.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys) ∧
      ∀ it ∈ ((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length,
        it.key ∈ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have hx₂ : S₀.bbRe₂ pl = st.S.right (facePerm st.S e₀) := by
    show S₀.S.right (facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hR, hF, he₀]; rfl
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRx pl :: (pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])) :=
    inv₁.records.vertCycle (S₀.bbRx pl, pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl, S₀.bbH₂ pl])
      (by rw [dat.verts]; exact List.mem_cons_self)
  have hxcyc' : IsCycleList st.S.left⁻¹ (S₀.bbRx pl :: (pl.dsX ++ [pl.e₁, S₀.bbRe₂ pl] ++ [S₀.bbH₂ pl])) := by
    rw [List.append_assoc]; exact hxcyc
  have hwr : st.S.left⁻¹ (S₀.bbH₂ pl) = S₀.bbRx pl := IsCycleList.wrap_graft hxcyc'
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₂ pl) = S₀.bbH₂ pl := rfl
  have hst : st.S.left⁻¹ e₀ = S₀.bbRe₂ pl := by
    rw [← he]; exact IsCycleList.step hxcyc (X := S₀.bbRx pl :: pl.dsX) (Y := [S₀.bbH₂ pl]) (by simp)
  have hbRx : st.black (S₀.bbRx pl) = true := inv₁.root_black (v := ⟨S₀.bbRx pl, _, pl.Tx⟩)
    (by rw [dat.verts]; exact List.mem_cons_self)
  have hbRe₂ : st.black (S₀.bbRe₂ pl) = true := dat.toBBCore.black_re₂ inv₁
  have hneRx : S₀.bbRe₂ pl ≠ S₀.bbRx pl := by
    intro h
    have hnd := IsCycleList.nodup hxcyc
    rw [← h] at hnd
    simp at hnd
  have hcP : st.cname (S₀.bbRe₂ pl) = r.graph.sbCname (r.graph.sbP d) := by
    rw [hN _ hbRe₂, ← hP]; rfl
  have hrx : (e (S₀.bbRx pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    rw [← hwr, ← hc₂, ← hLinv, ← hLinv, hP]
  have hcRx : st.cname (S₀.bbRx pl) = r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := by
    rw [hN _ hbRx, ← hrx]; rfl
  have hcne : st.cname (S₀.bbRe₂ pl) ≠ st.cname (S₀.bbRx pl) := fun h => hneRx (hu.cname_inj _ _ hbRe₂ hbRx h)
  -- the two runs in the old tree of `x`
  obtain ⟨u, hu', hH, tr, htr, hD₂⟩ := sb_last₂_delim hd hu hp spot hI hs dat inv₁ he he₀
  obtain ⟨u', hu'', he', tr', htr', S₁, G, c₁, hhead, hw₁, hD₁⟩ := sb_head₁_delim hd hu hp spot hI hs dat inv₁ he he₀
  have hcyc' := hu.records.vertCycle (u'.root, u'.ds) (List.mem_map_of_mem hu'')
  have hH' : S₀.bbH₂ pl ∈ u'.root :: u'.ds := by
    have h1 := IsCycleList.apply_mem hcyc' (List.mem_cons_of_mem _ he')
    rw [hst] at h1
    have h2 := IsCycleList.apply_mem hcyc' h1
    rwa [hc₂] at h2
  have huu : u = u' := uinv_vert_unique hu hu' hu'' (List.mem_cons_of_mem _ hH) hH'
  subst huu
  have hnd₀ := vertexTrees_fst_nodup hd hu
  have htt : tr = tr' := by
    have := eq_of_fst_nodup hnd₀ htr htr' rfl
    simpa using this
  subst htt
  -- the tree of `x` in the record
  obtain ⟨hlt, v, hv, he₀v, hroot, hMv⟩ := sb_findIdx_spec hd hu e₀
  have hvu : v = u := uinv_vert_unique hu hv hu' he₀v (List.mem_cons_of_mem _ he')
  subst hvu
  have hix : r.vertexTrees.findIdx (fun w => decide (r.graph.SameCycle r.graph.L w.1 (e e₀))) =
      (r.sbParts d).ix := by
    show _ = r.vertexTrees.findIdx fun w => decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₁ d))
    rw [← he₀]
  rw [hix] at hlt hroot hMv
  have hmemx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hvx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) = ((e v.root).val, tr) :=
    eq_of_fst_nodup hnd₀ hmemx htr hroot.symm
  -- the corners of the old tree
  have hcn : tr.cornerNames.Nodup := by
    have hl := hMv.1.1
    rw [hvx] at hl
    have h1 : tr.cornerNames = v.tree.leaves := by
      rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, CTree.leaves_eq_items, ← hl]
    rw [h1]
    exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v hv
  have hkn : tr.keys.Nodup := by
    have h := hI.keysNodup
    exact (List.nodup_flatMap.mp h).1 tr (List.mem_append_left _ (List.mem_map.mpr ⟨_, htr, rfl⟩))
  have hkeys : ∀ {c₁ c₂ : Option ℕ} {G : List RItem}, Delim c₁ c₂ G tr.citems → ∀ it ∈ G,
      it.key ∈ tr.keys := by
    intro c₁ c₂ G hD it hit
    obtain ⟨CA, CB, hc, -, -⟩ := hD
    exact RTree.citems_key tr it (by rw [hc]; simp [hit])
  have hk₁ := hkeys hD₁
  have hk₂ := hkeys hD₂
  have hcntP := hS.cornerP
  have hvxdef : (r.sbParts d).vx = sbRerootAt r.graph r.sbKeyBound
      (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) :=
    rfl
  have hrootX := hS.rootX
  rw [hvxdef, hvx] at hcntP ⊢
  rw [hvx] at hrootX
  have hcnt : ∀ T : RTree, T.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1 →
      (T.citems.filterMap fun x => x.getRight?).count (r.graph.sbCname (r.graph.sbP d)) = 1 := fun T h => by
    rw [RTree.citems_corners]; exact h
  by_cases hr : v.root = S₀.bbRx pl
  · -- no re-rooting
    have hr' : (e v.root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by rw [hr, hrx]
    have hRP : v.root ≠ S₀.bbRe₂ pl := fun h => hneRx (h.symm.trans hr)
    simp only [sbRerootAt, hr', if_true] at hcntP ⊢
    rw [if_neg hRP, if_pos hr, hcP] at hD₂
    rw [if_neg hRP, hcP] at hD₁
    obtain ⟨CA, hCA, hLE⟩ := delim_join hD₁ hD₂ (hcnt tr hcntP)
    have hid : ∀ L : List RItem, (L.map fun it => it.reroot r.sbKeyBound []) = L := fun L => by
      simp [RItem.reroot]
    refine ⟨S₁, G, CA, c₁, hhead, hw₁, ?_, hLE, hk₁, hk₂⟩
    rw [hid, hid, hCA]
  · -- re-rooted at the corner of the new root
    have hr' : (e v.root).val ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := fun h => hr (by
      apply e.injective; apply Fin.ext; rw [h, hrx])
    have hk := hrootX hr'
    simp only [sbRerootAt, hr', if_false] at hcntP ⊢
    set k := r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) with hkdef
    set c₀ := r.graph.sbCname (e v.root).val with hc₀
    rw [if_neg hr, hcRx] at hD₂
    have h₂ := Delim.rerootIn r.sbKeyBound k c₀ tr hk hkn hcn hD₂
    have h₁ := Delim.rerootIn r.sbKeyBound k c₀ tr hk hkn hcn hD₁
    have hcPk : r.graph.sbCname (r.graph.sbP d) ≠ k := fun h => hcne (hcP.trans (h.trans hcRx.symm))
    have hend : ∀ o : Option ℕ, o = (if v.root = S₀.bbRe₂ pl then none else some (st.cname (S₀.bbRe₂ pl))) →
        rerootLeft k c₀ o = some (r.graph.sbCname (r.graph.sbP d)) ∧
          rerootRight k c₀ o = some (r.graph.sbCname (r.graph.sbP d)) := by
      intro o ho
      by_cases hRP : v.root = S₀.bbRe₂ pl
      · rw [if_pos hRP] at ho
        subst ho
        refine ⟨?_, ?_⟩ <;> simp only [rerootLeft, rerootRight, hc₀, hRP, hP]
      · rw [if_neg hRP, hcP] at ho
        subst ho
        refine ⟨?_, ?_⟩ <;> simp [rerootLeft, rerootRight, hcPk]
    rw [(hend _ rfl).1] at h₂
    rw [(hend _ rfl).2] at h₁
    have hnone : rerootRight k c₀ (some k) = none := by simp [rerootRight]
    rw [hnone] at h₂
    obtain ⟨CA, hCA, hLE⟩ := delim_join h₁ h₂ (hcnt _ hcntP)
    exact ⟨S₁, G, CA, _, hhead, hw₁, hCA, hLE, hk₁, hk₂⟩

/-- **The run of the old tree of `y` at the graft corner**: re-rooted for the move, the tree of `y` reads the run of the
head entry of the face of `P_x` (after the stretch at its head), the corner of `Q_y`, and the rest of the entry of
`Q_y` after the stretch of `I`, to its end. -/
theorem sb_y_graft (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds])
    (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ} {e₀ : D} {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) (hS : SBShape r d) :
    ∃ (S₁ Le : List RItem) (CA : List (RItem ⊕ ℕ)) (c₁ : Option ℕ),
      (r.sbG₂ d).2.1.headD [] = S₁ ++ Le ∧
      (∃ w, S₁ = r.stretchItems (r.graph.R w) ∧ w ∈ (r.sbF₂ d).1 ∧ w ≠ r.graph.sbP d) ∧
      (r.sbParts d).vy.1.2.citems = CA ++ (Le.map fun it => it.reroot r.sbKeyBound (r.sbParts d).vy.2).map Sum.inl ++
        .inr (r.graph.sbCname (r.graph.sbQ d)) ::
          ((((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length).map
            fun it => it.reroot r.sbKeyBound (r.sbParts d).vy.2).map Sum.inl ∧
      LeftEnd c₁ CA ∧ (∀ it ∈ Le, it.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys) ∧
      ∀ it ∈ ((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length,
        it.key ∈ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have hx₂ : S₀.bbRe₁ pl = st.S.right e₀ := by
    show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hP : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₂, hR, he₀]; rfl
  have he₂ : (e (S₀.bbE₂ pl)).val = r.graph.sbE₂ d := by
    show (e (facePerm st.S pl.e₁)).val = _; rw [he, hF, he₀]; rfl
  have hxcyc : IsCycleList st.S.left⁻¹ (S₀.bbRy pl :: (pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])) :=
    inv₁.records.vertCycle (S₀.bbRy pl, pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl, S₀.bbH₁ pl])
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hxcyc' : IsCycleList st.S.left⁻¹ (S₀.bbRy pl :: (pl.dsY ++ [S₀.bbE₂ pl, S₀.bbRe₁ pl] ++ [S₀.bbH₁ pl])) := by
    rw [List.append_assoc]; exact hxcyc
  have hwr : st.S.left⁻¹ (S₀.bbH₁ pl) = S₀.bbRy pl := IsCycleList.wrap_graft hxcyc'
  have hc₂ : st.S.left⁻¹ (S₀.bbRe₁ pl) = S₀.bbH₁ pl := rfl
  have hst : st.S.left⁻¹ (S₀.bbE₂ pl) = S₀.bbRe₁ pl :=
    IsCycleList.step hxcyc (X := S₀.bbRy pl :: pl.dsY) (Y := [S₀.bbH₁ pl]) (by simp)
  have hbRx : st.black (S₀.bbRy pl) = true := inv₁.root_black (v := ⟨S₀.bbRy pl, _, pl.Ty⟩)
    (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hbRe₂ : st.black (S₀.bbRe₁ pl) = true := dat.toBBCore.black_re₁ inv₁
  have hneRx : S₀.bbRe₁ pl ≠ S₀.bbRy pl := by
    intro h
    have hnd := IsCycleList.nodup hxcyc
    rw [← h] at hnd
    simp at hnd
  have hcP : st.cname (S₀.bbRe₁ pl) = r.graph.sbCname (r.graph.sbQ d) := by
    rw [hN _ hbRe₂, ← hP]; rfl
  have hrx : (e (S₀.bbRy pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by
    rw [← hwr, ← hc₂, ← hLinv, ← hLinv, hP]
  have hcRx : st.cname (S₀.bbRy pl) = r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := by
    rw [hN _ hbRx, ← hrx]; rfl
  have hcne : st.cname (S₀.bbRe₁ pl) ≠ st.cname (S₀.bbRy pl) := fun h => hneRx (hu.cname_inj _ _ hbRe₂ hbRx h)
  -- the two runs in the old tree of `x`
  obtain ⟨u, hu', hH, tr, htr, hD₂⟩ := sb_last₁_delim hd hu hp spot hI hs dat inv₁ he he₀
  obtain ⟨u', hu'', he', tr', htr', S₁, G, c₁, hhead, hw₁, hD₁⟩ := sb_head₂_delim hd hu hp spot hI hs dat inv₁ he he₀
  have hcyc' := hu.records.vertCycle (u'.root, u'.ds) (List.mem_map_of_mem hu'')
  have hH' : S₀.bbH₁ pl ∈ u'.root :: u'.ds := by
    have h1 := IsCycleList.apply_mem hcyc' (List.mem_cons_of_mem _ he')
    rw [hst] at h1
    have h2 := IsCycleList.apply_mem hcyc' h1
    rwa [hc₂] at h2
  have huu : u = u' := uinv_vert_unique hu hu' hu'' (List.mem_cons_of_mem _ hH) hH'
  subst huu
  have hnd₀ := vertexTrees_fst_nodup hd hu
  have htt : tr = tr' := by
    have := eq_of_fst_nodup hnd₀ htr htr' rfl
    simpa using this
  subst htt
  -- the tree of `x` in the record
  obtain ⟨hlt, v, hv, he₀v, hroot, hMv⟩ := sb_findIdx_spec hd hu (S₀.bbE₂ pl)
  have hvu : v = u := uinv_vert_unique hu hv hu' he₀v (List.mem_cons_of_mem _ he')
  subst hvu
  have hix : r.vertexTrees.findIdx (fun w => decide (r.graph.SameCycle r.graph.L w.1 (e (S₀.bbE₂ pl)))) =
      (r.sbParts d).iy := by
    show _ = r.vertexTrees.findIdx fun w => decide (r.graph.SameCycle r.graph.L w.1 (r.graph.sbE₂ d))
    rw [← he₂]
  rw [hix] at hlt hroot hMv
  have hmemx : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hvx : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) = ((e v.root).val, tr) :=
    eq_of_fst_nodup hnd₀ hmemx htr hroot.symm
  -- the corners of the old tree
  have hcn : tr.cornerNames.Nodup := by
    have hl := hMv.1.1
    rw [hvx] at hl
    have h1 : tr.cornerNames = v.tree.leaves := by
      rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, CTree.leaves_eq_items, ← hl]
    rw [h1]
    exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v hv
  have hkn : tr.keys.Nodup := by
    have h := hI.keysNodup
    exact (List.nodup_flatMap.mp h).1 tr (List.mem_append_left _ (List.mem_map.mpr ⟨_, htr, rfl⟩))
  have hkeys : ∀ {c₁ c₂ : Option ℕ} {G : List RItem}, Delim c₁ c₂ G tr.citems → ∀ it ∈ G,
      it.key ∈ tr.keys := by
    intro c₁ c₂ G hD it hit
    obtain ⟨CA, CB, hc, -, -⟩ := hD
    exact RTree.citems_key tr it (by rw [hc]; simp [hit])
  have hk₁ := hkeys hD₁
  have hk₂ := hkeys hD₂
  have hcntP := hS.cornerQ
  have hvxdef : (r.sbParts d).vy = sbRerootAt r.graph r.sbKeyBound
      (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) :=
    rfl
  have hrootY := hS.rootY
  rw [hvxdef, hvx] at hcntP ⊢
  rw [hvx] at hrootY
  have hcnt : ∀ T : RTree, T.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1 →
      (T.citems.filterMap fun x => x.getRight?).count (r.graph.sbCname (r.graph.sbQ d)) = 1 := fun T h => by
    rw [RTree.citems_corners]; exact h
  by_cases hr : v.root = S₀.bbRy pl
  · -- no re-rooting
    have hr' : (e v.root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by rw [hr, hrx]
    have hRP : v.root ≠ S₀.bbRe₁ pl := fun h => hneRx (h.symm.trans hr)
    simp only [sbRerootAt, hr', if_true] at hcntP ⊢
    rw [if_neg hRP, if_pos hr, hcP] at hD₂
    rw [if_neg hRP, hcP] at hD₁
    obtain ⟨CA, hCA, hLE⟩ := delim_join hD₁ hD₂ (hcnt tr hcntP)
    have hid : ∀ L : List RItem, (L.map fun it => it.reroot r.sbKeyBound []) = L := fun L => by
      simp [RItem.reroot]
    refine ⟨S₁, G, CA, c₁, hhead, hw₁, ?_, hLE, hk₁, hk₂⟩
    rw [hid, hid, hCA]
  · -- re-rooted at the corner of the new root
    have hr' : (e v.root).val ≠ r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := fun h => hr (by
      apply e.injective; apply Fin.ext; rw [h, hrx])
    have hk := hrootY hr'
    simp only [sbRerootAt, hr', if_false] at hcntP ⊢
    set k := r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) with hkdef
    set c₀ := r.graph.sbCname (e v.root).val with hc₀
    rw [if_neg hr, hcRx] at hD₂
    have h₂ := Delim.rerootIn r.sbKeyBound k c₀ tr hk hkn hcn hD₂
    have h₁ := Delim.rerootIn r.sbKeyBound k c₀ tr hk hkn hcn hD₁
    have hcPk : r.graph.sbCname (r.graph.sbQ d) ≠ k := fun h => hcne (hcP.trans (h.trans hcRx.symm))
    have hend : ∀ o : Option ℕ, o = (if v.root = S₀.bbRe₁ pl then none else some (st.cname (S₀.bbRe₁ pl))) →
        rerootLeft k c₀ o = some (r.graph.sbCname (r.graph.sbQ d)) ∧
          rerootRight k c₀ o = some (r.graph.sbCname (r.graph.sbQ d)) := by
      intro o ho
      by_cases hRP : v.root = S₀.bbRe₁ pl
      · rw [if_pos hRP] at ho
        subst ho
        refine ⟨?_, ?_⟩ <;> simp only [rerootLeft, rerootRight, hc₀, hRP, hP]
      · rw [if_neg hRP, hcP] at ho
        subst ho
        refine ⟨?_, ?_⟩ <;> simp [rerootLeft, rerootRight, hcPk]
    rw [(hend _ rfl).1] at h₂
    rw [(hend _ rfl).2] at h₁
    have hnone : rerootRight k c₀ (some k) = none := by simp [rerootRight]
    rw [hnone] at h₂
    obtain ⟨CA, hCA, hLE⟩ := delim_join h₁ h₂ (hcnt _ hcntP)
    exact ⟨S₁, G, CA, _, hhead, hw₁, hCA, hLE, hk₁, hk₂⟩

end GraftX

end SymPlGH.Paper.Section14Record