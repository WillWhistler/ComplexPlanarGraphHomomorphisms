module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherOuter

/-!
# The inner white faces away from `W` after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Before the move the inner faces of the record match, in some order, the inner white faces of the state; the face
matched by a face other than `W` does not hold the mate of the tip, and the face matched by `W` does
(`sl_white_index`). In the normal form for the doubled leaf the inner white faces are those holding the mate of the
tip, listed from it, then the others as they are (`blNorm_whites_split`), so the inner white faces of the case are
those away from the tip, with the merged face first when `W` is inner (`SLCase.Valid.ws_cases`). Through the strip
and the cleaning they give the inner white faces after the move, and the faces of the record other than the outer
face and `W`, carried through the move, match them in some order (`SLCase.Valid.other_faces_match`), when the legs
they read survive the cleaning.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Lists

theorem forall₂_eraseIdx_sl {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → ∀ k : ℕ, List.Forall₂ R (l.eraseIdx k) (m.eraseIdx k)
  | [], [], .nil, _ => by simp
  | _ :: _, _ :: _, .cons _ h₂, 0 => by simpa using h₂
  | _ :: _, _ :: _, .cons h₁ h₂, k + 1 => by
    simpa using List.Forall₂.cons h₁ (forall₂_eraseIdx_sl h₂ k)

theorem forall₂_perm_sl {α β : Type} {R : α → β → Prop} {l l' : List α} (hp : l.Perm l') :
    ∀ {m : List β}, List.Forall₂ R l m → ∃ m' : List β, m'.Perm m ∧ List.Forall₂ R l' m' := by
  induction hp with
  | nil => intro m h; exact ⟨m, List.Perm.refl _, h⟩
  | cons x _ ih =>
    intro m h
    cases h with
    | cons h₁ h₂ =>
      obtain ⟨m', hm', h'⟩ := ih h₂
      exact ⟨_, hm'.cons _, .cons h₁ h'⟩
  | swap x y t =>
    intro m h
    cases h with
    | cons h₁ h₂ =>
      cases h₂ with
      | cons h₃ h₄ => exact ⟨_, List.Perm.swap _ _ _, .cons h₃ (.cons h₁ h₄)⟩
  | trans _ _ ih₁ ih₂ =>
    intro m h
    obtain ⟨m₁, hm₁, h₁⟩ := ih₁ h
    obtain ⟨m₂, hm₂, h₂⟩ := ih₂ h₁
    exact ⟨m₂, hm₂.trans hm₁, h₂⟩

theorem forall₂_and_mem_sl {α β : Type} {R : α → β → Prop} {p : α → Prop} {q : β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, p a) → (∀ b ∈ m, q b) →
      List.Forall₂ (fun a b => R a b ∧ p a ∧ q b) l m
  | [], [], .nil, _, _ => .nil
  | a :: _, b :: _, .cons h₁ h₂, hp, hq => .cons ⟨h₁, hp a List.mem_cons_self, hq b List.mem_cons_self⟩
      (forall₂_and_mem_sl h₂ (fun x hx => hp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hq x (List.mem_cons_of_mem _ hx)))

theorem forall₂_comp_sl {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ R l m → List.Forall₂ S m n →
      List.Forall₂ (fun a c => ∃ b, R a b ∧ S b c) l n
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ h₂, .cons h₃ h₄ => .cons ⟨_, h₁, h₃⟩ (forall₂_comp_sl h₂ h₄)

/-- A list whose entries satisfy `q` exactly at the index `k` has the other entries as its `¬ q` part. -/
theorem filter_not_eq_eraseIdx_sl {α : Type} (q : α → Bool) :
    ∀ (m : List α) (k : ℕ), (∀ i (hi : i < m.length), (q m[i] = true ↔ i = k)) →
      m.filter (fun x => !q x) = m.eraseIdx k
  | [], _, _ => by simp
  | a :: m, 0, h => by
    have h₀ : q a = true := (h 0 (by simp)).2 rfl
    have hr : ∀ x ∈ m, (!q x) = true := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      cases hq : q m[i]
      · rfl
      · exact absurd (this.1 hq) (by omega)
    simp [h₀, List.filter_eq_self.mpr hr]
  | a :: m, k + 1, h => by
    have h₀ : q a = false := by
      cases hq : q a
      · rfl
      · exact absurd ((h 0 (by simp)).1 (by simpa using hq)) (by omega)
    have ih := filter_not_eq_eraseIdx_sl q m k fun i hi => by
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    simp [h₀, ih]

/-- A list whose entries satisfy `q` exactly at the index `k` has its entry there, if any, as its `q` part. -/
theorem filter_eq_getElem?_sl {α : Type} (q : α → Bool) :
    ∀ (m : List α) (k : ℕ), (∀ i (hi : i < m.length), (q m[i] = true ↔ i = k)) →
      m.filter q = m[k]?.toList
  | [], _, _ => by simp
  | a :: m, 0, h => by
    have h₀ : q a = true := (h 0 (by simp)).2 rfl
    have hr : ∀ x ∈ m, q x = false := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      cases hq : q m[i]
      · rfl
      · exact absurd (this.1 hq) (by omega)
    have hn : m.filter q = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [hr x hx]
    simp [h₀, hn]
  | a :: m, k + 1, h => by
    have h₀ : q a = false := by
      cases hq : q a
      · rfl
      · exact absurd ((h 0 (by simp)).1 (by simpa using hq)) (by omega)
    have ih := filter_eq_getElem?_sl q m k fun i hi => by
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]; omega
    simp [h₀, ih]

end Lists

/-! ## The normal form -/

section Norm

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- A white face listed from its first dart is itself. -/
theorem WRec.rotate_zero_sl (dc : Deco D) (w : WRec D) : w.rotate dc 0 = w := by
  obtain ⟨ds, R⟩ := w
  have htb : dc.tailBlock (ds.take 0) (ds.drop 0) = [] := by
    unfold Deco.tailBlock; split <;> rfl
  simp only [WRec.rotate, htb]
  simp [itemLegs]

/-- **The inner white faces of the normal form for the doubled leaf**: those holding the mate of the tip, listed from
it, then the others as they are. -/
theorem blNorm_whites_split (st : OState D) (c y : D) (s : Bool) :
    ((st.liftAt c).blNorm y s).whites =
      (st.whites.filter fun w => listHas (st.S.right y) w.ds).map
        (fun w => w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds)) ++
      st.whites.filter fun w => !listHas (st.S.right y) w.ds := by
  have e₀ : ((st.liftAt c).blNorm y s).whites =
      (st.whites.map fun w => w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds)).filter
        (fun w => listHas (st.S.right y) w.ds) ++
      (st.whites.map fun w => w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds)).filter
        (fun w => !listHas (st.S.right y) w.ds) := rfl
  have hmem : ∀ w : WRec D, listHas (st.S.right y)
      (w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds)).ds = listHas (st.S.right y) w.ds := by
    intro w
    unfold listHas
    exact decide_eq_decide.mpr ((WRec.rotate_ds_perm _ w _).mem_iff)
  rw [e₀, List.filter_map, List.filter_map]
  congr 1
  · congr 1
    exact List.filter_congr fun w _ => hmem w
  · have h₁ : (st.whites.filter ((fun w => !listHas (st.S.right y) w.ds) ∘
        fun w => w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds))) =
        st.whites.filter fun w => !listHas (st.S.right y) w.ds :=
      List.filter_congr fun w _ => by simp only [Function.comp_apply, hmem]
    rw [h₁]
    refine (List.map_congr_left fun w hw => ?_).trans (List.map_id _)
    have hn : st.S.right y ∉ w.ds := by
      have := (List.mem_filter.mp hw).2
      simpa [listHas] using this
    have hturn : blTurn (st.S.right y) w.ds = 0 := by unfold blTurn; simp [hn]
    rw [hturn, WRec.rotate_zero_sl]
    rfl

end Norm

/-! ## The faces away from `W` -/

section Match

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The inner white face matched by `W`**: of the inner white faces of the state matched, in order, by the inner faces
of the record, the face at index `i` holds the mate of the tip exactly when the face `i + 1` of the record is `W`. -/
theorem sl_white_index (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) {y : D}
    (ha : Applies r .shadedLeaf (e y).val) (hf : r.graph.slFinal (e y).val = false)
    {outer : List ℕ × List (List RItem) × ℕ} {inner : List (List ℕ × List (List RItem) × ℕ)}
    (hfaces : r.faces = outer :: inner) {ws : List (WRec D)}
    (hF : List.Forall₂ (fun f (w : WRec D) =>
      FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws) :
    ∀ i (hi : i < ws.length),
      (listHas (st.S.right y) ws[i].ds = true ↔ i + 1 = faceOf r (r.graph.L (e y).val)) := by
  intro i hi
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  obtain ⟨-, ⟨-, hR, -⟩, -⟩ := hd
  have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
      (r.graph.L (e y).val)).1 by rw [hM]; simp)
  have hil : i < inner.length := by rw [hF.length_eq]; exact hi
  have hm := (List.forall₂_iff_get.mp hF).2 i hil hi
  simp only [List.get_eq_getElem] at hm
  obtain ⟨-, j₀, t₀, hds, -⟩ := hm
  have hg : r.faces.getD (i + 1) ([], [], 0) = inner[i] := by
    rw [List.getD_eq_getElem?_getD, hfaces]; simp [hil]
  have hlt : i + 1 < r.faces.length := by rw [hfaces]; simp; omega
  constructor
  · intro hm'
    have hm'' : st.S.right y ∈ ws[i].ds := by simpa [listHas] using hm'
    rw [hds, List.mem_rotate] at hm''
    have h₁ := mem_face_of_dartsOf e hm''
    rw [hR] at h₁
    exact sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) hlt hFS.W_lt
      (by rw [hg]; exact h₁) hRW
  · intro hiW
    have h₁ : (e (st.S.right y)).val ∈ inner[i].1 := by
      rw [hR, ← hg, hiW]; exact hRW
    have : st.S.right y ∈ ws[i].ds := by
      rw [hds, List.mem_rotate]; exact mem_dartsOf_of_val e h₁
    simpa [listHas] using this

/-- **The inner white faces of the case**: the inner white faces of the state away from the mate of the tip, after
the merged face when `W` is inner (`W` is then not the outer face of the record), and alone when `W` is the outer
face of the record. -/
theorem SLCase.Valid.ws_cases (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hne : Nonempty k.Dart)
    {inner : List (List ℕ × List (List RItem) × ℕ)} (hfaces : r.faces.tail = inner) {wo : List (WRec D)}
    (hperm : wo.Perm st.whites)
    (hF : List.Forall₂ (fun f (w : WRec D) =>
      FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner wo) :
    (faceOf r (r.graph.L (e y).val) ≠ 0 ∧
      ∃ W' : WRec D, k.ws = W' :: st.whites.filter fun w => !listHas (st.S.right y) w.ds) ∨
    (faceOf r (r.graph.L (e y).val) = 0 ∧ k.ws = st.whites.filter fun w => !listHas (st.S.right y) w.ds) := by
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  have hR := hd.2.1.2.1
  obtain ⟨outer, inner₀, hfaces₀, ⟨ds₀, hp₀, hFMo⟩, wo₀, hperm₀, hF₀⟩ := hd.2.1.2.2.2.2.2.2.2
  have hin : inner₀ = inner := by rw [← hfaces, hfaces₀]; rfl
  subst hin
  have hidx := sl_white_index hd hu hrun ha hf hfaces₀ hF
  set iW := faceOf r (r.graph.L (e y).val) with hiW
  set q : WRec D → Bool := fun w => listHas (st.S.right y) w.ds with hq
  set k₀ := if iW = 0 then inner₀.length else iW - 1 with hk₀
  have hlenW : wo.length = inner₀.length := hF.length_eq.symm
  have hiff : ∀ i (hi : i < wo.length), (q wo[i] = true ↔ i = k₀) := by
    intro i hi
    have := hidx i hi
    have hil : i < inner₀.length := hlenW ▸ hi
    rw [hq]; dsimp only; rw [this, hk₀]
    split_ifs <;> omega
  have hN : (st.whites.filter q).Perm wo[k₀]?.toList :=
    (filter_eq_getElem?_sl q wo k₀ hiff) ▸ (hperm.filter q).symm
  set H := (st.whites.filter q).map
    (fun w => w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds)) with hH
  have hHlen : H.length = (wo[k₀]?.toList).length := by rw [hH, List.length_map]; exact hN.length_eq
  have hHle : H.length ≤ 1 := by rw [hHlen]; cases wo[k₀]? <;> simp
  have hS₀ : ∀ s, ((st.liftAt c).blNorm y s).whites = H ++ st.whites.filter fun w => !listHas (st.S.right y) w.ds :=
    fun s => blNorm_whites_split st c y s
  have hzero : iW = 0 → H = [] := by
    intro h0
    have : wo[k₀]? = none := by
      rw [hk₀]; simp only [h0, ↓reduceIte]; rw [← hlenW]; exact List.getElem?_eq_none le_rfl
    rw [this] at hHlen
    exact List.eq_nil_of_length_eq_zero hHlen
  have hnz : H ≠ [] → iW ≠ 0 := fun hne h0 => hne (hzero h0)
  -- the mate of the tip lies in the outer face of the record when `W` is outer in the state
  have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
      (r.graph.L (e y).val)).1 by rw [hM]; simp)
  have houter : st.S.right y ∈ ds → iW = 0 := by
    intro hy
    have hds : ds₀ = ds := by
      have h₂ := hp₀.symm.trans hp
      simpa using h₂
    obtain ⟨-, j₀, -, hds₀, -⟩ := hFMo
    have h₁ : (e (st.S.right y)).val ∈ outer.1 := by
      rw [← hds, hds₀, List.mem_rotate] at hy
      exact mem_face_of_dartsOf e hy
    rw [hR] at h₁
    have h0 : 0 < r.faces.length := by rw [hfaces₀]; simp
    exact (sb_face_idx_unique (ds := Prod.fst) hrun.facesNodup.1 ([], [], 0) h0 hFS.W_lt
      (by rw [hfaces₀]; exact h₁) hRW).symm
  -- the inner case: the merged face is first
  have hinner : ∀ (W₀ : WRec D) (restW : List (WRec D)),
      W₀ :: restW = H ++ st.whites.filter (fun w => !listHas (st.S.right y) w.ds) → st.S.right y ∈ W₀.ds →
      iW ≠ 0 ∧ restW = st.whites.filter fun w => !listHas (st.S.right y) w.ds := by
    intro W₀ restW hw hW₀
    rcases hHc : H with _ | ⟨h₀, H'⟩
    · exfalso
      rw [hHc, List.nil_append] at hw
      have : W₀ ∈ st.whites.filter fun w => !listHas (st.S.right y) w.ds := by rw [← hw]; exact List.mem_cons_self
      have := (List.mem_filter.mp this).2
      simp [listHas, hW₀] at this
    · have hH' : H' = [] := by
        have := hHle; rw [hHc, List.length_cons] at this; exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hHc, hH'] at hw
      exact ⟨hnz (by rw [hHc]; simp), (List.cons.inj hw).2⟩
  cases h with
  | lx pl he fresh move₁ dat =>
    have hw := dat.whites
    rw [hS₀] at hw
    have hRe : ((st.liftAt c).blNorm y false).bbRe₁ pl = st.S.right y := by
      show ((st.liftAt c).blNorm y false).S.right (((st.liftAt c).blNorm y false).blU pl false) = _
      rw [he]; rfl
    obtain ⟨h0, hrest⟩ := hinner _ _ hw.symm (by rw [← hRe]; exact List.mem_cons_self)
    exact .inl ⟨h0, _, by show _ :: pl.restW = _; rw [hrest]⟩
  | ly pl he fresh move₁ dat =>
    have hw := dat.whites
    rw [hS₀] at hw
    have hRe : ((st.liftAt c).blNorm y true).bbRe₂ pl = st.S.right y := by
      show ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blU pl true) = _
      rw [he]; rfl
    obtain ⟨h0, hrest⟩ := hinner _ _ hw.symm (by rw [← hRe]; exact List.mem_cons_self)
    exact .inl ⟨h0, _, by show _ :: pl.restW = _; rw [hrest]⟩
  | lxo pl he fresh move₁ dat w L hWo =>
    have hpcs : ((st.liftAt c).blNorm y false).pieces = [.face (ds.drop (blTurn (st.S.right y) ds) ++
        ds.take (blTurn (st.S.right y) ds))] := by
      rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    rw [hpcs, List.mem_singleton] at hWo
    have hy : st.S.right y ∈ ds := by
      have hm : st.S.right y ∈ ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
        injection hWo with hWo
        rw [← hWo]
        have : ((st.liftAt c).blNorm y false).S.right (((st.liftAt c).blNorm y false).blU pl false) =
            st.S.right y := by rw [he]; rfl
        rw [this]; exact List.mem_cons_self
      rw [List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_of_mem_drop hm
      · exact List.mem_of_mem_take hm
    have h0 := houter hy
    exact .inr ⟨h0, by show ((st.liftAt c).blNorm y false).whites = _; rw [hS₀, hzero h0, List.nil_append]⟩
  | lyo pl he fresh move₁ dat w L hWo =>
    have hpcs : ((st.liftAt c).blNorm y true).pieces = [.face (ds.drop (blTurn (st.S.right y) ds) ++
        ds.take (blTurn (st.S.right y) ds))] := by
      rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    rw [hpcs, List.mem_singleton] at hWo
    have hy : st.S.right y ∈ ds := by
      have hm : st.S.right y ∈ ds.drop (blTurn (st.S.right y) ds) ++ ds.take (blTurn (st.S.right y) ds) := by
        injection hWo with hWo
        rw [← hWo]
        have : ((st.liftAt c).blNorm y true).S.right (((st.liftAt c).blNorm y true).blU pl true) =
            st.S.right y := by rw [he]; rfl
        rw [this]; exact List.mem_cons_self
      rw [List.mem_append] at hm
      rcases hm with hm | hm
      · exact List.mem_of_mem_drop hm
      · exact List.mem_of_mem_take hm
    have h0 := houter hy
    exact .inr ⟨h0, by show ((st.liftAt c).blNorm y true).whites = _; rw [hS₀, hzero h0, List.nil_append]⟩
  | lyd pl he fresh move₁ dat =>
    exfalso
    obtain ⟨hE, -⟩ := lyd_unmarked hu hp spot laws hcp hb move hcd dat fresh move₁
    exact hE.false hne.some

/-- **The inner faces of the record other than `W` after the shaded doubled leaf**: carried through the move, they
match, in some order, the inner white faces of the state after the move other than the merged face (all of them
when `W` is the outer face of the record), when the legs they read after the move survive the cleaning. -/
theorem SLCase.Valid.other_faces_match (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hs : StageInv K letters r)
    (hcl : st.Clean) {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) (ha : Applies r .shadedLeaf (e y).val)
    (hf : r.graph.slFinal (e y).val = false) (hFsd : r.FormsSound K Kt) {r' : Record} (hext : r.Extends r')
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) {m' : ℕ} (e' : k.Dart ≃ Fin m')
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph (e y)) (e ((k.move₁.cut k.S₀.C).flag z)))
    (hsurv : ∀ (j : ℕ) (hj : j < r.faces.length), j ≠ faceOf r (r.graph.L (e y).val) →
      ∀ n ∈ readingLegs r'.program (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (Record.faceReading (r.slFi (e y).val (r.faces[j]))), n ∈ (k.final Kt).legs) :
    ∃ ws₀ : List (WRec k.Dart),
      ws₀.Perm (if faceOf r (r.graph.L (e y).val) = 0 then (k.final Kt).whites else (k.final Kt).whites.tail) ∧
      List.Forall₂ (fun f (w : WRec k.Dart) =>
          FaceMatch K r' (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) e'
            (k.final Kt).frame.dc.entry (k.final Kt).ltr f w.ds w.R ((k.final Kt).frame.dc.reading w.ds))
        ((if faceOf r (r.graph.L (e y).val) = 0 then r.faces.tail
          else r.faces.tail.eraseIdx (faceOf r (r.graph.L (e y).val) - 1)).map (r.slFi (e y).val)) ws₀ := by
  have hFS := slFaceShape_of_denotes hd hu hrun ha hf
  have hR := hd.2.1.2.1
  obtain ⟨outer, inner, hfaces, -, wo, hperm, hF⟩ := hd.2.1.2.2.2.2.2.2.2
  have hRW : r.graph.R (e y).val ∈ (r.slW (e y).val).1 := by
    obtain ⟨M, -, hM⟩ := hFS.ends
    exact List.mem_rotate.mp (show r.graph.R (e y).val ∈ (endAt r.program (r.slW (e y).val)
      (r.graph.L (e y).val)).1 by rw [hM]; simp)
  have hidx := sl_white_index hd hu hrun ha hf hfaces hF
  set iW := faceOf r (r.graph.L (e y).val) with hiW
  set k₀ := if iW = 0 then inner.length else iW - 1 with hk₀
  have hlenW : wo.length = inner.length := hF.length_eq.symm
  have hiff : ∀ i (hi : i < wo.length), (listHas (st.S.right y) wo[i].ds = true ↔ i = k₀) := by
    intro i hi
    have := hidx i hi
    have hil : i < inner.length := hlenW ▸ hi
    rw [this, hk₀]
    split_ifs <;> omega
  set O := st.whites.filter fun w => !listHas (st.S.right y) w.ds with hO
  have hfil := filter_not_eq_eraseIdx_sl (fun w : WRec D => listHas (st.S.right y) w.ds) wo k₀ hiff
  have hws₁O : (wo.eraseIdx k₀).Perm O := hfil ▸ hperm.filter _
  have hF₁ := forall₂_eraseIdx_sl hF k₀
  have hfaces' : (if iW = 0 then r.faces.tail else r.faces.tail.eraseIdx (iW - 1)) = inner.eraseIdx k₀ := by
    rw [hfaces, List.tail_cons, hk₀]
    split_ifs
    · exact (List.eraseIdx_of_length_le le_rfl).symm
    · rfl
  -- the old matches away from `W`, with their faces and white faces
  have hF₂ := forall₂_and_mem_sl (p := fun f => f ∈ r.faces)
    (q := fun w : WRec D => w ∈ st.whites ∧ st.S.right y ∉ w.ds) hF₁
    (fun f hf' => by rw [hfaces]; exact List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hf'))
    (fun w hw => by
      rw [← hfil] at hw
      obtain ⟨hw₁, hw₂⟩ := List.mem_filter.mp hw
      exact ⟨hperm.subset hw₁, by simpa [listHas] using hw₂⟩)
  -- the state after the move
  have hdeg := sl_deg_of_final hd hf
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨a, -⟩ := SLCase.Valid.next_verts h inv hdeg
  have hne : Nonempty k.Dart := ⟨a.root⟩
  obtain ⟨hUs, ds', hps⟩ := SLCase.Valid.strip_uinv laws hcp hu hp spot hb move hcd h hne
  have hfc := white_clean₃_form laws hUs hps
  have hsw : (k.next Kt).strip.whites =
      k.ws.map fun w => (⟨pullList (k.move₁.cut k.S₀.C).flag w.ds, w.R⟩ : WRec k.Dart) := rfl
  rw [hsw] at hfc
  have hwc := SLCase.Valid.ws_cases laws hcp h hd hu hrun hp spot hb move hcd ha hf hne
    (by rw [hfaces]; rfl) hperm hF
  have hFO : List.Forall₂ (fun (w : WRec D) (w' : WRec k.Dart) =>
      w'.ds = pullList (k.move₁.cut k.S₀.C).flag w.ds ∧
        FaceForm Kt (k.next Kt).strip ((k.next Kt).strip.clean₃ Kt) (pullList (k.move₁.cut k.S₀.C).flag w.ds)
          w.R w'.R) O (if iW = 0 then (k.final Kt).whites else (k.final Kt).whites.tail) := by
    rcases hwc with ⟨h0, W', hws⟩ | ⟨h0, hws⟩
    · have h0' : ¬ iW = 0 := h0
      simp only [h0', ↓reduceIte]
      rw [hws, List.map_cons] at hfc
      show List.Forall₂ _ O ((k.next Kt).strip.clean₃ Kt).whites.tail
      revert hfc
      generalize ((k.next Kt).strip.clean₃ Kt).whites = G
      intro hfc
      cases hfc with
      | cons _ h₂ => exact List.forall₂_map_left_iff.mp h₂
    · have h0' : iW = 0 := h0
      simp only [h0', ↓reduceIte]
      rw [hws] at hfc
      exact List.forall₂_map_left_iff.mp hfc
  obtain ⟨F', hF'p, hF'⟩ := forall₂_perm_sl hws₁O.symm hFO
  refine ⟨F', hF'p, ?_⟩
  rw [hfaces', List.forall₂_map_left_iff]
  refine (forall₂_comp_sl hF₂ hF').imp fun f w' ⟨w, ⟨hm, hfm, hw, hny⟩, hw'ds, hFF⟩ => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  have hjW : j ≠ iW := by
    intro hjW
    apply hny
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    have h₁ : (e (st.S.right y)).val ∈ (r.faces[j]).1 := by
      rw [hR]
      have hW' : r.faces.getD iW ([], [], 0) = r.slW (e y).val := rfl
      rw [← List.getD_eq_getElem _ ([], [], 0) hj, hjW, hW']
      exact hRW
    rw [hds, List.mem_rotate]
    exact mem_dartsOf_of_val e h₁
  exact SLCase.Valid.other_face_match_at hK h hd hu hrun hs hcl move ha hf hFsd hext hprog e' he' hj hjW hw hm
    (hsurv j hj hjW) ⟨pullList (k.move₁.cut k.S₀.C).flag w.ds, w.R⟩ w' rfl (fun _ => rfl) hw'ds hFF

end Match

end SymPlGH.Paper.Section14Record
