module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafSetup
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDarts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherEntries

/-!
# The faces away from `W` in the stripped state after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

An inner white face of the state that does not hold `right y` (the mate of the tip) is no face of the doubled leaf:
it holds neither of the two corners `Q_y`, `P_x` of the bigon. It is a white face of the normal form, listed as
before, and a white face of the library's state after the move, on the surviving darts; there, and after the strip
of the marks, it reads its entries as before (`SLCase.Valid.other_strip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
theorem cycle_inv_mem_sl {p : Equiv.Perm D} {L : List D} (h : IsCycleList p L) {x : D} (hx : x ∈ L) : p⁻¹ x ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← SymPlGH.Paper.Section14Record.cycle_rotate_pred_sl h i hi]
  exact List.mem_rotate.mp (List.getElem_mem _)

omit [Fintype D] [DecidableEq D] in
theorem stripSeg_entry_sl (dc : Deco D) (w w' : D) : dc.stripSeg.entry w w' = (dc.entry w w').filter notMark := by
  show (dc.fringeLegs (dc.right w)).map Sum.inl ++ (dc.seg (dc.right w')).filter notMark =
    ((dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right w')).filter notMark
  rw [List.filter_append]
  congr 1
  refine (List.filter_eq_self.mpr fun x hx => ?_).symm
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  simp [notMark]

section Other

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}

/-- **A face away from the doubled leaf has the contents of its white corners unchanged by the move.** -/
theorem SLCase.Valid.bbSeg_off_L {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hu : UInv Kt letters decs PM st) (move : LeafAt st.S st.OuterP (fun _ => False) y) {L : List D}
    (hcyc : IsCycleList (facePerm st.S) L) (hwhite : ∀ x ∈ L, st.C.faceColour x = false) (hny : st.S.right y ∉ L) :
    ∀ x' ∈ L, k.S₀.bbSeg k.pl Kt (k.S₀.S.right x') = k.S₀.seg (k.S₀.S.right x') := by
  obtain ⟨hS, -, -, -, hU⟩ := SymPlGH.Paper.Section14Record.SLCase.Valid.base h
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  -- the two corners of the bigon are not in the face
  have hfR : facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hnl : st.S.left y ∉ L := fun hm => hny (by
    have := cycle_inv_mem_sl hcyc hm
    rw [← hfR] at this
    simpa using this)
  have hφ : facePerm st.S y = st.S.right (st.S.left y) := move.phi_d
  have hφφ : facePerm st.S (facePerm st.S y) = y := by rw [hφ]; exact move.phi_phi_d st.C
  have hRφ : st.S.right (facePerm st.S y) = st.S.left y := by rw [hφ, hpair]
  have hRe : k.S₀.bbRe₁ k.pl ∉ L ∧ k.S₀.bbRe₂ k.pl ∉ L := by
    unfold OState.bbRe₁ OState.bbRe₂ OState.bbE₂
    rw [hS]
    unfold OState.blU OState.bbE₂ at hU
    rw [hS] at hU
    cases hs : k.s
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hU
      rw [hU, hRφ]; exact ⟨hny, hnl⟩
    · simp only [hs, ↓reduceIte] at hU
      have he₁ : k.pl.e₁ = facePerm st.S y := by
        apply (facePerm st.S).injective
        rw [hU, hφφ]
      rw [hU, he₁, hRφ]; exact ⟨hnl, hny⟩
  intro x' hx'
  have hφx : facePerm k.S₀.S x' ∈ L := by rw [hS]; exact hcyc.apply_mem hx'
  exact OState.bbSeg_off k.S₀ k.pl Kt (w := facePerm k.S₀.S x') (w' := x') rfl
    (fun e => hRe.1 (e ▸ hφx)) (fun e => hRe.2 (e ▸ hφx))

/-- **A face away from the doubled leaf after the move, stripped, reads its entries as before.** -/
theorem SLCase.Valid.strip_entry_off {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hu : UInv Kt letters decs PM st) (move : LeafAt st.S st.OuterP (fun _ => False) y) {L : List D}
    (hcyc : IsCycleList (facePerm st.S) L) (hwhite : ∀ x ∈ L, st.C.faceColour x = false) (hny : st.S.right y ∉ L) :
    ∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z' ∈ L →
      (k.next Kt).strip.frame.dc.entry z z' =
        st.frame.dc.entry ((k.move₁.cut k.S₀.C).flag z) ((k.move₁.cut k.S₀.C).flag z') := by
  obtain ⟨hS, -, -, -, hU⟩ := SymPlGH.Paper.Section14Record.SLCase.Valid.base h
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  -- the two corners of the bigon are not in the face
  have hfR : facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hnl : st.S.left y ∉ L := fun hm => hny (by
    have := cycle_inv_mem_sl hcyc hm
    rw [← hfR] at this
    simpa using this)
  have hφ : facePerm st.S y = st.S.right (st.S.left y) := move.phi_d
  have hφφ : facePerm st.S (facePerm st.S y) = y := by rw [hφ]; exact move.phi_phi_d st.C
  have hRφ : st.S.right (facePerm st.S y) = st.S.left y := by rw [hφ, hpair]
  have hRe : k.S₀.bbRe₁ k.pl ∉ L ∧ k.S₀.bbRe₂ k.pl ∉ L := by
    unfold OState.bbRe₁ OState.bbRe₂ OState.bbE₂
    rw [hS]
    unfold OState.blU OState.bbE₂ at hU
    rw [hS] at hU
    cases hs : k.s
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hU
      rw [hU, hRφ]; exact ⟨hny, hnl⟩
    · simp only [hs, ↓reduceIte] at hU
      have he₁ : k.pl.e₁ = facePerm st.S y := by
        apply (facePerm st.S).injective
        rw [hU, hφφ]
      rw [hU, he₁, hRφ]; exact ⟨hnl, hny⟩
  -- the entries
  have hdeco : k.S₀.deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := by
    cases h <;> rfl
  have hseg : ∀ x' ∈ L, k.S₀.bbSeg k.pl Kt (st.S.right x') = k.S₀.seg (st.S.right x') := by
    intro x' hx'
    have hφx : facePerm k.S₀.S x' ∈ L := by rw [hS]; exact hcyc.apply_mem hx'
    exact OState.bbSeg_off k.S₀ k.pl Kt (w := facePerm k.S₀.S x') (w' := x') rfl
      (fun e => hRe.1 (e ▸ hφx)) (fun e => hRe.2 (e ▸ hφx)) |>.trans (by rw [hS]) |> fun h' => by
        rw [← hS]; exact h'
  intro z z' hz'
  · set K := k.move₁.cut k.S₀.C
    set x' := K.flag z' with hx'
    have hent : (k.next Kt).strip.frame.dc.entry z z' =
        ((k.S₀.bbDeco k.pl Kt).entry (K.flag z) x').filter notMark := by
      show ((k.next Kt).deco.stripSeg).entry z z' = _
      rw [stripSeg_entry_sl]
      congr 1
      show ((k.S₀.bbDeco k.pl Kt).comap K.flag K.map.right K.colouring.shore).entry z z' = _
      exact Deco.comap_entry (k.S₀.bbDeco k.pl Kt) K.flag (fun e => K.mate e) z z'
    rw [hent]
    have hb' : st.black (st.S.right x') = false := by rw [OState.black_right]; exact hwhite x' hz'
    have hnm : ∀ x ∈ st.seg (st.S.right x'), notMark x = true := fun x hx => by
      obtain ⟨n, rfl⟩ := hu.seg_legs _ hb' x hx
      simp [notMark]
    show ((k.S₀.deco.fringeLegs (k.S₀.S.right (K.flag z))).map Sum.inl ++
      k.S₀.bbSeg k.pl Kt (k.S₀.S.right x')).filter notMark =
      (st.deco.fringeLegs (st.S.right (K.flag z))).map Sum.inl ++ st.seg (st.S.right x')
    have hR' : k.S₀.S.right = st.S.right := by rw [hS]
    rw [hR', hseg x' hz', List.filter_append]
    congr 1
    · have hfl : k.S₀.deco.fringeLegs = st.deco.fringeLegs := by rw [hdeco]; rfl
      rw [hfl]
      refine List.filter_eq_self.mpr fun x hx => ?_
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
      simp [notMark]
    · have hsg : k.S₀.seg = k.S₀.deco.seg := rfl
      rw [hsg, hdeco]
      show (Function.update st.seg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) (st.S.right x')).filter notMark = _
      by_cases hc : st.S.right x' = c
      · rw [hc, Function.update_self]
        rw [hc] at hnm
        simp only [List.filter_cons, notMark]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.and_false]
        exact List.filter_eq_self.mpr hnm
      · rw [Function.update_of_ne hc]
        exact List.filter_eq_self.mpr hnm

/-- **A white face away from the doubled leaf after the move, stripped**: its entries read as before, and it is a
white face of the stripped state on the surviving darts with the same map. -/
theorem SLCase.Valid.other_strip {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hu : UInv Kt letters decs PM st) (move : LeafAt st.S st.OuterP (fun _ => False) y) {w : WRec D}
    (hw : w ∈ st.whites) (hny : st.S.right y ∉ w.ds) :
    (∀ z z' : k.Dart, (k.move₁.cut k.S₀.C).flag z' ∈ w.ds →
      (k.next Kt).strip.frame.dc.entry z z' =
        st.frame.dc.entry ((k.move₁.cut k.S₀.C).flag z) ((k.move₁.cut k.S₀.C).flag z')) ∧
    ∃ w₁ ∈ (k.next Kt).strip.whites, w₁.ds = pullList (k.move₁.cut k.S₀.C).flag w.ds ∧ ∀ l, w₁.R l = w.R l := by
  obtain ⟨hS, -, -, -, hU⟩ := SymPlGH.Paper.Section14Record.SLCase.Valid.base h
  have hcyc : IsCycleList (facePerm st.S) w.ds := (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).1
  have hwhite : ∀ x ∈ w.ds, st.C.faceColour x = false := (hu.records.whiteCycle w.ds (List.mem_map_of_mem hw)).2
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  -- the two corners of the bigon are not in the face
  have hfR : facePerm st.S (st.S.right y) = st.S.left y := by
    show st.S.left (st.S.right (st.S.right y)) = st.S.left y
    rw [hpair]
  have hnl : st.S.left y ∉ w.ds := fun hm => hny (by
    have := cycle_inv_mem_sl hcyc hm
    rw [← hfR] at this
    simpa using this)
  have hφ : facePerm st.S y = st.S.right (st.S.left y) := move.phi_d
  have hφφ : facePerm st.S (facePerm st.S y) = y := by rw [hφ]; exact move.phi_phi_d st.C
  have hRφ : st.S.right (facePerm st.S y) = st.S.left y := by rw [hφ, hpair]
  have hRe : k.S₀.bbRe₁ k.pl ∉ w.ds ∧ k.S₀.bbRe₂ k.pl ∉ w.ds := by
    unfold OState.bbRe₁ OState.bbRe₂ OState.bbE₂
    rw [hS]
    unfold OState.blU OState.bbE₂ at hU
    rw [hS] at hU
    cases hs : k.s
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hU
      rw [hU, hRφ]; exact ⟨hny, hnl⟩
    · simp only [hs, ↓reduceIte] at hU
      have he₁ : k.pl.e₁ = facePerm st.S y := by
        apply (facePerm st.S).injective
        rw [hU, hφφ]
      rw [hU, he₁, hRφ]; exact ⟨hnl, hny⟩
  -- the entries
  have hdeco : k.S₀.deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := by
    cases h <;> rfl
  have hseg : ∀ x' ∈ w.ds, k.S₀.bbSeg k.pl Kt (st.S.right x') = k.S₀.seg (st.S.right x') := by
    intro x' hx'
    have hφx : facePerm k.S₀.S x' ∈ w.ds := by rw [hS]; exact hcyc.apply_mem hx'
    exact OState.bbSeg_off k.S₀ k.pl Kt (w := facePerm k.S₀.S x') (w' := x') rfl
      (fun e => hRe.1 (e ▸ hφx)) (fun e => hRe.2 (e ▸ hφx)) |>.trans (by rw [hS]) |> fun h' => by
        rw [← hS]; exact h'
  refine ⟨fun z z' hz' => ?_, ?_⟩
  · set K := k.move₁.cut k.S₀.C
    set x' := K.flag z' with hx'
    have hent : (k.next Kt).strip.frame.dc.entry z z' =
        ((k.S₀.bbDeco k.pl Kt).entry (K.flag z) x').filter notMark := by
      show ((k.next Kt).deco.stripSeg).entry z z' = _
      rw [stripSeg_entry_sl]
      congr 1
      show ((k.S₀.bbDeco k.pl Kt).comap K.flag K.map.right K.colouring.shore).entry z z' = _
      exact Deco.comap_entry (k.S₀.bbDeco k.pl Kt) K.flag (fun e => K.mate e) z z'
    rw [hent]
    have hb' : st.black (st.S.right x') = false := by rw [OState.black_right]; exact hwhite x' hz'
    have hnm : ∀ x ∈ st.seg (st.S.right x'), notMark x = true := fun x hx => by
      obtain ⟨n, rfl⟩ := hu.seg_legs _ hb' x hx
      simp [notMark]
    show ((k.S₀.deco.fringeLegs (k.S₀.S.right (K.flag z))).map Sum.inl ++
      k.S₀.bbSeg k.pl Kt (k.S₀.S.right x')).filter notMark =
      (st.deco.fringeLegs (st.S.right (K.flag z))).map Sum.inl ++ st.seg (st.S.right x')
    have hR' : k.S₀.S.right = st.S.right := by rw [hS]
    rw [hR', hseg x' hz', List.filter_append]
    congr 1
    · have hfl : k.S₀.deco.fringeLegs = st.deco.fringeLegs := by rw [hdeco]; rfl
      rw [hfl]
      refine List.filter_eq_self.mpr fun x hx => ?_
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
      simp [notMark]
    · have hsg : k.S₀.seg = k.S₀.deco.seg := rfl
      rw [hsg, hdeco]
      show (Function.update st.seg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) (st.S.right x')).filter notMark = _
      by_cases hc : st.S.right x' = c
      · rw [hc, Function.update_self]
        rw [hc] at hnm
        simp only [List.filter_cons, notMark]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.and_false]
        exact List.filter_eq_self.mpr hnm
      · rw [Function.update_of_ne hc]
        exact List.filter_eq_self.mpr hnm
  · -- the white face
    have hturn : blTurn (st.S.right y) w.ds = 0 := by unfold blTurn; simp [hny]
    set w₀ := w.rotate (st.liftAt c).deco 0 with hw₀
    have hw₀ds : w₀.ds = w.ds := by simp [hw₀, WRec.rotate]
    have hw₀R : ∀ l, w₀.R l = w.R l := by
      intro l
      have htb : (st.liftAt c).deco.tailBlock (w.ds.take 0) (w.ds.drop 0) = [] := by
        unfold Deco.tailBlock; split <;> rfl
      show w.R (l.drop (itemLegs ((st.liftAt c).deco.tailBlock (w.ds.take 0) (w.ds.drop 0))).length ++
        l.take (itemLegs ((st.liftAt c).deco.tailBlock (w.ds.take 0) (w.ds.drop 0))).length) = w.R l
      rw [htb]; simp [itemLegs]
    have hmem₀ : w₀ ∈ k.S₀.whites := by
      have key : ∀ s : Bool, w₀ ∈ ((st.liftAt c).blNorm y s).whites := by
        intro s
        have : ((st.liftAt c).blNorm y s).whites = ((st.liftAt c).blWs y s).filter
            (fun w => listHas ((st.liftAt c).S.right y) w.ds) ++ ((st.liftAt c).blWs y s).filter
            (fun w => !listHas ((st.liftAt c).S.right y) w.ds) := rfl
        rw [this]
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
        · show w₀ ∈ ((st.liftAt c).bbRerooted (blE (st.liftAt c).S y s)).whites.map _
          refine List.mem_map.mpr ⟨w, hw, ?_⟩
          show w.rotate (st.liftAt c).deco (blTurn (st.S.right y) w.ds) = w₀
          rw [hturn]
        · show (!decide (st.S.right y ∈ w₀.ds)) = true
          rw [hw₀ds]; simp [hny]
      cases h <;> exact key _
    have hws : w₀ ∈ k.ws := by
      cases h with
      | lx pl he fresh move₁ dat =>
        show w₀ ∈ (⟨_, _⟩ :: pl.restW)
        have hw' := dat.whites
        rw [hw'] at hmem₀
        rcases List.mem_cons.mp hmem₀ with e | e
        · exact absurd (by rw [e]; exact List.mem_cons_self : ((st.liftAt c).blNorm y false).bbRe₁ pl ∈ w₀.ds)
            (by rw [hw₀ds]; exact hRe.1)
        · exact List.mem_cons_of_mem _ e
      | lxo pl he fresh move₁ dat w L hWo => exact hmem₀
      | ly pl he fresh move₁ dat =>
        show w₀ ∈ (⟨_, _⟩ :: pl.restW)
        have hw' := dat.whites
        rw [hw'] at hmem₀
        rcases List.mem_cons.mp hmem₀ with e | e
        · exact absurd (by rw [e]; exact List.mem_cons_self : ((st.liftAt c).blNorm y true).bbRe₂ pl ∈ w₀.ds)
            (by rw [hw₀ds]; exact hRe.2)
        · exact List.mem_cons_of_mem _ e
      | lyo pl he fresh move₁ dat w L hWo => exact hmem₀
      | lyd pl he fresh move₁ dat => exact hmem₀
    refine ⟨⟨pullList (k.move₁.cut k.S₀.C).flag w₀.ds, w₀.R⟩, ?_, by rw [hw₀ds], hw₀R⟩
    show _ ∈ k.ws.map fun w => (⟨pullList (k.move₁.cut k.S₀.C).flag w.ds, w.R⟩ : WRec _)
    exact List.mem_map_of_mem hws

end Other

end SymPlGH.Decision.Even.Open
