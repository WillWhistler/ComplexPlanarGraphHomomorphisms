module

public import SymPlGH.Decision.Even.Open.StateM2Next

/-!
# The normal form for M2 is normal

Lemma 14.8: the normal form of a state for M2 at `d` (`OState.m2Norm`) lists the records of
`x`, `z`, `x'` first, rooted at `ra = left⁻¹ b`, `d` and `rc = right c`, the black face of the move first from `b`
(then `c`, and `a` last), and every white face holding `d` from `rc` (`M2Normal.of_m2Norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation

variable {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] in
/-- The root of a record re-rooted at one of its darts. -/
theorem VRec.reroot_root (cname : D → ℕ) {v : VRec D} {r' : D} (hr : r' ∈ v.root :: v.ds) :
    (v.reroot cname r').root = r' := by
  by_cases h : r' ∈ v.ds
  · rw [v.reroot_of_mem cname r' h]
  · rw [v.reroot_of_not_mem cname r' h]
    rcases List.mem_cons.mp hr with e | e
    · exact e.symm
    · exact absurd e h

omit [Fintype D] in
/-- A re-rooted record holds the darts of the record. -/
theorem VRec.reroot_has (cname : D → ℕ) (v : VRec D) (r' x : D) :
    recordHas x (v.reroot cname r') = recordHas x v := by
  obtain ⟨j, e⟩ := v.reroot_list cname r'
  simp only [recordHas, e, List.mem_rotate]

omit [Fintype D] [DecidableEq D] in
/-- A listed cycle of two entries. -/
theorem IsCycleList.eq_pair {p : Equiv.Perm D} {x : D} {ds : List D} (h : IsCycleList p (x :: ds))
    (hp : p (p x) = x) (hne : p x ≠ x) : ds = [p x] := by
  rcases ds with _ | ⟨y, _ | ⟨z, rest⟩⟩
  · exact absurd (List.mem_singleton.mp (h.apply_mem List.mem_cons_self)) hne
  · have h0 := h.2.2 0 (by simp)
    have e : (0 + 1) % [x, y].length = 1 := by simp
    simp only [e, List.getElem_cons_succ, List.getElem_cons_zero] at h0
    rw [h0]
  · have h0 := h.2.2 0 (by simp)
    have e0 : (0 + 1) % (x :: y :: z :: rest).length = 1 :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
    simp only [e0, List.getElem_cons_succ, List.getElem_cons_zero] at h0
    have h1 := h.2.2 1 (by simp)
    have e1 : (1 + 1) % (x :: y :: z :: rest).length = 2 :=
      Nat.mod_eq_of_lt (by simp only [List.length_cons]; omega)
    simp only [e1, List.getElem_cons_succ, List.getElem_cons_zero] at h1
    rw [← h0, hp] at h1
    have nd := h.nodup
    rw [h1] at nd
    simp at nd

section Normal

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
  (hd : st.black d = true)

/-- A record of the re-rooted state is an old record re-rooted at its corner for M2. -/
theorem m2_rerooted_mem {w : VRec D} (hw : w ∈ (st.m2Rerooted d).verts) :
    ∃ v ∈ st.verts, w = v.reroot st.cname (m2Roots st.S d v) := by
  obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
  exact ⟨v, hv, e.symm⟩

include inv move hd in
/-- **The normal form for M2 at `d` is normal.** -/
theorem M2Normal.of_m2Norm : M2Normal (st.m2Norm d) d := by
  obtain ⟨h₁, h₂, h₃⟩ := inv.m2_picks move hd
  have inv₁ := inv.m2Rerooted hd
  have apartBD : ¬ st.S.left.SameCycle d (st.S.right d) := st.C.mate_at_differentVertex d
  have apartBRc : ¬ st.S.left.SameCycle (st.S.right d) (st.S.right (st.S.left d)) := move.2.2
  have apartDRc : ¬ st.S.left.SameCycle d (st.S.right (st.S.left d)) := fun h =>
    st.C.mate_at_differentVertex (st.S.left d) ((TwoDartCycle.sameCycle_next).symm.trans h)
  have memV : ∀ {w : VRec D}, w ∈ (st.m2Rerooted d).verts → ∀ {x : D}, recordHas x w = true →
      ∃ v ∈ st.verts, w = v.reroot st.cname (m2Roots st.S d v) ∧ x ∈ v.root :: v.ds := by
    intro w hw x hx
    obtain ⟨v, hv, rfl⟩ := m2_rerooted_mem hw
    refine ⟨v, hv, rfl, ?_⟩
    rw [VRec.reroot_has] at hx
    simpa [recordHas] using hx
  have notIn : ∀ {v : VRec D}, v ∈ st.verts → ∀ {x y : D}, x ∈ v.root :: v.ds → ¬ st.S.left.SameCycle x y →
      y ∉ v.root :: v.ds := fun hv x y hx apart hy =>
    apart (inv.record_sameCycle hv (by simpa [recordHas] using hx) (by simpa [recordHas] using hy))
  have cycOf : ∀ {v : VRec D}, v ∈ st.verts → IsCycleList st.S.left⁻¹ (v.root :: v.ds) := fun {v} hv =>
    inv.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  -- the three records
  have hX : (st.m2X d).root = st.S.left⁻¹ (st.S.right d) := by
    have memX : st.m2X d ∈ (st.m2Rerooted d).verts := List.mem_of_mem_filter (by rw [h₁]; exact List.mem_cons_self)
    have hasX : recordHas (st.S.right d) (st.m2X d) = true := by
      have := List.mem_filter.mp (show st.m2X d ∈ (st.m2Rerooted d).verts.filter (recordHas (st.S.right d)) by
        rw [h₁]; exact List.mem_cons_self)
      exact this.2
    obtain ⟨v, hv, e, hb⟩ := memV memX hasX
    have hr : m2Roots st.S d v = st.S.left⁻¹ (st.S.right d) := by
      unfold m2Roots; rw [ite_eq_left hb]
    rw [e, hr]
    exact VRec.reroot_root st.cname ((cycOf hv).apply_mem hb)
  have zFacts : (st.m2Z d).root = d ∧ (st.m2Z d).ds = [st.S.left d] := by
    have mem₁ : st.m2Z d ∈ (st.m2Rest₁ d).filter (recordHas d) := by rw [h₂]; exact List.mem_cons_self
    have mem_z : st.m2Z d ∈ (st.m2Rerooted d).verts := (List.mem_filter.mp (List.mem_filter.mp mem₁).1).1
    obtain ⟨v, hv, e, hdv⟩ := memV mem_z (List.mem_filter.mp mem₁).2
    have hr : m2Roots st.S d v = v.root := by
      unfold m2Roots
      rw [ite_eq_right (notIn hv hdv apartBD), ite_eq_right (notIn hv hdv apartDRc)]
    have nd := inv.vert_nodup hv
    have ev : st.m2Z d = v := by
      rw [e, hr, VRec.reroot_of_not_mem _ _ _ (List.nodup_cons.mp nd).1]
    rw [ev]
    have rootD : v.root = d := by
      have same : st.S.left.SameCycle d v.root :=
        inv.record_sameCycle hv (by simpa [recordHas] using hdv) (by simp [recordHas])
      rcases (move.1.sameCycle_iff).mp same with h | h
      · exact h
      · have := inv.root_black hv
        rw [h] at this
        have white : st.black (st.S.left d) = false := by
          change st.C.faceColour (st.S.left (st.S.left d)) = false
          rw [show st.S.left (st.S.left d) = d from move.1.second_to_first]
          exact (m2_colours hd).1
        rw [white] at this
        exact absurd this (by decide)
    refine ⟨rootD, ?_⟩
    have cyc := cycOf hv
    rw [rootD] at cyc
    have hinv : st.S.left⁻¹ d = st.S.left d := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact move.1.second_to_first.symm
    have := cyc.eq_pair (by rw [hinv]; simp) (by rw [hinv]; exact fun h => move.1.distinct h.symm)
    rw [this, hinv]
  have hX' : (st.m2X' d).root = st.S.right (st.S.left d) := by
    have mem₂ : st.m2X' d ∈ (st.m2Rest₂ d).filter (recordHas (st.S.right (st.S.left d))) := by
      rw [h₃]; exact List.mem_cons_self
    have mem_x' : st.m2X' d ∈ (st.m2Rerooted d).verts :=
      (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp mem₂).1).1).1
    obtain ⟨v, hv, e, hrc⟩ := memV mem_x' (List.mem_filter.mp mem₂).2
    have hr : m2Roots st.S d v = st.S.right (st.S.left d) := by
      unfold m2Roots
      rw [ite_eq_right (notIn hv hrc fun h => apartBRc h.symm), ite_eq_left hrc]
    rw [e, hr]
    exact VRec.reroot_root st.cname hrc
  -- the black face of the move
  have faceF : ∃ L₀, (st.m2Norm d).blacks.headD [] =
      st.S.right d :: st.S.left d :: (L₀ ++ [st.S.right (st.S.left⁻¹ (st.S.right d))]) := by
    obtain ⟨nd, uniq⟩ := inv₁.blacks_unique
    obtain ⟨L, hL, hbL⟩ := inv₁.mem_blacks_of_colour (m2_colours hd).2
    obtain ⟨-, hF, hFb⟩ := pick_spec (p := listHas (st.S.right d)) ([] : List D) nd
      ⟨L, hL, by simpa [listHas] using hbL⟩
      fun v hv w hw hx hy => uniq v hv w hw (by simpa [listHas] using hx) (by simpa [listHas] using hy)
    have hb : st.S.right d ∈ st.m2F d := by
      have := hFb
      simp only [listHas, decide_eq_true_eq] at this
      exact this
    have cyc := (inv₁.records.blackCycle _ hF).1
    change IsCycleList (facePerm st.S) (st.m2F d) at cyc
    have start := cyc.cutAt_start hb
    have stepb : facePerm st.S (st.S.right d) = st.S.left d := by
      change st.S.left (st.S.right (st.S.right d)) = _
      rw [st.C.pairInvolutive]
    have moved : facePerm st.S (st.S.right d) ≠ st.S.right d := by
      rw [stepb]
      intro e
      exact apartBD (by rw [← e]; exact TwoDartCycle.sameCycle_next)
    have hcut := cyc.cutAt_eq_cons hb moved
    rw [stepb] at hcut
    set tl := (cutAt (st.S.right d) (st.m2F d)).tail with htl
    rw [hcut] at start
    have tlNe : tl ≠ [] := by
      intro e
      rw [e] at start
      have := start.apply_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      change st.S.left (st.S.right (st.S.left d)) ∈ [st.S.right d, st.S.left d] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h
      · exact apartBRc ⟨-1, by rw [← h]; simp⟩
      · have e : st.S.right (st.S.left d) = d := st.S.left.injective h
        exact apartDRc ⟨0, by simp [e]⟩
    have lastA : tl.getLast tlNe = st.S.right (st.S.left⁻¹ (st.S.right d)) := by
      have := start.apply_getLast
      rw [List.getLast_cons_cons, List.getLast_cons tlNe] at this
      change st.S.left (st.S.right (tl.getLast tlNe)) = st.S.right d at this
      have e := Equiv.Perm.eq_inv_iff_eq.mpr this
      rw [← e, st.C.pairInvolutive]
    refine ⟨tl.dropLast, ?_⟩
    change ((st.m2F d).rotate ((st.m2F d).idxOf (st.S.right d))) = _
    rw [rotate_idxOf_eq hb, hcut, ← lastA, List.dropLast_append_getLast tlNe]
  obtain ⟨L₀, hF⟩ := faceF
  -- the white faces holding `d`
  have rcD : facePerm st.S (st.S.right (st.S.left d)) = d := (M2At.face_walks st.C move).2.2.1
  have rcNe : facePerm st.S (st.S.right (st.S.left d)) ≠ st.S.right (st.S.left d) := by
    rw [rcD]
    intro e
    exact apartDRc ⟨0, by rw [zpow_zero, Equiv.Perm.one_apply]; exact e⟩
  have turn : ∀ L : List D, IsCycleList (facePerm st.S) L → d ∈ L →
      ∃ L₄, L.drop (m2Turn st.S d L) ++ L.take (m2Turn st.S d L) = st.S.right (st.S.left d) :: d :: L₄ := by
    intro L cyc hdL
    have hrc : st.S.right (st.S.left d) ∈ L := by
      have := cyc.inv_apply_mem hdL
      rwa [show (facePerm st.S)⁻¹ d = st.S.right (st.S.left d) by rw [Equiv.Perm.inv_eq_iff_eq, rcD]] at this
    have hk : m2Turn st.S d L = L.idxOf (st.S.right (st.S.left d)) := by
      unfold m2Turn; rw [ite_eq_left hrc]
    rw [hk, ← List.rotate_eq_drop_append_take (List.idxOf_lt_length_of_mem hrc).le, rotate_idxOf_eq hrc,
      cyc.cutAt_eq_cons hrc rcNe, rcD]
    exact ⟨_, rfl⟩
  refine ⟨?_, ?_, zFacts.1, zFacts.2, ?_, ?_, ?_, ?_⟩
  · show 3 ≤ (st.m2X d :: st.m2Z d :: st.m2X' d :: st.m2Rest₃ d).length
    simp
  · exact hX
  · exact hX'
  · show (st.m2Norm d).blacks.headD [] = st.S.right d :: st.S.left d ::
      ((((st.m2Norm d).blacks.headD []).drop 2).dropLast ++ [st.S.right (st.S.left⁻¹ (st.S.right d))])
    rw [hF]
    simp
  · show st.m2Blacks d ≠ []
    simp [OState.m2Blacks]
  · intro L hL hdL
    rcases List.mem_append.mp hL with h | h
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp h
      change w' ∈ (st.m2Rerooted d).whites.map
        (fun w => w.rotate (st.m2Rerooted d).deco (m2Turn st.S d w.ds)) at hw'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hw'
      have cyc := (inv.records.whiteCycle w.ds (List.mem_map.mpr ⟨w, hw, rfl⟩)).1
      have hdw : d ∈ w.ds := (WRec.rotate_ds_perm _ w _).mem_iff.mp hdL
      exact turn w.ds cyc hdw
    · change L ∈ facePieces ((st.m2Mid d).pieces.map (Piece.rotateBy (m2Turn st.S d))) at h
      rw [facePieces_rotateBy] at h
      obtain ⟨L', hL', rfl⟩ := List.mem_map.mp h
      have cyc := (inv.records.outerCycle L' hL').1
      obtain ⟨i, hi⟩ := rotate_drop_take L' (m2Turn st.S d L')
      have hdL' : d ∈ L' := by rw [hi] at hdL; exact (List.mem_rotate).mp hdL
      exact turn L' cyc hdL'

include inv move hd in
/-- **The marked darts of the normal form** are those of the state: re-rooting keeps the darts and the marks of every
record, and the records are only reordered. -/
theorem OState.markedP_m2Norm : (st.m2Norm d).markedP = st.markedP := by
  have hr : ∀ v ∈ st.verts, m2Roots st.S d v ∈ v.ds → st.black (m2Roots st.S d v) = true := fun v hv _ => by
    unfold m2Roots
    split_ifs
    · exact (m2_roots_black hd).1
    · exact (m2_roots_black hd).2
    · exact inv.root_black hv
  have darts : ∀ v ∈ st.verts, ∀ x, (x = (v.reroot st.cname (m2Roots st.S d v)).root ∨
      x ∈ (v.reroot st.cname (m2Roots st.S d v)).ds) ↔ (x = v.root ∨ x ∈ v.ds) := by
    intro v _ x
    obtain ⟨j, e⟩ := v.reroot_list st.cname (m2Roots st.S d v)
    have := congrArg (x ∈ ·) e
    simp only [List.mem_cons, List.mem_rotate] at this
    exact Iff.of_eq this
  have marks : ∀ v ∈ st.verts, ∀ m, (m = markOne ∨ m = markTwo) →
      (Sum.inr m ∈ (v.reroot st.cname (m2Roots st.S d v)).tree.items ↔ Sum.inr m ∈ v.tree.items) := by
    intro v hv m hm
    by_cases hmem : m2Roots st.S d v ∈ v.ds
    · refine (inv.reroot_record hv hmem (hr v hv hmem)).2.2.2 m ?_ ?_
      · rcases hm with rfl | rfl
        · exact fun e => (inv.cname_mark _ (hr v hv hmem)).1 e.symm
        · exact fun e => (inv.cname_mark _ (hr v hv hmem)).2 e.symm
      · rcases hm with rfl | rfl
        · exact fun e => (inv.cname_mark _ (inv.root_black hv)).1 e.symm
        · exact fun e => (inv.cname_mark _ (inv.root_black hv)).2 e.symm
    · rw [v.reroot_of_not_mem st.cname _ hmem]
  have hv := inv.m2_vertsPerm move hd
  funext x
  apply propext
  constructor
  · rintro ⟨w, hw, hx, hm⟩
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp (hv.mem_iff.mp hw)
    exact ⟨v, hv', (darts v hv' x).mp hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mp)
      ((marks v hv' _ (Or.inr rfl)).mp)⟩
  · rintro ⟨v, hv', hx, hm⟩
    refine ⟨v.reroot st.cname (m2Roots st.S d v), hv.mem_iff.mpr (List.mem_map.mpr ⟨v, hv', rfl⟩),
      (darts v hv' x).mpr hx, hm.imp ((marks v hv' _ (Or.inl rfl)).mpr) ((marks v hv' _ (Or.inr rfl)).mpr)⟩

include inv move hd in
/-- **The move in the normal form.** -/
theorem M2At.m2Norm : M2At (st.m2Norm d).S (st.m2Norm d).markedP d := by
  rw [OState.markedP_m2Norm inv move hd]
  exact move

end Normal

end SymPlGH.Decision.Even.Open
