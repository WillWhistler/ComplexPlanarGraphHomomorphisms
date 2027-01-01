module

public import SymPlGH.Paper.Section14RecordMoveM2FacesNextMatch

/-!
# The legs of the readings after the contraction (Lemma 14.8)

The darts of the faces of the record are white, so the darts `L z` and `R z` lie on no face (`M2Run.face_white`,
`M2Run.face_dart_cases`). The reading of a face after the contraction is read off its surviving darts
(`readingLegs_m2Face`); a face holding neither `ra` nor `L b` keeps all its darts and the legs of its reading
(`M2Run.whole_other`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- The reading of a face from the items at its darts. -/
theorem faceReading_eq_darts (f : List ℕ × List (List RItem) × ℕ) (hnd : f.1.Nodup)
    (hlen : f.2.1.length = f.1.length) : Record.faceReading f = (f.1.map (faceItems f)).reverse.flatten := by
  unfold Record.faceReading; rw [face_entries_eq f hnd hlen]

/-- The legs of a reading of entries at a list of darts, the last dart first. -/
theorem readingLegs_darts (ws : WordProgram) (nm : Naming) (E : ℕ → List RItem) (L : List ℕ) :
    readingLegs ws nm (L.map E).reverse.flatten = L.reverse.flatMap fun i => readingLegs ws nm (E i) := by
  rw [readingLegs_flatten, List.map_reverse, List.map_map, List.flatMap_def, List.map_reverse]
  rfl

/-- **The legs of the reading of a face after the contraction**, from its surviving darts. -/
theorem readingLegs_m2Face (r : Record) (d : ℕ) (ws : WordProgram) (nm : Naming) (f : List ℕ × List (List RItem) × ℕ) :
    readingLegs ws nm (Record.faceReading (r.m2Face d f)) =
      (f.1.filter (r.graph.m2Keep (r.m2z d))).reverse.flatMap fun i => readingLegs ws nm (r.m2FaceE d f i) := by
  unfold Record.faceReading Record.m2Face
  exact readingLegs_darts ws nm (r.m2FaceE d f) _

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The darts of the faces of the record are white.** -/
theorem M2Run.face_white (hu : UInv Kt letters decs PM st) (R : M2Run Kt K letters decs PM r nm d st)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : Dt} (hw : (R.e w).val ∈ f.1) :
    st.C.faceColour w = false := by
  obtain ⟨ds, Rm, rd, hm, -, hds⟩ := R.face_matched hu hf
  have hwd : w ∈ ds := by
    obtain ⟨-, j, t, he, -⟩ := hm
    rw [he, List.mem_rotate]; exact (mem_dartsOf R.e).mpr hw
  rcases hds with h | h
  · exact (hu.records.whiteCycle ds h).2 w hwd
  · exact (hu.records.outerCycle ds h).2 w hwd

/-- **A dart of a face survives the contraction, or is `z` or `R (L z)`**: `L z` and `R z` are black. -/
theorem M2Run.face_dart_cases (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) :
    r.graph.m2Keep (r.m2z d) i = true ∨ i = r.m2z d ∨ i = r.graph.R (r.graph.L (r.m2z d)) := by
  have hlt : i < r.graph.count := hI.facesNodup.2.1 f hf i hi
  set w := R.e.symm ⟨i, hlt⟩ with hw
  have hwi : (R.e w).val = i := by rw [hw, Equiv.apply_symm_apply]
  have hwhite := R.face_white hu hf (hwi ▸ hi)
  have h0 : st.C.faceColour R.x₀ = false := by
    have h1 := R.black
    have h2 := st.C.colour_at_next_vertex R.x₀
    unfold OState.black at h1
    have h3 : (!st.C.faceColour R.x₀) = true := h2.symm.trans h1
    simpa using h3
  have hc_l : st.C.faceColour (st.S.left R.x₀) = true := by
    have h1 := R.black; unfold OState.black at h1; exact h1
  have hcR : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h0]; rfl
  have heL : (R.e (st.S.left R.x₀)).val = r.graph.L (r.m2z d) := by rw [R.hL, R.hx]; rfl
  have heR : (R.e (st.S.right R.x₀)).val = r.graph.R (r.m2z d) := by rw [R.hR, R.hx]; rfl
  by_cases hk : r.graph.m2Keep (r.m2z d) i = true
  · exact Or.inl hk
  · rw [DartCode.m2Keep_iff] at hk
    by_cases hz : i = r.m2z d
    · exact Or.inr (Or.inl hz)
    by_cases hrc : i = r.graph.R (r.graph.L (r.m2z d))
    · exact Or.inr (Or.inr hrc)
    exfalso
    by_cases hL : i = r.graph.L (r.m2z d)
    · have : w = st.S.left R.x₀ := R.e.injective (Fin.ext (by rw [hwi, heL, hL]))
      rw [this, hc_l] at hwhite; cases hwhite
    by_cases hR : i = r.graph.R (r.m2z d)
    · have : w = st.S.right R.x₀ := R.e.injective (Fin.ext (by rw [hwi, heR, hR]))
      rw [this, hcR] at hwhite; cases hwhite
    exact hk ⟨hz, hL, hR, hrc⟩

/-- **The white face of the contracted vertex** holds `z`, `R (L z)` and `L b`. -/
theorem M2Run.W_face (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ W ∈ r.faces, r.m2z d ∈ W.1 ∧ r.graph.R (r.graph.L (r.m2z d)) ∈ W.1 ∧
      r.graph.L (r.graph.R (r.m2z d)) ∈ W.1 := by
  obtain ⟨W, hW, hzW, hrcW, -⟩ := R.zFace hu hI
  obtain ⟨ds, Rm, rd, hm, hc, -⟩ := R.face_matched hu hW
  have hxds : R.x₀ ∈ ds := by
    obtain ⟨-, j, t, hds, -⟩ := hm
    rw [hds, List.mem_rotate]; exact (mem_dartsOf R.e).mpr (R.hx ▸ hzW)
  have hLds : facePerm st.S R.x₀ ∈ ds := hc.apply_mem hxds
  refine ⟨W, hW, hzW, hrcW, ?_⟩
  obtain ⟨-, j, t, hds, -⟩ := hm
  rw [hds, List.mem_rotate] at hLds
  have := (mem_dartsOf R.e).mp hLds
  have he : (R.e (facePerm st.S R.x₀)).val = r.graph.L (r.graph.R (r.m2z d)) := by
    show (R.e (st.S.left (st.S.right R.x₀))).val = _
    rw [R.hL, R.hR, R.hx]; rfl
  rwa [he] at this

/-- **A face holding neither `ra` nor `L b` keeps all its darts.** -/
theorem M2Run.other_keep (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1) {i : ℕ} (hi : i ∈ f.1) : r.graph.m2Keep (r.m2z d) i = true := by
  obtain ⟨W, hW, hzW, hrcW, hLbW⟩ := R.W_face hu hI
  rcases R.face_dart_cases hu hI hf hi with h | rfl | rfl
  · exact h
  · exact absurd (face_of_dart hI hf hW hi hzW ▸ hLbW) hLb
  · exact absurd (face_of_dart hI hf hW hi hrcW ▸ hLbW) hLb

/-- **A face holding neither `ra` nor `L b` keeps the legs of its reading.** -/
theorem M2Run.whole_other (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∉ f.1) (hLb : r.graph.L (r.graph.R (r.m2z d)) ∉ f.1) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d f)) =
      readingLegs r.program nm (Record.faceReading f) := by
  have hnd : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  rw [readingLegs_m2Face, faceReading_eq_darts f hnd (hI.facesNodup.2.2 f hf), readingLegs_darts,
    List.filter_eq_self.mpr fun i hi => R.other_keep hu hI hf hLb hi]
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_reverse.mp hi
  exact R.dart_other hu hI hD yf ys hf hi' (R.other_keep hu hI hf hLb hi') (fun h => hra (h ▸ hi'))
    (fun h => hLb (h ▸ hi'))

/-- **The walk of a face of the record**: the dart after `(e w)` in the list of darts of a face is `e (φ w)`. -/
theorem M2Run.face_succ (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {k : ℕ}
    {w : Dt} (hw : f.1[k]? = some (R.e w).val) :
    f.1[(k + 1) % f.1.length]? = some (R.e (facePerm st.S w)).val := by
  obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hw
  obtain ⟨ds, Rm, rd, hm, hc, -⟩ := R.face_matched hu hf
  obtain ⟨-, j, t, hds, -⟩ := hm
  rw [hds] at hc
  have hc' := IsCycleList.of_rotate_old hc
  have hlt : ∀ i ∈ f.1, i < r.graph.count := hI.facesNodup.2.1 f hf
  have hlen := dartsOf_length R.e f.1 hlt
  have hk' : k < (dartsOf R.e f.1).length := by rw [hlen]; exact hk
  have hwk : w = (dartsOf R.e f.1)[k] := R.e.injective (Fin.ext (by rw [← hw, dartsOf_getElem R.e f.1 hlt k hk']))
  have step := hc'.2.2 k hk'
  rw [← hwk] at step
  rw [step, dartsOf_getElem R.e f.1 hlt, List.getElem?_eq_getElem (by rw [← hlen]; exact Nat.mod_lt _ (by omega))]
  simp only [hlen]

/-- **Three entries of a list each followed by the next in the cyclic order** stand together, or the list wraps
between them. -/
theorem three_cases {L : List ℕ} {i a b c : ℕ} (ha : L[i]? = some a) (hb : L[(i + 1) % L.length]? = some b)
    (hc : L[(i + 2) % L.length]? = some c) (hab : a ≠ b) (hac : a ≠ c) :
    (∃ A B, L = A ++ a :: b :: c :: B) ∨ (∃ B, L = b :: c :: (B ++ [a])) ∨ (∃ B, L = c :: (B ++ [a, b])) := by
  have hi : i < L.length := (List.getElem?_eq_some_iff.mp ha).1
  set n := L.length with hn
  have hLi : L[i] = a := (List.getElem?_eq_some_iff.mp ha).2
  have h3 : 3 ≤ n := by
    by_contra h
    have : n = 1 ∨ n = 2 := by omega
    rcases this with h1 | h2
    · have e1 : (i + 1) % n = i := by rw [h1]; omega
      rw [e1, ha] at hb; exact hab (Option.some.inj hb)
    · have e2 : (i + 2) % n = i := by rw [h2]; omega
      rw [e2, ha] at hc; exact hac (Option.some.inj hc)
  rcases Nat.lt_or_ge (i + 2) n with hlt | hge
  · left
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < n)] at hb
    rw [Nat.mod_eq_of_lt hlt] at hc
    obtain ⟨hb₁, hb₂⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨hc₁, hc₂⟩ := List.getElem?_eq_some_iff.mp hc
    refine ⟨L.take i, L.drop (i + 3), ?_⟩
    conv_lhs => rw [← List.take_append_drop i L]
    rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hb₁, List.drop_eq_getElem_cons hc₁, hLi, hb₂, hc₂]
  · right
    obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp [hn] at hi
      | cons x L' => exact ⟨x, L', rfl⟩
    rcases Nat.lt_or_ge (i + 1) n with hlt1 | hge1
    · right
      have hi2 : i + 2 = n := by omega
      rw [Nat.mod_eq_of_lt hlt1] at hb
      rw [hi2, Nat.mod_self] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      refine ⟨L'.take (i - 1), ?_⟩
      have hL' : L'.length = i + 1 := by simp [hn] at hi2; omega
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simp only [List.getElem?_cons_succ] at ha hb
      congr 1
      conv_lhs => rw [← List.take_append_drop i' L']
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_eq_nil_of_le (by omega)]
      rw [(List.getElem?_eq_some_iff.mp ha).2, (List.getElem?_eq_some_iff.mp hb).2]
      simp
    · left
      have hi1 : i + 1 = n := by omega
      rw [hi1, Nat.mod_self] at hb
      rw [show i + 2 = n + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < n)] at hc
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      obtain ⟨y, L'', rfl⟩ : ∃ y L'', L' = y :: L'' := by
        cases L' with
        | nil => simp [hn] at h3
        | cons y L'' => exact ⟨y, L'', rfl⟩
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      have hL'' : L''.length = i - 1 := by simp [hn] at hi1; omega
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      simp only [List.getElem?_cons_succ] at ha
      refine ⟨L''.take i', ?_⟩
      congr 2
      conv_lhs => rw [← List.take_append_drop i' L'']
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
        (List.getElem?_eq_some_iff.mp ha).2]

/-- **The white face of the contracted vertex reads `R (L z)`, `z`, `L b` one after the other in its walk**: they
stand together in its list of darts, or the list wraps between them. -/
theorem M2Run.W_cases (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) :
    ∃ W ∈ r.faces, r.m2z d ∈ W.1 ∧ r.graph.R (r.graph.L (r.m2z d)) ∈ W.1 ∧
      r.graph.L (r.graph.R (r.m2z d)) ∈ W.1 ∧
      ((∃ A B, W.1 = A ++ r.graph.R (r.graph.L (r.m2z d)) :: r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: B) ∨
        (∃ B, W.1 = r.m2z d :: r.graph.L (r.graph.R (r.m2z d)) :: (B ++ [r.graph.R (r.graph.L (r.m2z d))])) ∨
        (∃ B, W.1 = r.graph.L (r.graph.R (r.m2z d)) :: (B ++ [r.graph.R (r.graph.L (r.m2z d)), r.m2z d]))) := by
  obtain ⟨W, hW, hzW, hrcW, hLbW⟩ := R.W_face hu hI
  refine ⟨W, hW, hzW, hrcW, hLbW, ?_⟩
  have walks := M2At.face_walks st.C R.move
  set rcs := st.S.right (st.S.left R.x₀) with hrcs
  have hrcv : (R.e rcs).val = r.graph.R (r.graph.L (r.m2z d)) := by rw [hrcs, R.hR, R.hL, R.hx]; rfl
  have hLbv : (R.e (facePerm st.S R.x₀)).val = r.graph.L (r.graph.R (r.m2z d)) := by
    show (R.e (st.S.left (st.S.right R.x₀))).val = _
    rw [R.hL, R.hR, R.hx]; rfl
  have hi := List.idxOf_lt_length_of_mem hrcW
  set i := W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))) with hidef
  have hpos : 0 < W.1.length := by omega
  have hWi : W.1[i]? = some (R.e rcs).val := by rw [List.getElem?_eq_getElem hi, List.getElem_idxOf hi, hrcv]
  have s₁ := R.face_succ hu hI hW hWi
  rw [walks.2.2.1] at s₁
  have s₂ := R.face_succ hu hI hW s₁
  rw [hLbv] at s₂
  have hmod : ((i + 1) % W.1.length + 1) % W.1.length = (i + 2) % W.1.length := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod] at s₂
  rw [R.hx] at s₁
  have hrcz : r.graph.R (r.graph.L (r.m2z d)) ≠ r.m2z d := by
    intro e
    have he : rcs = R.x₀ := R.e.injective (Fin.ext (by rw [hrcv, R.hx, e]))
    apply R.move.2.2
    have hr : st.S.right R.x₀ = st.S.left R.x₀ := by
      have := congrArg st.S.right he
      rw [hrcs, st.C.pairInvolutive] at this
      exact this.symm
    show st.S.left.SameCycle (st.S.right R.x₀) (st.S.right (st.S.left R.x₀))
    rw [hr, ← hrcs, he]
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  exact three_cases (i := i) (by rw [hWi, hrcv]) s₁ s₂ hrcz (R.rc_ne hu).2

/-- **The white face around `z` is the face found for it** (`m2White`). -/
theorem m2White_eq (hI : RunInvCore K r) {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces)
    (hzW : r.m2z d ∈ W.1) : r.m2White d = W := by
  have hex : ∃ f ∈ r.faces, decide (r.m2z d ∈ f.1) = true := ⟨W, hW, by simpa using hzW⟩
  obtain ⟨f, hf, hp⟩ := hex
  have hlt : r.m2WhiteIdx d < r.faces.length := by
    unfold Record.m2WhiteIdx
    exact List.findIdx_lt_length_of_exists ⟨f, hf, hp⟩
  have hget : decide (r.m2z d ∈ (r.faces[r.m2WhiteIdx d]'hlt).1) = true := List.findIdx_getElem (w := hlt)
  unfold Record.m2White
  rw [List.getD_eq_getElem _ _ hlt]
  exact face_of_dart hI (List.getElem_mem hlt) hW (of_decide_eq_true hget) hzW

/-- **The old legs of the moved interval, then the rest of the entry of `rc`,** are the legs of the entries of `z`
and of `rc`. -/
theorem M2Run.oldLegs_W (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r)
    (R : M2Run Kt K letters decs PM r nm d st) {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces)
    (hzW : r.m2z d ∈ W.1) :
    r.m2OldLegs nm d ++ readingLegs r.program nm ((faceItems W (r.graph.R (r.graph.L (r.m2z d)))).drop
        (r.stretchItems (r.graph.L (r.m2z d))).length) =
      readingLegs r.program nm (faceItems W (r.m2z d)) ++
        readingLegs r.program nm (faceItems W (r.graph.R (r.graph.L (r.m2z d)))) := by
  obtain ⟨W', hW', hzW', hrcW', hz, hrc⟩ := R.zFace hu hI
  have e := face_of_dart hI hW' hW hzW' hzW
  subst e
  set rcs := st.S.right (st.S.left R.x₀) with hrcs
  have hrcv : (R.e rcs).val = r.graph.R (r.graph.L (r.m2z d)) := by rw [hrcs, R.hR, R.hL, R.hx]; rfl
  have hRrc : r.graph.R (R.e rcs).val = r.graph.L (r.m2z d) := by
    have h1 := R.hR rcs
    rw [hrcs, st.C.pairInvolutive, R.hL, R.hx] at h1
    exact h1.symm
  have hT := R.take_legs hI hW' (w := rcs) (by rw [hrcv]; exact hrcW')
  rw [hRrc, hrcv] at hT
  have hfr : st.deco.fringeLegs (st.S.right rcs) = st.deco.fringeLegs (st.S.left R.x₀) := by
    rw [hrcs, st.C.pairInvolutive]
  rw [hfr] at hT
  rw [R.oldLegs_eq hu hI, hz]
  conv_rhs => rw [← List.take_append_drop (r.stretchItems (r.graph.L (r.m2z d))).length
    (faceItems W' (r.graph.R (r.graph.L (r.m2z d))))]
  rw [readingLegs_app_fuse, hT]
  simp only [List.append_assoc]

/-- The reading of a face from a cut of its list of entries: the entries after the cut, then those before it. -/
theorem faceReading_cut_at (f : List ℕ × List (List RItem) × ℕ) (k : ℕ) :
    Record.faceReading f = (f.2.1.drop k).reverse.flatten ++ (f.2.1.take k).reverse.flatten := by
  unfold Record.faceReading
  conv_lhs => rw [← List.take_append_drop k f.2.1]
  rw [List.reverse_append, List.flatten_append]


section Lists

variable {α : Type} {L L' : ℕ → List α} {keep : ℕ → Bool} {rc z Lb : ℕ}

theorem filter_keep_of {l : List ℕ} (h : ∀ i ∈ l, keep i = true) : l.filter keep = l :=
  List.filter_eq_self.mpr h

theorem flatMap_congr_of {l : List ℕ} (h : ∀ i ∈ l, L' i = L i) : l.reverse.flatMap L' = l.reverse.flatMap L :=
  List.flatMap_congr fun i hi => h i (List.mem_reverse.mp hi)

/-- The legs of the white face when `R (L z)`, `z`, `L b` stand together. -/
theorem wl_together {A B : List ℕ} (hnd : (A ++ rc :: z :: Lb :: B).Nodup)
    (hother : ∀ i ∈ A ++ rc :: z :: Lb :: B, i ≠ rc → i ≠ z → i ≠ Lb → L' i = L i ∧ keep i = true)
    (hkrc : keep rc = false) (hkz : keep z = false) (hkLb : keep Lb = true) (hLb' : L' Lb = L Lb ++ (L z ++ L rc)) :
    ((A ++ rc :: z :: Lb :: B).filter keep).reverse.flatMap L' = (A ++ rc :: z :: Lb :: B).reverse.flatMap L := by
  rw [List.nodup_append] at hnd
  obtain ⟨hA, hrest, hdis⟩ := hnd
  have hA' : ∀ i ∈ A, L' i = L i ∧ keep i = true := fun i hi =>
    hother i (List.mem_append_left _ hi) (fun e => hdis i hi rc List.mem_cons_self e)
      (fun e => hdis i hi z (by simp) e) (fun e => hdis i hi Lb (by simp) e)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hrest
  have hB' : ∀ i ∈ B, L' i = L i ∧ keep i = true := fun i hi =>
    hother i (by simp [hi]) (fun e => hrest.1.2.2 (e ▸ hi)) (fun e => hrest.2.1.2 (e ▸ hi))
      (fun e => hrest.2.2.1 (e ▸ hi))
  rw [List.filter_append, filter_keep_of fun i hi => (hA' i hi).2, List.filter_cons_of_neg (by simp [hkrc]),
    List.filter_cons_of_neg (by simp [hkz]), List.filter_cons_of_pos hkLb, filter_keep_of fun i hi => (hB' i hi).2]
  simp only [List.reverse_append, List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]
  rw [flatMap_congr_of fun i hi => (hA' i hi).1, flatMap_congr_of fun i hi => (hB' i hi).1, hLb']
  simp only [List.append_assoc]

/-- The legs of the white face when its list starts at `z`. -/
theorem wl_at_z {B : List ℕ} (hnd : (z :: Lb :: (B ++ [rc])).Nodup)
    (hother : ∀ i ∈ z :: Lb :: (B ++ [rc]), i ≠ rc → i ≠ z → i ≠ Lb → L' i = L i ∧ keep i = true)
    (hkrc : keep rc = false) (hkz : keep z = false) (hkLb : keep Lb = true) (hLb' : L' Lb = L Lb ++ (L z ++ L rc)) :
    ((z :: Lb :: (B ++ [rc])).filter keep).reverse.flatMap L' = B.reverse.flatMap L ++ L Lb ++ L z ++ L rc := by
  have h1 := List.nodup_cons.mp hnd
  have h1' := List.nodup_cons.mp h1.2
  have h2 := List.nodup_append.mp h1'.2
  have hB' : ∀ i ∈ B, L' i = L i ∧ keep i = true := fun i hi =>
    hother i (by simp [hi]) (fun e => h2.2.2 i hi rc (by simp) e) (fun e => h1.1 (e ▸ by simp [hi]))
      (fun e => h1'.1 (e ▸ List.mem_append_left _ hi))
  rw [List.filter_cons_of_neg (by simp [hkz]), List.filter_cons_of_pos hkLb, List.filter_append,
    filter_keep_of fun i hi => (hB' i hi).2]
  simp only [List.filter_cons, hkrc, List.filter_nil, Bool.false_eq_true, ite_false, List.append_nil,
    List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [flatMap_congr_of fun i hi => (hB' i hi).1, hLb']
  simp only [List.append_assoc]

/-- The legs of the white face when its list starts at `L b`. -/
theorem wl_at_Lb {B : List ℕ} (hnd : (Lb :: (B ++ [rc, z])).Nodup)
    (hother : ∀ i ∈ Lb :: (B ++ [rc, z]), i ≠ rc → i ≠ z → i ≠ Lb → L' i = L i ∧ keep i = true)
    (hkrc : keep rc = false) (hkz : keep z = false) (hkLb : keep Lb = true) (hLb' : L' Lb = L Lb ++ (L z ++ L rc)) :
    ((Lb :: (B ++ [rc, z])).filter keep).reverse.flatMap L' = B.reverse.flatMap L ++ L Lb ++ L z ++ L rc := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append.mp h1.2
  have hB' : ∀ i ∈ B, L' i = L i ∧ keep i = true := fun i hi =>
    hother i (by simp [hi]) (fun e => h2.2.2 i hi rc (by simp) e) (fun e => h2.2.2 i hi z (by simp) e)
      (fun e => h1.1 (e ▸ List.mem_append_left _ hi))
  rw [List.filter_cons_of_pos hkLb, List.filter_append, filter_keep_of fun i hi => (hB' i hi).2]
  simp only [List.filter_cons, hkrc, hkz, List.filter_nil, Bool.false_eq_true, ite_false, List.append_nil,
    List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
  rw [flatMap_congr_of fun i hi => (hB' i hi).1, hLb']
  simp only [List.append_assoc]

end Lists

section Idx

variable {rc z Lb : ℕ}

theorem idx_together {A B : List ℕ} (hnd : (A ++ rc :: z :: Lb :: B).Nodup) :
    (A ++ rc :: z :: Lb :: B).idxOf rc = A.length ∧ (A ++ rc :: z :: Lb :: B).idxOf Lb = A.length + 2 := by
  have h := List.nodup_append.mp hnd
  have hrc : rc ∉ A := fun hm => h.2.2 rc hm rc List.mem_cons_self rfl
  have hLb : Lb ∉ A := fun hm => h.2.2 Lb hm Lb (by simp) rfl
  have h2 := List.nodup_cons.mp h.2.1
  have h3 := List.nodup_cons.mp h2.2
  have hrcLb : rc ≠ Lb := fun e => h2.1 (by simp [e])
  have hzLb : z ≠ Lb := fun e => h3.1 (by simp [e])
  simp [List.idxOf_append, List.idxOf_cons, hrc, hLb, hrcLb, hzLb]
  omega

theorem idx_at_z {B : List ℕ} (hnd : (z :: Lb :: (B ++ [rc])).Nodup) :
    (z :: Lb :: (B ++ [rc])).idxOf rc = B.length + 2 ∧ (z :: Lb :: (B ++ [rc])).idxOf Lb = 1 := by
  have h1 := List.nodup_cons.mp hnd
  have h1' := List.nodup_cons.mp h1.2
  have h2 := List.nodup_append.mp h1'.2
  have hrcB : rc ∉ B := fun hm => h2.2.2 rc hm rc (by simp) rfl
  have hzrc : z ≠ rc := fun e => h1.1 (by simp [e])
  have hLbrc : Lb ≠ rc := fun e => h1'.1 (by simp [e])
  have hzLb : z ≠ Lb := fun e => h1.1 (by simp [e])
  simp [List.idxOf_append, List.idxOf_cons, hrcB, hzrc, hLbrc, hzLb]

theorem idx_at_Lb {B : List ℕ} (hnd : (Lb :: (B ++ [rc, z])).Nodup) :
    (Lb :: (B ++ [rc, z])).idxOf rc = B.length + 1 ∧ (Lb :: (B ++ [rc, z])).idxOf Lb = 0 := by
  have h1 := List.nodup_cons.mp hnd
  have h2 := List.nodup_append.mp h1.2
  have hrcB : rc ∉ B := fun hm => h2.2.2 rc hm rc (by simp) rfl
  have hLbrc : Lb ≠ rc := fun e => h1.1 (by simp [e])
  simp [List.idxOf_append, List.idxOf_cons, hrcB, hLbrc]

end Idx

open Classical in
/-- **The reading of the white face around `z` after the contraction, when `ra` is not on it**: the legs of the old
reading, cut at `R (L z)` when the content is rotated (the entries before `R (L z)` first). -/
theorem M2Run.whole_W (hu : UInv Kt letters decs PM st) (hI : RunInvCore K r) (hD : Denotes Kt K r nm st)
    (R : M2Run Kt K letters decs PM r nm d st) (yf ys : List ℕ) (hlive : r.m2Tx d ≠ .equality .nil)
    (hYo : intervalPieces (r.m2Fz d) ≠ [] →
      ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length = (r.m2OldLegs nm d).length)
    (hps0 : intervalPieces (r.m2Fz d) = [] → r.m2OldLegs nm d = [])
    {W : List ℕ × List (List RItem) × ℕ} (hW : W ∈ r.faces) (hzW : r.m2z d ∈ W.1) (hra : r.m2Ra d ∉ W.1) :
    readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d W)) =
      readingLegs r.program nm (if r.m2Wrap d = true then
        (W.2.1.take (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten ++
          (W.2.1.drop (W.1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten
        else Record.faceReading W) := by
  obtain ⟨W₀, hW₀, hzW₀, hrcW₀, hLbW₀, hcases⟩ := R.W_cases hu hI
  have e₀ := face_of_dart hI hW₀ hW hzW₀ hzW
  subst e₀
  set z := r.m2z d with hz
  set rc := r.graph.R (r.graph.L z) with hrc
  set Lb := r.graph.L (r.graph.R z) with hLb
  set keep := r.graph.m2Keep z with hkeep
  set E := faceItems W₀ with hE
  set L : ℕ → List ℕ := fun i => readingLegs r.program nm (E i) with hL
  set L' : ℕ → List ℕ := fun i => readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W₀ i)
    with hL'
  have hnd : W₀.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 W₀ hW₀
  have hlen := hI.facesNodup.2.2 W₀ hW₀
  have hent : W₀.2.1 = W₀.1.map E := face_entries_eq W₀ hnd hlen
  have hWh : r.m2White d = W₀ := m2White_eq hI hW₀ hzW₀
  have hN' : readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (Record.faceReading (r.m2Face d W₀)) =
      (W₀.1.filter keep).reverse.flatMap L' := readingLegs_m2Face r d _ _ W₀
  have hNd : ∀ l : List ℕ, readingLegs r.program nm (l.map E).reverse.flatten = l.reverse.flatMap L :=
    fun l => readingLegs_darts _ _ E l
  have hold : readingLegs r.program nm (Record.faceReading W₀) = W₀.1.reverse.flatMap L := by
    rw [faceReading_eq_darts W₀ hnd hlen, hNd]
  have hother : ∀ i ∈ W₀.1, i ≠ rc → i ≠ z → i ≠ Lb → L' i = L i ∧ keep i = true := by
    intro i hi h1 h2 h3
    have hk : keep i = true := by
      rcases R.face_dart_cases hu hI hW₀ hi with h | h | h
      · exact h
      · exact absurd h h2
      · exact absurd h h1
    exact ⟨R.dart_other hu hI hD yf ys hW₀ hi hk (fun e => hra (e ▸ hi)) h3, hk⟩
  have hkrc : keep rc = false := by simp [hkeep, DartCode.m2Keep, hrc]
  have hkz : keep z = false := by simp [hkeep, DartCode.m2Keep]
  have hkLb : keep Lb = true := R.Lb_keep
  have hLbne : Lb ≠ r.m2Ra d := fun e => hra (e ▸ hLbW₀)
  have hif : (if ∃ p, r.m2St d = [.stub (2 * r.keyBound) p false] then [] else r.m2OldLegs nm d) =
      r.m2OldLegs nm d := by
    split_ifs with hs
    · exact (hps0 ((R.stub_iff hu hI hlive).mp hs)).symm
    · rfl
  have hLb' : L' Lb = L Lb ++ (L z ++ L rc) := by
    have h1 := R.dart_Lb hu hI hD yf ys hW₀ hLbW₀ hLbne
      (fun hn => hYo (fun hp => hn ((R.stub_iff hu hI hlive).mpr hp)))
    rw [hif] at h1
    have h2 := R.oldLegs_W hu hI hW₀ hzW₀
    show readingLegs (r.m2Nf d).2.1.1 (r.m2Naming nm d yf ys) (r.m2FaceE d W₀ Lb) = _
    rw [h1, List.append_assoc, h2]
  have hcut : ∀ k, readingLegs r.program nm ((W₀.2.1.take k).reverse.flatten ++ (W₀.2.1.drop k).reverse.flatten) =
      (W₀.1.take k).reverse.flatMap L ++ (W₀.1.drop k).reverse.flatMap L := by
    intro k
    rw [readingLegs_app_fuse, hent, ← List.map_take, ← List.map_drop, hNd, hNd]
  have hRot : r.m2RotItems d = [] ↔ (W₀.2.1.drop (W₀.1.idxOf rc)).reverse.flatten = [] := by
    unfold Record.m2RotItems
    rw [hWh]
    exact List.map_eq_nil_iff
  have hWrap : r.m2Wrap d = true ↔
      W₀.1.idxOf Lb < W₀.1.idxOf rc ∧ (W₀.2.1.drop (W₀.1.idxOf rc)).reverse.flatten ≠ [] := by
    unfold Record.m2Wrap
    rw [hWh]
    simp only [ne_eq, hRot, decide_eq_true_eq]
    exact ⟨fun h => h.2.2, fun h => ⟨hLbW₀, hrcW₀, h⟩⟩
  rw [hN']
  rcases hcases with ⟨A, B, hW1⟩ | ⟨B, hW1⟩ | ⟨B, hW1⟩
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_together hnd1
    have hwrap : r.m2Wrap d = false := by
      by_contra hw
      have := (hWrap.mp (by simpa using hw)).1
      rw [hW1, i1, i2] at this
      omega
    rw [hwrap]
    simp only [Bool.false_eq_true, ite_false]
    rw [hold, hW1]
    exact wl_together hnd1 (hW1 ▸ hother) hkrc hkz hkLb hLb'
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_at_z hnd1
    have hlhs : (W₀.1.filter keep).reverse.flatMap L' = B.reverse.flatMap L ++ L Lb ++ L z ++ L rc := by
      rw [hW1]; exact wl_at_z hnd1 (hW1 ▸ hother) hkrc hkz hkLb hLb'
    have htk : W₀.1.take (W₀.1.idxOf rc) = z :: Lb :: B := by
      rw [hW1, i1]; simp [List.take_append_of_le_length]
    have hdr : W₀.1.drop (W₀.1.idxOf rc) = [rc] := by
      rw [hW1, i1]; simp [List.drop_append_of_le_length]
    rw [hlhs]
    split_ifs with hw
    · rw [hcut, htk, hdr]
      simp [List.append_assoc]
    · have hnil : L rc = [] := by
        by_contra hne
        apply hw
        refine hWrap.mpr ⟨by rw [hW1, i1, i2]; omega, fun h => hne ?_⟩
        rw [hent, ← List.map_drop, hdr] at h
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.flatten_cons, List.flatten_nil, List.append_nil] at h
        simp [hL, h, readingLegs]
      rw [hold, hW1]
      simp [List.append_assoc, hnil]
  · have hnd1 := hnd
    rw [hW1] at hnd1
    obtain ⟨i1, i2⟩ := idx_at_Lb hnd1
    have hlhs : (W₀.1.filter keep).reverse.flatMap L' = B.reverse.flatMap L ++ L Lb ++ L z ++ L rc := by
      rw [hW1]; exact wl_at_Lb hnd1 (hW1 ▸ hother) hkrc hkz hkLb hLb'
    have htk : W₀.1.take (W₀.1.idxOf rc) = Lb :: B := by
      rw [hW1, i1]; simp [List.take_append_of_le_length]
    have hdr : W₀.1.drop (W₀.1.idxOf rc) = [rc, z] := by
      rw [hW1, i1]; simp [List.drop_append_of_le_length]
    rw [hlhs]
    split_ifs with hw
    · rw [hcut, htk, hdr]
      simp [List.append_assoc]
    · have hnil : L z = [] ∧ L rc = [] := by
        by_contra hne
        apply hw
        refine hWrap.mpr ⟨by rw [hW1, i1, i2]; omega, fun h => hne ?_⟩
        rw [hent, ← List.map_drop, hdr] at h
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.singleton_append, List.cons_append,
          List.append_eq_nil_iff] at h
        simp [hL, h, readingLegs]
      rw [hold, hW1]
      simp [List.append_assoc, hnil.1, hnil.2]

end SymPlGH.Paper.Section14Record
