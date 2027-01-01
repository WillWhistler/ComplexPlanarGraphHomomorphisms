module

public import SymPlGH.Paper.Section14RecordWiringSeriesWBVisitTrack

/-!
# The faces of the visit, followed with the old occurrences (Lemma 14.39 (b))

The cups of a face (`VisitTrack.cupsOcc`) and one face of the visit (`VisitTrack.faceOcc`) keep the occurrences of the old
nodes going back (`VisitTrackO`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

open WBVisitKeys

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys} {cf : ℕ → ℕ}

/-- **The cups of the face `k`, followed** from a prefix `A` of its new reading made of whole cups. -/
theorem cupsOcc (G : V.VisitGeom r cf) (B : VisitBaseFacts r V) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program) (hRp : ∃ more, R.program = r.program ++ more)
    {k : ℕ} (hk : k < r.faces.length) :
    ∀ (rest : List RItem), CupBlocks (V.faceC r k) rest → ∀ (A : List RItem) (s pr : Record),
      V.faceN' r k = A ++ rest →
      (∀ j, j + 1 < V.nVisits r → cf j = k → (∃ x ∈ A, x.ks = (V.enterIt r (j + 1)).ks) →
        ∃ x ∈ A, x.ks = (V.leaveIt r j).ks) →
      VisitTrackO Cat K r R V s (V.cupsBefore r cf k ∪ V.placedIn r cf k A)
        (V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k A) k) (fun g => pr.contentOf g) →
      (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found k → k < pr.faces.length →
      (Record.cupsAt V.PQ k (cupStartPositions (lenIt r) (V.faceC r k) (A.map (lenIt r)).sum rest) pr).Extends R →
      ∃ s', VisitTrackO Cat K r R V s' (V.cupsBefore r cf k ∪ V.placedIn r cf k (A ++ rest))
        (V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k (A ++ rest)) k)
        (fun g => (Record.cupsAt V.PQ k
          (cupStartPositions (lenIt r) (V.faceC r k) (A.map (lenIt r)).sum rest) pr).contentOf g)
  | [], .nil, A, s, pr, _, _, T, _, _, _, _ => by
    refine ⟨s, ?_⟩
    simpa [cupStartPositions, Record.cupsAt] using T
  | a :: rest, .one _ _ ha hb, A, s, pr, hN, hAc, T, hpn, hFd, hfP, hR => by
    have hca : isCupStart (V.faceC r k) a = false := by
      unfold isCupStart
      unfold inCups at ha
      rw [List.any_eq_false] at ha ⊢
      intro c hc e
      exact ha c hc (by rw [e]; rfl)
    have hD : V.placedIn r cf k (A ++ [a]) = V.placedIn r cf k A := by
      rw [placedIn_append, G.placedIn_one hk ha, Finset.union_empty]
    have hpl : cupStartPositions (lenIt r) (V.faceC r k) (A.map (lenIt r)).sum (a :: rest) =
        cupStartPositions (lenIt r) (V.faceC r k) ((A ++ [a]).map (lenIt r)).sum rest := by
      simp [cupStartPositions, hca]
    rw [hpl] at hR ⊢
    have hAc' : ∀ j, j + 1 < V.nVisits r → cf j = k → (∃ x ∈ A ++ [a], x.ks = (V.enterIt r (j + 1)).ks) →
        ∃ x ∈ A ++ [a], x.ks = (V.leaveIt r j).ks := by
      rintro j hj hcf ⟨x, hx, e⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, e'⟩ := hAc j hj hcf ⟨x, hx, e⟩
        exact ⟨y, List.mem_append_left _ hy, e'⟩
      · rw [List.mem_singleton.mp hx] at e
        have := (G.inCups_iff hk a).mpr ⟨j, hj, hcf, .inr e⟩
        rw [ha] at this; cases this
    obtain ⟨s', T'⟩ := cupsOcc G B hK hF hWL hOW hRp hk rest hb (A ++ [a]) s pr (by rw [hN]; simp) hAc'
      (by rw [hD]; exact T) hpn hFd hfP hR
    exact ⟨s', by simpa using T'⟩
  | a :: b :: rest, .cup _ _ _ c hc hac hbc hr, A, s, pr, hN, hAc, T, hpn, hFd, hfP, hR => by
    obtain ⟨i, hin, hcf, h1, h2⟩ := G.cupClass k hk c hc
    have ha : a.ks = (V.leaveIt r i).ks := hac.trans h1
    have hb : b.ks = (V.enterIt r (i + 1)).ks := hbc.trans h2
    have hN' : V.faceN' r k = A ++ [a, b] ++ rest := by rw [hN]; simp
    have hnd := nodup_faceN' (G.nodupN k hk)
    rw [hN'] at hnd
    have haA : ∀ x ∈ A, x.ks ≠ a.ks := by
      intro x hx e
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
        List.nil_append] at hnd
      exact (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
        (List.mem_append_left _ (by rw [← e]; exact List.mem_map_of_mem hx))
    have hi : i ∉ V.cupsBefore r cf k ∪ V.placedIn r cf k A := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · have := (mem_cupsBefore.mp h).2; omega
      · obtain ⟨-, -, x, hx, e⟩ := mem_placedIn.mp h
        exact haA x hx (e.trans ha.symm)
    set D := V.cupsBefore r cf k ∪ V.placedIn r cf k A with hDdef
    obtain ⟨hrdk, hupd⟩ := G.midRd_insert hk hN' hin hcf ha hb hi
    have hAk : ∀ x ∈ A, x ∈ V.faceN r k := fun x hx => faceN'_mem (by rw [hN]; exact List.mem_append_left _ hx)
    have hsh := G.shown_prefix hk hAk hAc
    have hpre : V.tokRead r D A = A.map (V.tokOf r D) := tokRead_of_shown D hsh
    have hpos : (A.map (lenIt r)).sum = ((V.tokRead r D A).flatMap s.itemWord).length := by
      rw [hpre, prefix_letters G hk B.PQlt (by rw [T.1.prog]; exact hRp) D hAk]
    have hpl : cupStartPositions (lenIt r) (V.faceC r k) (A.map (lenIt r)).sum (a :: b :: rest) =
        (A.map (lenIt r)).sum :: cupStartPositions (lenIt r) (V.faceC r k) ((A ++ [a, b]).map (lenIt r)).sum rest := by
      have hca : isCupStart (V.faceC r k) a = true := by
        unfold isCupStart; exact List.any_eq_true.mpr ⟨c, hc, by simp [hac]⟩
      have hcb : isCupStart (V.faceC r k) b = false := by
        unfold isCupStart
        simp only [List.any_eq_false, beq_iff_eq]
        intro c' hc' e
        obtain ⟨i', hin', -, h1', -⟩ := G.cupClass k hk c' hc'
        exact G.enter_ne_leave hin (by omega : i' < V.nVisits r) (hb.symm.trans (e.symm.trans h1'))
      simp [cupStartPositions, hca, hcb, Nat.add_assoc]
    rw [hpl] at hR ⊢
    set pos := (A.map (lenIt r)).sum with hposdef
    have S := Record.FaceStepE.cupFace (Cat := Cat) (K := K) hpn V.PQ k pos
    have KK := Record.FaceKeep.cupFace hfP V.PQ pos
    have hR₁ : (pr.cupFace V.PQ k pos).Extends R :=
      (Record.FaceStepE.cupsAt (Cat := Cat) (K := K) V.PQ k _ S.nodes).ext.trans_mg hR
    obtain ⟨g, hg, hmem⟩ := G.locate hk hi hin
    obtain ⟨Pw, Qw, hPQ⟩ := List.append_of_mem hmem
    obtain ⟨s', T'⟩ := T.1.cupO T.2 B G.vok hK hF hWL hOW hRp (pr := pr) (fa := k) (pos := pos) (i := i)
      (Pre := V.tokRead r D A) (Rest := V.tokRead r D rest) hpn hFd hfP hR₁ rfl hk hrdk hpos hi hin
      ⟨g, hg, Pw, Qw, by rw [hPQ]; simp [hDdef]⟩
    have T₂ := VisitTrack.congrO T' hupd (fun g' => by
      by_cases hgk : g' = k
      · subst hgk; rw [if_pos rfl]
      · rw [if_neg hgk]; exact (S.other g' hgk).symm)
    have hAc' : ∀ j, j + 1 < V.nVisits r → cf j = k → (∃ x ∈ A ++ [a, b], x.ks = (V.enterIt r (j + 1)).ks) →
        ∃ x ∈ A ++ [a, b], x.ks = (V.leaveIt r j).ks := by
      rintro j hj hcfj ⟨x, hx, e⟩
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, e'⟩ := hAc j hj hcfj ⟨x, hx, e⟩
        exact ⟨y, List.mem_append_left _ hy, e'⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd (ha.symm.trans e) (G.enter_ne_leave hj (by omega)).symm
        · have := G.enter_inj hin hj (hb.symm.trans e)
          have hji : j = i := by omega
          subst hji
          exact ⟨a, by simp, ha⟩
    have hDeq : insert i D = V.cupsBefore r cf k ∪ V.placedIn r cf k (A ++ [a, b]) := by
      rw [placedIn_append, G.placedIn_pair hin hcf ha hb, hDdef]
      ext j
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    rw [hDeq] at T₂
    obtain ⟨s'', T''⟩ := cupsOcc G B hK hF hWL hOW hRp hk rest hr (A ++ [a, b]) s' (pr.cupFace V.PQ k pos)
      (by rw [hN]; simp) hAc' T₂ S.nodes (KK.found hFd) (by rw [S.faces]; exact hfP) hR
    have e : A ++ [a, b] ++ rest = A ++ a :: b :: rest := by simp
    rw [e] at T''
    exact ⟨s'', T''⟩

/-- **One face of the visit, followed** (see the head of the file). -/
theorem faceOcc {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (G : V.VisitGeom r cf) (B : VisitBaseFacts r V)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hRp : ∃ more, R.program = r.program ++ more) {k : ℕ} (hk : k < r.faces.length) {s pr : Record}
    (T : VisitTrackO Cat K r R V s (V.cupsBefore r cf k) (V.trackRd r (V.cupsBefore r cf k) k)
      (fun g => pr.contentOf g))
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found k) (hkP : k < pr.faces.length)
    (hpP : ∃ more, pr.program = r.program ++ more) (hR : (V.contentStep (K := K) r ops k pr).Extends R) :
    ∃ s', VisitTrackO Cat K r R V s' (V.cupsBefore r cf (k + 1)) (V.trackRd r (V.cupsBefore r cf (k + 1)) (k + 1))
      (fun g => (V.contentStep (K := K) r ops k pr).contentOf g) := by
  set D := V.cupsBefore r cf k with hD
  have hDk : ∀ j ∈ D, cf j ≠ k := fun j hj => by have := (mem_cupsBefore.mp hj).2; omega
  set O := faceO r k with hO
  set sh := V.shift r (V.faceC r k) O (V.faceN r k) with hsh
  have hshO : sh ≤ O.length := by
    rw [hsh]; unfold shift
    split
    · exact Nat.zero_le _
    · exact List.findIdx_le_length
  set A := (O.take sh).map (V.tokOld r D) with hA
  set Bs := (O.drop sh).map (V.tokOld r D) with hBs
  have hrdk : V.trackRd r D k k = A ++ Bs := by
    unfold trackRd; rw [if_neg (lt_irrefl k), hA, hBs, ← List.map_append, List.take_append_drop]
  -- the items rotated past
  have hio : ∀ x ∈ O, s.itemOf (V.tokOld r D x) = r.itemOf x := by
    intro x hx
    obtain ⟨hb, hq⟩ := G.oldClass k hk x hx
    by_cases hxq : x = ⟨V.kQ, some true, V.PQ⟩
    · subst hxq
      unfold tokOld; rw [if_pos rfl]
      have haD : blockStart D (V.nVisits r - 1) = 0 ∨ blockStart D (V.nVisits r - 1) - 1 ∈ D := by
        rcases blockStart_cases D (V.nVisits r - 1) with h | ⟨j, hj, -, e⟩
        · exact .inl h
        · right; rw [e]; simpa using hj
      rw [itemOf_far, (T.1.block_cross B haD).2, itemOf_far, B.kQinv]
    · unfold tokOld; rw [if_neg hxq]
      refine (T.1.itemOf x fun j hj e => ?_).1
      have := tokKey_ge (r := r) (V := V) (a := j + 1) (by omega)
      omega
  have hits : A.map s.itemOf = V.stepItems r k := by
    rw [hA, List.map_map]
    unfold stepItems
    refine List.map_congr_left fun x hx => ?_
    exact hio x (List.mem_of_mem_take hx)
  -- the pipeline
  have hce := contentStep_eq (K := K) r V ops k pr
  set pr₁ := Record.rotItems ops k (V.stepItems r k) pr with hpr₁
  have S₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops k (V.stepItems r k) hpn
  have K₁ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops k (V.stepItems r k) hpn hkP
  set pr₂ := Record.cupsAt V.PQ k (V.stepCups r k) pr₁ with hpr₂
  have S₂ := Record.FaceStepE.cupsAt (Cat := Cat) (K := K) V.PQ k (V.stepCups r k) S₁.nodes
  have K₂ := Record.FaceKeep.cupsAt (Cat := Cat) (K := K) V.PQ k (V.stepCups r k) S₁.nodes
    (by rw [S₁.faces]; exact hkP)
  have hR₂ : pr₂.Extends R := by
    have hR' := hR
    rw [hce] at hR'
    split at hR'
    · exact (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops k _ S₂.nodes).ext.trans_mg hR'
    · exact hR'
  have hR₁ : pr₁.Extends R := S₂.ext.trans_mg hR₂
  -- the rotation
  have hlr : r.program.length ≤ s.program.length := by
    obtain ⟨more, hm⟩ := hRp
    rw [T.1.prog, hm, List.length_append]; omega
  obtain ⟨s₁, T₁⟩ := T.1.rotO ops T.2 hlr hWL hOW hpn hFd hkP (by rw [hits]; exact hR₁) rfl hk hrdk
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hx' := List.mem_of_mem_take hx
      obtain ⟨more, hm⟩ := hpP
      have hnode : (V.tokOld r D x).node = x.node := by
        unfold tokOld; split_ifs with h
        · rw [h]
        · rfl
      rw [hnode, hm, List.length_append]
      have := G.oldNodeLt k hk x hx'; omega)
  rw [hits] at T₁
  have T₁' : VisitTrackO Cat K r R V s₁ (V.cupsBefore r cf k ∪ V.placedIn r cf k [])
      (V.midRd r (V.cupsBefore r cf k ∪ V.placedIn r cf k []) k) (fun g => pr₁.contentOf g) := by
    rw [placedIn_nil, Finset.union_empty]
    refine VisitTrack.congrO T₁ (fun g hg => ?_) (fun g => ?_)
    · by_cases hgk : g = k
      · subst hgk
        rw [if_pos rfl]
        have e := G.tokRead_start hk hDk
        rw [List.rotate_eq_drop_append_take (by simpa using hshO)] at e
        unfold midRd
        rw [if_neg (lt_irrefl g), if_pos rfl, ← e, hBs, hA, List.map_drop, List.map_take]
      · rw [if_neg hgk]; exact trackRd_eq_midRd D hgk
    · by_cases hgk : g = k
      · subst hgk; rw [if_pos rfl]
      · rw [if_neg hgk]; exact (S₁.other g hgk).symm
  -- the cups
  have hcups : V.stepCups r k = cupStartPositions (lenIt r) (V.faceC r k) (([] : List RItem).map (lenIt r)).sum
      (V.faceN' r k) := by
    unfold stepCups; rw [cupPositions_eq]; rfl
  obtain ⟨s₂, T₂⟩ := cupsOcc G B hK hF hWL hOW hRp hk (V.faceN' r k) (G.spot k hk).2 [] s₁ pr₁ (by simp)
    (fun j _ _ ⟨x, hx, _⟩ => absurd hx (by simp)) T₁' S₁.nodes (K₁.found hFd) (by rw [S₁.faces]; exact hkP)
    (by rw [← hcups]; exact hR₂)
  rw [← hcups, List.nil_append, G.cupsBefore_succ] at T₂
  -- the rotation back when a cup wraps
  rw [hce] at hR ⊢
  have hN'eq : V.faceN' r k = WBVisitKeys.startReading (V.faceC r k) (V.faceN r k) := rfl
  by_cases hw : wraps (V.faceC r k) (V.faceN r k) = true
  · have hsw : V.stepWraps r k = true := hw
    rw [if_pos hsw]
    rw [if_pos hsw] at hR
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.mp hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hl, -⟩ := hcw
    obtain ⟨last, hlast⟩ : ∃ last, (V.faceN r k).getLast? = some last := by
      cases h' : (V.faceN r k).getLast? with
      | none => rw [h'] at hl; simp at hl
      | some x => exact ⟨x, rfl⟩
    rw [hlast] at hl
    simp only [Option.map_some, Option.some.injEq] at hl
    obtain ⟨init, hNe⟩ : ∃ init, V.faceN r k = init ++ [last] := List.getLast?_eq_some_iff.mp hlast
    have hN' : V.faceN' r k = last :: init := by
      unfold faceN' WBVisitKeys.startReading; rw [if_pos hw, hNe, List.rotate_eq_drop_append_take (by simp)]; simp
    obtain ⟨i, hin, hcf, h1, -⟩ := G.cupClass k hk c hc
    have hlast_ks : last.ks = (V.leaveIt r i).ks := hl.trans h1
    set D' := V.cupsBefore r cf (k + 1) with hD'
    have hsh' : ∀ x ∈ V.faceN r k, V.shown r D' x = true := fun x hx =>
      G.shown_of_cupsBefore hk (Nat.lt_succ_self k) (le_refl _) hx
    have hrk : V.midRd r D' k k = V.tokOf r D' last :: init.map (V.tokOf r D') := by
      unfold midRd
      rw [if_neg (lt_irrefl k), if_pos rfl, tokRead_of_shown D' (fun x hx => hsh' x (faceN'_mem hx)), hN']
      rfl
    have htl : V.tokOf r D' last = ⟨V.tokKey r (blockStart D' i), some true, V.PQ⟩ :=
      tokOf_leave G (by omega) hlast_ks
    have haD : blockStart D' i = 0 ∨ blockStart D' i - 1 ∈ D' := by
      rcases blockStart_cases D' i with h | ⟨j, hj, -, e⟩
      · exact .inl h
      · right; rw [e]; simpa using hj
    have hitl : [V.tokOf r D' last].map s₂.itemOf = [Item.node V.PQ false] := by
      rw [List.map_singleton, htl, itemOf_far, (T₂.1.block_cross B haD).2]; rfl
    have hpP₂ : ∃ more, pr₂.program = r.program ++ more := program_prefix S₂.ext (program_prefix S₁.ext hpP)
    have hlr₂ : r.program.length ≤ s₂.program.length := by
      obtain ⟨more, hm⟩ := hRp
      rw [T₂.1.prog, hm, List.length_append]; omega
    obtain ⟨s₃, T₃⟩ := T₂.1.rotO ops T₂.2 hlr₂ hWL hOW (A := [V.tokOf r D' last]) (Bs := init.map (V.tokOf r D')) S₂.nodes
      (K₂.found (K₁.found hFd))
      (by rw [S₂.faces, S₁.faces]; exact hkP)
      (by rw [hitl]; exact hR)
      (by rfl) hk hrk
      (fun a ha => by
        rw [List.mem_singleton.mp ha, htl]
        obtain ⟨more, hm⟩ := hpP₂
        rw [hm, List.length_append]; have := B.PQlt; simp only; omega)
    rw [hitl] at T₃
    refine ⟨s₃, VisitTrack.congrO T₃ (fun g hg => ?_) (fun g => ?_)⟩
    · by_cases hgk : g = k
      · subst hgk
        rw [if_pos rfl]
        unfold trackRd
        rw [if_pos (Nat.lt_succ_self g), tokRead_of_shown D' hsh', hNe]
        simp
      · rw [if_neg hgk]
        unfold midRd trackRd
        by_cases hlt : g < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg hgk, if_neg (by omega)]
    · by_cases hgk : g = k
      · subst hgk; rw [if_pos rfl]
      · rw [if_neg hgk]
        exact (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops k [Item.node V.PQ false] S₂.nodes).other g hgk |>.symm
  · have hsw : V.stepWraps r k = false := by
      show wraps (V.faceC r k) (V.faceN r k) = false; simpa using hw
    rw [if_neg (by rw [hsw]; simp)]
    rw [if_neg (by rw [hsw]; simp)] at hR
    have hN' : V.faceN' r k = V.faceN r k := by
      unfold faceN' WBVisitKeys.startReading; rw [if_neg hw]
    refine ⟨s₂, VisitTrack.congrO T₂ (fun g hg => ?_) (fun g => rfl)⟩
    unfold midRd trackRd
    by_cases hlt : g < k
    · rw [if_pos hlt, if_pos (by omega)]
    · by_cases hgk : g = k
      · subst hgk; rw [if_neg hlt, if_pos rfl, if_pos (Nat.lt_succ_self g), hN']
      · rw [if_neg hlt, if_neg hgk, if_neg (by omega)]

end VisitTrack

end SymPlGH.Paper.Section14Record
