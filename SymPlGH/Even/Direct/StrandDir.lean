module

public import SymPlGH.Even.Direct.StrandBlocks

/-!
# The directions of a strand found on one marked orbit

Lemma 14.34 (the positions are computed from the finished diagram, without
scanning the expanded list, and every strand has a chosen start). Every partner reverses the direction of
an end under a labelling typing a recipe, so along a walk between the two kinds of partners the direction of the end
differs from the kind by a constant (`pairSeq_flip`).

* On a strand with ends without a partner, the two such ends are the first and the last marked ones among the marked
  coordinates of the band system, with a state of the strand marked alone (`freeHits_pair`).
* With the two ends `T` and `f` of the strand crossed (`System.crossTwo`), the orbit of the state `(T, 1)` is the walk
  from it, and the direction of a letter is read off its first end followed through the letter being on that orbit
  (`pathDir_eq`).
* On a circle, the orbit of the first end of a letter followed through it carries one direction, the other orbit the
  other (`circleDir_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {r : SymPlGH.Record.Direct.Expr}
  (TP : TablePieces listOne tsrc)

/-! ## The ends without a partner -/

variable (ws) in
/-- **The numbers of the ends without a partner through a join**, with the kind of their missing partner: the numbers
of the marked bands of the band system, in the order of the source line. -/
def freeCoords (r : SymPlGH.Record.Direct.Expr) : List ℕ :=
  blockCoords (endBands ws (fun _ => false) TP r).markedBlocks

/-- The state coordinate of the first copy without rails is the end coordinate. -/
theorem stateCoord_false (e : (ℕ × ℕ) × Bool) :
    stateCoord ws (fun _ => false) r (e, false) = endCoord ws (fun _ => false) r e := by
  simp [stateCoord]

/-- A free coordinate is the coordinate of an end with no join partner. -/
theorem mem_freeCoords (hr : r.CircleTyped ws listOne tsrc) {c : ℕ} :
    c ∈ freeCoords ws TP r ↔ ∃ e : (ℕ × ℕ) × Bool, e.1 ∈ positions ws r ∧ joinPartner ws listOne tsrc r e = none ∧
      c = stateCoord ws (fun _ => false) r (e, false) := by
  have hspec := (endBands_spec (TP := TP) (rail := fun _ => false) hr noRail_dual).2.2
  have hE := endBands_noRail TP hr
  unfold freeCoords
  rw [System.mem_blockCoords_markedBlocks hE.1]
  constructor
  · rintro ⟨hc, hm⟩
    rw [hE.2, ← retained_noRail ws r] at hc
    obtain ⟨⟨e, u⟩, hs, rfl⟩ := exists_stateCoord (ws := ws) (rail := fun _ => false) hr.nodup hc
    rw [retained_noRail] at hs
    have h := (hspec (e, u) (offRailEnd_noRail.mpr hs)).2.mp hm
    cases u
    · exact ⟨e, hs, by simpa [endPartner] using h, rfl⟩
    · simp [endPartner] at h
  · rintro ⟨e, he, hj, rfl⟩
    refine ⟨stateCoord_noRail_lt TP hr (s := (e, false)) he, ?_⟩
    exact (hspec (e, false) (offRailEnd_noRail.mpr he)).2.mpr (by simpa [endPartner] using hj)

/-- The free coordinates have no repeats. -/
theorem nodup_freeCoords (hr : r.CircleTyped ws listOne tsrc) : (freeCoords ws TP r).Nodup :=
  System.nodup_blockCoords_markedBlocks (endBands_noRail TP hr).1

open Classical in
/-- **The marked ends without a partner are the ends without a partner of the strand** of the state marked alone. -/
theorem mem_freeHits_iff (hr : r.CircleTyped ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) {c : ℕ} :
    c ∈ (freeCoords ws TP r).filter (fun c =>
        decide (c < (strandMarks ws TP r x).size ∧ (strandMarks ws TP r x).Marked c)) ↔
      ∃ e : (ℕ × ℕ) × Bool, e.1 ∈ positions ws r ∧ joinPartner ws listOne tsrc r e = none ∧
        Linked ws listOne tsrc r x e.1 ∧ c = stateCoord ws (fun _ => false) r (e, false) := by
  unfold strandMarks
  rw [List.mem_filter, mem_freeCoords TP hr, size_markOne_noRail TP hr (s := ((x, false), true)) hx]
  constructor
  · rintro ⟨⟨e, he, hj, rfl⟩, hm⟩
    simp only [decide_eq_true_eq] at hm
    have h := (markOne_marked_iff TP hr (s := ((x, false), true)) hx (t := (e, false)) he).mp hm.2
    exact ⟨e, he, hj, Relation.EqvGen.symm _ _ (linked_of_stepOrbit h), rfl⟩
  · rintro ⟨e, he, hj, hl, rfl⟩
    refine ⟨⟨e, he, hj, rfl⟩, ?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨?_, (markOne_marked_iff TP hr (s := ((x, false), true)) hx (t := (e, false)) he).mpr
      (stepOrbit_freeEnd hr (s := ((x, false), true)) hx hl hj)⟩
    rw [← (endBands_noRail TP hr).2]
    exact stateCoord_noRail_lt TP hr he

/-- A list without repetitions with exactly two members begins with one and ends with the other. -/
theorem head_getLast_of_two {l : List ℕ} (hnd : l.Nodup) {a b : ℕ} (hab : a ≠ b) (h : ∀ c, c ∈ l ↔ c = a ∨ c = b) :
    (l.head? = some a ∧ l.getLast? = some b) ∨ (l.head? = some b ∧ l.getLast? = some a) := by
  have hp : l.Perm [a, b] := (List.perm_ext_iff_of_nodup hnd (by simp [hab])).mpr fun c => by simp [h c]
  have hlen : l.length = 2 := by simpa using hp.length_eq
  match l, hlen with
  | [c, d], _ =>
      have hc := (h c).mp (by simp)
      have hd := (h d).mp (by simp)
      have hcd : c ≠ d := by
        intro e
        subst e
        simp at hnd
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq]
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact absurd rfl hcd
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hcd

open Classical in
/-- **The two ends without a partner of a strand are the first and the last marked ones**, with a state of the strand
marked alone: one is a given end without a partner, the other the end where the strand from it ends, of the other
direction. -/
theorem freeHits_pair (hr : r.CircleTyped ws listOne tsrc) {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) {a : (ℕ × ℕ) × Bool}
    (hapos : a.1 ∈ positions ws r) (ha : joinPartner ws listOne tsrc r a = none)
    (hxa : Linked ws listOne tsrc r x a.1) :
    ∃ b : (ℕ × ℕ) × Bool, b.1 ∈ positions ws r ∧ joinPartner ws listOne tsrc r b = none ∧
      Linked ws listOne tsrc r x b.1 ∧ endOut lab b = !endOut lab a ∧ b ≠ a ∧
      (((strandMarks ws TP r x).firstHit (freeCoords ws TP r) = some (stateCoord ws (fun _ => false) r (a, false)) ∧
          (strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse =
            some (stateCoord ws (fun _ => false) r (b, false))) ∨
        ((strandMarks ws TP r x).firstHit (freeCoords ws TP r) = some (stateCoord ws (fun _ => false) r (b, false)) ∧
          (strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse =
            some (stateCoord ws (fun _ => false) r (a, false)))) := by
  obtain ⟨b, hb, hab, hout, huniq⟩ := freeEnds_two lab hr.nodup hr.once hr.typed hL hr.tables ha hapos
  have hbpos : b.1 ∈ positions ws r := (mem_positions_of_eqvGen hab).mp hapos
  have hxb : Linked ws listOne tsrc r x b.1 := Relation.EqvGen.trans _ _ _ hxa (linked_of_endClass hab)
  have hne : b ≠ a := by
    intro e
    rw [e] at hout
    cases h : endOut lab a <;> simp [h] at hout
  have hcne : stateCoord ws (fun _ => false) r (a, false) ≠ stateCoord ws (fun _ => false) r (b, false) := by
    intro e
    have := stateCoord_inj (ws := ws) (rail := fun _ => false) (r := r) (s := (a, false)) (s' := (b, false))
      (by rw [retained_noRail]; exact hapos) (by rw [retained_noRail]; exact hbpos) e
    exact hne (congrArg Prod.fst this).symm
  refine ⟨b, hbpos, hb, hxb, hout, hne, ?_⟩
  have hmem : ∀ c, c ∈ (freeCoords ws TP r).filter (fun c =>
      decide (c < (strandMarks ws TP r x).size ∧ (strandMarks ws TP r x).Marked c)) ↔
      c = stateCoord ws (fun _ => false) r (a, false) ∨ c = stateCoord ws (fun _ => false) r (b, false) := by
    intro c
    rw [mem_freeHits_iff TP hr hx]
    constructor
    · rintro ⟨e, he, hj, hl, rfl⟩
      have hae : Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') a e :=
        eqvGen_ends ws listOne tsrc hr.nodup (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxa) hl) a.2 e.2
      rcases huniq e hj hae with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a, hapos, ha, hxa, rfl⟩
      · exact ⟨b, hbpos, hb, hxb, rfl⟩
  unfold System.firstHit
  rw [← List.head?_filter, ← List.getLast?_filter]
  exact head_getLast_of_two ((nodup_freeCoords TP hr).filter _) hcne hmem

/-! ## The direction on a path -/

open Classical in
/-- **The direction of a letter on a path**: with the two ends without a partner `T` and `f` of its strand crossed, the
letter leaves at its second end exactly when its first end followed through it lies on the orbit of `(T, 1)`, read
against the direction of `T`. -/
theorem pathDir_eq (hr : r.CircleTyped ws listOne tsrc) {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) {T f : (ℕ × ℕ) × Bool} (hTpos : T.1 ∈ positions ws r)
    (hfpos : f.1 ∈ positions ws r) (hT : joinPartner ws listOne tsrc r T = none)
    (hf : joinPartner ws listOne tsrc r f = none) (hTf : Linked ws listOne tsrc r T.1 f.1) (hne : T ≠ f) {z : ℕ × ℕ}
    (hz : Linked ws listOne tsrc r T.1 z) :
    (labOf lab z).2.2 = (decide ((((endBands ws (fun _ => false) TP r).crossTwo
        (stateCoord ws (fun _ => false) r (T, false)) (stateCoord ws (fun _ => false) r (f, false))).markOne
          (stateCoord ws (fun _ => false) r (T, true))).Marked (stateCoord ws (fun _ => false) r ((z, false), true))) !=
        endOut lab T) := by
  classical
  set P := endPartner ws listOne tsrc r with hPdef
  set E := endBands ws (fun _ => false) TP r with hEdef
  set crd := stateCoord ws (fun _ => false) r with hcrd
  have hinv : ∀ u e e', P u e = some e' → P u e' = some e := endPartner_inv ws listOne tsrc r hr.nodup hr.once
  have hstart : P (!true) T = none := by simpa [hPdef, endPartner] using hT
  have hzpos : z ∈ positions ws r := (mem_positions_iff_of_linked hz).mp hTpos
  have hret : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ positions ws r → e.1 ∈ retained ws (fun _ => false) r := fun h => by
    rw [retained_noRail]; exact h
  have hinj : ∀ {s s' : ((ℕ × ℕ) × Bool) × Bool}, s.1.1 ∈ positions ws r → s'.1.1 ∈ positions ws r →
      crd s = crd s' → s = s' := fun h h' e => stateCoord_inj (hret h) (hret h') e
  -- the walk from `(T, 1)` ends at `(f, 0)`
  have hF : ∀ j t, pairSeq P j (T, true) = some t →
      t ∈ ((positions ws r).toFinset ×ˢ (Finset.univ : Finset Bool)) ×ˢ (Finset.univ : Finset Bool) := by
    intro j t ht
    have := pairSeq_positions ws listOne tsrc (s := (T, true)) hTpos j ht
    simp [Finset.mem_product, this]
  obtain ⟨L, ⟨b', u⟩, ht, htn⟩ := pairSeq_last hinv hstart _ hF
  have hu : u = false := by
    cases u
    · rfl
    · simp [pairStep, hPdef, endPartner] at htn
  subst hu
  have hb' : joinPartner ws listOne tsrc r b' = none := by simpa [pairStep, hPdef, endPartner] using htn
  have hflip := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hr.typed hr.tables) L ht
  have hb'out : endOut lab b' = !endOut lab T := by
    simp only at hflip
    revert hflip
    cases endOut lab b' <;> cases endOut lab T <;> simp
  obtain ⟨bb, -, -, -, huniq⟩ := freeEnds_two lab hr.nodup hr.once hr.typed hL hr.tables hT hTpos
  have hTf' : Relation.EqvGen (fun e e' => ∃ u, P u e = some e') T f := by
    have := eqvGen_ends ws listOne tsrc hr.nodup hTf T.2 f.2
    simpa using this
  have hfb : f = bb := (huniq f hf hTf').resolve_left (Ne.symm hne)
  have hb'b : b' = bb := by
    rcases huniq b' hb' (eqvGen_of_pairSeq L ht) with h | h
    · rw [h] at hb'out
      cases hT' : endOut lab T <;> simp [hT'] at hb'out
    · exact h
  have hbf : b' = f := hb'b.trans hfb.symm
  subst hbf
  -- the crossed system
  have hE := endBands_noRail TP hr
  have hcT : crd (T, false) < E.size := stateCoord_noRail_lt TP hr (s := (T, false)) hTpos
  have hcf : crd (b', false) < E.size := stateCoord_noRail_lt TP hr (s := (b', false)) hfpos
  have hcne : crd (T, false) ≠ crd (b', false) := fun e => hne (congrArg Prod.fst (hinj hTpos hfpos e))
  obtain ⟨hCwf, hCsize, hC1, hC2, hCo, -⟩ := System.crossTwo_spec hE.1 hcT hcf hcne
  set C := E.crossTwo (crd (T, false)) (crd (b', false)) with hCdef
  have hconj : ∀ s : ((ℕ × ℕ) × Bool) × Bool, s.1.1 ∈ positions ws r → E.perm (crd s) = crd (endStep P s) :=
    fun s hs => ((endBands_spec (TP := TP) (rail := fun _ => false) hr noRail_dual).2.2 s (offRailEnd_noRail.mpr hs)).1
  have hlt : ∀ s : ((ℕ × ℕ) × Bool) × Bool, s.1.1 ∈ positions ws r → crd s < E.size :=
    fun s hs => stateCoord_noRail_lt TP hr hs
  -- the iterates of `(T, 1)` follow the walk
  have hwalk : ∀ j ≤ L, ∃ t, pairSeq P j (T, true) = some t ∧ C.perm^[j] (crd (T, true)) = crd t := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨(T, true), rfl, rfl⟩
    | succ j ih =>
        intro hj
        obtain ⟨t, htj, hct⟩ := ih (by omega)
        obtain ⟨t', ht'⟩ := pairSeq_some_of_le P ht (j + 1) hj
        have hstep : pairStep P t = some t' := by
          rw [pairSeq_succ', htj] at ht'
          exact ht'
        have htpos : t.1.1 ∈ positions ws r := pairSeq_positions ws listOne tsrc (s := (T, true)) hTpos j htj
        have hneT : t ≠ (T, false) := by
          rintro rfl
          simp [pairStep, hPdef, endPartner, hT] at hstep
        have hneF : t ≠ (b', false) := by
          rintro rfl
          simp [pairStep, hPdef, endPartner, hb'] at hstep
        have h1 : crd t ≠ crd (T, false) := fun e => hneT (hinj htpos hTpos e)
        have h2 : crd t ≠ crd (b', false) := fun e => hneF (hinj htpos hfpos e)
        refine ⟨t', ht', ?_⟩
        rw [Function.iterate_succ_apply', hct, hCo _ (hlt t htpos) h1 h2, hconj t htpos]
        obtain ⟨y, w⟩ := t
        simp only [pairStep, Option.map_eq_some_iff] at hstep
        obtain ⟨y', hy', rfl⟩ := hstep
        simp [endStep, hy']
  have hclose : C.perm^[L + 1] (crd (T, true)) = crd (T, true) := by
    obtain ⟨t, htL, hct⟩ := hwalk L le_rfl
    rw [ht] at htL
    obtain rfl := Option.some.inj htL
    rw [Function.iterate_succ_apply', hct, hC2, hconj (T, false) hTpos]
    simp [endStep, hPdef, endPartner, hT]
  -- the orbit of `(T, 1)` is the walk
  have hperm : PermOn C.perm C.size := ⟨fun x hx => System.perm_lt_size hCwf hx, System.perm_injOn hCwf⟩
  have hcT1 : crd (T, true) < C.size := by rw [hCsize]; exact hlt (T, true) hTpos
  have horbit : ∀ y < C.size, C.SameOrbit y (crd (T, true)) ↔
      ∃ j ≤ L, ∃ t, pairSeq P j (T, true) = some t ∧ y = crd t := by
    intro y hy
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Orbit.symm hperm hy h
      have hper : ∀ q, C.perm^[(L + 1) * q] (crd (T, true)) = crd (T, true) := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hclose, ih]
      have hk' : C.perm^[k % (L + 1)] (crd (T, true)) = y := by
        rw [← hk]
        conv_rhs => rw [← Nat.mod_add_div k (L + 1), Function.iterate_add_apply, hper]
      obtain ⟨t, htj, hct⟩ := hwalk (k % (L + 1)) (by have := Nat.mod_lt k (show 0 < L + 1 by omega); omega)
      exact ⟨k % (L + 1), by have := Nat.mod_lt k (show 0 < L + 1 by omega); omega, t, htj, by rw [← hk', hct]⟩
    · rintro ⟨j, hj, t, htj, rfl⟩
      obtain ⟨t', htj', hct⟩ := hwalk j hj
      rw [htj] at htj'
      obtain rfl := Option.some.inj htj'
      refine ⟨L + 1 - j, ?_⟩
      rw [← hct, ← Function.iterate_add_apply, show L + 1 - j + j = L + 1 by omega, hclose]
  -- the marked system
  obtain ⟨-, -, -, hmark⟩ := System.markOne_spec hCwf hcT1
  have hcz : crd ((z, false), true) < C.size := by rw [hCsize]; exact hlt ((z, false), true) hzpos
  have hdir : ∀ j t, pairSeq P j (T, true) = some t → (endOut lab t.1 != t.2) = !endOut lab T := by
    intro j t htj
    have := pairSeq_flip (endPartner_out ws listOne tsrc lab hL hr.typed hr.tables) j htj
    rw [this]
    cases endOut lab T <;> rfl
  have hzout : ∀ w : Bool, endOut lab (z, false) = ((labOf lab z).2.2 == false) := fun _ => rfl
  by_cases hm : (C.markOne (crd (T, true))).Marked (crd ((z, false), true))
  · obtain ⟨j, -, t, htj, hct⟩ := (horbit _ hcz).mp ((hmark _ hcz).mp hm)
    have htpos : t.1.1 ∈ positions ws r := pairSeq_positions ws listOne tsrc (s := (T, true)) hTpos j htj
    obtain rfl := hinj hzpos htpos hct
    have h := hdir j _ htj
    simp only [decide_eq_true hm]
    revert h
    simp only [endOut]
    cases (labOf lab z).2.2 <;> cases (labOf lab T.1).2.2 <;> cases T.2 <;> simp
  · have hzT : Relation.EqvGen (fun e e' => ∃ u, P u e = some e') (T, true).1 (z, false) := by
      have := eqvGen_ends ws listOne tsrc hr.nodup hz T.2 false
      simpa using this
    obtain ⟨k, ⟨e'', w⟩, hk, he''⟩ := pairSeq_eqvGen (s := (T, true)) hinv hstart
      (Q := fun e e' => ∃ u, P u e = some e') (fun _ _ h => Or.inr h)
      (fun e e' ⟨u, h⟩ => ⟨u, hinv u e e' h⟩) hzT
    simp only at he''
    subst he''
    have hkL : k ≤ L := by
      by_contra hlt'
      obtain ⟨t', ht'⟩ := pairSeq_some_of_le P hk (L + 1) (by omega)
      rw [pairSeq_succ', ht] at ht'
      simp [htn] at ht'
    have hw : w = false := by
      cases w
      · rfl
      · exact absurd ((hmark _ hcz).mpr ((horbit _ hcz).mpr ⟨k, hkL, _, hk, rfl⟩)) hm
    subst hw
    have h := hdir k _ hk
    simp only [decide_eq_false hm]
    revert h
    simp only [endOut]
    cases (labOf lab z).2.2 <;> cases (labOf lab T.1).2.2 <;> cases T.2 <;> simp

/-! ## The direction on a circle -/

/-- **Along an orbit on a circle the direction of the end differs from the kind by a constant.** -/
theorem stepOrbit_dir {lab : ℕ → List LabelSeg} (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {s t : ((ℕ × ℕ) × Bool) × Bool}
    (hfull : ∀ e, Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') s.1 e →
      joinPartner ws listOne tsrc r e ≠ none)
    (h : StepOrbit (endPartner ws listOne tsrc r) s t) : (endOut lab t.1 != t.2) = (endOut lab s.1 != s.2) := by
  obtain ⟨k, rfl⟩ := h
  have inv : ∀ j, Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') s.1
      ((endStep (endPartner ws listOne tsrc r))^[j] s).1 ∧
      (endOut lab ((endStep (endPartner ws listOne tsrc r))^[j] s).1 !=
        ((endStep (endPartner ws listOne tsrc r))^[j] s).2) = (endOut lab s.1 != s.2) := by
    intro j
    induction j with
    | zero => exact ⟨Relation.EqvGen.refl _, rfl⟩
    | succ j ih =>
        obtain ⟨hcl, hcol⟩ := ih
        rw [Function.iterate_succ_apply']
        set q := (endStep (endPartner ws listOne tsrc r))^[j] s
        obtain ⟨y, hy⟩ : ∃ y, endPartner ws listOne tsrc r q.2 q.1 = some y := by
          cases hq : q.2
          · simp only [endPartner, Bool.false_eq_true, ↓reduceIte]
            exact Option.ne_none_iff_exists'.mp (hfull _ hcl)
          · exact ⟨(q.1.1, !q.1.2), by simp [endPartner]⟩
        have hst : endStep (endPartner ws listOne tsrc r) q = (y, !q.2) := by simp [endStep, hy]
        rw [hst]
        refine ⟨Relation.EqvGen.trans _ _ _ hcl (Relation.EqvGen.rel _ _ ⟨_, hy⟩), ?_⟩
        rw [← hcol, endPartner_out ws listOne tsrc lab hL hTy hC _ _ _ hy]
        cases endOut lab q.1 <;> cases q.2 <;> rfl
  exact (inv k).2

open Classical in
/-- **The direction of a letter on a circle**: with the first end of a letter `y` followed through it marked alone, a
letter of the strand has the direction of `y` exactly when its first end followed through it is marked. -/
theorem circleDir_eq (hr : r.CircleTyped ws listOne tsrc) {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) {y : ℕ × ℕ} (hy : y ∈ positions ws r)
    (hin : ∀ e : (ℕ × ℕ) × Bool, Linked ws listOne tsrc r y e.1 → joinPartner ws listOne tsrc r e ≠ none) {z : ℕ × ℕ}
    (hz : Linked ws listOne tsrc r y z) :
    (labOf lab z).2.2 =
      (decide ((strandMarks ws TP r y).Marked (stateCoord ws (fun _ => false) r ((z, false), true))) ==
        (labOf lab y).2.2) := by
  classical
  have hzpos : z ∈ positions ws r := (mem_positions_iff_of_linked hz).mp hy
  have hfull : ∀ s : ((ℕ × ℕ) × Bool) × Bool, Linked ws listOne tsrc r y s.1.1 →
      ∀ e, Relation.EqvGen (fun e e' => ∃ u, endPartner ws listOne tsrc r u e = some e') s.1 e →
        joinPartner ws listOne tsrc r e ≠ none := by
    intro s hs e he
    exact hin e (Relation.EqvGen.trans _ _ _ hs (linked_of_endClass he))
  by_cases hm : (strandMarks ws TP r y).Marked (stateCoord ws (fun _ => false) r ((z, false), true))
  · have h := (markOne_marked_iff TP hr (s := ((y, false), true)) hy (t := ((z, false), true)) hzpos).mp hm
    have hd := stepOrbit_dir hL hr.typed hr.tables (hfull ((z, false), true) hz) h
    simp only [decide_eq_true hm]
    revert hd
    simp only [endOut]
    cases (labOf lab z).2.2 <;> cases (labOf lab y).2.2 <;> simp
  · rcases stepOrbit_of_linked (rail := fun _ => false) hr.nodup hr.once hr.labels.choose_spec hr.typed hr.tables
          noRail_dual (a := false)
        (offRailEnd_noRail.mpr hy) hz true false false with h | h
    · have hd := stepOrbit_dir hL hr.typed hr.tables (hfull ((y, false), true) (Relation.EqvGen.refl _)) h
      simp only [decide_eq_false hm]
      revert hd
      simp only [endOut]
      cases (labOf lab z).2.2 <;> cases (labOf lab y).2.2 <;> simp
    · exact absurd ((markOne_marked_iff TP hr (s := ((y, false), true)) hy (t := ((z, false), true)) hzpos).mpr
        (stepOrbit_comm hr hy h)) hm

end Expr

end SymPlGH.Record.Direct
