module

public import SymPlGH.Even.Direct.TerminalThread
public import SymPlGH.Even.Direct.TerminalInputs

/-!
# The members arriving at the read caps and the tables at a terminal state

Lemma 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`).

The members an owner recipe threads to its atoms are the values of their source ends (`atomsIn_terminal`), so they
are the members of the segments when the values of the source ends are (`decoThreadIn_of_atomsIn`). The letter of a
cap word is a table piece of its own (`pieceRep_cap`), so the member of its segment is the value of its first end
(`memOf_cap`), and a segment and its dual carry one member (`memOf_dual`). A letter of a read cap off the rails and
off the cuts of the circles (`mem_derivedCutsAt`) is no cut of its strand, so its two ends carry one value: the members
threaded to the atoms of every owner recipe are those of their segments (`threadIn_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Atoms

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm) (rail : Letter → Bool)

/-- The source end of the letter `i` of the word half of a cap, after the dual half. -/
theorem srcEnds_cap_word {w i : ℕ} (hi : i < (ws0.word w).length) :
    (Expr.srcEnds ws0 (.cap w)).getD ((ws0.word w).length + i) ((0, 0), false) = ((w, i), false) := by
  simp only [Expr.srcEnds, Expr.srcPos]
  rw [List.getD_append_right _ _ _ _ (by simp [Expr.length_posWord])]
  simp [Expr.posWord, List.getD_eq_getElem?_getD, hi]

/-- The source end of the letter `i` of the dual half of a cap, read backwards. -/
theorem srcEnds_cap_dual {w i : ℕ} (hi : i < (ws0.word w).length) :
    (Expr.srcEnds ws0 (.cap w)).getD ((ws0.word w).length - 1 - i) ((0, 0), false) = ((w, i), true) := by
  simp only [Expr.srcEnds, Expr.srcPos]
  rw [List.getD_append _ _ _ _ (by simp [Expr.length_posWord]; omega)]
  rw [List.getD_eq_getElem _ _ (by simp [Expr.length_posWord]; omega), List.getElem_reverse]
  simp [Expr.posWord]
  omega

/-- **The inputs of the atoms read the members of their segments** (`DecoThreadIn`, Lemma 14.34): when the
values of the source ends of every table of list `1` are the members of its source segments, and those of the letters
of every read cap off the rails the members of their segments, the dual ones off the cuts, the members a recipe
threads to its atoms are those members. -/
theorem decoThreadIn_of_atomsIn : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    AtomsIn NT ws ra cutsAt segs cw cv ws0 val r offW offV ms →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true → (segs (ra c.2.1)).length = (ws0.word c.2.1).length ∧
      ∀ k < (ws0.word c.2.1).length,
        AccSame (val ((c.2.1, k), false)) (mem ((segs (ra c.2.1)).getD k (0, false, false, 0)))) →
    (∀ w ∈ Expr.capAddrs r, (segs (ra w)).length = (ws0.word w).length ∧ ∀ i < (ws0.word w).length,
      (∀ x ∈ portWordAt ws (((segs (ra w)).getD i (0, false, false, 0)).1,
        !((segs (ra w)).getD i (0, false, false, 0)).2.1), rail x = false) →
      AccSame (val ((w, i), false)) (mem ((segs (ra w)).getD i (0, false, false, 0))) ∧
        (i ∉ (cutsAt w).map Prod.fst → AccSame (val ((w, i), true))
          (mem (((segs (ra w)).getD i (0, false, false, 0)).1, !((segs (ra w)).getD i (0, false, false, 0)).2.1,
            !((segs (ra w)).getD i (0, false, false, 0)).2.2.1,
            ((segs (ra w)).getD i (0, false, false, 0)).2.2.2)))) →
    DecoThreadIn NT ws ra cutsAt segs mem cw cv rail r offW offV ms
  | .coupon l s t, _, _, ms, hA, hc, _ => by
      intro hl G _ leaf fr
      obtain ⟨hlen, hval⟩ := hc (l, s, t) (by simp [recipeTriples]) hl
      simp only at hlen hval
      obtain ⟨hms, hin⟩ := hA
      have hms' : ms.length = (ws0.word s).length := by simpa [Expr.srcPos, Expr.length_posWord] using hms
      refine List.ext_getElem (by simp [hms', hlen]) fun k h₁ h₂ => ?_
      have hk : k < (ws0.word s).length := by simpa [hms'] using h₁
      have h1 := hin k (by simpa [Expr.srcPos, Expr.length_posWord] using hk) _ leaf fr
      have he : (Expr.srcEnds ws0 (.coupon l s t)).getD k ((0, 0), false) = ((s, k), false) := by
        simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, List.getD_eq_getElem?_getD, hk]
      rw [he, List.getD_eq_getElem _ _ (by omega)] at h1
      simp only [List.getElem_map]
      rw [h1, hval k hk _ leaf fr, List.getD_eq_getElem _ _ (by omega)]
  | .identity _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _ => trivial
  | .cap w, _, _, ms, hA, _, hcap => by
      intro G _ leaf fr i hi hrail
      obtain ⟨hlen, hval⟩ := hcap w (by simp [Expr.capAddrs])
      obtain ⟨-, hin⟩ := hA
      have hi' : i < (ws0.word w).length := by omega
      have hsrc : ((Expr.cap w).srcPos ws0).length = (ws0.word w).length + (ws0.word w).length := by
        simp [Expr.srcPos, Expr.length_posWord]
      obtain ⟨hv1, hv2⟩ := hval i hi' hrail
      refine ⟨?_, fun hcut => ?_⟩
      · have h1 := hin ((ws0.word w).length + i) (by omega) _ leaf fr
        rw [srcEnds_cap_word ws0 hi'] at h1
        rw [hlen, h1]
        exact hv1 _ leaf fr
      · have h1 := hin ((ws0.word w).length - 1 - i) (by omega) _ leaf fr
        rw [srcEnds_cap_dual ws0 hi'] at h1
        rw [hlen, h1]
        exact hv2 hcut _ leaf fr
  | .comp f g, offW, offV, ms, hA, hc, hcap =>
      ⟨decoThreadIn_of_atomsIn f offW offV ms hA.1 (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hcap w (List.mem_append_left _ h)),
        decoThreadIn_of_atomsIn g _ _ _ hA.2 (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hcap w (List.mem_append_right _ h))⟩
  | .tensor f g, offW, offV, ms, hA, hc, hcap =>
      ⟨decoThreadIn_of_atomsIn f offW offV _ hA.1 (fun c h => hc c (List.mem_append_left _ h))
          (fun w h => hcap w (List.mem_append_left _ h)),
        decoThreadIn_of_atomsIn g _ _ _ hA.2 (fun c h => hc c (List.mem_append_right _ h))
          (fun w h => hcap w (List.mem_append_right _ h))⟩

end Atoms

/-- **Every cut of a recipe datum is a cut of its cap word in the decorated replay**: its letter index is the index of
a cut at its address. -/
theorem mem_derivedCutsAt (dd : MacroState → RecipeDatum) (p : MacroState) {c : ℕ × ℕ} (hc : c ∈ (dd p).cuts) :
    c.2 ∈ (derivedCutsAt dd p c.1).map Prod.fst := by
  have hlen := (derivedProg_spec dd p).2.length_eq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  have hj' : j < (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2.length := by omega
  have hz : ((dd p).cuts[j], (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2[j]) ∈
      (dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2 := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp [hj, hj'], by simp⟩
  refine List.mem_map.mpr ⟨((dd p).cuts[j].2, (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1
    (dd p).cuts).2[j]), ?_, rfl⟩
  unfold derivedCutsAt
  exact List.mem_filterMap.mpr ⟨_, hz, by simp⟩

section ThreadIn

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **A letter of a cap word is a table piece of its own.** -/
theorem pieceRep_cap {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x.1 ∈ Expr.capAddrs r) : Expr.pieceRep listOne tsrc p.1.1 r x = x := by
  have hnd := owner_nodup hF hv hr
  rcases Expr.tableLinked_cases p.1.1 listOne tsrc (Expr.pieceRep_spec (listOne := listOne) (tsrc := tsrc)
    (ws := p.1.1) (r := r) (x := x)) with h | ⟨⟨c, hc, hxc⟩, -⟩
  · exact h.symm
  · obtain ⟨h1, h2⟩ := Expr.coupon_not_capAddrs r hnd c hc
    rcases hxc with hxc | hxc
    · exact absurd (hxc ▸ hx) h1
    · exact absurd (hxc ▸ hx) h2

/-- **The member of the segment of a letter of a cap word is the value of its first end.** -/
theorem memOf_cap {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x ∈ Expr.positions p.1.1 r) (hcap : x.1 ∈ Expr.capAddrs r) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v
        (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p x.1)).getD x.2 (0, false, false, 0)) =
      ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r (x, false) := by
  rw [memOf_getD hF hv hr hx, pieceRep_cap hF hv hr hcap]

/-- **A segment of a recipe word of an owner and its dual carry one member.** -/
theorem memOf_dual {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {a : ℕ}
    (ha : a ∈ r.addresses) {s : ℕ × Bool × Bool × ℕ}
    (hs : s ∈ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p a)) (v' : MacroVertex) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v' (s.1, !s.2.1, !s.2.2.1, s.2.2.2) =
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v' s := by
  have hrk := rank_of_mem_segsAt (rail := rail) hF hv hr ha hs
  rw [memOf_rank v' (s := (s.1, !s.2.1, !s.2.2.1, s.2.2.2)) hrk, memOf_rank v' hrk, terminalMem_dual]

/-- **The members an owner recipe threads to its atoms are the values of their source ends.** -/
theorem atomsIn_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc) :
    AtomsIn NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      (cwAt NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0)
      (cvAt NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0) p.1.1
      (ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r) r 0 0 [] := by
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  exact atomsIn_flow NT _ _ _ _ _ _ _ p.1.1 _ r 0 0 [] hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hv hr hOnce) (by simp [hsrc0])
    (by simp [hsrc0])

/-- **The members threaded to the atoms of every owner recipe are the members of their segments** (`DecoThreadInAt`,
Lemma 14.34): at a table of list `1` the members of its source segments, at a read cap, letter by letter off
the rails, the members of the segments of its word, and off the cuts those of their duals. -/
theorem threadIn_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoThreadInAt NT rail p := by
  intro v hv r hr
  have hnd := owner_nodup hF hv hr
  simp only [cwDecoOf, cvDecoOf, hr]
  refine decoThreadIn_of_atomsIn NT _ _ _ _ _ _ _ p.1.1 _ rail r 0 0 []
    (atomsIn_terminal hF X carries hC hv hr (hOnce v hv r hr)) (fun c hc hl => ?_) (fun w hw => ?_)
  · -- a table: the values of its source letters are the members of their table pieces
    have ha := (recipeTriples_addresses r c hc).1
    refine ⟨by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord],
      fun k hk => ?_⟩
    have hx : (c.2.1, k) ∈ Expr.positions p.1.1 r :=
      List.mem_flatMap.mpr ⟨_, ha, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hk⟩⟩
    have hm := memOf_getD (rail := rail) (NT := NT) hF hv hr hx
    simp only at hm
    rw [hm]
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (c.2.1, k) := fun h =>
      (Expr.coupon_not_capAddrs r hnd c hc).1 h.1
    exact ownerVal_piece hF hv hr (hOnce v hv r hr) _ hnc Expr.pieceRep_spec false false
  · -- a read cap: the word half reads the members of its segments, the dual half off the cuts
    have hwa : w ∈ r.addresses := Expr.capAddrs_sub r w hw
    have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr hwa
    refine ⟨by rw [hseg, List.length_map, Expr.length_posWord], fun i hi hrail => ?_⟩
    have hx : (w, i) ∈ Expr.positions p.1.1 r :=
      List.mem_flatMap.mpr ⟨_, hwa, (Expr.mem_posWord p.1.1).mpr ⟨rfl, hi⟩⟩
    have hcap := memOf_cap (rail := rail) (NT := NT) hF hv hr hx hw
    simp only at hcap
    refine ⟨by rw [hcap]; exact AccSame.refl _, fun hcut => ?_⟩
    have hs : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).getD i (0, false, false, 0) ∈
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w) := by
      rw [List.getD_eq_getElem _ _ (by rw [hseg, List.length_map, Expr.length_posWord]; exact hi)]
      exact List.getElem_mem _
    rw [memOf_dual (rail := rail) hF hv hr hwa hs v, hcap]
    -- the letter is off the rails and off the cuts
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r (w, i) := by
      rintro ⟨-, hcc | hrl⟩
      · have hmem : (w, i) ∈ (terminalDatum listOne tsrc rail NT p).cuts :=
          (circleCutAt_iff listOne tsrc rail (p := p) hF.nodup hv hr hwa).mpr hcc
        exact hcut (mem_derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p hmem)
      · have hlet : List.Forall₂
            (SegLetter (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p) p)
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)) (p.1.1.word w) := by
          have h := segLetter_terminalSegs hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
            (circleCuts listOne tsrc rail p) hv hr hwa
          show List.Forall₂ _ (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
            (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p w)) _
          rw [derivedSegs_derivedRa_eq_segs NT _ p (recipeAddrs_of_owner hv hr hwa) h.length_eq]
          exact h
        have hi1 : i < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w)).length := by
          rw [hlet.length_eq]; exact hi
        have hσ := hlet.get hi1 (by rw [← hlet.length_eq]; exact hi1)
        simp only [List.get_eq_getElem, SegLetter] at hσ
        have hpw : (decoWordAt (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].1
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
              ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].2.1).map Prod.fst =
            portWordAt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
              (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
                ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].1,
              !((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
                ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p w))[i].2.1) :=
          map_fst_decoWordAt _ _ (fun a => word_eraseDecorated _ a) _ _
        rw [hσ] at hpw
        have hr0 := hrail (Expr.letterOf p.1.1 (w, i)) (by
          rw [List.getD_eq_getElem _ _ hi1, ← hpw]
          simp [Expr.letterOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        rw [hr0] at hrl
        exact Bool.false_ne_true hrl
    exact ownerVal_letter hF hv hr (hOnce v hv r hr) _ hnc true false

end ThreadIn

end SymPlGH.Record.Direct
