module

public import SymPlGH.Even.Direct.TerminalMembers
public import SymPlGH.Even.Direct.Replay.ReplayDecoRanks

/-!
# The members threaded through the owner recipes at a terminal state

See Section 12.

The flow of an owner recipe carries the values of the ends of its letters (`flowLaws_terminal`): the members of the
creators are the values of their letters, the joins carry the values by their factors, and the letters off the cap
words keep them. So the members an owner recipe threads to its ports are the values of its target ends (`memOut_flow`):
at a leaving port the member the owner threads (`threaded_terminal`), at an entering port the anchor value, the frame
of its run or the unit at a reset read (`thread_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The creators read the members of the segments of the recipe words only -/

section Creators

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))
  {mem mem' : ℕ × Bool × Bool × ℕ → AccTerm}

/-- The word counts depend only on the members at the segments of the addresses. -/
theorem cwAt_congr_mem : ∀ (r : Recipe) (offW k : ℕ), (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), mem s = mem' s) →
    cwAt NT ws ra cutsAt segs mem r offW k = cwAt NT ws ra cutsAt segs mem' r offW k
  | .coupon _ _ t, _, _, h => by
      simp only [cwAt]
      rw [List.map_congr_left (h t (by simp [Expr.addresses]))]
  | .identity _, _, _, _ => rfl
  | .cup w, _, _, h => by
      simp only [cwAt]
      rw [List.map_congr_left (h w (by simp [Expr.addresses]))]
  | .cap _, _, _, _ => rfl
  | .comp f g, offW, k, h => by
      simp only [cwAt]
      rw [cwAt_congr_mem f offW k fun a ha => h a (List.mem_append_left _ ha),
        cwAt_congr_mem g _ k fun a ha => h a (List.mem_append_right _ ha)]
  | .tensor f g, offW, k, h => by
      simp only [cwAt]
      rw [cwAt_congr_mem f offW k fun a ha => h a (List.mem_append_left _ ha),
        cwAt_congr_mem g _ k fun a ha => h a (List.mem_append_right _ ha)]

/-- The variable counts depend only on the members at the segments of the addresses. -/
theorem cvAt_congr_mem : ∀ (r : Recipe) (offV k : ℕ), (∀ a ∈ r.addresses, ∀ s ∈ segs (ra a), mem s = mem' s) →
    cvAt NT ws ra cutsAt segs mem r offV k = cvAt NT ws ra cutsAt segs mem' r offV k
  | .coupon _ _ t, _, _, h => by
      simp only [cvAt]
      rw [List.map_congr_left (h t (by simp [Expr.addresses]))]
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, offV, k, h => by
      simp only [cvAt]
      rw [cvAt_congr_mem f offV k fun a ha => h a (List.mem_append_left _ ha),
        cvAt_congr_mem g _ k fun a ha => h a (List.mem_append_right _ ha)]
  | .tensor f g, offV, k, h => by
      simp only [cvAt]
      rw [cvAt_congr_mem f offV k fun a ha => h a (List.mem_append_left _ ha),
        cvAt_congr_mem g _ k fun a ha => h a (List.mem_append_right _ ha)]

end Creators

/-- The segments the members an owner threads are computed over are those of the decorated replay at its words. -/
theorem recipeSegsOf_derivedRa (NT : NodeTables R.signature) (dd : MacroState → RecipeDatum) (p : MacroState) {a : ℕ}
    (ha : a ∈ recipeAddrs p) : recipeSegsOf dd p (derivedRa dd p a) = derivedSegs NT dd p (derivedRa dd p a) := by
  by_cases hne : p.1.1.word a = []
  · have h0 := derivedSegs_derivedRa_nil NT dd p ha hne
    unfold recipeSegsOf
    unfold derivedSegs at h0 ⊢
    cases hb : recipeAt dd p (derivedRa dd p a) with
    | some w => rfl
    | none =>
        rw [hb] at h0
        exact h0.symm
  · unfold recipeSegsOf derivedSegs
    rw [recipeAt_derivedRa dd p ha hne]

/-- Every place of a list of lists is the entry of one of its lists at its run index. -/
theorem exists_runIndex {α β : Type} (F : α → List β) : ∀ (l : List α) (k : ℕ), k < (l.flatMap F).length →
    ∃ k' i q, l[k']? = some q ∧ i < (F q).length ∧ k = ((l.take k').map fun a => (F a).length).sum + i
  | [], k, h => by simp at h
  | a :: l, k, h => by
      by_cases hk : k < (F a).length
      · exact ⟨0, k, a, rfl, hk, by simp⟩
      · obtain ⟨k', i, q, hq, hi, he⟩ := exists_runIndex F l (k - (F a).length)
          (by simp only [List.flatMap_cons, List.length_append] at h; omega)
        refine ⟨k' + 1, i, q, by simpa using hq, hi, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

namespace Expr

/-- The letters of the target of a recipe are no letters of its cap words. -/
theorem tgtPos_not_capAddrs (ws : WordProgram) : ∀ (r : Recipe), r.addresses.Nodup →
    ∀ xb ∈ r.tgtPos ws, xb.1.1 ∉ capAddrs r
  | .coupon _ _ _, _, _, _ => by simp [capAddrs]
  | .identity _, _, _, _ => by simp [capAddrs]
  | .cup _, _, _, _ => by simp [capAddrs]
  | .cap _, _, xb, h => by simp [tgtPos] at h
  | .comp f g, hnd, xb, h => by
      have hg := (List.nodup_append.mp hnd).2.1
      have ih := tgtPos_not_capAddrs ws g hg xb h
      have hxg : xb.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_tgtPos ws h)
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) hxg
      · exact ih hm
  | .tensor f g, hnd, xb, h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rcases List.mem_append.mp h with h | h
      · have ih := tgtPos_not_capAddrs ws f hf xb h
        have hxf : xb.1.1 ∈ f.addresses := addr_of_mem_positions ws (mem_positions_of_tgtPos ws h)
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact ih hm
        · exact List.disjoint_of_nodup_append hnd hxf (capAddrs_sub g _ hm)
      · have ih := tgtPos_not_capAddrs ws g hg xb h
        have hxg : xb.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_tgtPos ws h)
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact List.disjoint_of_nodup_append hnd (capAddrs_sub f _ hm) hxg
        · exact ih hm

end Expr

/-! ## The read runs -/

section Reads

variable (NT : NodeTables R.signature) {p : MacroState}

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- **The reset read of a port of a node at its run index**: the reset flags of the datum with unit members are those
of the terminal datum, which has the same segments and cuts (`resetFlags_derived`). -/
theorem resetPlace_run {v : MacroVertex} {k' i : ℕ} {q : ℕ × Bool} (hq : v.2[k']? = some q)
    (hi : i < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q).length) :
    resetPlace listOne tsrc rail NT p v (((v.2.take k').map fun a =>
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i) =
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false := by
  unfold resetPlace
  have hF : (derivedDeco NT fun _ => segsDatum listOne tsrc rail p).resetFlags NT p =
      (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p :=
    funext fun a => resetFlags_derived NT (fun _ => segsDatum listOne tsrc rail p)
      (dd' := fun _ => terminalDatum listOne tsrc rail NT p) (fun _ => rfl) (fun _ => rfl) p a
  have hlen : ∀ a, ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p a).length =
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length := fun a => by
    simp [ReplayDeco.resetFlags]
  have hi' : i < ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).length := by
    rw [hlen]
    exact hi
  have hfl : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q)[i]? =
      some (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false) := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem?_eq_getElem hi'
  have h := getElem?_flatMap_runIndex _ v.2 k' i q hq hfl
  simp only [hlen] at h
  rw [hF, h]
  rfl

end Reads

/-! ## The flow of the owner recipes -/

section Thread

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The member of the segment of a letter of an owner recipe is the value of the first letter of its table piece.** -/
theorem memOf_getD {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x ∈ Expr.positions p.1.1 r) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v
        (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p x.1)).getD x.2 (0, false, false, 0)) =
      ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r (Expr.pieceRep listOne tsrc p.1.1 r x, false) := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, h2⟩ := (Expr.mem_posWord p.1.1).mp hxa
  have hseg := segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha
  have hmem : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p x.1)).getD x.2 (0, false, false, 0) ∈
        (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p x.1) := by
    rw [hseg, getD_map_posWord _ _ _ _ h2]
    exact List.mem_map.mpr ⟨(x.1, x.2), (Expr.mem_posWord p.1.1).mpr ⟨rfl, h2⟩, rfl⟩
  rw [memOf_terminal hF hv hr ha hmem v, terminalMem_eq hF hv hr, hseg, getD_map_posWord _ _ _ _ h2,
    rankPiece_rkTerminal hF hv hr ha]

/-- **The values of the ends of an owner recipe are carried by its flow** (`FlowLaws`, Lemma 14.34). -/
theorem flowLaws_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) (hOnce : r.TablesOnce p.1.1 listOne tsrc) :
    FlowLaws NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) p.1.1
      (ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
        (anchorValue listOne tsrc rail NT p v r) v r) r 0 := by
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  refine flowLaws_of_vals NT _ _ _ _ p.1.1 listOne tsrc _ _ r 0 hnd hTy (fun a ha => ?_) (fun c hc => ?_)
    (fun e e' h => ownerVal_join hF hv hr hOnce _ h)
    (fun x _ hx => ownerVal_letter hF hv hr hOnce _ (fun h => hx h.1) true false) (fun x hx hxc => ?_)
  · rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord]
  · by_cases hl : listOne c.1 = true
    · left
      rw [hC.listOneEq]
      exact hl
    · right
      obtain ⟨k, hk, -⟩ := hC.occ v hv r hr c hc (by simpa using hl)
      have e1 : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1) = p.1.1.word c.2.1 :=
        words_derivedRa _ p (recipeAddrs_of_owner hv hr (recipeTriples_addresses r c hc).1)
      have e2 : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2) = p.1.1.word c.2.2 :=
        words_derivedRa _ p (recipeAddrs_of_owner hv hr (recipeTriples_addresses r c hc).2)
      exact ⟨k, by rw [e1, e2]; exact hk⟩
  · intro _ _ leaf fr
    rw [memOf_getD hF hv hr hx]
    exact ((ownerVal_piece hF hv hr hOnce _ (fun h => hxc h.1) Expr.pieceRep_spec true false) _ leaf fr).symm

/-- **The members an owner threads are those its recipe threads from its creators in the decorated replay.** -/
theorem threaded_terminal {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    threaded NT (fun _ => terminalDatum listOne tsrc rail NT p) p v =
      memOut NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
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
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0) r 0 0 [] := by
  have hseg : ∀ a ∈ r.addresses, recipeSegsOf (fun _ => terminalDatum listOne tsrc rail NT p) p
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p a) =
        derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
          (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p a) :=
    fun a ha => recipeSegsOf_derivedRa NT _ p (recipeAddrs_of_owner hv hr ha)
  have hmem : ∀ a ∈ r.addresses, ∀ s ∈ derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p a),
        (terminalDatum listOne tsrc rail NT p).mem v s =
          (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s :=
    fun a ha s hs => (memOf_terminal hF hv hr ha hs v).symm
  have hcw : cwAt NT (compressWords (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (recipeSegsOf (fun _ => terminalDatum listOne tsrc rail NT p) p)
      ((terminalDatum listOne tsrc rail NT p).mem v) r 0 =
        cwAt NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0 := by
    funext k
    rw [cwAt_congr NT _ _ _ _ r 0 k hseg]
    exact cwAt_congr_mem NT _ _ _ _ r 0 k hmem
  have hcv : cvAt NT (compressWords (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p)
      (derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (derivedCutsAt (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (recipeSegsOf (fun _ => terminalDatum listOne tsrc rail NT p) p)
      ((terminalDatum listOne tsrc rail NT p).mem v) r 0 =
        cvAt NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0 := by
    funext k
    rw [cvAt_congr NT _ _ _ _ r 0 k hseg]
    exact cvAt_congr_mem NT _ _ _ _ r 0 k hmem
  simp only [threaded, hr]
  rw [hcw, hcv, memOut_congr NT _ _ _ _ _ r 0 0 [] hseg]
  rfl

/-- **The members threaded through every owner recipe to its ports are the members of the port segments**
(`DecoThread`, Lemma 14.34): the member of a leaving segment is the one the owner threads, and the value of
the target end of an entering letter is its anchor value, the frame of its run or the unit at a reset read. -/
theorem thread_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).DecoThread NT p := by
  intro v hv r hr G _ leaf fr
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  have hpn := derivedDeco_portsNodup NT (fun _ => terminalDatum listOne tsrc rail NT p) p hports
  simp only [cwDecoOf, cvDecoOf, hr]
  -- the members at the target are the values of the target ends
  obtain ⟨hl, hfl⟩ := memOut_flow NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) _ _ p.1.1
    (ownerVal listOne tsrc rail NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).cutsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p) p
      (anchorValue listOne tsrc rail NT p v r) v r) r 0 0 [] hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hv hr (hOnce v hv r hr)) (by simp [hsrc0])
    (by simp [hsrc0])
  -- the keys of the target segments are those of the port segments
  have hkeys : (r.segTgt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)).map segKey =
        (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  have hP : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).length =
      (r.tgtPos p.1.1).length := by
    have h := congrArg List.length hkeys
    simp only [List.length_map] at h
    exact h.symm
  apply List.ext_getElem
  · simp only [List.length_map]
    rw [hl, hP]
  intro k hk1 hk2
  simp only [List.getElem_map]
  have hkt : k < (r.tgtPos p.1.1).length := by simpa [hl] using hk1
  have hkP : k < (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).length := by
    rw [hP]
    exact hkt
  obtain ⟨k', i, q, hq, hi, hk⟩ := exists_runIndex _ v.2 k hkP
  obtain ⟨s, hs⟩ : ∃ s, ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  have hPs : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p))[k]? =
      some s := by
    rw [hk]
    exact getElem?_flatMap_runIndex _ v.2 k' i q hq hs
  rw [(List.getElem?_eq_some_iff.mp hPs).2]
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (wrapperAddr p)) := List.mem_of_getElem? hPs
  cases hdir : s.2.2.1
  · -- an entering segment: the value of the target end is its anchor value
    obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[k]? = some xb := ⟨_, List.getElem?_eq_getElem hkt⟩
    have hval := hfl k hkt _ leaf fr
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hkt)] at hval
    rw [hval]
    have htgt : (Expr.tgtEnds p.1.1 r).getD k ((0, 0), false) = (x, !b) := by
      simp [Expr.tgtEnds, List.getD_eq_getElem?_getD, List.getElem?_map, hxb]
    have hmemT : (x, !b) ∈ Expr.tgtEnds p.1.1 r :=
      List.mem_map.mpr ⟨(x, b), List.mem_of_getElem? hxb, rfl⟩
    have hidx : (Expr.tgtEnds p.1.1 r).idxOf (x, !b) = k := by
      have hlt : k < (Expr.tgtEnds p.1.1 r).length := by simpa [Expr.tgtEnds] using hkt
      have he : (Expr.tgtEnds p.1.1 r)[k] = (x, !b) := by
        rw [← List.getD_eq_getElem _ ((0, 0), false) hlt]
        exact htgt
      rw [← he]
      exact (Expr.tgtEnds_nodup p.1.1 r hnd).idxOf_getElem _ hlt
    -- the direction of the letter at the port
    have hkey := congrArg (fun l => l[k]?) hkeys
    simp only [List.getElem?_map, hxb, hPs, Option.map_some, Option.some.injEq] at hkey
    have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 = b := by
      rw [← letterKey_dir (listOne := listOne) (tsrc := tsrc) p v r x]
      have h3 := congrArg (fun t => t.2.2) hkey
      cases b
      · simpa [segKey, hdir] using h3
      · simpa [segKey, dualSeg, hdir] using h3
    have hout : Expr.endOut (ownerLab listOne tsrc p v) (x, !b) = false := by
      show ((Expr.labOf (ownerLab listOne tsrc p v) x).2.2 == !b) = false
      rw [hlab]
      cases b <;> rfl
    have hcut : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := fun h =>
      Expr.tgtPos_not_capAddrs p.1.1 r hnd (x, b) (List.mem_of_getElem? hxb) h.1
    have hcf : Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, !b) := by
      left
      simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
      exact Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr hmemT)
    rw [htgt, ownerVal_start hF hv hr (hOnce v hv r hr) _ hcf ⟨hcut, hout⟩]
    simp only [anchorValue, hmemT, hout, and_self, ↓reduceIte, hidx]
    rw [hk, resetPlace_run NT hq hi]
    by_cases hrd : (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q i
    · have hflag :=
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q i).mpr ⟨hi, hrd⟩
      rw [hflag, derivedDeco_readStart NT _ p v hv k' q i s hq hs hdir hrd]
      rfl
    · have hflag : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false =
          false := by
        cases h : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags NT p q).getD i false
        · rfl
        · exact absurd
            (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q i).mp h).2 hrd
      rw [hflag, derivedDeco_enter NT _ p hpn v hv k' q i s hq hs hdir hrd]
      rfl
  · -- a leaving segment: its member is the one the owner threads
    have hidx : (v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
        (wrapperAddr p))).idxOf s = k := by
      rw [← (List.getElem?_eq_some_iff.mp hPs).2]
      exact (hpn v hv).idxOf_getElem _ hkP
    show _ = (derivedMem NT (fun _ => terminalDatum listOne tsrc rail NT p) p v s).eval leaf fr
    simp only [derivedMem, hport, hdir, ↓reduceIte, hr, hidx]
    rw [threaded_terminal hF hv hr, List.getD_eq_getElem _ _ (by rw [hl]; exact hkt)]

end Thread

end SymPlGH.Record.Direct
