module

public import SymPlGH.Even.Direct.TerminalThread

/-!
# The frames of the members the owners thread at a terminal state

See Section 12.

The factors of the steps of the strands carry no frame (`frames_joinFactor`), so the value of an end carries the frames
of the anchor of its cut strand only (`frames_ownerVal`). The members an owner recipe threads to its target carry the
frames allowed at its target ends, when the creators carry those allowed at their letters and the allowed frames agree
across the joins and the letters off the cap words (`memOut_frames`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The factors carry no frame -/

section Factors

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- The source multipliers have no frames. -/
theorem frames_srcMult : ∀ (r : Recipe) (offV k : ℕ), (srcMult NT ws ra cutsAt segs r offV k).frames = []
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f _, offV, k => frames_srcMult f offV k
  | .tensor f g, offV, k => by
      simp only [srcMult]
      split_ifs
      · simp [AccTerm.frames, frames_srcMult f, frames_rootTerm]
      · exact frames_srcMult g _ _

variable (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The join factors have no frames. -/
theorem frames_joinFactor : ∀ (r : Recipe) (offV : ℕ) (e : (ℕ × ℕ) × Bool),
    (joinFactor NT ws ra cutsAt segs ws0 listOne tsrc r offV e).frames = []
  | .coupon _ _ _, _, _ => rfl
  | .identity _, _, _ => rfl
  | .cup _, _, _ => rfl
  | .cap _, _, _ => rfl
  | .comp f g, offV, e => by
      simp only [joinFactor]
      split_ifs
      · exact frames_joinFactor f offV e
      · exact frames_joinFactor g _ e
      · exact frames_srcMult NT ws ra cutsAt segs g _ _
      · simp [AccTerm.frames, frames_srcMult]
  | .tensor f g, offV, e => by
      simp only [joinFactor]
      split_ifs
      · exact frames_joinFactor f offV e
      · exact frames_joinFactor g _ e

end Factors

section Walk

variable {α : Type} {P : Bool → α → Option α} (fac : Bool → α → AccTerm)

/-- **A value along a walk carries the frames of its first value**, when the factors of the steps carry none. -/
theorem frames_walkVal (hfac : ∀ u x, (fac u x).frames = []) (s : α × Bool) (v₀ : AccTerm) :
    ∀ k, ∀ j ∈ (walkVal fac P s v₀ k).frames, j ∈ v₀.frames
  | 0, j, hj => hj
  | k + 1, j, hj => by
      cases h : pairSeq P k s with
      | some t =>
          rw [walkVal_succ fac h] at hj
          simp only [AccTerm.frames, hfac, List.nil_append] at hj
          exact frames_walkVal hfac s v₀ k j hj
      | none =>
          simp only [walkVal, h] at hj
          exact frames_walkVal hfac s v₀ k j hj

end Walk

section Owner

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {ws : WordProgram} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {p : MacroState}

/-- **The value of an end carries the frames of the anchor of its cut strand.** -/
theorem frames_ownerVal (anchorVal : (ℕ × ℕ) × Bool → AccTerm) (v : MacroVertex) (r : Recipe)
    (e : (ℕ × ℕ) × Bool) :
    ∀ j ∈ (ownerVal listOne tsrc rail NT ws ra cutsAt segs p anchorVal v r e).frames,
      j ∈ (anchorVal (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
        (ownerLab listOne tsrc p v) r e)).frames := by
  intro j hj
  unfold ownerVal Expr.endVal at hj
  refine frames_walkVal _ (fun u x => ?_) _ _ _ j hj
  unfold ownerFac
  split_ifs
  · rfl
  · exact frames_joinFactor NT ws ra cutsAt segs p.1.1 listOne tsrc r 0 x

variable (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)

include hF hv hr

/-- **The letters of a table piece lie on one cut strand**, at both their ends, when the piece is off the cuts. -/
theorem cutLinked_piece {x y : ℕ × ℕ} (hc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x)
    (h : Expr.TableLinked listOne tsrc p.1.1 r x y) (b b' : Bool) :
    Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, b) (y, b') := by
  have hnd := owner_nodup hF hv hr
  -- the two ends of a letter off the cuts lie on one cut strand
  have hlet : ∀ z, ¬ Expr.ownerCut p.1.1 listOne tsrc rail r z → ∀ c c' : Bool,
      Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (z, c) (z, c') := by
    intro z hz c c'
    by_cases hcc : c = c'
    · rw [hcc]
      exact Relation.EqvGen.refl _
    · have hc' : c' = !c := by cases c <;> cases c' <;> simp_all
      rw [hc']
      exact Relation.EqvGen.rel _ _ ⟨true, by simp [Expr.cutPartner, hz]⟩
  have hcut : ∀ {x y : ℕ × ℕ}, Expr.TableLinked listOne tsrc p.1.1 r x y →
      ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x → ¬ Expr.ownerCut p.1.1 listOne tsrc rail r y := by
    intro x y hxy hx
    rcases Expr.tableLinked_cases p.1.1 listOne tsrc hxy with rfl | ⟨-, c, hc, hy⟩
    · exact hx
    · exact not_ownerCut_of_coupon hF hv hr hc hy
  have key : ∀ x y, Expr.TableLinked listOne tsrc p.1.1 r x y → ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x →
      ∀ b b', Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, b) (y, b') := by
    intro x y h
    induction h with
    | rel a d had =>
        intro hc b b'
        obtain ⟨c, hc', φ, hJ⟩ := had
        obtain ⟨a0, d0, hj⟩ := Expr.joins_joinPartner p.1.1 listOne tsrc _ (Expr.coupon_nodup r hnd c hc') hJ
        have hin := Expr.insideEnd_of_coupon_join p.1.1 listOne tsrc hj
        have hj' : Expr.joinPartner p.1.1 listOne tsrc r (a, a0) = some (d, d0) := by
          rw [Expr.joinPartner_insideEnd p.1.1 listOne tsrc r hnd c hc' _ hin]
          exact hj
        have hd : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r d := hcut (Relation.EqvGen.rel _ _ ⟨c, hc', φ, hJ⟩) hc
        refine Relation.EqvGen.trans _ _ _ (hlet a hc b a0) (Relation.EqvGen.trans _ _ _ ?_ (hlet d hd d0 b'))
        exact Relation.EqvGen.rel _ _ ⟨false, by simpa only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] using hj'⟩
    | refl a =>
        intro hc b b'
        exact hlet a hc b b'
    | symm a d had ih =>
        intro hc b b'
        exact Relation.EqvGen.symm _ _ (ih (hcut (Relation.EqvGen.symm _ _ had) hc) b' b)
    | trans a d f had _ ih1 ih2 =>
        intro hc b b'
        exact Relation.EqvGen.trans _ _ _ (ih1 hc b false) (ih2 (hcut had hc) false b')
  exact key x y h hc b b'

end Owner

/-! ## The frames threaded through a recipe -/

section FramesFlow

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (mem : ℕ × Bool × Bool × ℕ → AccTerm) (cw cv : ℕ → List AccTerm)
  (ws0 : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (A : (ℕ × ℕ) × Bool → List ℕ)

/-- **The frames a recipe threads to its target are allowed at its target ends** (Lemma 14.34), when the creators carry
the frames allowed at their letters, the members at its source those allowed at its source ends, and the allowed frames
agree across the joins and the letters off the cap words. -/
theorem memOut_frames : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), r.addresses.Nodup → r.Typed ws0 →
    (∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) →
    CreatorsAt NT ws ra cutsAt segs mem cw cv r offW offV →
    (∀ c ∈ recipeTriples r, NT.listOne c.1 = true ∨
      ∃ k, NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k) →
    (∀ e e', Expr.joinPartner ws0 listOne tsrc r e = some e' → A e' = A e) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r → A (x, true) = A (x, false)) →
    (∀ x ∈ Expr.positions ws0 r, x.1 ∉ Expr.capAddrs r →
      ∀ j ∈ (mem ((segs (ra x.1)).getD x.2 (0, false, false, 0))).frames, j ∈ A (x, true)) →
    ms.length = (r.srcPos ws0).length →
    (∀ i < (r.srcPos ws0).length, ∀ j ∈ (ms.getD i .one).frames,
      j ∈ A ((Expr.srcEnds ws0 r).getD i ((0, 0), false))) →
    (memOut NT ws ra cutsAt segs cw cv r offW offV ms).length = (r.tgtPos ws0).length ∧
      ∀ k < (r.tgtPos ws0).length, ∀ j ∈ ((memOut NT ws ra cutsAt segs cw cv r offW offV ms).getD k .one).frames,
        j ∈ A ((Expr.tgtEnds ws0 r).getD k ((0, 0), false))
  | .coupon l s t, offW, offV, ms, _, _, hlen, hC, hkind, _, _, hcr, _, _ => by
      have ht : (segs (ra t)).length = (ws0.word t).length := hlen t (by simp [Expr.addresses])
      have hpos : ∀ k < (ws0.word t).length, (t, k) ∈ Expr.positions ws0 (.coupon l s t) := fun k hk =>
        List.mem_flatMap.mpr ⟨t, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hk⟩⟩
      have hout : memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms = (segs (ra t)).map mem := by
        cases hL : NT.listOne l
        · obtain ⟨k, hk⟩ := (hkind (l, s, t) (by simp [recipeTriples])).resolve_left (by simp [hL])
          have hn : 0 < nVars (recipeC NT ws ra cutsAt (.coupon l s t)) := by
            cases hd : decoderLeg NT ws l (ra t) k with
            | none =>
                have hc : recipeC NT ws ra cutsAt (.coupon l s t) = occExpr k := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [occExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                  List.length_nil]
                omega
            | some r =>
                have hc : recipeC NT ws ra cutsAt (.coupon l s t) = decoderExpr k r := by
                  simp [recipeC, translateRecipeCut, couponExpr, hL, hk, hd]
                rw [hc]
                simp only [decoderExpr, nVars, CExpr.varKinds, List.length_append, List.length_map, List.length_cons,
                  List.length_nil]
                omega
          have e := hC.2 offV le_rfl (by omega)
          simp only [cvAt, hL, and_self, ite_true] at e
          simp [memOut, hL, hk, e]
        · have hn := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
          have hw : wordCount (recipeC NT ws ra cutsAt (.coupon l s t)) =
              inWords NT ws l (ra s) (ra t) + wordCount (tableExpr NT ws l (ra s) (ra t)) :=
            wordCount_couponExpr_listOne hL
          have e := hC.1 (offW + inWords NT ws l (ra s) (ra t)) (by omega) (by omega)
          simp only [cwAt, hL, and_self, ite_true] at e
          simp [memOut, hL, e]
      rw [hout]
      refine ⟨by simp [Expr.tgtPos, Expr.length_posWord, ht], fun k hk j hj => ?_⟩
      have hk' : k < (segs (ra t)).length := by simpa [Expr.tgtPos, Expr.length_posWord, ht] using hk
      rw [tgtEnds_coupon_getD ws0 l s t k (ht ▸ hk')]
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map] at hj
      have h := hcr (t, k) (hpos k (ht ▸ hk')) (by simp [Expr.capAddrs])
      rw [List.getD_eq_getElem _ _ hk'] at h
      exact h j hj
  | .identity w, _, _, ms, _, _, _, _, _, _, hlet, _, hms, hin => by
      refine ⟨by simpa [memOut, Expr.srcPos, Expr.tgtPos] using hms, fun k hk j hj => ?_⟩
      have hk' : k < (ws0.word w).length := by simpa [Expr.tgtPos, Expr.length_posWord] using hk
      have hs : (Expr.srcEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), false) := by
        simp [Expr.srcEnds, Expr.srcPos, Expr.posWord, hk']
      have htg : (Expr.tgtEnds ws0 (.identity w)).getD k ((0, 0), false) = ((w, k), true) := by
        simp [Expr.tgtEnds, Expr.tgtPos, Expr.posWord, hk']
      have h1 := hin k (by simpa [Expr.srcPos, Expr.length_posWord] using hk') j hj
      rw [hs] at h1
      rw [htg, hlet (w, k) (List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr
        ⟨rfl, hk'⟩⟩) (by simp [Expr.capAddrs])]
      exact h1
  | .cup w, offW, offV, ms, _, _, hlen, hC, _, _, hlet, hcr, _, _ => by
      have hw : (segs (ra w)).length = (ws0.word w).length := hlen w (by simp [Expr.addresses])
      have e := hC.1 offW le_rfl (by simp [recipeC, translateRecipeCut, wordCount])
      simp only [cwAt, ite_true] at e
      have hout : memOut NT ws ra cutsAt segs cw cv (.cup w) offW offV ms =
          (segs (ra w)).map mem ++ ((segs (ra w)).map mem).reverse := by
        simp [memOut, e]
      rw [hout]
      have htl : ((Expr.cup w).tgtPos ws0).length = 2 * (ws0.word w).length := by
        simp [Expr.tgtPos, Expr.length_posWord]
        omega
      have hpos : ∀ i < (ws0.word w).length, (w, i) ∈ Expr.positions ws0 (.cup w) := fun i hi =>
        List.mem_flatMap.mpr ⟨w, by simp [Expr.addresses], (Expr.mem_posWord ws0).mpr ⟨rfl, hi⟩⟩
      have hnc : ∀ i : ℕ, (w, i).1 ∉ Expr.capAddrs (.cup w) := fun _ => by simp [Expr.capAddrs]
      refine ⟨by simp [htl, hw]; omega, fun k hk j hj => ?_⟩
      rw [htl] at hk
      rw [tgtEnds_cup_getD ws0 hk]
      by_cases hkn : k < (ws0.word w).length
      · simp only [hkn, ↓reduceIte]
        have hk1 : k < (segs (ra w)).length := hw ▸ hkn
        rw [List.getD_append _ _ _ _ (by simpa using hk1), List.getD_eq_getElem _ _ (by simpa using hk1),
          List.getElem_map] at hj
        have h := hcr (w, k) (hpos k hkn) (hnc k)
        rw [List.getD_eq_getElem _ _ hk1] at h
        exact h j hj
      · simp only [hkn, ↓reduceIte]
        have hk1 : 2 * (ws0.word w).length - 1 - k < (segs (ra w)).length := by omega
        rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_map, List.getD_reverse _ (by simp; omega),
          List.length_map, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map] at hj
        have hidx : (segs (ra w)).length - 1 - (k - (segs (ra w)).length) = 2 * (ws0.word w).length - 1 - k := by
          omega
        simp only [hidx] at hj
        have hj' : 2 * (ws0.word w).length - 1 - k < (ws0.word w).length := by omega
        have h := hcr (w, 2 * (ws0.word w).length - 1 - k) (hpos _ hj') (hnc _)
        rw [List.getD_eq_getElem _ _ hk1] at h
        rw [← hlet (w, 2 * (ws0.word w).length - 1 - k) (hpos _ hj') (hnc _)]
        exact h j hj
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨by simp [memOut, Expr.tgtPos], fun k hk => by simp [Expr.tgtPos] at hk⟩
  | .comp f g, offW, offV, ms, hnd, hT, hlen, hC, hkind, hjoin, hlet, hcr, hms, hin => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg, hfg⟩ := hT
      obtain ⟨hCf, hCg⟩ := creatorsAt_comp hC
      have hlenfg : (f.tgtPos ws0).length = (g.srcPos ws0).length := by
        have := congrArg List.length hfg
        rwa [Expr.tgt_eq ws0 f, Expr.src_eq ws0 g, List.length_map, List.length_map] at this
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.comp f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hxa⟩
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.comp f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hxa⟩
      have hjf : ∀ e e', Expr.joinPartner ws0 listOne tsrc f e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        rw [Expr.joinPartner_comp, h]
        rfl
      have hjg : ∀ e e', Expr.joinPartner ws0 listOne tsrc g e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc fun hpf =>
            List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hpf)
              (Expr.addr_of_mem_positions ws0 hpg)
        rw [Expr.joinPartner_comp, hfe, h]
        rfl
      obtain ⟨hl1, h1⟩ := memOut_frames f offW offV ms hf hTf (fun a ha => hlen a (List.mem_append_left _ ha)) hCf
        (fun c hc => hkind c (List.mem_append_left _ hc)) hjf
        (fun x hx hc => hlet x (hposf x hx) (hnf x hx hc)) (fun x hx hc => hcr x (hposf x hx) (hnf x hx hc)) hms hin
      exact memOut_frames g _ _ _ hg hTg (fun a ha => hlen a (List.mem_append_right _ ha)) hCg
        (fun c hc => hkind c (List.mem_append_right _ hc)) hjg
        (fun x hx hc => hlet x (hposg x hx) (hng x hx hc)) (fun x hx hc => hcr x (hposg x hx) (hng x hx hc))
        (hl1.trans hlenfg) fun i hi j hj => by
          have hi' : i < (f.tgtPos ws0).length := hlenfg ▸ hi
          have hmid := (joinPartner_comp_mid NT ws ra cutsAt segs ws0 listOne tsrc hnd (offV := offV) (k := i)
            (by simpa [Expr.tgtEnds] using hi') (by simp [Expr.tgtEnds, Expr.srcEnds, hlenfg])).1
          rw [hjoin _ _ hmid]
          exact h1 i hi' j hj
  | .tensor f g, offW, offV, ms, hnd, hT, hlen, hC, hkind, hjoin, hlet, hcr, hms, hin => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      obtain ⟨hTf, hTg⟩ := hT
      obtain ⟨hCf, hCg⟩ := creatorsAt_tensor hC
      have hlf : ∀ a ∈ f.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_left _ ha)
      have hlg : ∀ a ∈ g.addresses, (segs (ra a)).length = (ws0.word a).length :=
        fun a ha => hlen a (List.mem_append_right _ ha)
      have hsf : (f.segSrc segs ra).length = (f.srcPos ws0).length := length_segSrc ra segs ws0 f hlf
      have hms' : ms.length = (f.srcPos ws0).length + (g.srcPos ws0).length := by
        simpa [Expr.srcPos] using hms
      have hnf : ∀ x ∈ Expr.positions ws0 f, x.1 ∉ Expr.capAddrs f → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact hc h
        · exact List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hx) (Expr.capAddrs_sub g _ h)
      have hng : ∀ x ∈ Expr.positions ws0 g, x.1 ∉ Expr.capAddrs g → x.1 ∉ Expr.capAddrs (.tensor f g) := by
        intro x hx hc hm
        rcases List.mem_append.mp hm with h | h
        · exact List.disjoint_of_nodup_append hnd (Expr.capAddrs_sub f _ h) (Expr.addr_of_mem_positions ws0 hx)
        · exact hc h
      have hposf : ∀ x ∈ Expr.positions ws0 f, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_left _ ha, hxa⟩
      have hposg : ∀ x ∈ Expr.positions ws0 g, x ∈ Expr.positions ws0 (.tensor f g) := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hxa⟩
      have hjf : ∀ e e', Expr.joinPartner ws0 listOne tsrc f e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        rw [Expr.joinPartner_tensor, h]
        rfl
      have hjg : ∀ e e', Expr.joinPartner ws0 listOne tsrc g e = some e' → A e' = A e := by
        intro e e' h
        refine hjoin e e' ?_
        have hpg := (Expr.joinPartner_mem ws0 listOne tsrc g h).1
        have hfe : Expr.joinPartner ws0 listOne tsrc f e = none :=
          Expr.joinPartner_eq_none_of_not_mem ws0 listOne tsrc fun hpf =>
            List.disjoint_of_nodup_append hnd (Expr.addr_of_mem_positions ws0 hpf)
              (Expr.addr_of_mem_positions ws0 hpg)
        rw [Expr.joinPartner_tensor, hfe, h]
        rfl
      -- the first arm reads the members of its source, multiplied by a term without frames
      have hpf : ∀ i < (f.srcPos ws0).length, ∀ j ∈ ((armIn NT ws ra cutsAt segs f g offV ms).getD i .one).frames,
          j ∈ A ((Expr.srcEnds ws0 f).getD i ((0, 0), false)) := by
        intro i hi j hj
        have hi2 : i < (f.segSrc segs ra).length := hsf ▸ hi
        have ha : (armIn NT ws ra cutsAt segs f g offV ms).getD i .one =
            .mul (rootTerm (recipeC NT ws ra cutsAt g) (offV + nVars (recipeC NT ws ra cutsAt f)))
              (ms.getD i .one) := by
          unfold armIn
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi2,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          rfl
        rw [ha] at hj
        simp only [AccTerm.frames, frames_rootTerm, List.nil_append] at hj
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD i ((0, 0), false) =
            (Expr.srcEnds ws0 f).getD i ((0, 0), false) :=
          List.getD_append _ _ _ _ (by simpa [Expr.srcEnds] using hi)
        have h := hin i (by simp [Expr.srcPos]; omega) j hj
        rwa [he] at h
      -- the second arm reads the rest of the source
      have hpg : ∀ i < (g.srcPos ws0).length, ∀ j ∈ ((ms.drop (f.segSrc segs ra).length).getD i .one).frames,
          j ∈ A ((Expr.srcEnds ws0 g).getD i ((0, 0), false)) := by
        intro i hi j hj
        have hd : (ms.drop (f.segSrc segs ra).length).getD i .one = ms.getD ((f.segSrc segs ra).length + i) .one := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        have he : (Expr.srcEnds ws0 (.tensor f g)).getD ((f.segSrc segs ra).length + i) ((0, 0), false) =
            (Expr.srcEnds ws0 g).getD i ((0, 0), false) := by
          rw [show Expr.srcEnds ws0 (.tensor f g) = Expr.srcEnds ws0 f ++ Expr.srcEnds ws0 g from rfl,
            List.getD_append_right _ _ _ _ (by simp [Expr.srcEnds]; omega)]
          congr 1
          simp [Expr.srcEnds]
          omega
        rw [hd] at hj
        have h := hin ((f.segSrc segs ra).length + i) (by simp [Expr.srcPos]; omega) j hj
        rwa [he] at h
      obtain ⟨hl1, h1⟩ := memOut_frames f offW offV (armIn NT ws ra cutsAt segs f g offV ms) hf hTf hlf hCf
        (fun c hc => hkind c (List.mem_append_left _ hc)) hjf
        (fun x hx hc => hlet x (hposf x hx) (hnf x hx hc)) (fun x hx hc => hcr x (hposf x hx) (hnf x hx hc))
        (by simp [armIn, hsf]; omega) hpf
      obtain ⟨hl2, h2⟩ := memOut_frames g (offW + wordCount (recipeC NT ws ra cutsAt f))
        (offV + nVars (recipeC NT ws ra cutsAt f))
        (ms.drop (f.segSrc segs ra).length) hg hTg hlg hCg (fun c hc => hkind c (List.mem_append_right _ hc)) hjg
        (fun x hx hc => hlet x (hposg x hx) (hng x hx hc)) (fun x hx hc => hcr x (hposg x hx) (hng x hx hc))
        (by simp [hsf]; omega) hpg
      have hte : Expr.tgtEnds ws0 (.tensor f g) = Expr.tgtEnds ws0 f ++ Expr.tgtEnds ws0 g := by
        simp [Expr.tgtEnds, Expr.tgtPos]
      refine ⟨by simp [memOut, hl1, hl2, Expr.tgtPos], fun k hk j hj => ?_⟩
      change j ∈ ((memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
        memOut NT ws ra cutsAt segs cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)).getD k .one).frames at hj
      rw [hte]
      by_cases hkf : k < (f.tgtPos ws0).length
      · rw [List.getD_append _ _ _ _ (by rw [hl1]; exact hkf)] at hj
        rw [List.getD_append _ _ _ _ (by simpa [Expr.tgtEnds] using hkf)]
        exact h1 k hkf j hj
      · rw [List.getD_append_right _ _ _ _ (by rw [hl1]; omega), hl1] at hj
        rw [List.getD_append_right _ _ _ _ (by simp [Expr.tgtEnds]; omega)]
        have hlt : (Expr.tgtEnds ws0 f).length = (f.tgtPos ws0).length := by simp [Expr.tgtEnds]
        rw [hlt]
        exact h2 _ (by simp [Expr.tgtPos] at hk; omega) j hj

end FramesFlow

/-! ## The last end of a cut strand -/

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {Cut : ℕ × ℕ → Prop}

/-- **An end of a cut strand without a partner, other than the start of the walk, is its last end.** -/
theorem cutFree_last {r : Recipe} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    {a e : (ℕ × ℕ) × Bool} (ha : CutFree ws listOne tsrc Cut r a) (he : CutFree ws listOne tsrc Cut r e)
    (hae : CutLinked ws listOne tsrc Cut r a e) (hne : e ≠ a) :
    ∃ L w, pairSeq (cutPartner ws listOne tsrc Cut r) L (a, startKind Cut a) = some (e, w) ∧
      pairStep (cutPartner ws listOne tsrc Cut r) (e, w) = none := by
  have hinv := cutPartner_inv (Cut := Cut) hnd hT
  obtain ⟨L, w, hL⟩ := cut_visit hnd hT ha hae
  refine ⟨L, w, hL, ?_⟩
  cases L with
  | zero =>
      simp only [pairSeq, Option.some.injEq, Prod.mk.injEq] at hL
      exact absurd hL.1.symm hne
  | succ L =>
      obtain ⟨⟨x, u⟩, -, hst⟩ := pairSeq_pred _ hL
      simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hst
      obtain ⟨y, hy, hye, hw⟩ := hst
      subst hye hw
      have hback := hinv _ _ _ hy
      simp only [pairStep, Option.map_eq_none_iff]
      rcases he with h | h
      · cases u
        · rw [h] at hback
          exact absurd hback (by simp)
        · exact h
      · cases u
        · exact h
        · rw [h] at hback
          exact absurd hback (by simp)

end Expr

/-! ## The frames of the leaving members -/

section Frames

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {NT : NodeTables R.signature}
  {p : MacroState} (hF : SegFacts listOne tsrc p)

include hF

/-- **The letters of one cut strand have one letter node.** -/
theorem letterKey_cutLinked {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r)
    {e e' : (ℕ × ℕ) × Bool}
    (h : Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e e') :
    (letterKey listOne tsrc p v r e.1).1 = (letterKey listOne tsrc p v r e'.1).1 := by
  induction h with
  | rel a b hab =>
      obtain ⟨u, hu⟩ := hab
      cases u
      · simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] at hu
        obtain ⟨φ, hJ, -⟩ := Expr.joinPartner_joins p.1.1 listOne tsrc r hu
        rcases hJ with hJ | hJ
        · rw [letterKey_of_joins hF hv hr hJ]
          split_ifs <;> rfl
        · rw [letterKey_of_joins hF hv hr hJ]
          split_ifs <;> rfl
      · simp only [Expr.cutPartner, ↓reduceIte] at hu
        by_cases hc : Expr.ownerCut p.1.1 listOne tsrc rail r a.1
        · simp [hc] at hu
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hu
          subst hu
          rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- **The segment of a port of an owner at a place of the target of its recipe** carries the letter node of the
target letter there and its direction, read in the orientation of the target. -/
theorem portSeg_key (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {K : ℕ} {x : ℕ × ℕ} {b : Bool} (hxb : (r.tgtPos p.1.1)[K]? = some (x, b))
    {s : ℕ × Bool × Bool × ℕ}
    (hs : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p))[K]? = some s) :
    s.1 = (letterKey listOne tsrc p v r x).1 ∧
      s.2.2.1 = (if b then !(letterKey listOne tsrc p v r x).2.2 else (letterKey listOne tsrc p v r x).2.2) := by
  have hkeys : (r.segTgt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)).map segKey =
        (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  have hkey := congrArg (fun l => l[K]?) hkeys
  simp only [List.getElem?_map, hxb, hs, Option.map_some, Option.some.injEq] at hkey
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, segKey, Prod.mk.injEq] at hkey ⊢
    exact ⟨hkey.1.symm, hkey.2.2.symm⟩
  · simp only [↓reduceIte, segKey, dualSeg, Prod.mk.injEq] at hkey ⊢
    exact ⟨hkey.1.symm, hkey.2.2.symm⟩

/-- **The member of a leaving segment of a port of an owner is the member its recipe threads there.** -/
theorem memOf_leaving (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {k : ℕ} {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ} (hq : v.2[k]? = some q)
    (hs : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s)
    (hdir : s.2.2.1 = true) :
    (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s =
      (memOut NT ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p)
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
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v) r 0) r 0 0 []).getD
        (((v.2.take k).map fun a => ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p
          a).length).sum + i) .one := by
  have hpn := derivedDeco_portsNodup NT (fun _ => terminalDatum listOne tsrc rail NT p) p hports
  have hPs := getElem?_flatMap_runIndex _ v.2 k i q hq hs
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (wrapperAddr p)) := List.mem_of_getElem? hPs
  have hidx : (v.2.flatMap (portSegsAt (derivedSegs NT (fun _ => terminalDatum listOne tsrc rail NT p) p)
      (wrapperAddr p))).idxOf s = ((v.2.take k).map fun a =>
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i := by
    have hlt := (List.getElem?_eq_some_iff.mp hPs).1
    rw [← (List.getElem?_eq_some_iff.mp hPs).2]
    exact (hpn v hv).idxOf_getElem _ hlt
  show derivedMem NT (fun _ => terminalDatum listOne tsrc rail NT p) p v s = _
  simp only [derivedMem, hport, hdir, ↓reduceIte, hr, hidx]
  rw [threaded_terminal hF hv hr]

omit hF in
/-- Every coupon triple of a terminal owner has a label of list one or has an occurrence on the
    derived words at its two addresses. -/
theorem kinds_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true ∨
      ∃ k, NT.occOf c.1 (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p).word
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.1))
        (((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).words p).word
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p c.2.2)) = some k := by
  intro c hc
  by_cases hl : listOne c.1 = true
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

/-- **The frames of the member of a leaving segment of an owner are those of the anchor of the cut strand of its
target end.** -/
theorem frames_leaving (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe}
    (hr : v.1 = .inr r) {k : ℕ} {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ} (hq : v.2[k]? = some q)
    (hs : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s)
    (hdir : s.2.2.1 = true) :
    ∀ j ∈ ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s).frames,
      j ∈ (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
        (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD
          (((v.2.take k).map fun a => ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p
            a).length).sum + i) ((0, 0), false)))).frames := by
  intro j hj
  rw [memOf_leaving hF hports hv hr hq hs hdir] at hj
  have hnd := owner_nodup hF hv hr
  have hTy : r.Typed p.1.1 := (hF.words v hv r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hv hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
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
  have hK := (List.getElem?_eq_some_iff.mp (getElem?_flatMap_runIndex _ v.2 k i q hq hs)).1
  rw [hP] at hK
  refine (memOut_frames NT _ _ _ _ _ _ _ p.1.1 listOne tsrc
    (fun e => (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r e)).frames) r 0 0 [] hnd hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hv hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (kinds_terminal X carries hC hv hr) (fun e e' h => ?_) (fun x _ hx => ?_)
    (fun x hx hxc j hj => ?_) (by simp [hsrc0]) (by simp [hsrc0])).2 _ hK j hj
  · show (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r e')).frames = (anchorValue listOne tsrc
        rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p v) r e)).frames
    rw [Expr.anchorOf_congr (Relation.EqvGen.rel _ _ ⟨false, by
      simpa only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte] using h⟩ :
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r e e')]
  · show (anchorValue listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc
      (Expr.ownerCut p.1.1 listOne tsrc rail r) (ownerLab listOne tsrc p v) r (x, true))).frames = (anchorValue
        listOne tsrc rail NT p v r (Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
          (ownerLab listOne tsrc p v) r (x, false))).frames
    have hnc : ¬ Expr.ownerCut p.1.1 listOne tsrc rail r x := fun h => hx h.1
    rw [Expr.anchorOf_congr (Relation.EqvGen.rel _ _ ⟨true, by simp [Expr.cutPartner, hnc]⟩ :
        Expr.CutLinked p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r (x, true) (x, false))]
  · rw [memOf_getD hF hv hr hx] at hj
    have h1 := frames_ownerVal _ v r _ j hj
    have hcl := cutLinked_piece hF hv hr (rail := rail) (fun h => hxc h.1) Expr.pieceRep_spec true false
    rw [← Expr.anchorOf_congr hcl] at h1
    exact h1

omit hF in
/-- The frames of an anchor value: the frame of the run of an entering port end that is no reset read. -/
theorem frames_anchorValue {v : MacroVertex} {r : Recipe} {a : (ℕ × ℕ) × Bool} {j : ℕ}
    (h : j ∈ (anchorValue listOne tsrc rail NT p v r a).frames) :
    a ∈ Expr.tgtEnds p.1.1 r ∧ Expr.endOut (ownerLab listOne tsrc p v) a = false ∧
      resetPlace listOne tsrc rail NT p v ((Expr.tgtEnds p.1.1 r).idxOf a) = false ∧
        j = (Expr.tgtEnds p.1.1 r).idxOf a := by
  unfold anchorValue at h
  split_ifs at h with hc hrd
  · simp [AccTerm.frames] at h
  · simp only [AccTerm.frames, List.mem_singleton] at h
    exact ⟨hc.1, hc.2, by simpa using hrd, h⟩
  · simp [AccTerm.frames] at h

omit hF in
/-- The target end of a letter read at the target of a recipe. -/
theorem tgtEnds_getElem? {r : Recipe} {K : ℕ} {x : ℕ × ℕ} {b : Bool} (h : (r.tgtPos p.1.1)[K]? = some (x, b)) :
    (Expr.tgtEnds p.1.1 r)[K]? = some (x, !b) := by
  simp [Expr.tgtEnds, List.getElem?_map, h]

/-- The segments of the ports of an owner are as many as the letters of the target of its recipe. -/
theorem length_portSegs_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) :
    (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).length =
      (r.tgtPos p.1.1).length := by
  have hkeys : (r.segTgt ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p)).map segKey =
        (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
      (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).segsAt p)
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  have h := congrArg List.length hkeys
  simp only [List.length_map] at h
  exact h.symm

/-- **The frames of a leaving member are entering runs of its strand** (`framesOnStrand`, Lemma 14.34): at most one,
the frame of the entering port end anchoring the cut strand of its target end, of the letter node of its segment, and
no reset read. -/
theorem framesOnStrand_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s,
      v.2[k]? = some q → ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s →
        s.2.2.1 = true →
      (∀ j ∈ AccTerm.frames ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s),
        ∃ (k' : ℕ) (q' : ℕ × Bool) (i' : ℕ) (s' : ℕ × Bool × Bool × ℕ), v.2[k']? = some q' ∧
          ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? = some s' ∧
          s'.2.2.1 = false ∧ ¬ (derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetRun NT p q' i' ∧
          s'.1 = s.1 ∧ j = ((v.2.take k').map fun q =>
            ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q).length).sum + i') ∧
      ∀ j ∈ AccTerm.frames ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s),
        ∀ j' ∈ AccTerm.frames ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s), j = j' := by
  intro v hv r hr k q i s hq hs hdir
  have hnd := owner_nodup hF hv hr
  have hfl := frames_leaving hF X carries hC hports hv hr hq hs hdir
  refine ⟨fun j hj => ?_, fun j hj j' hj' => ?_⟩
  swap
  · obtain ⟨-, -, -, h1⟩ := frames_anchorValue (hfl j hj)
    obtain ⟨-, -, -, h2⟩ := frames_anchorValue (hfl j' hj')
    rw [h1, h2]
  obtain ⟨hmem, hout, hread, rfl⟩ := frames_anchorValue (hfl j hj)
  have hP := length_portSegs_terminal (rail := rail) hF X carries hC hv hr
  -- the run of the anchor
  generalize hadef : Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
    (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD (((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i)
        ((0, 0), false)) = a at hmem hout hread
  generalize hJdef : (Expr.tgtEnds p.1.1 r).idxOf a = J at hread
  have hJlt : J < (Expr.tgtEnds p.1.1 r).length := hJdef ▸ List.idxOf_lt_length_of_mem hmem
  have hJt : J < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hJlt
  obtain ⟨k', i', q', hq', hi', hJeq⟩ := exists_runIndex _ v.2 J (hP ▸ hJt)
  obtain ⟨s', hs'⟩ : ∃ s', ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q')[i']? =
      some s' := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hPs' : (v.2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p))[J]? =
      some s' := by
    rw [hJeq]
    exact getElem?_flatMap_runIndex _ v.2 k' i' q' hq' hs'
  obtain ⟨⟨x', b'⟩, hxb'⟩ : ∃ xb, (r.tgtPos p.1.1)[J]? = some xb := ⟨_, List.getElem?_eq_getElem hJt⟩
  have haJ : a = (x', !b') := by
    have h2 := tgtEnds_getElem? hxb'
    rw [← hJdef, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf] at h2
    exact Option.some.inj h2
  obtain ⟨hs'1, hs'2⟩ := portSeg_key hF X carries hC hv hr hxb' hPs'
  -- the direction of the anchor's letter
  have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 = b' := by
    have h : ((Expr.labOf (ownerLab listOne tsrc p v) x').2.2 == !b') = false := by
      rw [haJ] at hout
      exact hout
    revert h
    cases (Expr.labOf (ownerLab listOne tsrc p v) x').2.2 <;> cases b' <;> simp
  -- the target end of the leaving segment
  have hPs := getElem?_flatMap_runIndex _ v.2 k i q hq hs
  have hK : ((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i <
        (r.tgtPos p.1.1).length := hP ▸ (List.getElem?_eq_some_iff.mp hPs).1
  obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i]? = some xb :=
    ⟨_, List.getElem?_eq_getElem hK⟩
  obtain ⟨hs1, -⟩ := portSeg_key hF X carries hC hv hr hxb hPs
  have he : (Expr.tgtEnds p.1.1 r).getD (((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i)
        ((0, 0), false) = (x, !b) := by
    rw [List.getD_eq_getElem?_getD, tgtEnds_getElem? hxb]
    rfl
  have hcl := (Expr.anchorOf_spec (lab := ownerLab listOne tsrc p v)
    (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd (hOnce v hv r hr) ((Expr.tgtEnds p.1.1 r).getD
      (((v.2.take k).map fun a =>
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i)
          ((0, 0), false)))).2.1
  rw [hadef] at hcl
  have hkey := letterKey_cutLinked hF hv hr hcl
  rw [he, haJ] at hkey
  refine ⟨k', q', i', s', hq', hs', ?_, ?_, ?_, hJeq⟩
  · rw [hs'2, letterKey_dir p v r x', hlab]
    cases b' <;> rfl
  · intro hrd
    have h :=
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).resetFlags_getD NT p q' i').mpr ⟨hi', hrd⟩
    rw [← resetPlace_run NT hq' hi', ← hJeq] at h
    rw [h] at hread
    exact Bool.noConfusion hread
  · rw [hs'1, hs1]
    exact hkey.symm

/-- **The target end of a leaving segment of a port** is an end of the target without a partner, at which its strand
leaves its letter. -/
theorem leaving_end (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {k : ℕ} {q : ℕ × Bool} {i : ℕ} {s : ℕ × Bool × Bool × ℕ}
    (hq : v.2[k]? = some q)
    (hs : ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s)
    (hdir : s.2.2.1 = true) :
    ((v.2.take k).map fun a => ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p
        a).length).sum + i < (Expr.tgtEnds p.1.1 r).length ∧
      Expr.CutFree p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r) r ((Expr.tgtEnds p.1.1 r).getD
        (((v.2.take k).map fun a => ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p
          a).length).sum + i) ((0, 0), false)) ∧
      Expr.endOut (ownerLab listOne tsrc p v) ((Expr.tgtEnds p.1.1 r).getD
        (((v.2.take k).map fun a => ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p
          a).length).sum + i) ((0, 0), false)) = true := by
  have hnd := owner_nodup hF hv hr
  have hPs := getElem?_flatMap_runIndex _ v.2 k i q hq hs
  have hP := length_portSegs_terminal (rail := rail) hF X carries hC hv hr
  have hK : ((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i <
        (r.tgtPos p.1.1).length := hP ▸ (List.getElem?_eq_some_iff.mp hPs).1
  have hKe : ((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i <
        (Expr.tgtEnds p.1.1 r).length := by simpa [Expr.tgtEnds] using hK
  obtain ⟨⟨x, b⟩, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i]? = some xb :=
    ⟨_, List.getElem?_eq_getElem hK⟩
  obtain ⟨-, hs2⟩ := portSeg_key hF X carries hC hv hr hxb hPs
  have he : (Expr.tgtEnds p.1.1 r).getD (((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i)
        ((0, 0), false) = (x, !b) := by
    rw [List.getD_eq_getElem?_getD, tgtEnds_getElem? hxb]
    rfl
  refine ⟨hKe, ?_, ?_⟩
  · left
    simp only [Expr.cutPartner, Bool.false_eq_true, ↓reduceIte]
    refine Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr ?_)
    rw [List.getD_eq_getElem _ _ hKe]
    exact List.getElem_mem hKe
  · rw [he]
    have hlab : (Expr.labOf (ownerLab listOne tsrc p v) x).2.2 = !b := by
      rw [← letterKey_dir p v r x]
      rw [hdir] at hs2
      revert hs2
      cases (letterKey listOne tsrc p v r x).2.2 <;> cases b <;> simp
    show ((Expr.labOf (ownerLab listOne tsrc p v) x).2.2 == !b) = true
    rw [hlab]
    cases b <;> rfl

/-- **Distinct leaving segments read distinct frames** (`framesDistinct`, Lemma 14.34): a frame is the entering port
end
anchoring a cut strand, whose other free end is its one leaving port end. -/
theorem framesDistinct_terminal (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)
    {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) :
    ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ (k k₂ : ℕ) (q q₂ : ℕ × Bool) (i i₂ : ℕ) s s₂,
      v.2[k]? = some q → ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q)[i]? = some s →
        s.2.2.1 = true →
      v.2[k₂]? = some q₂ →
        ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p q₂)[i₂]? = some s₂ →
        s₂.2.2.1 = true →
      (∃ j ∈ AccTerm.frames ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s),
        j ∈ AccTerm.frames ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).memOf p v s₂)) →
      k = k₂ ∧ i = i₂ := by
  intro v hv r hr k k₂ q q₂ i i₂ s s₂ hq hs hdir hq₂ hs₂ hdir₂ ⟨j, hj, hj₂⟩
  have hnd := owner_nodup hF hv hr
  have hT := hOnce v hv r hr
  obtain ⟨hmem, hout, -, hJ⟩ := frames_anchorValue (frames_leaving hF X carries hC hports hv hr hq hs hdir j hj)
  obtain ⟨hmem₂, -, -, hJ₂⟩ :=
    frames_anchorValue (frames_leaving hF X carries hC hports hv hr hq₂ hs₂ hdir₂ j hj₂)
  obtain ⟨hKl, hfree, hleave⟩ := leaving_end hF X carries hC hv hr hq hs hdir
  obtain ⟨hKl₂, hfree₂, hleave₂⟩ := leaving_end hF X carries hC hv hr hq₂ hs₂ hdir₂
  have hs1 := Expr.anchorOf_spec (lab := ownerLab listOne tsrc p v)
    (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hT ((Expr.tgtEnds p.1.1 r).getD (((v.2.take k).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i)
        ((0, 0), false)))
  have hs2 := Expr.anchorOf_spec (lab := ownerLab listOne tsrc p v)
    (Expr.exists_cutFree p.1.1 listOne tsrc rail hnd hT ((Expr.tgtEnds p.1.1 r).getD (((v.2.take k₂).map fun a =>
      ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i₂)
        ((0, 0), false)))
  generalize hK : ((v.2.take k).map fun a =>
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i = K
      at hmem hout hJ hKl hfree hleave hs1
  generalize hK₂ : ((v.2.take k₂).map fun a =>
    ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs p a).length).sum + i₂ = K₂
      at hmem₂ hJ₂ hKl₂ hfree₂ hleave₂ hs2
  generalize hadef : Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
    (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD K ((0, 0), false)) = a at hmem hout hJ hs1
  generalize hadef₂ : Expr.anchorOf p.1.1 listOne tsrc (Expr.ownerCut p.1.1 listOne tsrc rail r)
    (ownerLab listOne tsrc p v) r ((Expr.tgtEnds p.1.1 r).getD K₂ ((0, 0), false)) = a₂ at hmem₂ hJ₂ hs2
  -- one frame, one anchor
  have haa : a₂ = a := by
    have h1 : (Expr.tgtEnds p.1.1 r)[j]? = some a := by
      rw [hJ, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem), List.getElem_idxOf]
    have h2 : (Expr.tgtEnds p.1.1 r)[j]? = some a₂ := by
      rw [hJ₂, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem₂), List.getElem_idxOf]
    exact Option.some.inj (h2.symm.trans h1)
  rw [haa] at hs2
  -- the two target ends are the last end of the walk from the anchor
  have hne : (Expr.tgtEnds p.1.1 r).getD K ((0, 0), false) ≠ a := fun h => by
    rw [h, hout] at hleave
    exact Bool.noConfusion hleave
  have hne₂ : (Expr.tgtEnds p.1.1 r).getD K₂ ((0, 0), false) ≠ a := fun h => by
    rw [h, hout] at hleave₂
    exact Bool.noConfusion hleave₂
  obtain ⟨L, w, hL, hLn⟩ := Expr.cutFree_last hnd hT hs1.1 hfree (Relation.EqvGen.symm _ _ hs1.2.1) hne
  obtain ⟨L₂, w₂, hL₂, hLn₂⟩ := Expr.cutFree_last hnd hT hs1.1 hfree₂ (Relation.EqvGen.symm _ _ hs2.2.1) hne₂
  have heq := congrArg Prod.fst (pairSeq_last_unique hL hLn hL₂ hLn₂)
  simp only at heq
  rw [List.getD_eq_getElem _ _ hKl, List.getD_eq_getElem _ _ hKl₂] at heq
  have hKK : K = K₂ := (List.Nodup.getElem_inj_iff (Expr.tgtEnds_nodup p.1.1 r hnd)).mp heq
  rw [← hK, ← hK₂] at hKK
  exact runIndex_inj _ v.2 k k₂ i i₂ q q₂ hq hq₂ (List.getElem?_eq_some_iff.mp hs).1
    (List.getElem?_eq_some_iff.mp hs₂).1 hKK

end Frames

end SymPlGH.Record.Direct
