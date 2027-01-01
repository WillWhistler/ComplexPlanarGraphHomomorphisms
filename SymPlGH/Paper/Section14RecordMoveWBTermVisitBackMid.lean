module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitBackCyc

/-!
# The unshaded bigon on records: the face after the visit read back, across the ghost roots (Theorem 14.10)

Read back through `visitBack`, the reading of a face after the visit is the middle reading `visitMid` up to the
starting point (`VisitCtx.back_mid`): when the last visit is of the last hanging tree on the edge of `right q` the
entries agree; otherwise the far side of `κQ` is read at the end of the entry where the last visit leaves, and the
entries between it and `q` are those of ghost roots, empty after the visit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

theorem group_nil_csd {x : Dt} (h : stateGroup t r e pl.csd x = []) :
    pl.csd (t.S.right x) = none ∧ (t.fringes x).length = 0 := by
  have hl := congrArg List.length h
  unfold stateGroup at h hl
  refine ⟨?_, ?_⟩
  · cases hc : pl.csd (t.S.right x) with
    | none => rfl
    | some _ => simp [hc] at h
  · simp only [List.length_append, List.length_map, List.length_range, List.length_nil] at hl
    omega

/-- **The entry after the visit of a ghost root between** the last visit and `q` is empty. -/
theorem ghost_between_nil {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) {pre mid post : List Dt} {ya yb : Dt}
    (hL : pl.L = pre ++ ya :: mid ++ yb :: post) {x : Dt} (hx : x ∈ mid) (hgx : stateGroup t r e pl.csd x = [])
    (hxD : t.S.right x ∈ dartsOf e f.1) : faceNew t r e V f (t.S.right x) = [] := by
  have hxL : x ∈ pl.L := by rw [hL]; simp [hx]
  obtain ⟨hcs, hn0⟩ := c.group_nil_csd hgx
  obtain ⟨v, hv, hvr, hvt⟩ := c.ghost_of_unvisited hxL (c.right_ne_q hL (List.mem_cons_of_mem _ hx)) hcs
  rw [c.faceNew_ghost hf hold hcyc hxD hv hvr hvt hcs, t.C.pairInvolutive,
    stretchItemsAfter_eq_blocks r V (c.host_mem hxL)]
  have hsl := c.stretch_len x
  rw [hn0] at hsl
  rw [List.length_eq_zero_iff.mp hsl]
  rfl

open Classical in
/-- **The reading after the visit read back is the middle reading**, up to the starting point. -/
theorem back_mid {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hold : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      t.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hcyc : IsCycleList (facePerm t.S) (dartsOf e f.1)) :
    CycEq (((dartsOf e f.1).map fun w => (faceNew t r e V f w).filterMap (V.visitBack r)).reverse.flatten)
      (((dartsOf e f.1).map (visitMid t r e V d pl.q f)).reverse.flatten) := by
  have hqL : t.S.right pl.q ∈ pl.L := List.mem_of_getLast? c.vf.last
  rcases c.last_cases with ⟨hnq, hlq⟩ | ⟨hnq, pre, mid, ya, zl, hL, hmid, hzl', hlast⟩
  · -- the last visit is of the last hanging tree on the edge of `right q`: the entries agree
    have hzl : ∀ y ∈ pl.L, ∀ j, Visit.fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1) =
        .fringe (e y).val j → j + 1 = (t.fringes y).length := by
      intro y _ j h
      obtain ⟨h1, h2⟩ := Visit.fringe.inj h
      have := c.val_inj h1
      subst this
      omega
    apply CycEq.of_eq
    congr 2
    apply List.map_congr_left
    intro w hw
    rw [c.back_first hlq (e (t.S.right pl.q)).isLt hzl hf hold hcyc hw]
    unfold visitMid
    have hLC : ¬ ((pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
        Visit.fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1) =
          .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val) := fun h => Visit.noConfusion h.2
    rw [if_neg hLC, List.append_nil]
    by_cases hwq : w = pl.q
    · subst hwq
      rw [if_pos (show t.S.right pl.q ∈ pl.L ∧ 0 < (t.fringes (t.S.right pl.q)).length ∧
        Visit.fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1) =
          .fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1) from ⟨hqL, hnq, rfl⟩), if_pos rfl]
    · have hLF : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
          Visit.fringe (e (t.S.right pl.q)).val ((t.fringes (t.S.right pl.q)).length - 1) =
            .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1)) :=
        fun h => hwq (c.right_inj (c.val_inj (Visit.fringe.inj h.2.2).1)).symm
      rw [if_neg hLF, if_neg hwq]
  · -- the far side moves from the end of the entry where the last visit leaves to the entry of `q`
    have hya : ya ∈ pl.L := by rw [hL]; simp
    obtain ⟨P, hP⟩ : ∃ P, P = if (pl.csd (t.S.right ya)).isSome then t.S.left (t.S.left (t.S.right ya))
        else t.S.right ya := ⟨_, rfl⟩
    have hFP := c.leaveDart_step hL
    rw [← hP] at hFP
    have hchain := c.chain_next hL hmid hFP
    rw [t.C.pairInvolutive] at hchain
    have hSIq : r.stretchItems (e (t.S.right pl.q)).val = [] := c.stretchItems_nil hnq
    have hdq : pl.q ≠ d := fun h => c.d_ne_q h.symm
    rw [stateGroup_getLast?] at hzl'
    -- the entries at `P` and elsewhere
    obtain ⟨okl, hzl, hBP, hBw⟩ : WBVisitKeys.visitOk r zl ∧
        (∀ y ∈ pl.L, ∀ j, zl = .fringe (e y).val j → j + 1 = (t.fringes y).length) ∧
        (P ∈ dartsOf e f.1 → (faceNew t r e V f P).filterMap (V.visitBack r) =
          (if P = d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++ r.stretchItems (e (t.S.right P)).val ++
            ((faceOld r e f P).drop (r.stretchItems (e (t.S.right P)).val).length).filter
              (fun it => it.key != V.kQ) ++ [(⟨V.kQ, some true, V.PQ⟩ : RItem)]) ∧
        (∀ w ∈ dartsOf e f.1, w ≠ P → (faceNew t r e V f w).filterMap (V.visitBack r) =
          (if w = d then [(⟨V.kQ, some false, V.PQ⟩ : RItem)] else []) ++ r.stretchItems (e (t.S.right w)).val ++
            ((faceOld r e f w).drop (r.stretchItems (e (t.S.right w)).val).length).filter
              (fun it => it.key != V.kQ)) := by
      by_cases hcs : (pl.csd (t.S.right ya)).isSome = true
      · rw [if_pos hcs, Option.some.injEq] at hzl'
        subst hzl'
        rw [if_pos hcs] at hP
        have hzl : ∀ y ∈ pl.L, ∀ j, Visit.corner (e (t.S.right ya)).val = .fringe (e y).val j →
            j + 1 = (t.fringes y).length := fun y _ j h => Visit.noConfusion h
        refine ⟨(e _).isLt, hzl, fun hPD => ?_, fun w hw hwP => ?_⟩
        · rw [c.back_first hlast (e _).isLt hzl hf hold hcyc hPD]
          have hPP : t.S.left⁻¹ (t.S.left⁻¹ P) = t.S.right ya := by rw [hP]; simp
          have hLF : ¬ (t.S.right P ∈ pl.L ∧ 0 < (t.fringes (t.S.right P)).length ∧
              Visit.corner (e (t.S.right ya)).val =
                .fringe (e (t.S.right P)).val ((t.fringes (t.S.right P)).length - 1)) :=
            fun h => Visit.noConfusion h.2.2
          rw [hPP, if_neg hLF, if_pos (show (pl.csd (t.S.right ya)).isSome = true ∧
            Visit.corner (e (t.S.right ya)).val = .corner (e (t.S.right ya)).val from ⟨hcs, rfl⟩), List.append_nil]
        · have hLF : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
              Visit.corner (e (t.S.right ya)).val =
                .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1)) :=
            fun h => Visit.noConfusion h.2.2
          have hLC : ¬ ((pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
              Visit.corner (e (t.S.right ya)).val = .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val) :=
            fun h => hwP (by rw [hP, c.val_inj (Visit.corner.inj h.2)]; simp)
          rw [c.back_first hlast (e _).isLt hzl hf hold hcyc hw, if_neg hLF, if_neg hLC, List.append_nil,
            List.append_nil]
      · rw [if_neg hcs] at hzl' hP
        split at hzl'
        · next hn =>
          rw [Option.some.injEq] at hzl'
          subst hzl'
          have hzl : ∀ y ∈ pl.L, ∀ j, Visit.fringe (e ya).val ((t.fringes ya).length - 1) = .fringe (e y).val j →
              j + 1 = (t.fringes y).length := by
            intro y _ j h
            obtain ⟨h1, h2⟩ := Visit.fringe.inj h
            have := c.val_inj h1
            subst this
            omega
          have hcs' : pl.csd (t.S.right ya) = none := by simpa using hcs
          refine ⟨(e _).isLt, hzl, fun hPD => ?_, fun w hw hwP => ?_⟩
          · rw [c.back_first hlast (e _).isLt hzl hf hold hcyc hPD]
            obtain ⟨v, hv, hvr, hvt⟩ := c.ghost_of_unvisited hya (c.right_ne_q hL List.mem_cons_self) hcs'
            have hK := c.old_ghost_nil hf hold hcyc hPD hv (by rw [hvr, hP]) hvt
            have hLC : ¬ ((pl.csd (t.S.left⁻¹ (t.S.left⁻¹ P))).isSome = true ∧
                Visit.fringe (e ya).val ((t.fringes ya).length - 1) =
                  .corner (e (t.S.left⁻¹ (t.S.left⁻¹ P))).val) := fun h => Visit.noConfusion h.2
            rw [hK, if_neg hLC]
            rw [hP, t.C.pairInvolutive] at *
            rw [if_pos (show ya ∈ pl.L ∧ 0 < (t.fringes ya).length ∧
              Visit.fringe (e ya).val ((t.fringes ya).length - 1) =
                .fringe (e ya).val ((t.fringes ya).length - 1) from ⟨hya, hn, rfl⟩)]
            simp
          · have hLC : ¬ ((pl.csd (t.S.left⁻¹ (t.S.left⁻¹ w))).isSome = true ∧
                Visit.fringe (e ya).val ((t.fringes ya).length - 1) =
                  .corner (e (t.S.left⁻¹ (t.S.left⁻¹ w))).val) := fun h => Visit.noConfusion h.2
            have hLF : ¬ (t.S.right w ∈ pl.L ∧ 0 < (t.fringes (t.S.right w)).length ∧
                Visit.fringe (e ya).val ((t.fringes ya).length - 1) =
                  .fringe (e (t.S.right w)).val ((t.fringes (t.S.right w)).length - 1)) :=
              fun h => hwP (by rw [hP, c.val_inj (Visit.fringe.inj h.2.2).1, t.C.pairInvolutive])
            rw [c.back_first hlast (e _).isLt hzl hf hold hcyc hw, if_neg hLF, if_neg hLC, List.append_nil,
              List.append_nil]
        · cases hzl'
    -- the entries of the ghost roots between are empty
    have hPD_mid : P ∈ dartsOf e f.1 → ∀ s, 1 ≤ s → s ≤ mid.length →
        (faceNew t r e V f (((facePerm t.S)⁻¹ ^ s) P)).filterMap (V.visitBack r) = [] := by
      intro hPD s h₁ h₂
      have hs : s - 1 < mid.length := by omega
      have hmd : mid = mid.take (s - 1) ++ mid[s - 1] :: mid.drop s := by
        conv_lhs => rw [← List.take_append_drop (s - 1) mid]
        rw [List.drop_eq_getElem_cons hs, show s - 1 + 1 = s by omega]
      have hLs : pl.L = pre ++ ya :: mid.take (s - 1) ++ mid[s - 1] :: (mid.drop s ++ [t.S.right pl.q]) := by
        rw [hL]; conv_lhs => rw [hmd]
        simp
      have hch := c.chain_next hLs (fun x hx => hmid x (List.mem_of_mem_take hx)) hFP
      rw [List.length_take, Nat.min_eq_left (by omega), show s - 1 + 1 = s by omega] at hch
      rw [hch]
      have hxD : t.S.right mid[s - 1] ∈ dartsOf e f.1 := by rw [← hch]; exact IsCycleList.inv_pow_mem hcyc hPD s
      rw [c.ghost_between_nil hf hold hcyc hL (List.getElem_mem hs) (hmid _ (List.getElem_mem hs)) hxD]
      rfl
    refine move_cyc hcyc _ _ (u := P) (t := mid.length) (x := ⟨V.kQ, some true, V.PQ⟩) (fun hPD => ⟨?_, hPD_mid hPD⟩) ?_
    · rw [hBP hPD]; simp
    · intro w hw
      rw [hchain]
      unfold visitMid
      by_cases hwP : w = P
      · rw [if_pos hwP]
        rw [hwP] at hw ⊢
        rw [hBP hw, List.dropLast_concat]
        by_cases hPq : P = pl.q
        · rw [hPq, if_pos rfl, if_neg hdq, hSIq]
          simp
        · rw [if_neg hPq]
          simp
      · rw [if_neg hwP, hBw w hw hwP]
        by_cases hwq : w = pl.q
        · rw [hwq, if_pos rfl, if_neg hdq, hSIq]
          simp
        · rw [if_neg hwq]
          simp

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
