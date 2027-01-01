module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOcc

/-!
# A first part of new letters before a simulation

A part `G` all of whose letters are new, composed before an expression `A` whose source letters are all new, keeps a
simulation of `A` by `B`, for the runs (`RunSim.prefixNew`) and, when `G` has no occurrences of the nodes concerned,
for the occurrences (`OccSim.prefixNew`): the letters and the occurrences of `A` are moved past the leaves of `G`.
This is the shape of the map of a juxtaposition, the gathering map before the juxtaposed maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Prefix

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ}
  {NA NB : ℕ × ℕ → Prop}

/-- **A first part of new letters before a simulation of runs**, the source of `A` being new. -/
theorem RunSim.prefixNew (G : CExpr S) (h : RunSim W A B back NA NB) (hsA : ∀ vb ∈ runSrc W A 0, NA vb.1) :
    RunSim W (.comp G A) B (fun x => back (unshiftL (leafCount G) x)) (newC (leafCount G) (fun _ => True) NA) NB := by
  have geL : ∀ {x : ℕ × ℕ}, ¬ newC (leafCount G) (fun _ => True) NA x → leafCount G ≤ x.1 := fun hx => by
    by_contra hl; exact hx (by rw [newC_lt (not_le.mp hl)]; trivial)
  refine ⟨?_, h.closedB, fun x hx hxn => ?_, fun x hx hxn => ?_, fun x y hj hxn => ?_, ?_, ?_, ?_⟩
  · intro x y hj
    rcases joinsAt_comp0 G A hj with ⟨hx, hy, -⟩ | ⟨hx, hy, hj⟩ | ⟨k, a, b, y₀, hxk, hyk, rfl⟩
    · rw [newC_lt hx, newC_lt hy]
    · rw [← shiftL_unshiftL hx, ← shiftL_unshiftL hy, newC_shift, newC_shift]; exact h.closedA _ _ hj
    · have hx : x.1 < leafCount G := by
        have := letterAt_range (runTgt_letter (ws := W) G 0 _ (List.mem_of_getElem? hxk)); simpa using this.2
      rw [newC_lt hx, newC_shift]
      exact ⟨fun _ => hsA _ (List.mem_of_getElem? hyk), fun _ => trivial⟩
  · have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (runLetter_comp0 W G A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · exact h.letter _ hx hxn
  · have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (lj_comp0 G A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · exact h.backNew _ hx hxn
  · have hl := geL hxn
    rcases joinsAt_comp0 G A hj with ⟨h1, -, -⟩ | ⟨-, -, hj⟩ | ⟨k, a, b, y₀, hxk, -, -⟩
    · omega
    · rw [← shiftL_unshiftL hl, newC_shift] at hxn
      exact h.joinBack _ _ hj hxn
    · have := letterAt_range (runTgt_letter (ws := W) G 0 _ (List.mem_of_getElem? hxk)); simp at this; omega
  · obtain ⟨ℓ, hj, hb⟩ := h.lift
    refine ⟨fun y => shiftL (leafCount G) (ℓ y), fun c d hcd hc => linkedAt_comp_right0 (hj c d hcd hc),
      fun x hx hxn => ?_⟩
    have hl := geL hxn
    rw [← shiftL_unshiftL hl, newC_shift] at hxn
    rcases (runLetter_comp0 W G A x).mp hx with ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · have := linkedAt_comp_right0 (f := G) (hb _ hx hxn)
      have e : shiftL (leafCount G) (x.1 - leafCount G, x.2) = x := shiftL_unshiftL hl
      rwa [e] at this
  · -- the source of `G ; A` is that of `G`, all new; the kept source of `B` is that of `A`, empty
    have hA0 : (runSrc W A 0).filter (keepP NA) = [] := by
      rw [List.filter_eq_nil_iff]; intro vb hvb; simp [keepP, hsA vb hvb]
    have hB0 : ((runSrc W B 0).filter (keepP NB)).map Prod.fst = [] := by
      rw [← h.src, hA0]; rfl
    show ((runSrc W G 0).filter _).map _ = _
    rw [hB0, filter_keep_all_new _ (fun vb hvb => by
      have := letterAt_range (runSrc_letter (ws := W) G 0 vb hvb); simpa using this.2)]
    rfl
  · show ((runTgt W A (0 + leafCount G)).filter _).map _ = _
    rw [runTgt_zero_add, filter_map_shift_keep, List.map_map, ← h.tgt]
    apply List.map_congr_left
    intro vb _
    simp [shiftLB, unshiftL_shiftL]

/-- **A first part of new letters without occurrences before a simulation of occurrences.** -/
theorem OccSim.prefixNew {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock} (G : CExpr S)
    (h : OccSim W A B back NA NB addr GO GB bB bF) (hR : RunSim W A B back NA NB) (hsA : ∀ vb ∈ runSrc W A 0, NA vb.1)
    (hG : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W G (addr q) β) :
    OccSim W (.comp G A) B (fun x => back (unshiftL (leafCount G) x)) (newC (leafCount G) (fun _ => True) NA) NB
      addr GO GB (fun q β => bB q (unshiftB (leafCount G) β)) (fun q β => shiftB (leafCount G) (bF q β)) := by
  refine ⟨fun q hq p x hx => ?_, h.occNewB, fun q hq β hβ => ?_, fun q hq β β' h1 h2 h3 => ?_,
    fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_, fun q hq hp0 β ks hβ hks => ?_⟩
  · rcases occLetter_comp0 hx with ⟨-, hx⟩ | ⟨hl, hx⟩
    · exact absurd hx (not_occLetter_of (hG q (.inl hq)))
    · obtain ⟨hn, y, hy, hly⟩ := h.occ q hq p _ hx
      exact ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, y, hy, hly⟩
  · rcases occAt_comp0' hβ with ⟨-, hβ⟩ | ⟨-, hβ⟩
    · exact absurd hβ (hG q (.inr hq) β)
    · exact h.block q hq _ hβ
  · exact chainLinked_comp_right0 G A (h.step q hq β β' h1 h2 h3)
  · rcases occAt_comp0' hβ with ⟨-, hβ1⟩ | ⟨hl, hβ1⟩
    · exact absurd hβ1 (hG q (.inr hq) β)
    · have := chainLinked_comp_right0 G A (h.backFwd q hq _ hβ1)
      rwa [shiftB_unshiftB hl] at this
  · obtain ⟨D, hD, hDk, hDc⟩ := h.tgtBlock q hq hp0 β ks hβ hks
    refine ⟨shiftB (leafCount G) D, occAt_comp_right0 hD, fun p hp => ?_, chainLinked_comp_right0 G A hDc⟩
    rw [tgtN_comp0, blockLetter_shift]; exact getElem?_map_shiftL_of (hDk p hp)
  · -- the kept source of `B` is empty
    exfalso
    have hA0 : srcN W A NA = [] := by
      unfold srcN; rw [List.filter_eq_nil_iff.mpr (fun vb hvb => by simp [keepP, hsA vb hvb])]; rfl
    have hB0 : srcN W B NB = [] := List.length_eq_zero_iff.mp (by rw [← hR.srcN_length, hA0]; rfl)
    have := hks 0 hp0
    rw [hB0] at this; simp at this

end Prefix

end SymPlGH.Paper.Section14Record
