module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormSim
public import SymPlGH.Paper.Section14RecordPlusRunsSimTop

/-!
# The occurrences of the stored forms of the entrance, step by step: boxes, cups, closings, scalars

The occurrences of the map of a stored form of the entrance are simulated by those of its node (`OccSim`) at the
steps on boxes, cups, closings and fixed scalars: a completed map and its box carry no occurrence of a node of
nonempty word (`OccSim.none`); a closing puts the same layer after both (`OccSim.compSame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **Two expressions without occurrences of the nodes concerned simulate each other's occurrences.** -/
theorem OccSim.none {A B : CExpr S} (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (addr : ℕ → ℕ)
    (GO GB : ℕ → Prop) (bBack bFwd : ℕ → OccBlock → OccBlock)
    (hA : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W A (addr q) β) (hB : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W B (addr q) β) :
    OccSim W A B back NA NB addr GO GB bBack bFwd := by
  have nA : ∀ q, GO q → ∀ p x, ¬ OccLetter W A (addr q) p x := fun q hq p x hx => by
    obtain ⟨-, β, hβ, -⟩ := (occLetter_iff W _ _ p _).mp hx; exact hA q (.inl hq) β hβ
  have nB : ∀ q, GO q → ∀ p x, ¬ OccLetter W B (addr q) p x := fun q hq p x hx => by
    obtain ⟨-, β, hβ, -⟩ := (occLetter_iff W _ _ p _).mp hx; exact hB q (.inl hq) β hβ
  exact ⟨fun q hq p x hx => absurd hx (nA q hq p x), fun q hq p y hy => absurd hy (nB q hq p y),
    fun q hq β hβ => absurd hβ (hA q (.inr hq) β), fun q hq β β' h1 => absurd h1 (hB q (.inr hq) β),
    fun q hq β hβ => absurd hβ (hA q (.inr hq) β), fun q hq _ β ks hβ => absurd hβ (hB q (.inr hq) β),
    fun q hq _ β ks hβ => absurd hβ (hB q (.inr hq) β)⟩

/-- **One layer after both parts of a simulation of the occurrences**, when no target letter of either is new. -/
theorem OccSim.compSame {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} {addr : ℕ → ℕ}
    {GO GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock} (Q : CExpr S)
    (h : OccSim W A B back NA NB addr GO GB bB bF) (hpos : ∀ q, GB q → 0 < (W.word (addr q)).length)
    (hA : ∀ vb ∈ runTgt W A 0, ¬ NA vb.1) (hB : ∀ vb ∈ runTgt W B 0, ¬ NB vb.1)
    (hlA : (runTgt W A 0).length = (runSrc W Q 0).length) (hlB : (runTgt W B 0).length = (runSrc W Q 0).length) :
    OccSim W (.comp A Q) (.comp B Q) (backC (leafCount A) (leafCount B) back id)
      (newC (leafCount A) NA fun _ => False) (newC (leafCount B) NB fun _ => False) addr GO GB
      (backBC (leafCount A) (leafCount B) bB fun _ => id) (backBC (leafCount B) (leafCount A) bF fun _ => id) := by
  refine OccSim.comp h (OccSim.refl Q addr GO GB) hpos ?_ ?_ ?_
  · apply List.ext_getElem (by simp [hlA])
    intro i h1 h2
    simp only [List.getElem_map, keepP, decide_false, Bool.not_false]
    simpa using hA _ (List.getElem_mem _)
  · apply List.ext_getElem (by simp [hlB])
    intro i h1 h2
    simp only [List.getElem_map, keepP, decide_false, Bool.not_false]
    simpa using hB _ (List.getElem_mem _)
  · intro q _ β _ p _ k a hk
    exact hB _ (List.mem_of_getElem? hk)

/-! ## The simulations of a stored form, packaged -/

/-- **The map `A` of a stored form is simulated by its node `B`**, runs and occurrences, the letters of the source of
`A` new and no letter of either target. -/
def FormSimAt (A B : CExpr S) (addr : ℕ → ℕ) (GO GB : ℕ → Prop) : Prop :=
  ∃ (back : ℕ × ℕ → ℕ × ℕ) (NA NB : ℕ × ℕ → Prop) (bB bF : ℕ → OccBlock → OccBlock),
    RunSim W A B back NA NB ∧ OccSim W A B back NA NB addr GO GB bB bF ∧
    (∀ vb ∈ runSrc W A 0, NA vb.1) ∧ (∀ vb ∈ runTgt W A 0, ¬ NA vb.1) ∧ (∀ vb ∈ runTgt W B 0, ¬ NB vb.1)

theorem FormSimAt.refl (A : CExpr S) (addr : ℕ → ℕ) (GO GB : ℕ → Prop) (hs : runSrc W A 0 = []) :
    FormSimAt (W := W) A A addr GO GB :=
  ⟨id, _, _, _, _, RunSim.refl A, OccSim.refl A addr GO GB, fun vb hvb => by rw [hs] at hvb; simp at hvb,
    fun _ _ h => h, fun _ _ h => h⟩

/-- **A closing after both parts of the stored form.** -/
theorem FormSimAt.compSame {A B : CExpr S} {addr : ℕ → ℕ} {GO GB : ℕ → Prop} (h : FormSimAt (W := W) A B addr GO GB)
    (Q : CExpr S) (hpos : ∀ q, GB q → 0 < (W.word (addr q)).length)
    (hlB : (runTgt W B 0).length = (runSrc W Q 0).length) :
    FormSimAt (W := W) (.comp A Q) (.comp B Q) addr GO GB := by
  obtain ⟨back, NA, NB, bB, bF, hR, hO, hs, htA, htB⟩ := h
  have hlA : (runTgt W A 0).length = (runSrc W Q 0).length := by
    have e := hR.tgtN_length
    have eA : (runTgt W A 0).filter (keepP NA) = runTgt W A 0 :=
      List.filter_eq_self.mpr fun vb hvb => by simp [keepP, htA vb hvb]
    have eB : (runTgt W B 0).filter (keepP NB) = runTgt W B 0 :=
      List.filter_eq_self.mpr fun vb hvb => by simp [keepP, htB vb hvb]
    simp only [tgtN, eA, eB, List.length_map] at e
    rw [e, hlB]
  refine ⟨_, _, _, _, _, RunSim.compSame Q hR htA htB hlA hlB, OccSim.compSame Q hO hpos htA htB hlA hlB,
    fun vb hvb => ?_, fun vb hvb => ?_, fun vb hvb => ?_⟩
  · have hl := letterAt_range (runSrc_letter (ws := W) A 0 vb hvb)
    simp only [newC, show vb.1.1 < leafCount A by simpa using hl.2, if_true]
    exact hs vb hvb
  · simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb₁, -, rfl⟩ := List.mem_map.mp hvb
    simp [newC, shiftLB, shiftL, unshiftL]
  · simp only [runTgt] at hvb
    rw [runTgt_offset] at hvb
    obtain ⟨vb₁, -, rfl⟩ := List.mem_map.mp hvb
    simp [newC, shiftLB, shiftL, unshiftL]

end SymPlGH.Paper.Section14Record
