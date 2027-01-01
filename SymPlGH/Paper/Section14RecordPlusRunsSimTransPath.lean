module

public import SymPlGH.Paper.Section14RecordPlusRunsSimWirePaths

/-!
# The path of the current through a transport

The current crossing one port (`crossRead`) runs from the last letter of the source to the first letter of the target
through the table and the reader: with the letters of the port new, the crossing is simulated by the identity of one
letter (`RunSim.crossPath`). The letters `N` away from the new letters of a simulation keep the complementary pattern
in a list of letters (`keep_compl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Compl

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- **The pattern of the complementary letters** in a list of letters of `A`. -/
theorem keep_compl {A : CExpr S} {N N' : ℕ × ℕ → Prop} (hC : Compl W A N N') {l : List ((ℕ × ℕ) × Bool)}
    (hl : ∀ vb ∈ l, LetterAt W A 0 vb.1) : l.map (keepP N') = l.map (fun vb => !keepP N vb) := by
  apply List.map_congr_left
  intro vb hvb
  have := hC vb.1 (hl vb hvb)
  by_cases h : N vb.1
  · have h' : ¬ N' vb.1 := this.mp h
    simp [keepP, h, h']
  · have h' : N' vb.1 := by by_contra h'; exact h (this.mpr h')
    simp [keepP, h, h']

theorem map_not_replicate (k : ℕ) (b : Bool) : (List.replicate k b).map (fun x => !x) = List.replicate k (!b) := by
  simp

end Compl

section Cross

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {l : ℕ} {s t a : ℕ × Bool} {z : Fin n} {m : ℕ}
  (hm : (portWordAt W a).length = m) (hs : (portWordAt W s).length = m + 1) (ht : (portWordAt W t).length = m + 1)
  (hc : ∀ j < m + 1, tableCont W s (m + 1) j = (j + m) % (m + 1))
include hm hs ht hc

/-- **The current through a crossing**: with the letters of the port new, a crossing is simulated by the identity of
one letter. -/
theorem RunSim.crossPath {c : ℕ × Bool} (hc1 : (portWordAt W c).length = 1) :
    RunSim W (crossRead (S := S) l s t a z) (.identity c) (fun _ => (0, 0)) (fun x => ¬ crossNew m x)
      (fun _ => False) := by
  have hR := RunSim.cross (S := S) (l := l) (z := z) hm hs ht hc
  have noJB : ∀ x y, ¬ JoinsAt W (CExpr.identity (S := S) c) 0 x y := fun x y ⟨φ, h⟩ => h
  have hlet : LetterAt W (CExpr.identity (S := S) c) 0 (0, 0) := letterAt_identity_of hc1 (by omega)
  -- the joins of the current
  have j1 : JoinsAt W (crossRead (S := S) l s t a z) 0 (0, m + 1) (0, m) := by
    have := joinsAt_crossRead_table hm hs ht hc (S := S) (l := l) (z := z) (j := 0) (by omega)
    rwa [cyc_mod_zero, Nat.add_zero] at this
  have j2 : JoinsAt W (crossRead (S := S) l s t a z) 0 (0, m + 1) (1, 0) := by
    refine ⟨false, Or.inr (Or.inr ⟨0, false, false, ?_, ?_, rfl⟩)⟩
    · simp [crossRead, runTgt, ht, hs]
    · simp [crossRead, runSrc, leafCount, lettersAt]
  have j3 : JoinsAt W (crossRead (S := S) l s t a z) 0 (1, 1) (1, 0) :=
    ⟨false, Or.inr (Or.inl (Or.inl ⟨rfl, rfl, rfl⟩))⟩
  refine ⟨fun x y hj => not_congr (hR.closedA x y hj), fun x y hj => absurd hj (noJB x y),
    fun x _ _ => ⟨hlet, id⟩, fun x _ _ => ⟨.inl hlet, id⟩, fun x y _ _ => Relation.EqvGen.refl _,
    ⟨fun _ => (0, m), fun c d hj _ => absurd hj (noJB c d), fun x hx hn => ?_⟩, ?_, ?_⟩
  · simp only [not_not] at hn
    rcases hn with rfl | rfl | h1
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ j1
    · rcases letterAt_crossRead hm hs ht hx with ⟨h, -⟩ | ⟨-, h2⟩ | ⟨h, -⟩
      · omega
      · obtain ⟨x1, x2⟩ := x
        simp only at h1 h2; subst h1
        have l10 : LinkedAt W (crossRead (S := S) l s t a z) 0 (1, 0) (0, m) :=
          LinkedAt.trans' (LinkedAt.symm' (Relation.EqvGen.rel _ _ j2)) (Relation.EqvGen.rel _ _ j1)
        rcases (show x2 = 0 ∨ x2 = 1 by omega) with rfl | rfl
        · exact l10
        · exact LinkedAt.trans' (Relation.EqvGen.rel _ _ j3) l10
      · omega
  · rw [runSrc_crossRead hm hs ht]
    simp only [runSrc, hc1]
    rw [show lettersAt 0 (m + 1) false = lettersAt 0 m false ++ [((0, m), false)] by
      simp [lettersAt, List.range_succ]]
    rw [List.filter_append]
    simp only [List.filter_cons, List.filter_nil, keepP, crossNew, true_or, not_true_eq_false, decide_false,
      Bool.not_false, ite_true]
    rw [List.filter_eq_nil_iff.mpr]
    · simp [lettersAt, filt_false]
    · intro vb hvb
      simp only [lettersAt, List.mem_map, List.mem_range] at hvb
      obtain ⟨i, hi, rfl⟩ := hvb
      have : ¬ crossNew m (0, i) := by
        intro h; rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      simp [keepP, this] <;> (try exact ⟨by omega, by omega⟩)
  · rw [runTgt_crossRead hm hs ht]
    simp only [runTgt, hc1, List.filter_cons, keepP, crossNew, or_true, not_true_eq_false, decide_false,
      Bool.not_false, ite_true]
    rw [List.filter_eq_nil_iff.mpr]
    · simp [lettersAt, filt_false]
    · intro vb hvb
      simp only [lettersAt, List.mem_map, List.mem_range] at hvb
      obtain ⟨i, hi, rfl⟩ := hvb
      have : ¬ crossNew m (2, i) := by
        intro h; rcases h with h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      simp [keepP, this] <;> (try exact ⟨by omega, by omega⟩)

end Cross

end SymPlGH.Paper.Section14Record
