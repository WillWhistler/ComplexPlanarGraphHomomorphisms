module

public import SymPlGH.Paper.Section14CompositeSourcesMoveLeaf
public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLaws
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvExprs

/-!
# The sources along the steps of the unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The content of the face beyond an unshaded doubled leaf is written by rotations of the content with its form
(`wlpRotStep`), the emitted vector (`leafRun`: the stored form of the bigon aligned, the emission `emitStep`, the last
rotation), the juxtaposition with the gathering map (`wlpJuxtStep`) and the closing along `U` (`wlpCloseStep`). The
emission writes the critical nodes of the bent map: its tensor product with the identity of the dual of the exposed
wire is loose, its composite has the source of the identity of the other wire, a single displacement wire, and the map
applied to the base vector has the empty source. So every step grows the node with its form, and the move for the term
checks the sources (`wlpStep_crit`), when the stored forms of the bigon and of the face beyond have their sources.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem pushNodeS_extends (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more := by
  cases acc <;> cases inv <;> simp [pushNodeS]

theorem pushAll_extends (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
      obtain ⟨m, hm⟩ := pushAll_extends ws xs
      obtain ⟨m', hm'⟩ := pushNodeS_extends (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
      exact ⟨m ++ m', by simp only [pushAll]; rw [hm', hm, List.append_assoc]⟩

/-- The source of the identity of a node whose string is one displacement wire. -/
theorem mapW_ident_wire {R : Record} {j p : ℕ} (he : R.exprs[j]? = some (.ident p)) {a : ℕ}
    (hw : R.program.word p = [K.wire a]) : Record.MapW K R 1 j := by
  intro S T hL
  rw [legs_at he] at hL
  simp only [ENode.legs, Option.some.injEq, Prod.mk.injEq] at hL
  rw [← hL.1]
  exact wireSrc_of_word (w := [a]) (by simp [itemsWord, Item.word, hw]) (by simp)

section Rot

variable (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
include hrot

theorem pGrow_wlpRotStep (s : Record) (fm : BVForm) :
    ∀ l : List (ℕ × Bool), PGrow K (s, fm) (wlpRotStep ops s fm l)
  | [] => PGrow.refl _
  | x :: l => (pGrow_program (s, fm) _ (pushAll_extends _ _)).trans (pGrow_rotStep ops hrot _ _ _)

end Rot

/-- **The emission grows the node with its form**: the bent map, its fixed scalar, the base vector of the other wire
and the map applied to it. -/
theorem pGrow_emitStep (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    PGrow K (s, f) (emitStep ops cT side s f) := by
  unfold emitStep
  split
  · exact PGrow.refl _
  next m hm =>
  generalize ho : f.sideWire (!side) = o
  set n := s.exprs.length
  set b := s.program.length
  have hn : (({ s with program := s.program ++ emitWords K b m o } : Record).pushExprs
      (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) o)).exprs =
      s.exprs ++ emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) o := Record.pushExprs_exprs _ _
  refine ⟨⟨⟨emitWords K b m o, by simp [Record.pushExprs_program]⟩, ⟨_, hn⟩⟩, fun Rf hR _ _ => ?_⟩
  cases o with
  | some a =>
    have hat := fun i (hi : i < 9) => at_new hn hR (i := i) (by cases side <;> simp [emitNodes] <;> omega)
    have hpA : Rf.program.word (b + 2) = [K.wire a] := by
      have hlt : b + 2 < (s.program ++ emitWords K b m (some a)).length := by simp [emitWords, b]
      rw [extends_word hR (by simpa [Record.pushExprs_program] using hlt)]
      exact efWord_letter _ _ hlt _ _ (by simp [emitWords, b, List.getElem_append_right])
    have a0 := hat 0 (by omega)
    have a1 := hat 1 (by omega)
    have a2 := hat 2 (by omega)
    have a3 := hat 3 (by omega)
    have a4 := hat 4 (by omega)
    have a5 := hat 5 (by omega)
    have a6 := hat 6 (by omega)
    have a7 := hat 7 (by omega)
    have a8 := hat 8 (by omega)
    have hwA : WireNodes K Rf.program [b + 2] := fun p hp => ⟨a, by simp at hp; subst hp; exact hpA⟩
    have h0 : Record.MapW K Rf 1 n := mapW_fixedMap (by simpa [emitNodes] using a0) hwA
    have h1 : Record.MapW K Rf 0 (n + 1) := by
      cases side
      · exact mapW_cup (by simpa [emitNodes] using a1)
      · exact mapW_cup (by simpa [emitNodes] using a1)
    have h2 : Record.MapW K Rf 1 (n + 2) := by
      cases side
      · exact mapW_mtensor h0 h1 (by simpa [emitNodes] using a2)
      · exact mapW_mtensor h1 h0 (by simpa [emitNodes] using a2)
    have hl4 : Record.Loose Rf (n + 4) := by
      cases side
      · exact .right (by simpa [emitNodes] using a4) (.ident (by simpa [emitNodes] using a3))
      · exact .left (by simpa [emitNodes] using a4) (.ident (by simpa [emitNodes] using a3))
    have h5 : Record.MapW K Rf 1 (n + 5) := mapW_mcomp h2 (by cases side <;> simpa [emitNodes] using a5)
    have h6 : Record.MapW K Rf 1 (n + 6) := mapW_scalar h5 (by cases side <;> simpa [emitNodes] using a6)
    have h7 : Record.MapW K Rf 0 (n + 7) :=
      mapW_fixed (by cases side <;> simpa [emitNodes] using a7) (fun p hp => by cases hp)
    have h8 : Record.MapW K Rf 0 (n + 8) := mapW_apply h7 (by cases side <;> simpa [emitNodes] using a8)
    refine ⟨?_, fun j hj1 hj2 e he _ => ?_⟩
    · cases side
      · exact ⟨h6.mono (by omega), h8⟩
      · exact ⟨h6.mono (by omega), h8⟩
    · rw [hn] at hj2
      have hl : (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) (some a)).length = 9 := by
        cases side <;> simp [emitNodes]
      simp only [List.length_append, hl] at hj2
      have hj1' : n ≤ j := hj1
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 ∨ j = n + 7 ∨
          j = n + 8 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h0.mono (by omega)).srcOK
      · exact (h1.mono (by omega)).srcOK
      · exact (h2.mono (by omega)).srcOK
      · exact Or.inl (.ident (by simpa [emitNodes] using a3))
      · exact Or.inl hl4
      · exact (h5.mono (by omega)).srcOK
      · exact (h6.mono (by omega)).srcOK
      · exact (h7.mono (by omega)).srcOK
      · exact (h8.mono (by omega)).srcOK
  | none =>
    have hat := fun i (hi : i < 7) => at_new hn hR (i := i) (by cases side <;> simp [emitNodes] <;> omega)
    have a0 := hat 0 (by omega)
    have a1 := hat 1 (by omega)
    have a2 := hat 2 (by omega)
    have a3 := hat 3 (by omega)
    have a4 := hat 4 (by omega)
    have a5 := hat 5 (by omega)
    have a6 := hat 6 (by omega)
    have h0 : Record.MapW K Rf 0 n := by cases side <;> exact mapW_cup (by simpa [emitNodes] using a0)
    have hl2 : Record.Loose Rf (n + 2) := by
      cases side
      · exact .right (by simpa [emitNodes] using a2) (.ident (by simpa [emitNodes] using a1))
      · exact .left (by simpa [emitNodes] using a2) (.ident (by simpa [emitNodes] using a1))
    have h3 : Record.MapW K Rf 0 (n + 3) := mapW_mcomp h0 (by cases side <;> simpa [emitNodes] using a3)
    have h4 : Record.MapW K Rf 0 (n + 4) := mapW_scalar h3 (by cases side <;> simpa [emitNodes] using a4)
    have h5 : Record.MapW K Rf 0 (n + 5) :=
      mapW_fixed (by cases side <;> simpa [emitNodes] using a5) (fun p hp => by cases hp)
    have h6 : Record.MapW K Rf 0 (n + 6) := mapW_apply h5 (by cases side <;> simpa [emitNodes] using a6)
    refine ⟨⟨h4.mono (by omega), h6⟩, fun j hj1 hj2 e he _ => ?_⟩
    rw [hn] at hj2
    have hl : (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) none).length = 7 := by
      cases side <;> simp [emitNodes]
    simp only [List.length_append, hl] at hj2
    have hj1' : n ≤ j := hj1
    have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h0.mono (by omega)).srcOK
    · exact Or.inl (.ident (by simpa [emitNodes] using a1))
    · exact Or.inl hl2
    · exact (h3.mono (by omega)).srcOK
    · exact (h4.mono (by omega)).srcOK
    · exact (h5.mono (by omega)).srcOK
    · exact (h6.mono (by omega)).srcOK

/-- **The closing along `U` grows the node with its form.** -/
theorem pGrow_wlpCloseStep (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), PGrow K (s, fm) (wlpCloseStep s fm pos o)
  | none => PGrow.refl _
  | some (_, p, inv) => by
      have h₀ : PGrow K (s, fm) ((if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)), fm) := by
        split
        · exact PGrow.refl _
        · exact pGrow_program (s, fm) _ ⟨_, rfl⟩
      exact h₀.trans (pGrow_closeStep pos _ _)

/-- **The juxtaposition of the nodes of two forms** writes the gathering map and the critical nodes of `juxtNodes`. -/
theorem wlpJuxtStep_srcGrow (s : Record) (f₁ f₂ : BVForm) :
    s.Extends (wlpJuxtStep ops s f₁ f₂).1 ∧ ∀ Rf, (wlpJuxtStep ops s f₁ f₂).1.Extends Rf → FormW K Rf f₁ →
      FormW K Rf f₂ → FormW K Rf (wlpJuxtStep ops s f₁ f₂).2 ∧ CritOK K Rf s (wlpJuxtStep ops s f₁ f₂).1 := by
  have h := slJuxtStep_srcGrow ops f₂ (s, f₁)
  have e : wlpJuxtStep ops s f₁ f₂ = slJuxtStep ops f₂ (s, f₁) := rfl
  rw [e]
  exact ⟨h.1, fun Rf hR h₁ h₂ => h.2 Rf hR h₁ h₂⟩

end SymPlGH.Paper.Section14Composite
