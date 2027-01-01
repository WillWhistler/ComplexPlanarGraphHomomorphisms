module

public import SymPlGH.Even.Direct.Cut.CutGraphPathSol

/-!
# The solution of the cut graph is unique on its ends

Lemma 14.23: a strand with a prescribed first value has one value at every
end, by induction along its steps.

When the partner maps keep the ends of the state, are involutions, and every end is linked to a starting end, any two
solutions of the equations of the cut graph agree on every end (`pathSol_unique`): an equation determines the value at
either end of an edge from the value at the other, and the two solutions agree at the starting end. So whatever any
solution reads at the ends, it reads what one solution reads (`flatMap_readSlot_congr`, `memberEval_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G] (leaf : ℕ → G)

/-- Reading a slot depends only on the values at the letters it reads. -/
theorem readSlot_congr {v w : CEnd → CutValG G} {it : ReadItem R} (h : ∀ e d g, it = .letter e d g → v e = w e) :
    readSlot leaf v it = readSlot leaf w it := by
  cases it with
  | letter e d g => simp only [readSlot, h e d g rfl]
  | lit _ => rfl

/-- Reading a list of slots depends only on the values at the letters they read. -/
theorem flatMap_readSlot_congr {v w : CEnd → CutValG G} {items : List (ReadItem R)}
    (h : ∀ e d g, ReadItem.letter e d g ∈ items → v e = w e) :
    items.flatMap (readSlot leaf v) = items.flatMap (readSlot leaf w) :=
  List.flatMap_congr fun _ hit => readSlot_congr leaf fun e d g he => h e d g (he ▸ hit)

/-- The value of a member read depends only on the values at its ends. -/
theorem memberEval_congr {v w : CEnd → CutValG G} : ∀ (m : MemberRead), (∀ e ∈ m.ends, v e = w e) →
    memberEval leaf v m = memberEval leaf w m
  | .at e g, h => by simp only [memberEval, h e (by simp [MemberRead.ends])]
  | .ratio t a b, h => by
      simp only [MemberRead.ends, List.mem_append] at h
      simp only [memberEval]
      rw [memberEval_congr t fun e he => h e (Or.inl (Or.inl he)),
        memberEval_congr a fun e he => h e (Or.inl (Or.inr he)),
        memberEval_congr b fun e he => h e (Or.inr he)]

end Reads

section Unique

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- **Two solutions of the equations of the cut graph agree on every end** (Lemma 14.34), when the partner maps
keep the ends, are involutions, and every end is linked to a starting end. -/
theorem pathSol_unique
    (hends : ∀ e ∈ endsOf (fun _ => false) p, ∀ e',
      aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e' →
        e' ∈ endsOf (fun _ => false) p)
    (hinvA : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' →
      aPartner listOne tsrc rail p e' = some e)
    (hinvB : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', bPartner NT Dd listOne tsrc p e = some e' →
      bPartner NT Dd listOne tsrc p e' = some e)
    (hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT Dd rail listOne tsrc p s ∧ Linked NT Dd rail listOne tsrc p e s)
    {v w : CEnd → CutValG G} (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v)
    (hw : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf w) :
    ∀ e ∈ endsOf (fun _ => false) p, v e = w e := by
  have step : ∀ e e', e ∈ endsOf (fun _ => false) p →
      (aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e') → v e = w e →
        v e' = w e' := by
    intro e e' he h hvw
    rcases h with h | h
    · rw [hv.letter e he e' h, hw.letter e he e' h, hvw]
    · rw [hv.join e he e' h, hw.join e he e' h, hvw]
  have key : ∀ a b, Relation.EqvGen (fun e e' => e ∈ endsOf (fun _ => false) p ∧
      (aPartner listOne tsrc rail p e = some e' ∨ bPartner NT Dd listOne tsrc p e = some e')) a b →
        (v a = w a ↔ v b = w b) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
        obtain ⟨hx, h⟩ := hxy
        have hy := hends x hx y h
        refine ⟨step x y hx h, fun hvw => step y x hy ?_ hvw⟩
        rcases h with h | h
        · exact Or.inl (hinvA x hx y h)
        · exact Or.inr (hinvB x hx y h)
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  intro e he
  obtain ⟨s, hs, hcs, hlink⟩ := hstarts e he
  exact (key e s hlink).mpr ((hv.start s hs hcs).trans (hw.start s hs hcs).symm)

end Unique

end CutGraph

end SymPlGH.Record.Direct
