module

public import SymPlGH.Even.Direct.PositionsStrips
public import SymPlGH.Even.Direct.SharedPositions
public import Mathlib.Data.Nat.Pairing

/-!
# One extra program for the far words of the strips

Lemma 14.34.

A strip value in the mirror shape (`StripMirror`) reads its far word `F` under members `ms₁` and the dual of `F` under
members agreeing with `ms₁` in reverse order. Write, after the program, for every segment of `F` its letter node in its
orientation under a decoration whose value is its member, and concatenate (`pushFar`): the new node read forward under
the unit is the far word under `ms₁`, and read as its genuine dual under the unit it is the dual of `F` under the
members in reverse order (`den_farPair_segSel`, from `selOf_decorate` and `selOf_dual_decorate`). One such node for
every strip entry of the compiled expression, all after one another (`pushMarks`), gives the extra program of the
position theorem, with one decoration for every far letter (`positions_of_mirror`). Appending nodes keeps the selected
words of the terms that refer to earlier nodes only (`DecoSel.den_append_of_refsBelow`); an out-of-range reference
reads the empty word and may acquire letters (`den_ref_of_length_le`), so the guard is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Far words written after a program -/

section Den

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Den

/-! ## The provenance of the decorations -/

/-! ## The strip entries of an expression -/

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The strip entries of an expression**, with their keys among its word nodes, in order. -/
def stripEntries (isStrip : ℕ → Bool) : CExpr R.signature → List (ℕ × ℕ × (ℕ × Bool) × (ℕ × Bool))
  | .table l s t => if isStrip l then [(0, l, s, t)] else []
  | .comp f g => stripEntries isStrip f ++ (stripEntries isStrip g).map fun e => (e.1 + wordCount f, e.2)
  | .tensor f g => stripEntries isStrip f ++ (stripEntries isStrip g).map fun e => (e.1 + wordCount f, e.2)
  | _ => []

/-- **The strip entries of an expression are its strips.** -/
theorem mem_stripEntries (isStrip : ℕ → Bool) : ∀ (c : CExpr R.signature) (off l : ℕ) (s t : ℕ × Bool),
    (off, l, s, t) ∈ stripEntries isStrip c ↔ StripAt isStrip c off l s t
  | .table l₀ s₀ t₀, off, l, s, t => by
      simp only [stripEntries, StripAt]
      split_ifs with h
      · simp only [List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl, h⟩
        · rintro ⟨rfl, rfl, rfl, rfl, -⟩; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [List.not_mem_nil, false_iff, not_and]
        intro _ hl _ _
        subst hl
        simp_all
  | .comp f g, off, l, s, t => by
      simp only [stripEntries, StripAt, List.mem_append, List.mem_map, Prod.mk.injEq, mem_stripEntries isStrip f]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨e, he, h1, h2⟩
        have h3 : (e.1, l, s, t) ∈ stripEntries isStrip g := by rw [← h2]; exact he
        rw [mem_stripEntries isStrip g] at h3
        refine ⟨by omega, ?_⟩
        rw [show off - wordCount f = e.1 by omega]
        exact h3
      · rintro ⟨hle, h⟩
        rw [← mem_stripEntries isStrip g] at h
        exact ⟨(off - wordCount f, l, s, t), h, by omega, rfl⟩
  | .tensor f g, off, l, s, t => by
      simp only [stripEntries, StripAt, List.mem_append, List.mem_map, Prod.mk.injEq, mem_stripEntries isStrip f]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨e, he, h1, h2⟩
        have h3 : (e.1, l, s, t) ∈ stripEntries isStrip g := by rw [← h2]; exact he
        rw [mem_stripEntries isStrip g] at h3
        refine ⟨by omega, ?_⟩
        rw [show off - wordCount f = e.1 by omega]
        exact h3
      · rintro ⟨hle, h⟩
        rw [← mem_stripEntries isStrip g] at h
        exact ⟨(off - wordCount f, l, s, t), h, by omega, rfl⟩
  | .occ _, _, _, _, _ => by simp [stripEntries, StripAt]
  | .read _, _, _, _, _ => by simp [stripEntries, StripAt]
  | .select _, _, _, _, _ => by simp [stripEntries, StripAt]
  | .identity _, _, _, _, _ => by simp [stripEntries, StripAt]
  | .cup _, _, _, _, _ => by simp [stripEntries, StripAt]
  | .cap _, _, _, _, _ => by simp [stripEntries, StripAt]

/-! ## The extra program -/

open Classical in
/-- **The far word and the members of the two halves** of a value in the mirror shape (empty lists otherwise). -/
def mirrorOf (P : DecoProgram) (n : ℕ) (σ : DecoSel R AccTerm) :
    List (ℕ × Bool × Bool × ℕ) × List AccTerm × List AccTerm :=
  if h : StripMirror P n σ then (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose) else ([], [], [])

open Classical in
/-- **A short representative of a term at the unit frames**: a term of size at most `B` with its values in every group
when there is one, the term itself otherwise. -/
def repOf (B : ℕ) (m : AccTerm) : AccTerm :=
  if h : ∃ r : AccTerm, AccTerm.size r ≤ B ∧
      ∀ {G : Type} [Group G] (leaf : ℕ → G), r.eval leaf (fun _ => 1) = m.eval leaf (fun _ => 1)
  then h.choose else m

/-- **The mark of the strip entry `k`**: its far segments, the segment `j` under the decoration `Nat.pair k j`. -/
def markOf (P : DecoProgram) (len : ℕ × Bool → ℕ) (W : NodeW R) (k : ℕ) (e : ℕ × ℕ × (ℕ × Bool) × (ℕ × Bool)) :
    List ((ℕ × Bool × Bool × ℕ) × ℕ) :=
  (mirrorOf P (len e.2.2.2) ((W.2.2.1.lookup e.1).getD (.lit []))).1.zip
    ((List.range (mirrorOf P (len e.2.2.2) ((W.2.2.1.lookup e.1).getD (.lit []))).1.length).map (Nat.pair k))

/-! ## The position theorem for the decorated replay -/

section Deco

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool)

end Deco

end SymPlGH.Record.Direct
