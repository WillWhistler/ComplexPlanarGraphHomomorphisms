module

public import SymPlGH.Paper.Section14RecordPlusEntryTupleKinds
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingKinds

/-!
# The kinds of the coordinates at the lifts of a closed expansion (Section 14.10, Lemma 14.47; Lemma 14.37)

At a closed expansion of an expression, a coordinate of a reader variable whose kind (`coordKind`, at increasing
coordinates of the variables) is a reader has that reader as its kind at the lifts of the expansion, at the coordinate
of the variable in the expansion (`coordKind_liftKind`); a typed letter of the leaf of a reader variable is the reader of the kind at the lifts of
its coordinate (`leafEntry_eq_of_liftKind`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A reader kind of a coordinate is the kind at the lifts of the coordinate of its variable** in a closed
expansion. -/
theorem coordKind_liftKind {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (a₀ : Fin R₀.letters) {psC : List ℕ}
    (hps : psC.Pairwise (· < ·)) (hlen : psC.length = (CExpr.varKinds c).length) {v : ℕ} (hv : v < nVars c)
    {b : Fin RT.letters} (hk : coordKind T (outPC T X ws) a₀ c psC (psC.getD v 0) = .reader b) :
    (T.liftKinds 1 e).getD (ps.getD v 0) .unit = .reader b := by
  have hkv := varKinds_eq_offsets T X ws c
  have hvl : v < (CExpr.liftOffsets T X ws c).length := by
    rw [← List.length_map (f := Prod.fst), ← hkv]; exact hv
  have hvC : v < psC.length := by rw [hlen]; exact hv
  obtain ⟨⟨o, π⟩, hx⟩ : ∃ x, (CExpr.liftOffsets T X ws c)[v]? = some x := ⟨_, List.getElem?_eq_getElem hvl⟩
  have hko : (CExpr.varKinds c)[v]? = some o := by rw [hkv, List.getElem?_map, hx]; rfl
  cases o with
  | none =>
      exfalso
      have hnd : psC.Nodup := hps.imp (fun h => Nat.ne_of_lt h)
      have hg : psC.getD v 0 = psC[v] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvC]
      have hi : psC.idxOf (psC.getD v 0) = v := by rw [hg]; exact List.get_idxOf hnd ⟨v, hvC⟩
      unfold coordKind at hk
      rw [hi, if_pos hvC, hko] at hk
      cases hk
  | some a =>
      have h1 := coordKind_getD T (outPC T X ws) a₀ c psC hps (v, 0) hvC hko
      have hl : (varLifts T (outPC T X ws) 1 c)[v]? = some (some (π * 1)) := by
        rw [varLifts_eq_offsets T X ws c 1, List.getElem?_map, hx]; rfl
      have hst : varStart T (outPC T X ws) a₀ c (v, 0) = (π * 1, a) := by
        unfold varStart
        simp only [hko, hl]
      rw [hk, hst, mul_one] at h1
      rw [liftKind_var_of_offset T X ws hE hx, ← h1]

/-- **A typed letter of the leaf of a reader variable is the reader of the kind at the lifts of its coordinate** in a
closed expansion. -/
theorem leafEntry_eq_of_liftKind {c : CExpr R₀.signature} {e : OExpr R₀.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps)) (inProgram : CExpr R₀.signature → H) {x₀ : ℕ × ℕ} {v : ℕ}
    {a : Fin RT.letters} (hv : (x₀, v) ∈ varLetters c 0 0)
    (hle : LeafEntry T inProgram (outPC T X ws) X ws 1 c 0 x₀ a) {b : Fin RT.letters}
    (hk : (T.liftKinds 1 e).getD (ps.getD v 0) .unit = .reader b) : a = b := by
  obtain ⟨a', l, h1, h2, rfl⟩ := leafEntry_varLifts T inProgram (outPC T X ws) X ws c 1 0 0 x₀ v a hv hle
  rw [Nat.sub_zero] at h1 h2
  have hkv := varKinds_eq_offsets T X ws c
  have hvl : v < (CExpr.liftOffsets T X ws c).length := by
    rw [← List.length_map (f := Prod.fst), ← hkv]
    exact (List.getElem?_eq_some_iff.mp h1).1
  obtain ⟨⟨o, π⟩, hx⟩ : ∃ x, (CExpr.liftOffsets T X ws c)[v]? = some x := ⟨_, List.getElem?_eq_getElem hvl⟩
  have ho : o = some a' := by
    have := h1
    rw [hkv, List.getElem?_map, hx] at this
    simpa using this
  subst ho
  have hl : l = π * 1 := by
    have := h2
    rw [varLifts_eq_offsets T X ws c 1, List.getElem?_map, hx] at this
    simpa using this.symm
  rw [liftKind_var_of_offset T X ws hE hx] at hk
  rw [hl, mul_one]
  exact LabShape.reader.inj hk

end SymPlGH.Paper.Section14Record
