module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormSegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormStepInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivStub

/-!
# The steps of the normal form keep the invariant of the expansion (Lemma 14.8, Lemma 14.23)

The normal form of the merged tree after the contraction makes at most one step (`M2Run.m2St_cases`): without a
piece it removes the two sides of the crossing `K₀`, which were not written, and the contraction with its cups has the
items of the contraction before it (`m2_nil_sameItems`); over a leg that ends nowhere it removes `K₀` with its two
sides, the record before the removal being the contraction before the normal form (`m2_dead_stubAt`,
`m2Subdiv_stubSides`); it merges `K₀` with a crossing or absorbs it into a readout leaf (`m2_merge_plusInv`,
`m2_absorb_plusInv`), or keeps it (`m2_keep_sameItems`). So the steps keep the invariant of the expansion
(`m2NormPlus`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

theorem pieceNodes_ne_nil (ws : WordProgram) {ps : List (ℕ × Bool)} (h : ps ≠ []) : pieceNodes ws ps ≠ [] := by
  cases ps with
  | nil => exact absurd rfl h
  | cons x ps => simp [pieceNodes]

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The steps of the normal form keep the invariant of the expansion.** -/
theorem m2NormPlus : M2NormPlus Cat Kt K letters decs PM ops := by
  intro Dt _ _ st r nm d facts hF hCat hNew hK rs r₁ hs h₁ hC₁ hP
  have facts' := facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨-, -, -, -, -, -, -, hkb, hwy, hdd, hct, hca⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htxv, htx'v, -⟩ := m2RotView_parts ops facts
  obtain ⟨hold, hmoved, -, hk₂⟩ := m2RotView_fresh ops facts
  have hna := m2RotView_na ops facts
  set V := r.m2RotView ops d with hV
  have hvx : (V.m2Tx d).VertexNormal := by rw [htxv]; exact R.m2Tx_vnormal hu hI.toCore
  have hvx' : (V.m2Tx' d).VertexNormal := by rw [htx'v]; exact R.m2Tx'_vnormal hu hI.toCore
  rw [← hdd, ← hkb, ← hwy, ← hct, ← hca]
  by_cases hps : intervalPieces (V.m2Fz d) = []
  · have hdead : V.m2Dead d = false := by
      unfold Record.m2Dead Record.m2Pn
      rw [hps]; simp [pieceNodes]
    refine ⟨fun _ => plusInv_sameItems Cat K (m2_nil_sameItems hs h₁ hps hvx hvx' hold hmoved hna) hP,
      fun h => absurd h (by rw [hdead]; simp)⟩
  · have hps' : intervalPieces (r.m2Fz d) ≠ [] := by rw [← hfz]; exact hps
    match htx : r.m2Tx d with
    | .equality .nil =>
      have htx₁ : V.m2Tx d = .equality .nil := htxv.trans htx
      have hdead : V.m2Dead d = true := by
        unfold Record.m2Dead
        rw [htx₁]
        simp only [RTree.isEmptyEquality, Bool.true_and, decide_eq_true_eq]
        exact pieceNodes_ne_nil _ hps
      refine ⟨fun h => absurd h (by rw [hdead]; simp), fun _ => ⟨rs, ?_, ?_, hP⟩⟩
      · exact m2_dead_stubAt hs h₁ hps htx₁ hvx' hk₂ hold hmoved
      · exact m2Subdiv_stubSides Kt K letters decs PM ops facts hdead hs
    | .crossing k₂ p₂ inv₂ c₂ =>
      have htx₁ : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂ := htxv.trans htx
      have hdead : V.m2Dead d = false := by
        unfold Record.m2Dead; rw [htx₁]; simp [RTree.isEmptyEquality]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hdead]; simp)⟩
      exact m2_merge_plusInv Cat K hF hs h₁ hps htx₁ hvx hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_mergeSegs ops facts hs hps htx) hP
    | .readout kr k z dd =>
      have htx₁ : V.m2Tx d = .readout kr k z dd := htxv.trans htx
      have hdead : V.m2Dead d = false := by
        unfold Record.m2Dead; rw [htx₁]; simp [RTree.isEmptyEquality]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hdead]; simp)⟩
      exact m2_absorb_plusInv Cat K hF hs h₁ hps htx₁ hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_absorbSegs ops facts hs hps htx) hP
    | .equality (.cons t rest) =>
      have htx₁ : V.m2Tx d = .equality (.cons t rest) := htxv.trans htx
      have hdead : V.m2Dead d = false := by
        unfold Record.m2Dead; rw [htx₁]; simp [RTree.isEmptyEquality]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hdead]; simp)⟩
      exact plusInv_sameItems Cat K (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl)) hP
    | .corner c =>
      have htx₁ : V.m2Tx d = .corner c := htxv.trans htx
      have hdead : V.m2Dead d = false := by
        unfold Record.m2Dead; rw [htx₁]; simp [RTree.isEmptyEquality]
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hdead]; simp)⟩
      exact plusInv_sameItems Cat K (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl)) hP

end SymPlGH.Paper.Section14Record
