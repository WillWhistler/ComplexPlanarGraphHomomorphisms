module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelTrace

/-!
# The leaf letters of the letters of the diagram of the entrance are kept by every join

With the leaf letters as labels (`tracePL`, `legMk`), every join of the diagram of the entrance with forms keeps the
labels (`entrance_join_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

/-- **The label of a letter of the diagram of the entrance**: its leaf letter. -/
abbrev ewfLab (Cat : PlusCatalogue P) (K : RecordKit) : WPos → Option (ℕ × ℕ) :=
  entLab Cat K (tracePL Cat (entranceWithForms C x wt ops B banks).program)
    (legMk Cat (entranceWithForms C x wt ops B banks)) none (entranceWithForms C x wt ops B banks)

/-- A dual node of a program of leaves and duals refers to an earlier node. -/
theorem dual_lt_of_leaves {ws : WordProgram} (hP : ProgramOfLeaves ws) {q qd : ℕ}
    (h : ws.getD qd .empty = .dual q) : q < qd ∧ qd < ws.length := by
  have hqd : qd < ws.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h
    cases h
  rw [List.getD_eq_getElem _ _ hqd] at h
  rcases hP qd hqd with ⟨a, b, hab⟩ | ⟨q', hq', hd⟩
  · rw [hab] at h; cases h
  · rw [hd] at h; cases h; exact ⟨hq', hqd⟩

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat)
include hC hcov hF

/-- **Every join of the diagram of the entrance keeps the leaf letters.** -/
theorem entrance_join_trace :
    ∀ a b, Record.WJoin Cat K (entranceWithForms C x wt ops B banks) a b →
      ewfLab C x wt ops B banks Cat K a = ewfLab C x wt ops B banks Cat K b := by
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward (entranceWithForms C x wt ops B banks).program := backward_of_leaves _ hP
  have hinj := flatAddr_inj hF hb
  have hws : (entranceWithForms C x wt ops B banks).program = (entranceBase C x wt K banks).program :=
    ewf_program C x wt ops B banks (K := K)
  refine entrance_join C x wt ops B banks hC (by rw [← hws]; exact dualSymm_trace _) (fun q qd h => ?_) hcov
    (mkBox_trace hinj) (slot_trace C x wt ops B banks hF)
  rw [← hws] at h ⊢
  obtain ⟨hq, hqd⟩ := dual_lt_of_leaves hP h
  exact capLabels_dual hinj hq hqd h

end SymPlGH.Paper.Section14Record
