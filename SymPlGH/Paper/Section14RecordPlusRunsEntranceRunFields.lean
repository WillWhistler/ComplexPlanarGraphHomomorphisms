module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceEndCount

/-!
# The runs of the diagram of the entrance: arcs, ribbons and leaf wires

With the leaf letters as labels, the diagram of the entrance with forms has labels kept by every join, every letter on
the run of an end, every end on a run with a second end and no label on three ends (`entrance_runLabels`); so every
letter lies on an arc, the occurrences of a letter of a node lie on one run, and two leaf letters on one run are the same
(`entrance_runFields`), the fields `codes`, `arcs`, `ribbons` and `leafWires` of `PlusRunInvW`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat)
include hC hcov hF

/-- **The leaf letters of the diagram of the entrance are labels of its runs.** -/
theorem entrance_runLabels :
    RunLabels Cat K (entranceWithForms C x wt ops B banks) (ewfLab C x wt ops B banks Cat K) :=
  ⟨entrance_join_trace C x wt ops B banks hC hcov hF, entrance_cover C x wt ops B banks Cat hC hcov,
    entrance_pair C x wt ops B banks Cat hC hcov, entrance_count C x wt ops B banks hC hcov hF⟩

variable (hR : Cat.FlatReach)
include hR

/-- **The runs of the diagram of the entrance**: the fields `codes`, `arcs`, `ribbons` and `leafWires` of `PlusRunInvW`. -/
theorem entrance_runFields :
    (∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
        (Record.faceContent (entranceWithForms C x wt ops B banks) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (entranceWithForms C x wt ops B banks)
        (Record.faceContent (entranceWithForms C x wt ops B banks) f')) →
      f < (entranceWithForms C x wt ops B banks).faces.length →
      f' < (entranceWithForms C x wt ops B banks).faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e') ∧
    (∀ x', Record.WLetter Cat K (entranceWithForms C x wt ops B banks) x' → ∃ a b, a ≠ b ∧
      Record.WEnd Cat K (entranceWithForms C x wt ops B banks) a ∧ Record.WEnd Cat K (entranceWithForms C x wt ops B banks) b ∧
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) x' a ∧
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) x' b ∧
      ∀ c, Record.WEnd Cat K (entranceWithForms C x wt ops B banks) c →
        Record.WLinked Cat K (entranceWithForms C x wt ops B banks) x' c → c = a ∨ c = b) ∧
    (∀ q < (entranceWithForms C x wt ops B banks).program.length,
      ¬ Record.SharedLeaf K (entranceWithForms C x wt ops B banks) q → ∀ p x' y,
      Record.WOcc Cat K (entranceWithForms C x wt ops B banks) q p x' →
      Record.WOcc Cat K (entranceWithForms C x wt ops B banks) q p y →
      Record.WLinked Cat K (entranceWithForms C x wt ops B banks) x' y) ∧
    (∀ q < (entranceWithForms C x wt ops B banks).program.length,
      ∀ q' < (entranceWithForms C x wt ops B banks).program.length,
      (∃ c o, (entranceWithForms C x wt ops B banks).program.getD q .empty = .letter c o) →
      (∃ c o, (entranceWithForms C x wt ops B banks).program.getD q' .empty = .letter c o) →
      ¬ Record.SharedLeaf K (entranceWithForms C x wt ops B banks) q →
      ¬ Record.SharedLeaf K (entranceWithForms C x wt ops B banks) q' →
      ∀ p p' x' y, Record.WOcc Cat K (entranceWithForms C x wt ops B banks) q p x' →
        Record.WOcc Cat K (entranceWithForms C x wt ops B banks) q' p' y →
        Record.WLinked Cat K (entranceWithForms C x wt ops B banks) x' y → q = q' ∧ p = p') := by
  have h := entrance_runLabels C x wt ops B banks hC hcov hF
  have ho := entrance_occLabels C x wt ops B banks hC hcov hF hR
  exact ⟨entrance_codes C x wt ops B banks hC hcov, fun x' hx => h.ends hx, ribbons_of_labels h ho,
    leafWires_of_labels h ho⟩

end SymPlGH.Paper.Section14Record
