module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceFormsRun
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStarts
public import SymPlGH.Paper.Section14RecordPlusRunsInvW
public import SymPlGH.Paper.Section14RecordPlusRunInv

/-!
# The invariant of the expansion at the entrance (Lemma 14.21, proof of Lemma 14.23)

The runs of the diagram of the entrance with forms give the fields `codes`, `arcs`, `ribbons` and `leafWires` of
`PlusRunInvW` (`entrance_runFields`), every auxiliary run starts once (`entrance_starts`) and no shared
leaf has an occurrence (`entrance_sharedNoOcc`); with the chains of the occurrences of the nodes, the runs of the
entrance hold (`entranceWithForms_plusRunInvW`), and with its coverage and the runs of its stored forms
(`entranceWithForms_formsRun`) the invariant of the expansion holds at the entrance (`entranceWithForms_plusInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

variable (hC : EntranceClassWires C) (hcov : Record.Covered Cat K (entranceWithForms C x wt ops B banks))
  (hF : Cat.FlatCat) (hR : Cat.FlatReach)
include hC hcov hF hR

/-- **The runs of the entrance** (`PlusRunInvW` at the entrance with forms), with the chains of its occurrences. -/
theorem entranceWithForms_plusRunInvW (hch : Record.WRibbonsChain Cat K (entranceWithForms C x wt ops B banks)) :
    PlusRunInvW Cat K (entranceWithForms C x wt ops B banks) := by
  obtain ⟨hcodes, harcs, hrib, hleaf⟩ := entrance_runFields C x wt ops B banks hC hcov hF hR
  exact ⟨hcodes, harcs, entrance_starts C x wt ops B banks hC hcov hF,
    entrance_sharedNoOcc C x wt ops B banks hC hcov hF hR, hch, hrib, hleaf⟩

/-- **The invariant of the expansion at the entrance** (Lemma 14.21, proof of Lemma 14.23). -/
theorem entranceWithForms_plusInv (hch : Record.WRibbonsChain Cat K (entranceWithForms C x wt ops B banks))
    (hforms : Record.FormsRun Cat K (entranceWithForms C x wt ops B banks)) :
    PlusInv Cat K (entranceWithForms C x wt ops B banks) :=
  ⟨entranceWithForms_plusRunInvW C x wt ops B banks hC hcov hF hR hch, hcov, hforms⟩

end SymPlGH.Paper.Section14Record
