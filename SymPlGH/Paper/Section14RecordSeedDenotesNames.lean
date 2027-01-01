module

public import SymPlGH.Paper.Section14RecordSeedDenotesTrees
public import SymPlGH.Paper.Section14RecordEntranceFaces

/-!
# The naming of the legs of the entrance names them as in the seed state (Lemma 14.21)

With the class wires of the kit of one letter each (`EntranceTreeKit`), the naming `entNaming` of the legs of the
record of `D₀` names the readout legs and the two sides of every crossing as the seed state does (`entNaming_names`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable {C : EntranceCodes} {x : Input D} {wt : PublicExteriorSite (seedGraph x) → ℕ}
variable {Kt : OpenKit} {EK : EntKit Kt} {vcp : PublicExteriorSite (seedGraph x) → VCoupon}

attribute [local irreducible] halfDegree siteBlacks

/-- **The naming of the entrance names the legs as the seed state does.** -/
theorem entNaming_names (hT : EntranceTreeKit C x wt EK vcp) : EntranceNames x (entNaming x EK vcp) := by
  intro v
  refine ⟨fun i => ?_, fun j h1 h2 i => ⟨?_, ?_⟩⟩
  · have e := entNaming_at x EK vcp v (j := 0) (by unfold nodesPerSite; omega) readSide i
    rw [Nat.add_zero] at e
    rw [e]
    simp [nameAt]
  · rw [entNaming_at x EK vcp v (by unfold nodesPerSite; omega)]
    simp [nameAt, readSide, nearSide]
  · rw [entNaming_at x EK vcp v (by unfold nodesPerSite; omega)]
    simp only [nameAt, readSide, nearSide, farSide]
    rw [hT.str_eq v j h1 h2.le]
    simp

end Instance

end SymPlGH.Paper.Section14Record
