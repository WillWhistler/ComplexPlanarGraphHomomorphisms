module

public import SymPlGH.Paper.SharpCertificate.PadFree
public import SymPlGH.Paper.SharpCertificate.Interfaces

/-!
# The closing pads of the strings can be left out

Seed data whose strings are the stored row strings and the duals of the padded carries, with their vectors, give seed
data with the same grades whose string of degree `j` has at most `2j` letters and whose decoders are the same
(`exists_entranceSeedData_padFree`): this is `ClosingPadsDrop`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.NativeOwner

/-- **The closing pads of the strings can be left out.** -/
theorem closingPadsDrop : ClosingPadsDrop := by
  intro q _ period phasePeriod P₀ R₀ D L T DL DR C E divides twoPower N data hs hc hvf hvt
  obtain ⟨data', hstr, hdd⟩ := exists_entranceSeedData_padFree divides twoPower data hs hc hvf hvt
  refine ⟨data', fun s j h1 _ => ?_, fun s m => ?_⟩
  · rw [hstr]
    exact freeStr_length divides twoPower (E := E) s j h1
  · rw [hdd]

end SymPlGH.Decision.Even.Exist
