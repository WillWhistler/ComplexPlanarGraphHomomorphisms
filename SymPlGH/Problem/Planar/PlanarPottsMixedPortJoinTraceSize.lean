module

public import SymPlGH.Problem.Planar.PlanarPottsMixedPortJoinNumeric
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Source-paid size of a mixed-join numeric fold

Mixed joins preserve the dart carrier even while a stage is
disconnected. Each stage therefore has two rows of the original length,
with every entry bounded by that length. The capped fold's bound is
computed from the physical framed input packet.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev PlanarPottsMixedPortJoinTraceSize.N := natBitEncoding
open PlanarPottsMixedPortJoinTraceSize
abbrev PlanarPottsMixedPortJoinTraceSize.NL := listBitEncoding N
abbrev PlanarPottsMixedPortJoinTraceSize.Rows := prodBitEncoding NL NL
abbrev PlanarPottsMixedPortJoinTraceSize.Sites := prodBitEncoding N N
abbrev PlanarPottsMixedPortJoinTraceSize.Source := prodBitEncoding Rows (listBitEncoding Sites)

/-- The framed size of the raw Potts tables of a code with `n` darts is at most `6 n (n + 1) + 7`. -/
theorem rawPottsTables_fixed_framedSize_le
    (code : SymPlGH.Source.MapCode) :
    Rows.size (rawPottsTables code) ≤
      6 * code.dartCount * (code.dartCount + 1) + 7 := by
  let n := code.dartCount
  have hrotation (value : ℕ)
      (hmem : value ∈ (rawPottsTables code).1) :
      N.size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.rotation dart).val
    omega
  have hpairing (value : ℕ)
      (hmem : value ∈ (rawPottsTables code).2) :
      N.size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.pairing dart).val
    omega
  have hr := listBitEncoding_size_le N
    (rawPottsTables code).1 n hrotation
  have hp := listBitEncoding_size_le N
    (rawPottsTables code).2 n hpairing
  have hrLen : (rawPottsTables code).1.length = n := by
    simp [rawPottsTables, n]
  have hpLen : (rawPottsTables code).2.length = n := by
    simp [rawPottsTables, n]
  rw [hrLen] at hr
  rw [hpLen] at hp
  simpa only [prodBitEncoding_size] using
    (show 2 * NL.size (rawPottsTables code).1 + 1 +
        NL.size (rawPottsTables code).2 ≤
        6 * n * (n + 1) + 7 by nlinarith)

end SymPlGH.Problem.Potts
