module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordEval
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedStep

/-!
# The records are pin evaluations: the hypothesis of the resolution step

Theorem 15.22 (`f(z) conj f(z′) = Tr(b b^* r_z a a^* r_{z′})`) and Theorem 15.22:
`Resolved.HypMember` is `Resolved.record_mul_conj_eq_eval`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

/-- **The records times a fixed conjugate record are pin evaluations** (for Theorem 15.22). -/
theorem hypMember : HypMember :=
  fun K hres hpin spinors hsp c0 x z₀ => record_mul_conj_eq_eval K hres hpin spinors hsp c0 x z₀

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
