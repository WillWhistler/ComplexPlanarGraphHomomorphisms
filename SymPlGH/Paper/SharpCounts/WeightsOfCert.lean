module

public import SymPlGH.Paper.SharpCounts.NWeights
public import SymPlGH.Decision.Branch.CycCode
public import SymPlGH.Decision.Branch.PrimFullComplete

/-!
# The listed pairs of a certificate with normalized moments

At a certificate whose listed two-power parts of the moments are lists of exactly `n` exponents below `2^t`, the
generators of each shore are normalized at their nonzero patterns, so the listed pairs of each shore of its cyclic
datum are pairwise different and normalized at their nonzero patterns (`satGood_shorePairs`), and the nonzero
listed pairs of a shore number at most the nonzero weights of that shore (`length_filter_le_shoreWeights`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Branch

/-- **The listed pairs of the shores of a certificate with normalized moments are pairwise different and
normalized** at their nonzero patterns. -/
theorem satGood_shorePairs {w : PrimCert}
    (hmom : ∀ k j f, (w.moments.getD k []).getD j none = some f → f.length = w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t)
    (sh : Bool) :
    SatGood (gradeMod w.couponExponent w.period w.t) (2 ^ w.t) w.n
      (shorePairs (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) sh) := by
  have hG := gradeMod_pos w.couponExponent w.period w.t
  have key : ∀ k, ∀ g ∈ shoreGens (gradeMod w.couponExponent w.period w.t) w.period (w.moments.getD k []),
      patZero g.2 = false → NormalPair (gradeMod w.couponExponent w.period w.t) (2 ^ w.t) w.n g := by
    intro k g hg hz
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hg
    rcases hf : (w.moments.getD k []).getD j none with _ | f
    · simp only [hf, Option.getD_none] at hz
      exact absurd hz (by decide)
    · obtain ⟨hl, hv⟩ := hmom k j f hf
      refine ⟨Nat.mod_lt _ hG, by simp only [Option.getD_some]; exact hl, fun x e he => ?_⟩
      simp only [Option.getD_some] at he
      exact hv e (mem_of_getD_eq_some he)
  cases sh
  · exact saturate_nodup_normal hG (Nat.two_pow_pos _) (key 0)
  · exact saturate_nodup_normal hG (Nat.two_pow_pos _) (key 1)

/-- **The nonzero listed pairs of a shore of a certificate with normalized moments number at most the nonzero
weights of the shore.** -/
theorem length_filter_le_shoreWeights {w : PrimCert}
    (hmom : ∀ k j f, (w.moments.getD k []).getD j none = some f → f.length = w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t)
    (sh : Bool) :
    ((shorePairs (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) sh).filter
        fun e => !patZero e.2).length ≤
      (shoreWeights w.t w.n (shorePairs (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) sh)).card :=
  length_filter_le_card_shoreWeights (satGood_shorePairs hmom sh).1 (satGood_shorePairs hmom sh).2

end SymPlGH.Decision.Even.Cert
