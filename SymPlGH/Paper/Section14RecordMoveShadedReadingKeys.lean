module

public import SymPlGH.Paper.Section14RecordMoveShadedInvKeyed

/-!
# The keys of the merged reading before the normal forms (proof of Lemma 14.23)

The items of the merged reading before the normal forms have distinct keys and sides (`Record.sb_reading₀_keySide_nodup`):
they are, up to order, the items of the new entries of the merged face, re-keyed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The items of the merged reading before the normal forms have distinct keys and sides.** -/
theorem sb_reading₀_keySide_nodup (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hd : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x) :
    ((r.sbReading₀ d).map RItem.keySide).Nodup := by
  have hn := sb_rr_nodup hI h hFS hd hFd hRR
  have hp : (r.sbReading₀ d).Perm ((sbB r d).map (r.sbRR d)) := by
    unfold Record.sbReading₀ Record.faceReading sbB
    rw [List.map_flatten]
    exact (List.reverse_perm _).flatten
  refine (hp.map _).nodup_iff.mpr ?_
  rw [List.map_append, List.map_append] at hn
  exact (List.nodup_append.mp hn).2.1

end Record

end SymPlGH.Paper.Section14Record
