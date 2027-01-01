module

public import SymPlGH.Problem.Ising.IsingAmbientProbeWord
public import PlanarHom.FixedVectorMachines

/-!
# Costed printing of fixed labelled probe words

Each word is a fixed ordered list of probes. One query appends all
its occurrences at the original vertex zero. A batch applies each
word to the same host.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity

/-- The generic probe writer specialized to a fixed host vertex number. -/
theorem fp_attachProbeAtRoot {b : ℕ} (probe : MixedCode) (probeRoot : Fin probe.vertices)
    (bridge : Fin b) (root : ℕ) :
    FP MixedCode.encoding MixedCode.encoding
      (fun host => attachProbe probe probeRoot bridge (root, host)) :=
  ((fp_const MixedCode.encoding BitEncoding.nat root).pair (fp_id MixedCode.encoding)).comp
    (fp_attachProbe probe probeRoot bridge)

/-- Composing the writers for a fixed word prints its successive attachments
at the same original numeric root. -/
theorem fp_attachProbeWord {b : ℕ} (word : List (LabelledProbe b))
    (bridge : Fin b) (root : ℕ) :
    FP MixedCode.encoding MixedCode.encoding (fun host => attachProbeWord word bridge (root, host)) := by
  induction word with
  | nil => exact fp_id MixedCode.encoding
  | cons probe rest ih => exact (fp_attachProbeAtRoot probe.code probe.root bridge root).comp ih

end SymPlGH.IsingAmbient
