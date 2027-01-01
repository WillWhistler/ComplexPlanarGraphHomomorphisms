module

public import SymPlGH.Problem.Ising.IsingAmbientProbePlanar

/-!
# Ordered words of same-component bridge probes

Each probe copy is a separate occurrence attached at the same original host
vertex. The value is the corresponding product of closed probe evaluations
within each common colour component.
-/

@[expose] public section

namespace SymPlGH.IsingAmbient

open PlanarHom.Complexity PlanarHom.GraphComponentCode
open scoped BigOperators

/-- A connected planar occurrence graph with one selected probe root. -/
structure LabelledProbe (b : ℕ) where
  code : MixedCode
  planar : code.PlanarValid b 0
  connected : (support code).Connected
  root : Fin code.vertices

/-- Compile the given ordered copies at a single original host vertex. -/
def attachProbeWord {b : ℕ} (word : List (LabelledProbe b)) (bridge : Fin b)
    (host : ℕ × MixedCode) : MixedCode :=
  word.foldl (fun current probe => attachProbe probe.code probe.root bridge (host.1, current)) host.2

/-- Every attachment preserves the same original root and the planar promise. -/
theorem attachProbeWord_planarValid {b : ℕ} (word : List (LabelledProbe b)) (bridge : Fin b)
    (host : MixedCode) (hostValid : host.PlanarValid b 0) (root : Fin host.vertices) :
    (attachProbeWord word bridge (root.val, host)).PlanarValid b 0 := by
  induction word generalizing host with
  | nil => exact hostValid
  | cons probe rest ih =>
      let next := attachProbe probe.code probe.root bridge (root.val, host)
      let nextRoot : Fin next.vertices := ⟨root.val, root.isLt.trans_le (Nat.le_add_right _ _)⟩
      exact ih next (attachProbe_planarValid probe.code probe.planar probe.root bridge host
        hostValid root) nextRoot

variable {I R : Type} [CommSemiring R] {b : ℕ}

end SymPlGH.IsingAmbient
