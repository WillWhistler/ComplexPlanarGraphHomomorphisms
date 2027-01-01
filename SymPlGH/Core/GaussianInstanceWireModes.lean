module

public import SymPlGH.Core.KoszulMaskSign
public import SymPlGH.Core.GaussianRegularChartLaws
public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalCupModeMask
public import SymPlGH.Core.PortOrder

/-!
# Physical Fock modes of numbered edges

A supplied wire sort gives a fixed number of Fock modes on each edge.
The dependent finite sum orders these modes first by edge and then by
mode number. Each such wire mode has two physical endpoint positions.
For an actual edge assignment, both positions have the same Fock bit;
the positions with bit zero form a canonical selected-cup mask.

This order is used to compare vertex-local chart indices with the
edge indices of a numeric Gaussian packet.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

/-- An edge together with one of the modes of its fixed wire sort. -/
abbrev InstanceWireMode
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount) :=
  Σ edge : Fin e, Fin (B.modeCount (wireSort edge))

/-- The number of physical wire-mode pairs. -/
def instanceWireModeCount
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount) : ℕ :=
  ∑ edge : Fin e, B.modeCount (wireSort edge)

/-- The finite dependent-sum order is edge-major, then mode-major. -/
noncomputable def instanceWireModeOrder
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount) :
    Fin (instanceWireModeCount B wireSort) ≃
      InstanceWireMode B wireSort :=
  finSigmaFinEquiv.symm

/-- The wire mode underlying either endpoint of a physical mode pair. -/
noncomputable def physicalInstanceWireMode
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount)
    (mode : Fin (2 * instanceWireModeCount B wireSort)) :
    InstanceWireMode B wireSort :=
  instanceWireModeOrder B wireSort (canonicalPairIndex mode)

/-- The first mode of a pair is the ordered wire mode of the pair. -/
@[simp] theorem physicalInstanceWireMode_first
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount)
    (pair : Fin (instanceWireModeCount B wireSort)) :
    physicalInstanceWireMode B wireSort
        (blockFirst pair) =
      instanceWireModeOrder B wireSort pair := by
  simp [physicalInstanceWireMode,
    canonicalPairIndex_blockFirst]

/-- The second mode of a pair is the ordered wire mode of the pair. -/
@[simp] theorem physicalInstanceWireMode_second
    {d : ℕ} {Γ : Grading d}
    (B : CommonFockBases Γ)
    {e : ℕ} (wireSort : Fin e → Fin Γ.sortCount)
    (pair : Fin (instanceWireModeCount B wireSort)) :
    physicalInstanceWireMode B wireSort
        (blockSecond pair) =
      instanceWireModeOrder B wireSort pair := by
  simp [physicalInstanceWireMode,
    canonicalPairIndex_blockSecond]

end SymPlGH.Core.Gaussian
