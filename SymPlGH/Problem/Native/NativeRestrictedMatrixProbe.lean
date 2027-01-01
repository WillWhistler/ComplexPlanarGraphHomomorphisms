module

public import SymPlGH.Problem.Native.NativeProbePlacement
public import SymPlGH.Problem.Native.NativeSupportedProbePassage
public import SymPlGH.Core.RestrictedMixedProbeCable

/-!
# A literal probe restricted to its occupied matrix host

The host projector is placed alongside the probe identity.
The two-site passage retains the whole supported input, so
its restriction is a native unitary with the same COPY law.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r}
  {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]

/-- A placed passage on a fixed supported host. The unit in
the equation is the uniform unit of the probe code. -/
structure NativeRestrictedProbe (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (host : Fin a → Bool) (probe : Fin b → Bool)
    (K : Matrix (Fin a → Fin l ⊕ Fin r) Y ℂ) (J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ)
    (s : P.field.K) (M : Matrix (Y×D) (D×Y) ℂ) : Prop where
  scaleLive : s ≠ 0
  occupied_iso : Kᴴ*K=1
  placement : ∃ G : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0,
    G.table.map embed = embed s • (orderedProductChart K J * M * (orderedProductChart J K)ᴴ)
  iso : Mᴴ*M=1
  coiso : M*Mᴴ=1
  copyNatural : MatrixPassNatural (successiveCablePassage M M) M (coordinateCopy (C := D))ᴴ
  probeUnit : ∀ u, ∑ v, passageBlock M u v = 1

namespace NativeProbePlacement

variable {R : ResiduePalette P} {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {probe : Fin b → Bool} {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
  (A : NativeProbePlacement R colour embed side probe J)

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour
local notation "H" => physicalPinChart pins
local notation "M" => mixedProbePassage A.passage A.passage

/-- The known native projector on the same occupied current
suffices for an actual restricted probe passage. The scalar is
the original cable scale times the two projector scales. -/
theorem restricted_matrix_probe
    (S : Submodule ℂ ((I×I) → ℂ)) (V : Matrix (I×I) Y ℂ) (iso : Vᴴ*V=1)
    (chart : ∀ v, v ∈ S ↔ ∃ w : Y → ℂ, V *ᵥ w = v)
    (image : (M *ᵥ ·) '' (probeCurrent (D := D) S : Set (D×(I×I) → ℂ)) =
      {v | ∀ u, (fun p => v (p,u)) ∈ S})
    (L : MarkedRectangularOperator R (Fin.append probe host) (Fin.append host probe) 0 0)
    (Q : MarkedRectangularOperator R host host 0 0)
    (s q : P.field.K) (sLive : s ≠ 0) (qLive : q ≠ 0)
    (readL : L.table.map embed = embed s • (orderedProductChart H J * M * (orderedProductChart J H)ᴴ))
    (readQ : Q.table.map embed = embed q • ((H*V)*(H*V)ᴴ)) :
    NativeRestrictedProbe R embed host probe (H*V) J (s*(A.identityScale*q)) (restrictProbePassage V M) := by
  have hIso := physicalPinChart_isometry pins
  have occupied : (H*V)ᴴ*(H*V)=1 := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Hᴴ,hIso,Matrix.one_mul,iso]
  have keeps := mixedProbePassage_restrict_keeps S V chart A.passage A.passage image
  have slide := restrictProbePassage_block_slide V iso M keeps
  have read := table_nativeSupportedProbePassage H J hIso A.chartIso V M slide
    A.identity Q L embed A.identityScale q s A.identityRead readQ readL
  have unitary := (mixedProbePassage_unitary A.passage A.passage A.iso A.coiso A.iso A.coiso).1
  have restrictUnitary := restrictProbePassage_unitary V iso M unitary keeps
  have copy := mixedProbePassage_copyNatural A.passage A.iso A.coiso A.copyNatural A.probeUnit
  have unit := mixedProbePassage_probeUnit A.passage A.passage A.probeUnit
    (passageBlock_columnUnit A.passage A.iso A.hermitian_block A.probeUnit)
  exact ⟨mul_ne_zero sLive (mul_ne_zero A.identityLive qLive),occupied,⟨_,read⟩,
    restrictUnitary.1,restrictUnitary.2,copy.restrict_probe_product V iso keeps,
    restrictProbePassage_probeUnit V iso M unit⟩

end NativeProbePlacement
end SymPlGH.TwoSorted
