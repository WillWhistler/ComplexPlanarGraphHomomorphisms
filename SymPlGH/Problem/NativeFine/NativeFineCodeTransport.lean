module

public import SymPlGH.Problem.NativeFine.NativeFineCodeCable
public import SymPlGH.Problem.Native.NativeNeutralProbeCode
public import SymPlGH.Problem.Marked.MarkedTwoSiteProjectionTransport

/-!
# Transport the maximal fine code through the original probes

The paid endomorphism cable flips the vectorized identity and
the uniform probe unit. A finite-ray trace on the same host
then preserves the maximal code projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] (F : NativeNeutralProbeFamily R V)

local notation "site[" i "]" => (fun _ : Fin 1 => F.shore i)
local notation "host[" i "]" => neutralChannelWord (F.shore i)
local notation "pair[" i "]" => orderedProductChart (F.chart i) (F.chart i)
local notation "embed" => P.field.complexEmbedding

private theorem vectorIdentity_fixed {I : Type} [Fintype I] [DecidableEq I]
    {E : Matrix (I × I) (I × I) ℂ} (D : SplitExpectationModel I E) :
    D.commutantChannel *ᵥ entries (1 : Matrix I I ℂ) = entries (1 : Matrix I I ℂ) := by
  have total : (∑ a, entries (D.codeAtom a)) = entries (1 : Matrix I I ℂ) := by
    funext p
    simpa only [Finset.sum_apply,entries,Matrix.sum_apply] using
      congrArg (fun M : Matrix I I ℂ => M p.1 p.2) D.codeAtom_sum
  rw [← total,Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun a _ => D.commutantChannel_fixes_atom a

private theorem zero_append (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

/-- The genuine endomorphism cable preserves the common fine
code at the same occupied chart on both sides. -/
theorem NativeNeutralProbeFamily.endomorphismPassage_transports_code
    (probe carrier : Z) {E : Matrix (V carrier × V carrier) (V carrier × V carrier) ℂ}
    (D : SplitExpectationModel (V carrier) E)
    (code : D.commutantChannel ∈ R.currentCodeMapBank host[carrier] host[carrier] 0 0
      pair[carrier] pair[carrier])
    (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, embed (P.block a b ^ (M.period-1)) = star (embed (P.block a b)))
    (left : ∀ i a, embed (P.leftFields.get (M.leftLabel i) a) = star (embed (P.leftFields.get i a)))
    (right : ∀ i b, embed (P.rightFields.get (M.rightLabel i) b) = star (embed (P.rightFields.get i b)))
    (mate : P.field.K →+* P.field.K) (keep : ∀ a, embed (mate a) = star (embed a))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host[carrier] host[carrier])).Finite) :
    let A := (F.exchange probe carrier).exchange
    let T := mixedProbePassage A A
    T * ((1 : Matrix (V probe) (V probe) ℂ) ⊗ₖ D.commutantChannel) =
      (D.commutantChannel ⊗ₖ (1 : Matrix (V probe) (V probe) ℂ)) * T := by
  intro A T
  let X := F.exchange probe carrier
  let η := entries (1 : Matrix (V carrier) (V carrier) ℂ)
  let ε : V probe → ℂ := 1
  have hη : η ≠ 0 := by
    intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty (V carrier))
    have dead := congrFun h (a,a)
    simp only [η,entries,Matrix.one_apply_eq,Pi.zero_apply,one_ne_zero] at dead
  have hε : ε ≠ 0 := by
    intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty (V probe))
    have dead := congrFun h a
    simp only [ε,Pi.one_apply,Pi.zero_apply,one_ne_zero] at dead
  have pairIso := orderedProductChart_isometry _ _ (F.isometry carrier) (F.isometry carrier)
  have passIso := (mixedProbePassage_unitary A A X.iso X.coiso X.iso X.coiso).1
  obtain ⟨hostFlip,probeFlip⟩ := F.endomorphismPassage_flips probe carrier
  exact R.commutes_projection_of_finiteTwoSiteRays (F.chart probe) pair[carrier] (F.isometry probe)
    pairIso D.commutantChannel T passIso D.commutantChannel_hermitian D.commutantChannel_idempotent
    η ε hη hε (vectorIdentity_fixed D) hostFlip probeFlip code (F.wire probe)
    (by simpa only [zero_append] using F.paid_endomorphismPassage probe carrier)
    M mate keep edge left right finite

end SymPlGH.TwoSorted
