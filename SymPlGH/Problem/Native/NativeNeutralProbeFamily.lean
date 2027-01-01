module

public import SymPlGH.Problem.Native.NativeExchangeBraid

/-!
# A family of placed neutral probes

One chart, identity and COPY are shared by all passages involving
each probe. The same paid comparison proves the braid relation for
every ordered triple of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r}

local notation "site[" s "]" => (fun _ : Fin 1 => (s : Bool))

/-- A family of placed neutral probes. -/
structure NativeNeutralProbeFamily (R : ResiduePalette P) {ι : Type}
    (V : ι → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] where
  shore : ι → Bool
  chart : (i : ι) → Matrix (Fin 1 → Fin l ⊕ Fin r) (V i) ℂ
  isometry : ∀ i, (chart i)ᴴ * chart i = 1
  wire : ∀ i, (1 : Matrix (V i) (V i) ℂ) ∈ R.currentCodeMapBank site[shore i] site[shore i] 0 0
    (chart i) (chart i)
  copy : ∀ i, (coordinateCopy (C := V i)) ∈ R.currentCodeMapBank site[shore i]
    (Fin.append site[shore i] site[shore i]) 0 (Fin.append 0 0) (chart i) (orderedProductChart (chart i) (chart i))
  exchange : ∀ i j, NativeProbeExchange R P.field.complexEmbedding site[shore i] site[shore j] (chart i) (chart j)

namespace NativeNeutralProbeFamily

variable {R : ResiduePalette P} {ι : Type} {V : ι → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (F : NativeNeutralProbeFamily R V)

local notation "emb" => P.field.complexEmbedding

/-- The pairwise placed exchanges form a half-braid on any
three carriers, including repeated probes. -/
theorem half_braid (i j k : ι) (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ t, emb (conj t) = star (emb t))
    (finite : ∀ {n : ℕ} (w : Fin n → Bool), (ResidueBoundaryGadget.rays R w).Finite) :
    ProbeHalfBraid (F.exchange i j).exchange (F.exchange i k).exchange (F.exchange j k).exchange :=
  (F.exchange i j).probeHalfBraid_of_finiteRays (F.exchange i k) (F.exchange j k)
    (F.isometry i) (F.isometry j) (F.isometry k) (F.copy i) (F.copy j)
    (F.wire i) (F.wire j) (F.wire k) M edge left right conj keep (finite _)

end NativeNeutralProbeFamily

end SymPlGH.TwoSorted
