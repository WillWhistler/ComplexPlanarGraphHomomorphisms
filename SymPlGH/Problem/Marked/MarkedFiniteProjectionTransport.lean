module

public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedChargedRightRangeMarginal
public import SymPlGH.Core.TwoCurrentChartRestriction

/-!
# Finite-ray transport of a paid neutral projection

Trace the original probe out of the transported projection. The
two transparent units identify the output projection with the input
one. The marked contour for the finite ray test is the host cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P) {side : Bool}
  {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] [Nonempty D]
  {K : Matrix (Fin 1 → Fin l ⊕ Fin r) X ℂ} {J : Matrix (Fin 1 → Fin l ⊕ Fin r) D ℂ}

local notation "read" => P.field.complexEmbedding
local notation "host" => (fun _ : Fin 1 => side)
local notation "probe" => (fun _ : Fin 1 => true)
local notation "curr[" g "]" => (fun _ : Fin 1 => (g : R.PortCurrent))
local notation "tvec[" u "," v "]" => (fun i => u (Prod.fst i) * v (Prod.snd i))

/-- Both transparent units and the finite marginal powers force
the original passage to preserve the paid host projection. -/
theorem commutes_projection_of_finiteMarkedRays (grade : R.PortCurrent)
    (kIso : Kᴴ * K = 1) (jIso : Jᴴ * J = 1)
    (Q : Matrix X X ℂ) (T : Matrix (X × D) (D × X) ℂ)
    (iso : Tᴴ * T = 1) (adj : Q.IsHermitian) (projector : IsIdempotentElem Q)
    (η : X → ℂ) (ε : D → ℂ) (ηLive : η ≠ 0) (εLive : ε ≠ 0)
    (anchor : Q *ᵥ η = η)
    (hostFlip : ∀ x : D → ℂ, T *ᵥ tvec[x,η] = tvec[η,x])
    (probeFlip : ∀ x : X → ℂ, T *ᵥ tvec[ε,x] = tvec[x,ε])
    (nativeQ : Q ∈ R.currentCodeMapBank host host curr[0] curr[0] K K)
    (nativeE : (1 : Matrix D D ℂ) ∈ R.currentCodeMapBank probe probe curr[grade] curr[grade] J J)
    (nativeT : T ∈ R.currentCodeMapBank (Fin.append probe host) (Fin.append host probe)
      (Fin.append curr[grade] curr[0]) (Fin.append curr[0] curr[grade])
      (orderedProductChart J K) (orderedProductChart K J))
    (M : MarkedMirrorPlacement R)
    (edge : ∀ a b, read (P.block a b ^ (M.period-1)) = star (read (P.block a b)))
    (left : ∀ m a, read (P.leftFields.get (M.leftLabel m) a) = star (read (P.leftFields.get m a)))
    (right : ∀ m b, read (P.rightFields.get (M.rightLabel m) b) = star (read (P.rightFields.get m b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) :
    T * ((1 : Matrix D D ℂ) ⊗ₖ Q) = (Q ⊗ₖ (1 : Matrix D D ℂ)) * T := by
  obtain ⟨Q₀,q,qLive,qRead⟩ := nativeQ
  obtain ⟨E,e,eLive,wire⟩ := nativeE
  obtain ⟨G,g,gLive,gRead⟩ := nativeT
  have eRead : E.table.map read = read e • (J * Jᴴ) := by
    simpa only [Matrix.mul_one] using wire
  have mateRead : (G.adjoint M).table.map read =
      star (read g) • (orderedProductChart J K * Tᴴ * (orderedProductChart K J)ᴴ) := by
    rw [G.table_map_adjoint M read edge left right,gRead,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  obtain ⟨marginal,table⟩ := exists_placedChargedRightRangeMarginal_of_mate K J kIso jIso Q T Q₀ E G
    (G.adjoint M) read (read q) (read e) (read g) (star (read g)) qRead eRead gRead mateRead
  let pay := read g * ((read e * read q) * star (read g)) * (Fintype.card D : ℂ)
  have gNonzero := (map_ne_zero read).mpr gLive
  have payLive : pay ≠ 0 := mul_ne_zero
    (mul_ne_zero gNonzero
      (mul_ne_zero (mul_ne_zero ((map_ne_zero read).mpr eLive) ((map_ne_zero read).mpr qLive))
        (star_ne_zero.mpr gNonzero))) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have powers := marginal.finite_serialPowerRays_of_supportedRead read K kIso
    (anchoredProjectionMarginal T Q) pay payLive table finite
  exact anchoredProjection_commute_of_two_units T Q iso adj projector η ε ηLive εLive anchor hostFlip probeFlip powers

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted.ResiduePalette

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r a b : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {p : Fin a → Bool} {x : Fin b → Bool} {u : Fin a → R.PortCurrent} {v : Fin b → R.PortCurrent}
  {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  {J : Matrix (Fin a → Fin l ⊕ Fin r) D ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) X ℂ}

/-- The two ends of the same paid projection compress a carrier
passage on its original ordered currents. -/
theorem currentCodeMapBank_restrictCarrier (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (F : Matrix X Y ℂ) (T : Matrix (X × D) (D × X) ℂ)
    (codeWire : (1 : Matrix D D ℂ) ∈ R.currentCodeMapBank p p u u J J)
    (projection : F * Fᴴ ∈ R.currentCodeMapBank x x v v K K)
    (passage : T ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append u v) (Fin.append v u) (orderedProductChart J K) (orderedProductChart K J)) :
    let L := K * F
    restrictBetweenCurrentCharts F F T ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append u v) (Fin.append v u) (orderedProductChart J L) (orderedProductChart L J) := by
  intro L
  obtain ⟨G,s,live,table⟩ := projection
  have enter : F ∈ R.currentCodeMapBank x x v v L K := by
    refine ⟨G,s,live,?_⟩
    rw [table,show L = K * F from rfl,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have exit : Fᴴ ∈ R.currentCodeMapBank x x v v K L := by
    refine ⟨G,s,live,?_⟩
    rw [table,show L = K * F from rfl]
    simp only [Matrix.mul_assoc]
  have first := R.currentCodeMapBank_series (by convert orderedProductChart_isometry J K jIso kIso)
    (R.currentCodeMapBank_parallel codeWire enter) passage
  have last := R.currentCodeMapBank_series (by convert orderedProductChart_isometry K J kIso jIso)
    first (R.currentCodeMapBank_parallel exit codeWire)
  simpa only [restrictBetweenCurrentCharts,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one] using last

end SymPlGH.TwoSorted.ResiduePalette
