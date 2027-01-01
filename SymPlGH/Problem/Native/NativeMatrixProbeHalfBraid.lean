module

public import SymPlGH.Problem.Native.NativeCopyPassageHalfBraid
public import SymPlGH.Problem.Native.NativeMatrixHostWire
public import SymPlGH.Problem.Native.NativeProbePlacement

/-!
# The half-braid of two original matrix-host probes

The genuine two-site cables inherit COPY from the one-site
passages. They share the transparent matrix identity. The
original native exchange then acts on the exact contour of
the five-rail return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r}
  {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A placed exchange between two supported probes, with the
COPY laws on its two ordered strips. -/
structure NativeProbeExchange (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (left : Fin a → Bool) (right : Fin b → Bool)
    (J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ) (K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ) where
  exchange : Matrix (B×A) (A×B) ℂ
  iso : exchangeᴴ*exchange=1
  coiso : exchange*exchangeᴴ=1
  copyLeft : MatrixPassNatural (successiveCablePassage exchange exchange) exchange (coordinateCopy (C := A))ᴴ
  copyRight : MatrixPassNatural
    (successiveCablePassage (secondProbeExchange exchange) (secondProbeExchange exchange))
    (secondProbeExchange exchange) (coordinateCopy (C := B))ᴴ
  units : ProbeExchangeUnits exchange
  placement : MarkedRectangularOperator R (Fin.append left right) (Fin.append right left) 0 0
  scale : P.field.K
  scaleLive : scale ≠ 0
  read : placement.table.map embed = embed scale •
    (orderedProductChart K J * exchange * (orderedProductChart J K)ᴴ)

namespace FramedProductData

variable {R : ResiduePalette P} (D : FramedProductData P R)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Nonempty A] [Nonempty B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {aWord : Fin a → Bool} {bWord : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "palette" => D.residuePalette
local notation "site" => (fun _ : Fin 1 => side)
local notation "host" => neutralChannelWord side
local notation "H" => physicalPinChart (physicalChannelNumbering colour)
local notation "pin" => singleHostNumbering colour

/-- The exact two-site placements of the original probes
supply the ambient half-braid with their given exchange. -/
theorem native_matrix_probe_half_braid
    (U : NativeProbePlacement palette colour embed side aWord J)
    (V : NativeProbePlacement palette colour embed side bWord K)
    (X : NativeProbeExchange palette embed aWord bWord J K)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : MarkedRectangularOperator palette site site 0 0) (t : D.presentation.field.K) (tLive : t ≠ 0)
    (identity : ∀ i j : I, wire.table (pin i) (pin j) = if i = j then t else 0)
    (L : MarkedRectangularOperator palette (Fin.append aWord host) (Fin.append host aWord) 0 0)
    (M : MarkedRectangularOperator palette (Fin.append bWord host) (Fin.append host bWord) 0 0)
    (u v : D.presentation.field.K) (uLive : u ≠ 0) (vLive : v ≠ 0)
    (readL : L.table.map embed = embed u •
      (orderedProductChart H J * mixedProbePassage U.passage U.passage * (orderedProductChart J H)ᴴ))
    (readM : M.table.map embed = embed v •
      (orderedProductChart H K * mixedProbePassage V.passage V.passage * (orderedProductChart K H)ᴴ))
    (mirror : MarkedMirrorPlacement palette)
    (edge : ∀ i j, embed (D.presentation.block i j ^ (mirror.period-1)) = star (embed (D.presentation.block i j)))
    (left : ∀ m i, embed (D.presentation.leftFields.get (mirror.leftLabel m) i) = star (embed (D.presentation.leftFields.get m i)))
    (right : ∀ m j, embed (D.presentation.rightFields.get (mirror.rightLabel m) j) = star (embed (D.presentation.rightFields.get m j)))
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour (fiveRailWord aWord bWord host)
      (fiveRailWord aWord bWord host))).Finite) :
    ProbeHalfBraid X.exchange (mixedProbePassage U.passage U.passage) (mixedProbePassage V.passage V.passage) := by
  have nativeX : X.exchange ∈ D.neutralCodeMapBank (Fin.append aWord bWord) (Fin.append bWord aWord)
      (orderedProductChart J K) (orderedProductChart K J) :=
    ⟨X.placement,embed X.scale,(map_ne_zero embed).mpr X.scaleLive,X.read⟩
  have nativeU : mixedProbePassage U.passage U.passage ∈ D.neutralCodeMapBank
      (Fin.append aWord host) (Fin.append host aWord) (orderedProductChart J H) (orderedProductChart H J) :=
    ⟨L,embed u,(map_ne_zero embed).mpr uLive,readL⟩
  have nativeV : mixedProbePassage V.passage V.passage ∈ D.neutralCodeMapBank
      (Fin.append bWord host) (Fin.append host bWord) (orderedProductChart K H) (orderedProductChart H K) :=
    ⟨M,embed v,(map_ne_zero embed).mpr vLive,readM⟩
  have copyU : coordinateCopy (C := A) ∈ D.neutralCodeMapBank aWord (Fin.append aWord aWord)
      J (orderedProductChart J J) :=
    ⟨U.copy,embed U.copyScale,(map_ne_zero embed).mpr U.copyLive,U.copyRead⟩
  have copyV : coordinateCopy (C := B) ∈ D.neutralCodeMapBank bWord (Fin.append bWord bWord)
      K (orderedProductChart K K) :=
    ⟨V.copy,embed V.copyScale,(map_ne_zero embed).mpr V.copyLive,V.copyRead⟩
  have wireU : (1 : Matrix A A ℂ) ∈ D.neutralCodeMapBank aWord aWord J J :=
    ⟨U.identity,embed U.identityScale,(map_ne_zero embed).mpr U.identityLive,by
      rw [Matrix.mul_one]; exact U.identityRead⟩
  have wireV : (1 : Matrix B B ℂ) ∈ D.neutralCodeMapBank bWord bWord K K :=
    ⟨V.identity,embed V.identityScale,(map_ne_zero embed).mpr V.identityLive,by
      rw [Matrix.mul_one]; exact V.identityRead⟩
  obtain ⟨hostWire,readWire⟩ := exists_nativeMatrixHostWire colour embed complete wire t identity
  have wireX : (1 : Matrix (I×I) (I×I) ℂ) ∈ D.neutralCodeMapBank host host H H :=
    ⟨hostWire,embed (t^2),(map_ne_zero embed).mpr (pow_ne_zero _ tLive),by
      rw [Matrix.mul_one]; exact readWire⟩
  have isoU := mixedProbePassage_unitary U.passage U.passage U.iso U.coiso U.iso U.coiso
  have isoV := mixedProbePassage_unitary V.passage V.passage V.iso V.coiso V.iso V.coiso
  let ξ := entries (1 : Matrix I I ℂ)
  have ξLive : ξ ≠ 0 := by
    intro zero
    obtain ⟨i⟩ := ‹Nonempty I›
    have h := congrFun zero (i,i)
    simp [ξ,entries] at h
  have pointU (i : A) : passageBlock (mixedProbePassage U.passage U.passage) i i *ᵥ ξ = ξ := by
    simpa only [ξ,ite_true] using mixedProbePassage_transparentIdentity U.passage U.iso U.hermitian_block i i
  have pointV (i : B) : passageBlock (mixedProbePassage V.passage V.passage) i i *ᵥ ξ = ξ := by
    simpa only [ξ,ite_true] using mixedProbePassage_transparentIdentity V.passage V.iso V.hermitian_block i i
  exact D.probeHalfBraid_of_nativeCopyPassages U.chartIso V.chartIso
    (physicalPinChart_isometry (physicalChannelNumbering colour)) X.exchange _ _ X.iso X.coiso isoU.2 isoV.2
    X.copyLeft X.copyRight
    (mixedProbePassage_copyNatural U.passage U.iso U.coiso U.copyNatural U.probeUnit)
    (mixedProbePassage_copyNatural V.passage V.iso V.coiso V.copyNatural V.probeUnit)
    X.units ξ ξLive pointU pointV nativeX nativeU nativeV copyU copyV wireU wireV wireX mirror edge left right finite

end FramedProductData
end SymPlGH.TwoSorted
