module

public import SymPlGH.Problem.Native.NativeMatrixProbeHalfBraid

/-!
# The five-rail comparison at one physical source

The actual COPY passages on one physical strand use that
strand's uniform unit in the five-rail return.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {aWord : Fin a → Bool} {bWord : Fin b → Bool}
  {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ} {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ}

local notation "embed" => D.presentation.field.complexEmbedding
local notation "palette" => D.residuePalette
local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)

/-- Two native probe placements on one source satisfy the probe half-braid relation. -/
theorem native_one_source_probe_half_braid
    (U : NativeProbePlacement palette colour embed side aWord J)
    (V : NativeProbePlacement palette colour embed side bWord K)
    (X : NativeProbeExchange palette embed aWord bWord J K)
    (wire : (1 : Matrix I I ℂ) ∈ D.neutralCodeMapBank site site (H) (H))
    (mirror : MarkedMirrorPlacement palette)
    (edge : ∀ i j, embed (D.presentation.block i j ^ (mirror.period-1)) = star (embed (D.presentation.block i j)))
    (left : ∀ m i, embed (D.presentation.leftFields.get (mirror.leftLabel m) i) =
      star (embed (D.presentation.leftFields.get m i)))
    (right : ∀ m j, embed (D.presentation.rightFields.get (mirror.rightLabel m) j) =
      star (embed (D.presentation.rightFields.get m j)))
    (finite : (ResidueBoundaryGadget.rays palette (operatorContour (fiveRailWord aWord bWord site)
      (fiveRailWord aWord bWord site))).Finite) :
    ProbeHalfBraid X.exchange U.passage V.passage := by
  have exchange : X.exchange ∈ D.neutralCodeMapBank (Fin.append aWord bWord) (Fin.append bWord aWord)
      (orderedProductChart J K) (orderedProductChart K J) :=
    ⟨X.placement,embed X.scale,(map_ne_zero embed).mpr X.scaleLive,X.read⟩
  have passageU : U.passage ∈ D.neutralCodeMapBank
      (Fin.append aWord site) (Fin.append site aWord) (orderedProductChart J (H)) (orderedProductChart (H) J) :=
    ⟨U.placement,embed U.placementScale,(map_ne_zero embed).mpr U.placementLive,U.placementRead⟩
  have passageV : V.passage ∈ D.neutralCodeMapBank
      (Fin.append bWord site) (Fin.append site bWord) (orderedProductChart K (H)) (orderedProductChart (H) K) :=
    ⟨V.placement,embed V.placementScale,(map_ne_zero embed).mpr V.placementLive,V.placementRead⟩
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
  let unit : I → ℂ := fun _ => 1
  have live : unit ≠ 0 := by
    intro zero
    obtain ⟨i⟩ := ‹Nonempty I›
    exact one_ne_zero (congrFun zero i)
  have pointU (i : A) : passageBlock U.passage i i *ᵥ unit = unit := by
    simpa only [unit,ite_true] using U.hostUnit i i
  have pointV (j : B) : passageBlock V.passage j j *ᵥ unit = unit := by
    simpa only [unit,ite_true] using V.hostUnit j j
  exact D.probeHalfBraid_of_nativeCopyPassages U.chartIso V.chartIso
    (physicalPinChart_isometry (singleHostNumbering colour)) X.exchange U.passage V.passage
    X.iso X.coiso U.coiso V.coiso X.copyLeft X.copyRight U.copyNatural V.copyNatural
    X.units unit live pointU pointV exchange passageU passageV copyU copyV wireU wireV wire
    mirror edge left right finite

end SymPlGH.TwoSorted.FramedProductData
