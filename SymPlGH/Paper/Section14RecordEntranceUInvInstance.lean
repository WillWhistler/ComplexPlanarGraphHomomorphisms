module

public import SymPlGH.Paper.Section14RecordSeedMapRecords
public import SymPlGH.Paper.Section14RecordEntranceUInv
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity
public import SymPlGH.Source.Map.MapComponentReachability

/-!
# The invariant of the unmarked seed state of an instance (Lemma 14.21)

The darts of the seed map of an instance are numbered by the darts of the plane map of the instance (`sdart`), the
rotation and the pairing carried along (`instSeedIso`). The plane map of an instance is connected and plane, so the
seed map is too (`instSeedMap_connected`, `instSeedMap_plane`), and its unmarked seed state has the invariant of the
unmarked open state (`instSeedMap_uinv`): the diagram `D₀` of Lemma 14.21 has no protected vertex, and the selector of
Lemma 14.5 runs on it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open SymPlGH.Decision.Even.Open SymPlGH.Source.Rows SymPlGH.Paper.Section14OpenUnmarked SymPlGH.NativeOwner

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (x : Input D)

theorem boardSystem_left : ((board D x).componentPermutationSystem (board_wellFormed x)).left = rotP x := rfl

theorem boardSystem_right : ((board D x).componentPermutationSystem (board_wellFormed x)).right = pairP x := rfl

attribute [local irreducible] rotP pairP halfDegree

/-- **The seed map of an instance is its plane map, relabelled.** -/
def instSeedIso :
    (instSeedMap x).S.Isomorphism ((board D x).componentPermutationSystem (board_wellFormed x)) :=
  { pointEquiv := sdart x
    left_commutes := fun d => by rw [boardSystem_left]; exact sdart_left x d
    right_commutes := fun d => by rw [boardSystem_right]; exact sdart_right x d }

/-- **The seed map of an instance is connected.** -/
theorem instSeedMap_connected (d e : (instSeedMap x).D) : (instSeedMap x).S.Connected d e := by
  have plane := x.val.property.1
  refine ((instSeedIso x).connected_iff d e).mpr ?_
  exact ((board D x).mem_reachableFrom_iff_eqvGen (board_wellFormed x) _ _).mp (plane.2.2.1 _ _)

/-- **The seed map of an instance is plane.** -/
theorem instSeedMap_plane : (instSeedMap x).S.planarEulerMeasure = 0 := by
  have plane := x.val.property.1
  have hplanar : (board D x).IsPlanar :=
    ((board D x).isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane
  exact (instSeedIso x).planarEulerMeasure_eq.trans
    ((board D x).componentPermutationSystem_planarEulerMeasure_zero (board_wellFormed x) hplanar)

/-- **The unmarked seed state of an instance has the invariant of the unmarked open state** (Lemma 14.21): for a
naming of the corners and a kit with the laws of the entrance, the plane maps of its junctions, vertex coupons and edge
coupon, and the chain of grades at every site. -/
theorem instSeedMap_uinv {Kt : OpenKit} (EK : EntKit Kt) (vcp : PublicExteriorSite (seedGraph x) → VCoupon)
    (cn : (instSeedMap x).D → ℕ) (hcn : (instSeedMap x).CornerNaming cn) {letters : List ℕ}
    (laws : EK.Laws letters) {decs : Bool → List ℕ} (hdec : ∀ v, (vcp v).dec ∈ decs ((instSeedMap x).shore v))
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
    (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
      WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
    (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str ((instSeedMap x).shore v) (vcp v).grade) ++
      Kt.decWord ((instSeedMap x).shore v) (vcp v).dec) (vcp v).B)
    (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
    (hg : ∀ v, ChainGrades EK.N ((instSeedMap x).gr EK vcp v) ((instSeedMap x).half v)) :
    UInv Kt letters decs PM ((instSeedMap x).ustate EK vcp cn) :=
  (instSeedMap x).uinv EK vcp cn (instSeedMap_ugood x) hcn laws hdec PM hJ hB hE hg (instSeedMap_plane x)
    (instSeedMap_connected x)

end Instance

end SymPlGH.Paper.Section14Record
