module

public import SymPlGH.Even.Direct.TrackCarriedD
public import SymPlGH.Even.Direct.NodeTurnsState

/-!
# The carried positions and their members at the nodes of the decorated replay

See Lemmas 14.34 and 14.36. At a node of the decorated replay of a recipe datum the
positions carried by its read layers are the letters of the strand starts at its ports, read forward, under
consecutive variables from the number of variables of the expression of the node (`startsCarriedW`); at a coupon node
the positions carried by its ports are the letters of the leaf occurrences of their ribbons (`couponCarriedW`). The
member reads of the read layers are the exposed ends at the places of the strand starts (`startReadsW`), and those of
the ports of a coupon node the ends of the node (`nodeCarried_snd_derived`, `nodeCarriedReads_derived`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Forms

variable (p : MacroState)

/-- **The positions carried by the ports of a coupon node**: the letters of the leaf occurrences of the ribbons of its
ports, under consecutive variables from `1`. -/
def couponCarriedW (row : List (ℕ × Bool)) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (row.flatMap fun q => (List.range (ribOccs p q.1).length).map fun j =>
    ((portOcc p q j).1, 0, (portOcc p q j).2)).mapIdx fun j x => (x, 1 + j)

/-- **The positions carried by the read layers of a node**: the letters of the strand starts `S` at its ports, read
forward, under consecutive variables from `base`. -/
def startsCarriedW (S : List StrandStart) (row : List (ℕ × Bool)) (base : ℕ) : List ((ℕ × ℕ × Bool) × ℕ) :=
  (S.filter fun s => decide (startPort p s ∈ row)).mapIdx fun k s =>
    (((startOcc p s).1, 0, false), base + k)

/-- **The member reads of the read layers of a node**: the exposed ends at the places of the strand starts `S` at its
ports. -/
def startReadsW (S : List StrandStart) (v : ℕ) : List MemberRead :=
  (S.filter fun s => decide (startPort p s ∈ (vertexAt p v).2)).map fun s =>
    MemberRead.at (exposedEnd p v ((vertexAt p v).2.idxOf (startPort p s)) (startPlace p s)) .one

/-- The member reads of the ports of a coupon node: the end of the node at every position of every port. -/
def couponReadsW (v : ℕ) : List MemberRead :=
  (List.range (vertexAt p v).2.length).flatMap fun k =>
    (List.range (portLen p (portOf p v k))).map fun i => MemberRead.at (.term v k i) .one

/-- The exposed end of a coupon vertex is its terminal end. -/
theorem exposedEnd_coupon {v : ℕ} {l : ℕ} (hv : (vertexAt p v).1 = .inl l) (k i : ℕ) :
    exposedEnd p v k i = .term v k i := by
  unfold exposedEnd
  rw [hv]

end Forms

section Derived

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (dd : MacroState → RecipeDatum) (p : MacroState)

/-- The segments of the ports of the decorated replay are one letter each. -/
theorem unit_portSegsAt_derived (q : ℕ × Bool) :
    ∀ s ∈ portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q,
      (compressDeco (derivedProg dd) wrapperAddr p).len s.1 = 1 :=
  len_portSegs_derived NT dd p q

/-- **The ports of a coupon node of the decorated replay carry the letters of the leaf occurrences of their ribbons**,
under one member per segment. -/
theorem couponCarried_derived {row : List (ℕ × Bool)} {mss : List (List AccTerm)}
    (hlen : List.Forall₂ (fun q ms => ms.length = (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).length) row
      mss) :
    (carriedAt (compressDeco (derivedProg dd) wrapperAddr p) 1
        (row.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))) mss.flatten).map Prod.snd =
      couponCarriedW p row := by
  have hu : ∀ s ∈ row.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)),
      (compressDeco (derivedProg dd) wrapperAddr p).len s.1 = 1 := by
    intro s hs
    obtain ⟨q, -, hs⟩ := List.mem_flatMap.mp hs
    exact unit_portSegsAt_derived NT dd p q s hs
  have hl : (row.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).length = mss.flatten.length := by
    rw [List.length_flatMap, List.length_flatten]
    congr 1
    exact (map_eq_of_forall₂ _ _ (fun q ms h => h.symm) hlen)
  rw [carriedAt_snd_unit _ 1 hu hl.le]
  unfold couponCarriedW unitRefs
  rw [List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun q _ => ?_
  exact unitRefs_portSegs_derived NT dd p q

/-- **The positions carried at a node of the decorated replay**, without their members, whatever the flags of the
runs read: at a coupon node those of its ports, at an owner those of its recipe, then those of its read layers, from
the number of variables of its expression, when the starts lie inside the words of their ribbons, the ports of the
node are distinct and its runs have one member per segment. -/
theorem nodeCarried_snd_derived (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length) (v : MacroVertex)
    (hnd : v.2.Nodup) (rd : MacroState → ℕ × Bool → List Bool)
    (hlen : List.Forall₂ (fun q ms => ms.length = (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q).length) v.2
      (nodePortsOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
        (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt
        (cwDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf)
        (cvDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf) rd p v)) :
    (nodeCarriedOf X NT T (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
        (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt
        (cwDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf)
        (cvDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
          (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf) rd p v).map Prod.snd =
      (match v.1 with
        | .inl _ => couponCarriedW p v.2
        | .inr recipe => (passCarried NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p)
            (derivedCutsAt dd p) (derivedSegs NT dd p)
            (cwDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
              (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf p v)
            (cvDecoOf NT (derivedDeco NT dd).progOf (derivedDeco NT dd).addrOf (derivedDeco NT dd).raOf
              (derivedDeco NT dd).cutsAt (derivedDeco NT dd).segsAt (derivedDeco NT dd).memOf p v)
            (compressDeco (derivedProg dd) wrapperAddr p) recipe 0 0 []).map Prod.snd) ++
        startsCarriedW p (labelStarts p) v.2 (nVars (nodeExprC NT T p.1.1 (compressWords (derivedProg dd) wrapperAddr p)
          (wrapperAddr p) (derivedRa dd p) (cutCapsOf NT (derivedProg dd) wrapperAddr (derivedRa dd)
            (derivedCutsAt dd) p) v)) := by
  have hu : ∀ q ∈ v.2, ∀ s ∈ portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q,
      (compressDeco (derivedProg dd) wrapperAddr p).len s.1 = 1 :=
    fun q _ => unit_portSegsAt_derived NT dd p q
  unfold nodeCarriedOf
  rw [List.map_append]
  congr 1
  · obtain ⟨kind, row⟩ := v
    cases kind with
    | inl l => exact couponCarried_derived NT dd p hlen
    | inr r => rfl
  · exact (readsCarried_snd (compressDeco (derivedProg dd) wrapperAddr p)
      (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) (compressWords (derivedProg dd) wrapperAddr p) _
      (readEnd (compressDeco (derivedProg dd) wrapperAddr p)) _ _ hnd hlen hu
      (startPieces (derivedProg dd) wrapperAddr p) _).trans (readsCarriedS_derived NT dd p v.2 hst _)

/-- **The member reads of a node of the decorated replay**: at a coupon node the ends of the node at the positions of
its ports, at an owner those of its recipe, then the exposed ends at the places of the strand starts at its ports. -/
theorem nodeCarriedReads_derived (hst : ∀ s ∈ labelStarts p, s.2 < (ribOccs p s.1).length) (vi : ℕ) :
    nodeCarriedReads NT (derivedDeco NT dd) p vi =
      (match (vertexAt p vi).1 with
        | .inl _ => couponReadsW p vi
        | .inr r => passCarriedReads NT (derivedDeco NT dd) p r) ++ startReadsW p (labelStarts p) vi := by
  unfold nodeCarriedReads
  congr 1
  · cases hk : (vertexAt p vi).1 with
    | inl l =>
      simp only []
      unfold couponReadsW
      refine List.flatMap_congr fun k _ => List.map_congr_left fun i _ => ?_
      rw [exposedEnd_coupon p hk]
    | inr r => rfl
  · exact startReads_derived dd p hst vi (vertexAt p vi).2

end Derived

end CutGraph

end SymPlGH.Record.Direct
