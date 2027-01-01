module

public import SymPlGH.Problem.Arc.ArcSweepCommonPortNumbers
public import SymPlGH.Problem.Ordered.OrderedCapRows
public import SymPlGH.Problem.Ribbon.RibbonRimBasepoint
public import SymPlGH.Problem.Placed.PlacedRibbonCapRows
public import SymPlGH.Problem.Ribbon.RibbonPairedCapRows
public import SymPlGH.Problem.VertexDiskCurveContacts

/-!
# Number the actual caps around one vertex rim

Choose a basepoint in an exposed gap, orient each cap with
the traversal and sort its first point. This gives each
original cap an actual consecutive interval.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RibbonDrawing PlaneDrawing Kasteleyn

/-- The signed row of a finite disjoint family of measured
caps follows their actual increasing order around the rim. -/
theorem exists_numberedRimCapRow {J : Type*} [Finite J]
    (H : Plane ≃ₜ Plane) (cap : J → C(I,Plane))
    (simple : ∀ j, Function.Injective (cap j))
    (onRim : ∀ j t, cap j t ∈ frontier (homeomorphicClosedDisk H))
    (apart : Pairwise fun i j => Disjoint (range (cap i)) (range (cap j))) :
    ∃ (base : Circle) (order : Fin (Nat.card J) ≃ J) (reverseCap : J → Bool)
      (time : Fin (Nat.card J*2) → I) (increasing : StrictMono time) (inside : ∀ i, Inside (time i)),
      (∀ j t, cap j t ≠ roundRimTraversal H base 0) ∧
      ∀ j,
        let p := (cap (order j)).comp (orientedTime (reverseCap (order j)))
        let a := (roundRimCutDrawing H base time increasing inside).curve ⟨(),orderedCapPiece (Nat.card J) j⟩
        p 0 = a 0 ∧ p 1 = a 1 := by
  obtain ⟨base,fresh⟩ := exists_roundRimBase_off_simpleArcs H cap simple onRim apart
  have orient (j : J) : ∃ (b : Bool) (a z : I), Inside a ∧ Inside z ∧ a < z ∧
      cap j (orientedTime b 0) = roundRimTraversal H base a ∧
      cap j (orientedTime b 1) = roundRimTraversal H base z := by
    have off (t : I) : cap j t ≠ roundRimPoint H base := by
      simpa only [roundRimTraversal_zero] using fresh j t
    obtain ⟨l,liveL,readL⟩ := exists_roundRimTraversal_inside H base (onRim j 0) (off 0)
    obtain ⟨r,liveR,readR⟩ := exists_roundRimTraversal_inside H base (onRim j 1) (off 1)
    have different : l ≠ r := by
      intro same
      exact zero_ne_one (simple j (readL.symm.trans ((congrArg (roundRimTraversal H base) same).trans readR)))
    rcases lt_or_gt_of_ne different with before | after
    · exact ⟨false,l,r,liveL,liveR,before,readL.symm,readR.symm⟩
    · exact ⟨true,r,l,liveR,liveL,after,
        by simpa [orientedTime,reverseTime] using readR.symm,
        by simpa [orientedTime,reverseTime] using readL.symm⟩
  choose back first last reads using orient
  let oriented (j : J) := (cap j).comp (orientedTime (back j))
  have firstInj : Function.Injective first := by
    intro i j same
    by_contra different
    have fromI : cap i (orientedTime (back i) 0) = cap j (orientedTime (back j) 0) :=
      (reads i).2.2.2.1.trans ((congrArg (roundRimTraversal H base) same).trans (reads j).2.2.2.1.symm)
    exact disjoint_left.mp (apart different) (mem_range_self _) ⟨_,fromI.symm⟩
  obtain ⟨number,sorted⟩ := exists_orderedContactNumbers (⟨first,firstInj⟩ : J ↪ I)
  let label := number.symm
  have earlier : StrictMono (first ∘ label) := by
    intro i j lt
    apply (sorted (label i) (label j)).mp
    simpa only [label,Equiv.apply_symm_apply] using lt
  have traced (j : J) : range (oriented j) = range (cap j) := by
    change range (cap j ∘ orientedTime (back j)) = range (cap j)
    rw [range_comp, (orientedTime_involutive (back j)).surjective.range_eq, image_univ]
  obtain ⟨time,strict,inside,endpoints⟩ :=
    exists_roundRimCutDrawing_of_orderedCaps H base (oriented ∘ label) (first ∘ label) (last ∘ label)
      earlier (fun i => (reads (label i)).2.2.1) (fun i => (reads (label i)).1)
      (fun i => (reads (label i)).2.1)
      (fun i => (simple (label i)).comp (orientedTime_injective (back (label i))))
      (fun i t => onRim (label i) _) (fun i t => fresh (label i) _)
      (fun i j distinct => by
        change Disjoint (range (oriented (label i))) (range (oriented (label j)))
        rw [traced,traced]
        exact apart (label.injective.ne distinct))
      (fun i => (reads (label i)).2.2.2.1) (fun i => (reads (label i)).2.2.2.2)
  exact ⟨base,label,back,time,strict,inside,fresh,endpoints⟩

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {R : E → Set Plane}

end PlaneDrawing

end PlanarHom.MultiGraph
