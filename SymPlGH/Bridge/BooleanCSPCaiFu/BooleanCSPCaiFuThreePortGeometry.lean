module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCurriedAllWeightObstruction
/-!
# Geometry mismatch on exactly three tail ports

At original arity four, the tail has three ports. An incompatible
geometry witness may occupy all of them, so the extra-port proof
cannot apply. Deleting the witness on one side leaves the other
side with a whole two-port block and the deleted side discrete.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Three pairwise distinct ports exhaust a finite type of
cardinality three. -/
theorem caiFu_threePorts_cover
    {Port : Type} [Fintype Port]
    (hcard : Fintype.card Port = 3)
    (anchor first second : Port)
    (hfirst : anchor ≠ first)
    (hsecond : anchor ≠ second)
    (hfirstSecond : first ≠ second)
    (port : Port) :
    port = anchor ∨ port = first ∨ port = second := by
  classical
  let three : Finset Port := {anchor, first, second}
  have hthree : three.card = 3 := by
    simp [three, hfirst, hsecond, hfirstSecond]
  have hwhole : three = Finset.univ :=
    Finset.eq_of_subset_of_card_le
      (Finset.subset_univ three) (by simp [hthree, hcard])
  have hmem : port ∈ three := by
    rw [hwhole]
    simp
  simpa [three, eq_comm] using hmem

/-- If the first partition connects the anchor to one witness and
the second partition does not, deleting the other witness leaves
the first restricted partition whole and the second discrete. -/
theorem caiFu_threePortGeometry_left
    {Port : Type} [Fintype Port]
    (first second : Setoid Port)
    (hcard : Fintype.card Port = 3)
    (anchor firstWitness secondWitness : Port)
    (hfirstDistinct : anchor ≠ firstWitness)
    (hsecondDistinct : anchor ≠ secondWitness)
    (hfirstRel : first.r anchor firstWitness)
    (hsecondRel : second.r anchor secondWitness)
    (hnotSecond : ¬ second.r anchor firstWitness) :
    firstWitness ≠ secondWitness ∧
      (∀ firstPort secondPort :
        {port : Port // port ≠ secondWitness},
        (caiFuRestrictedPartition first secondWitness).r
          firstPort secondPort) ∧
      (∀ firstPort secondPort :
        {port : Port // port ≠ secondWitness},
        (caiFuRestrictedPartition second secondWitness).r
          firstPort secondPort → firstPort = secondPort) := by
  have hwitnessDistinct : firstWitness ≠ secondWitness := by
    intro heq
    exact hnotSecond (heq ▸ hsecondRel)
  have hremaining (port : {port : Port //
      port ≠ secondWitness}) :
      port.val = anchor ∨ port.val = firstWitness := by
    rcases caiFu_threePorts_cover hcard
      anchor firstWitness secondWitness
      hfirstDistinct hsecondDistinct
      hwitnessDistinct port.val with
      hanchor | hfirstPort | hremoved
    · exact Or.inl hanchor
    · exact Or.inr hfirstPort
    · exact False.elim (port.property hremoved)
  refine ⟨hwitnessDistinct, ?_, ?_⟩
  · intro firstPort secondPort
    change first.r firstPort.val secondPort.val
    rcases hremaining firstPort with hfirstAnchor | hfirstWitness
    · rcases hremaining secondPort with hsecondAnchor | hsecondWitness
      · simpa only [hfirstAnchor, hsecondAnchor] using
          first.iseqv.refl anchor
      · simpa only [hfirstAnchor, hsecondWitness] using
          hfirstRel
    · rcases hremaining secondPort with hsecondAnchor | hsecondWitness
      · simpa only [hfirstWitness, hsecondAnchor] using
          first.iseqv.symm hfirstRel
      · simpa only [hfirstWitness, hsecondWitness] using
          first.iseqv.refl firstWitness
  · intro firstPort secondPort hrel
    change second.r firstPort.val secondPort.val at hrel
    rcases hremaining firstPort with hfirstAnchor | hfirstWitness
    · rcases hremaining secondPort with hsecondAnchor | hsecondWitness
      · exact Subtype.ext (hfirstAnchor.trans hsecondAnchor.symm)
      · exact False.elim (hnotSecond
          (by simpa only [hfirstAnchor, hsecondWitness]
            using hrel))
    · rcases hremaining secondPort with hsecondAnchor | hsecondWitness
      · exact False.elim (hnotSecond
          (second.iseqv.symm
            (by simpa only [hfirstWitness, hsecondAnchor]
              using hrel)))
      · exact Subtype.ext
          (hfirstWitness.trans hsecondWitness.symm)

end SymPlGH.Bridge
