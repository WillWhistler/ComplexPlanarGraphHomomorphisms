module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeDiscreteFullUnary

/-!
# The deleted discrete block at three tail ports

The geometry mismatch witness identifies the exact old two-port
block that becomes a singleton after deletion. This strengthens the
whole-versus-discrete shape with the data needed to prove that the
surviving unary has both values nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- At three ports, the second witness's primitive block is exactly
itself and the anchor when the other witness is unrelated there. -/
theorem caiFu_threePort_crossedPairClass
    {Port : Type} [Fintype Port]
    (partition : Setoid Port)
    (hcard : Fintype.card Port = 3)
    (anchor firstWitness secondWitness : Port)
    (hfirstDistinct : anchor ≠ firstWitness)
    (hsecondDistinct : anchor ≠ secondWitness)
    (hwitnessDistinct : firstWitness ≠ secondWitness)
    (hsecondRelated : partition.r anchor secondWitness)
    (hnotFirst : ¬ partition.r anchor firstWitness) :
    ∀ port : Port,
      partition.r secondWitness port →
        port = secondWitness ∨ port = anchor := by
  intro port hrelated
  rcases caiFu_threePorts_cover hcard
      anchor firstWitness secondWitness
      hfirstDistinct hsecondDistinct
      hwitnessDistinct port with
    hanchor | hfirst | hsecond
  · exact Or.inr hanchor
  · exact False.elim (hnotFirst (by
      simpa only [hfirst] using
        partition.iseqv.trans hsecondRelated hrelated))
  · exact Or.inl hsecond

/-- A three-port primitive geometry mismatch has a deletion that
leaves one restricted partition whole and the other discrete. The
old block on the discrete side is precisely a pair. -/
theorem caiFuIncompatibleGeometry_threePort_pairShape
    {Port : Type} [Fintype Port]
    (first second : Setoid Port)
    (hcard : Fintype.card Port = 3)
    (hfailure : ¬ CaiFuPrimitivePartitionsCompatible
      first second) :
    ∃ removed survivor : Port,
      survivor ≠ removed ∧
      (((∀ a b : {port : Port // port ≠ removed},
          (caiFuRestrictedPartition first removed).r a b) ∧
        (∀ a b : {port : Port // port ≠ removed},
          (caiFuRestrictedPartition second removed).r a b →
            a = b) ∧
        second.r survivor removed ∧
        (∀ port : Port, second.r removed port →
          port = removed ∨ port = survivor)) ∨
       ((∀ a b : {port : Port // port ≠ removed},
          (caiFuRestrictedPartition second removed).r a b) ∧
        (∀ a b : {port : Port // port ≠ removed},
          (caiFuRestrictedPartition first removed).r a b →
            a = b) ∧
        first.r survivor removed ∧
        (∀ port : Port, first.r removed port →
          port = removed ∨ port = survivor))) := by
  obtain ⟨anchor, firstWitness, secondWitness,
    hfirstDistinct, hsecondDistinct, hfirstRel,
    hsecondRel, hwhich⟩ :=
    caiFuIncompatibleGeometry_extractThreePorts
      first second hfailure
  rcases hwhich with hnotSecond | hnotFirst
  · obtain ⟨hwitnessDistinct, hwhole, hdiscrete⟩ :=
      caiFu_threePortGeometry_left first second
        hcard anchor firstWitness secondWitness
        hfirstDistinct hsecondDistinct
        hfirstRel hsecondRel hnotSecond
    refine ⟨secondWitness, anchor,
      hsecondDistinct, Or.inl
        ⟨hwhole, hdiscrete, hsecondRel, ?_⟩⟩
    exact caiFu_threePort_crossedPairClass
      second hcard anchor firstWitness secondWitness
      hfirstDistinct hsecondDistinct hwitnessDistinct
      hsecondRel hnotSecond
  · obtain ⟨hwitnessDistinct, hwhole, hdiscrete⟩ :=
      caiFu_threePortGeometry_left second first
        hcard anchor secondWitness firstWitness
        hsecondDistinct hfirstDistinct
        hsecondRel hfirstRel hnotFirst
    refine ⟨firstWitness, anchor,
      hfirstDistinct, Or.inr
        ⟨hwhole, hdiscrete, hfirstRel, ?_⟩⟩
    exact caiFu_threePort_crossedPairClass
      first hcard anchor secondWitness firstWitness
      hsecondDistinct hfirstDistinct hwitnessDistinct
      hfirstRel hnotFirst

end SymPlGH.Bridge
