module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuIncompatibilityBlockExtraction

/-!
# Whole-or-discrete geometry of an incompatible common block

Each primitive source partition is either one whole block or a
collection of singleton blocks inside a pairwise common block.
Combined with the nontrivial bad-block extraction, this isolates
the two geometric shapes in Cai–Fu Theorem 3.5's compatible-
partition incompatibility argument.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A fine partition is discrete on a particular coarse block. -/
def CaiFuDiscreteOnBlock
    {Port : Type} (fine coarse : Setoid Port)
    (block : Quotient coarse) : Prop :=
  ∀ first second : Port,
    Quotient.mk coarse first = block →
    fine.r first second → first = second

/-- If every nontrivial fine class already fills its coarse class,
then on each coarse block the fine partition is whole or discrete. -/
theorem caiFuRefinement_wholeOrDiscrete_onBlock
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (hwholeClass : ∀ {first second : Port},
      first ≠ second → fine.r first second →
        ∀ port, coarse.r first port ↔ fine.r first port)
    (block : Quotient coarse) :
    CaiFuWholeFineBlock fine coarse hcontains block ∨
      CaiFuDiscreteOnBlock fine coarse block := by
  induction block using Quotient.inductionOn with
  | _ anchor =>
      rcases caiFuRefinement_class_wholeOrDiscrete
        fine coarse hwholeClass anchor with
        ⟨_, _, _, hclass⟩ | hdiscrete
      · exact Or.inl <|
          caiFuWholeFineBlock_of_class_eq
            fine coarse hcontains
            (Quotient.mk coarse anchor)
            anchor rfl hclass
      · right
        intro first second hblock hrel
        have hfirst : coarse.r anchor first :=
          Quotient.exact hblock.symm
        have hsecond : coarse.r anchor second :=
          coarse.iseqv.trans hfirst (hcontains hrel)
        exact hdiscrete first second hfirst hsecond hrel

/-- The first primitive partition is whole or discrete on every
block of its pairwise common partition. -/
theorem caiFuCommonTwo_first_wholeOrDiscrete
    {Port : Type}
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)) :
    CaiFuWholeFineBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry) block ∨
    CaiFuDiscreteOnBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block := by
  apply caiFuRefinement_wholeOrDiscrete_onBlock
    first
    (caiFuCommonTwoPrimitivePartitions
      first second hgeometry)
    (caiFuCommonTwo_containsFirst
      first second hgeometry)
  intro anchor witness hneq hrel
  exact caiFuCommonThree_class_eq_first_of_nontrivial
    first second second hgeometry hgeometry
    (caiFuPrimitivePartitionsCompatible_refl second)
    hneq hrel

/-- The second primitive partition has the same whole-or-discrete
alternative on each pairwise common block. -/
theorem caiFuCommonTwo_second_wholeOrDiscrete
    {Port : Type}
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)) :
    CaiFuWholeFineBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry) block ∨
    CaiFuDiscreteOnBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block := by
  apply caiFuRefinement_wholeOrDiscrete_onBlock
    second
    (caiFuCommonTwoPrimitivePartitions
      first second hgeometry)
    (caiFuCommonTwo_containsSecond
      first second hgeometry)
  intro anchor witness hneq hrel
  exact caiFuCommonThree_class_eq_second_of_nontrivial
    first second second hgeometry hgeometry
    (caiFuPrimitivePartitionsCompatible_refl second)
    hneq hrel

/-- The three possible geometric shapes of a nontrivial pairwise
common primitive block: both whole, first whole and second
discrete, or first discrete and second whole. -/
def CaiFuCommonBlockShape
    {Port : Type}
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)) : Prop :=
  (CaiFuWholeFineBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry) block ∧
    CaiFuWholeFineBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry) block) ∨
  (CaiFuWholeFineBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry) block ∧
    CaiFuDiscreteOnBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block) ∨
  (CaiFuDiscreteOnBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) block ∧
    CaiFuWholeFineBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry) block)

/-- An incompatible pair with compatible primitive partitions has
a bad nontrivial common block in one of the three geometric shapes
used by Cai–Fu's arity-reduction proof. -/
theorem CaiFuCompatibleType.failure_commonBlockShape
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry),
      CaiFuIncompatibleCommonBlock
        firstP.partition secondP.partition hgeometry
        firstP.factor secondP.factor block ∧
      CaiFuCommonBlockShape
        firstP.partition secondP.partition hgeometry
        block := by
  obtain ⟨block, hbad, hwhole⟩ :=
    CaiFuCompatibleType.failure_wholeSource
      firstP secondP hgeometry hfailure
  refine ⟨block, hbad, ?_⟩
  rcases hwhole with hfirstWhole | hsecondWhole
  · rcases caiFuCommonTwo_second_wholeOrDiscrete
      firstP.partition secondP.partition hgeometry block with
      hsecondWhole | hsecondDiscrete
    · exact Or.inl ⟨hfirstWhole, hsecondWhole⟩
    · exact Or.inr (Or.inl
        ⟨hfirstWhole, hsecondDiscrete⟩)
  · rcases caiFuCommonTwo_first_wholeOrDiscrete
      firstP.partition secondP.partition hgeometry block with
      hfirstWhole | hfirstDiscrete
    · exact Or.inl ⟨hfirstWhole, hsecondWhole⟩
    · exact Or.inr (Or.inr
        ⟨hfirstDiscrete, hsecondWhole⟩)

end SymPlGH.Bridge
