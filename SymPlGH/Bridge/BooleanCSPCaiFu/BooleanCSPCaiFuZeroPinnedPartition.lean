module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroWeightSmallBlock

/-!
# Primitive geometry after a zero pin on a larger block

If the selected primitive block has several surviving ports, fixing
the removed port to zero leaves only one supported assignment on
that block. Its surviving ports therefore become singleton blocks.
Every other primitive block keeps its old partition geometry. This
file records that split as an explicit setoid and proves its exact
relation to the restricted original partition.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Split the selected block of a primitive partition into singleton
ports after deleting one physical port; keep every other block. -/
def caiFuZeroPinnedPartition
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    Setoid {port : Port // port ≠ removed} where
  r := fun first second =>
    first = second ∨
      (¬ partition.r removed first.val ∧
        partition.r first.val second.val)
  iseqv := ⟨
    by intro port; exact Or.inl rfl,
    by
      intro first second h
      rcases h with hsame | ⟨houtside, hrel⟩
      · exact Or.inl hsame.symm
      · right
        constructor
        · intro hremovedSecond
          exact houtside
            (partition.iseqv.trans hremovedSecond
              (partition.iseqv.symm hrel))
        · exact partition.iseqv.symm hrel,
    by
      intro first middle last hfirst hsecond
      rcases hfirst with hsame | ⟨houtside, hfirstRel⟩
      · subst middle
        exact hsecond
      rcases hsecond with hsame | ⟨_, hsecondRel⟩
      · subst last
        exact Or.inr ⟨houtside, hfirstRel⟩
      · exact Or.inr ⟨houtside,
          partition.iseqv.trans hfirstRel hsecondRel⟩⟩

/-- The split partition refines the ordinary restricted primitive
partition. -/
theorem caiFuZeroPinnedPartition_refines_restricted
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    {first second : {port : Port // port ≠ removed}}
    (hrelated : (caiFuZeroPinnedPartition
      partition removed).r first second) :
    (caiFuRestrictedPartition
      partition removed).r first second := by
  rcases hrelated with hsame | ⟨_, hrel⟩
  · subst second
    exact (caiFuRestrictedPartition
      partition removed).iseqv.refl first
  · exact hrel

/-- Every surviving port from the old selected block is a
singleton in the zero-pin partition. -/
theorem caiFuZeroPinnedPartition_selected_singleton
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (port : {port : Port // port ≠ removed})
    (hselected : partition.r removed port.val)
    (other : {port : Port // port ≠ removed})
    (hrelated : (caiFuZeroPinnedPartition
      partition removed).r port other) :
    other = port := by
  rcases hrelated with hsame | ⟨houtside, _⟩
  · exact hsame.symm
  · exact False.elim (houtside hselected)

/-- On a class outside the deleted primitive block, the zero-pin
partition and the old restricted partition have identical classes.
-/
theorem caiFuZeroPinnedPartition_outside_class
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (port : {port : Port // port ≠ removed})
    (houtside : ¬ partition.r removed port.val)
    (other : {port : Port // port ≠ removed}) :
    (caiFuZeroPinnedPartition
      partition removed).r port other ↔
      (caiFuRestrictedPartition
        partition removed).r port other := by
  constructor
  · exact caiFuZeroPinnedPartition_refines_restricted
      partition removed
  · intro hrel
    exact Or.inr ⟨houtside, hrel⟩

/-- The zero-pin split and the ordinary restricted partition have
compatible Cai–Fu geometry: every nontrivial split class lies
outside the selected block and remains a whole restricted class. -/
theorem caiFuZeroPinnedPartition_compatible_restricted
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    CaiFuPrimitivePartitionsCompatible
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed) := by
  intro anchor firstWitness secondWitness
    hfirstDistinct _ hfirstRel _ testPort
  have houtside : ¬ partition.r removed anchor.val := by
    intro hselected
    exact hfirstDistinct
      ((caiFuZeroPinnedPartition_selected_singleton
        partition removed anchor hselected
        firstWitness hfirstRel).symm)
  exact caiFuZeroPinnedPartition_outside_class
    partition removed anchor houtside testPort

/-- The pairwise common partition of the zero-pin split and the
ordinary restricted partition is exactly the restricted partition.
No additional port classes are merged. -/
theorem caiFuZeroPinnedPartition_common_eq_restricted
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    caiFuCommonTwoPrimitivePartitions
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_compatible_restricted
        partition removed) =
      caiFuRestrictedPartition partition removed := by
  apply Setoid.ext
  intro first second
  constructor
  · intro h
    rcases h with hsplit | hrestricted | hrestricted
    · exact caiFuZeroPinnedPartition_refines_restricted
        partition removed hsplit
    · exact hrestricted
    · exact hrestricted
  · intro h
    exact Or.inr (Or.inl h)

/-- Every surviving port in the old selected block becomes a
singleton fine block, so the zero-pin partition is discrete on the
entire selected restricted class. -/
theorem caiFuZeroPinnedPartition_selected_discrete
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed) :
    CaiFuDiscreteOnBlock
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed) block := by
  intro first second hblock hrel
  have hquotient : Quotient.mk partition first.val =
      Quotient.mk partition removed := by
    calc
      Quotient.mk partition first.val =
          caiFuRestrictedQuotientMap partition removed
            (Quotient.mk
              (caiFuRestrictedPartition partition removed)
              first) := rfl
      _ = caiFuRestrictedQuotientMap partition removed
            block := congrArg _ hblock
      _ = Quotient.mk partition removed := hselected
  have hselectedFirst : partition.r removed first.val :=
    partition.iseqv.symm (Quotient.exact hquotient)
  exact (caiFuZeroPinnedPartition_selected_singleton
    partition removed first hselectedFirst second hrel).symm

/-- Every unaffected old primitive block remains one whole block
of the zero-pin split partition. -/
theorem caiFuZeroPinnedPartition_outside_whole
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hother : caiFuRestrictedQuotientMap
      partition removed block ≠
        Quotient.mk partition removed) :
    CaiFuWholeFineBlock
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) block := by
  induction block using Quotient.inductionOn with
  | _ anchor =>
      have houtside : ¬ partition.r removed anchor.val := by
        intro hrelated
        exact hother
          (Quotient.sound
            (partition.iseqv.symm hrelated))
      exact caiFuWholeFineBlock_of_class_eq
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed)
        (Quotient.mk
          (caiFuRestrictedPartition partition removed)
          anchor)
        anchor rfl
        (fun port =>
          (caiFuZeroPinnedPartition_outside_class
            partition removed anchor houtside port).symm)

end SymPlGH.Bridge
