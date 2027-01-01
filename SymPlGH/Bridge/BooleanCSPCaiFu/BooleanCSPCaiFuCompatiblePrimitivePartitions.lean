module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePortPartition

/-!
# Cai–Fu compatible primitive partition geometry

The geometric part of Cai–Fu Definition 2.23 says that overlapping
non-singleton blocks in two primitive partitions coincide. For
equivalence relations on ports, this is the statement that if the
classes of an anchor in both partitions contain another port, those
two classes have the same members. Under pairwise compatibility, the
union of three equivalence relations is again an equivalence relation
and gives a finite common coarsening. Support compatibility and the
common factor tables of Lemma 2.25 are separate obligations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Geometric compatibility of two primitive port partitions. If
both classes of an anchor are non-singleton, they coincide. -/
def CaiFuPrimitivePartitionsCompatible
    {Port : Type} (first second : Setoid Port) : Prop :=
  ∀ anchor firstWitness secondWitness : Port,
    anchor ≠ firstWitness → anchor ≠ secondWitness →
    first.r anchor firstWitness →
    second.r anchor secondWitness →
      ∀ port : Port,
        first.r anchor port ↔ second.r anchor port

/-- Compatibility of primitive partitions is symmetric. -/
theorem caiFuPrimitivePartitionsCompatible_symm
    {Port : Type} (first second : Setoid Port)
    (h : CaiFuPrimitivePartitionsCompatible first second) :
    CaiFuPrimitivePartitionsCompatible second first := by
  intro anchor secondWitness firstWitness
    hsecond hfirst hsecondRel hfirstRel port
  exact (h anchor firstWitness secondWitness
    hfirst hsecond hfirstRel hsecondRel port).symm

/-- The mixed transitivity step: a first-partition edge followed by
a second-partition edge lies in the common non-singleton class. -/
theorem caiFuPrimitivePartitionsCompatible_mixedTrans
    {Port : Type} (first second : Setoid Port)
    (hcompatible : CaiFuPrimitivePartitionsCompatible
      first second)
    {start middle finish : Port}
    (hfirst : first.r start middle)
    (hsecond : second.r middle finish) :
    first.r start finish ∨ second.r start finish := by
  by_cases hstart : start = middle
  · subst middle
    exact Or.inr hsecond
  by_cases hfinish : middle = finish
  · subst finish
    exact Or.inl hfirst
  have hclass := hcompatible middle start finish
    (Ne.symm hstart) hfinish
    (first.iseqv.symm hfirst) hsecond
  have hmiddle : first.r middle finish :=
    (hclass finish).mpr hsecond
  exact Or.inl (first.iseqv.trans hfirst hmiddle)

/-- Pairwise geometrically compatible partitions have a common
coarsening: the union of their equivalence relations is already
transitive, so no additional blocks are created. -/
def caiFuCommonThreePrimitivePartitions
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third) : Setoid Port where
  r := fun start finish =>
    first.r start finish ∨ second.r start finish ∨
      third.r start finish
  iseqv := ⟨
    by intro port; exact Or.inl (first.iseqv.refl port),
    by
      intro start finish h
      rcases h with hfirst | hsecond | hthird
      · exact Or.inl (first.iseqv.symm hfirst)
      · exact Or.inr (Or.inl (second.iseqv.symm hsecond))
      · exact Or.inr (Or.inr (third.iseqv.symm hthird)),
    by
      intro start middle finish hleft hright
      rcases hleft with hF | hS | hT
      · rcases hright with hF' | hS' | hT'
        · exact Or.inl (first.iseqv.trans hF hF')
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            first second hfirstSecond hF hS' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            first third hfirstThird hF hT' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      · rcases hright with hF' | hS' | hT'
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            second first
            (caiFuPrimitivePartitionsCompatible_symm
              first second hfirstSecond) hS hF' with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inl
            (second.iseqv.trans hS hS'))
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            second third hsecondThird hS hT' with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · rcases hright with hF' | hS' | hT'
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            third first
            (caiFuPrimitivePartitionsCompatible_symm
              first third hfirstThird) hT hF' with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        · rcases caiFuPrimitivePartitionsCompatible_mixedTrans
            third second
            (caiFuPrimitivePartitionsCompatible_symm
              second third hsecondThird) hT hS' with h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr
            (third.iseqv.trans hT hT'))⟩

/-- Every original primitive block is contained in a common block. -/
theorem caiFuCommonThreePrimitivePartitions_containsFirst
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {start finish : Port}
    (h : first.r start finish) :
    (caiFuCommonThreePrimitivePartitions first second third
      hfirstSecond hfirstThird hsecondThird).r start finish :=
  Or.inl h

/-- The common refinement of three pairwise compatible primitive partitions is finer than the
    second partition. -/
theorem caiFuCommonThreePrimitivePartitions_containsSecond
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {start finish : Port}
    (h : second.r start finish) :
    (caiFuCommonThreePrimitivePartitions first second third
      hfirstSecond hfirstThird hsecondThird).r start finish :=
  Or.inr (Or.inl h)

/-- The common refinement of three pairwise compatible primitive partitions is finer than the third
    partition. -/
theorem caiFuCommonThreePrimitivePartitions_containsThird
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {start finish : Port}
    (h : third.r start finish) :
    (caiFuCommonThreePrimitivePartitions first second third
      hfirstSecond hfirstThird hsecondThird).r start finish :=
  Or.inr (Or.inr h)

/-- Once the first partition has a non-singleton edge inside a
common block, its whole class is already that common block. -/
theorem caiFuCommonThree_class_eq_first_of_nontrivial
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {anchor witness : Port}
    (hneq : anchor ≠ witness)
    (hfirst : first.r anchor witness) :
    ∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
        first.r anchor port := by
  intro port
  constructor
  · intro hcommon
    rcases hcommon with h | h | h
    · exact h
    · by_cases hsame : anchor = port
      · subst port
        exact first.iseqv.refl anchor
      exact (hfirstSecond anchor witness port
        hneq hsame hfirst h port).mpr h
    · by_cases hsame : anchor = port
      · subst port
        exact first.iseqv.refl anchor
      exact (hfirstThird anchor witness port
        hneq hsame hfirst h port).mpr h
  · exact Or.inl

/-- A non-singleton edge from the second partition likewise fills
its common block. -/
theorem caiFuCommonThree_class_eq_second_of_nontrivial
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {anchor witness : Port}
    (hneq : anchor ≠ witness)
    (hsecond : second.r anchor witness) :
    ∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
        second.r anchor port := by
  intro port
  constructor
  · intro hcommon
    rcases hcommon with h | h | h
    · by_cases hsame : anchor = port
      · subst port
        exact second.iseqv.refl anchor
      exact ((caiFuPrimitivePartitionsCompatible_symm
        first second hfirstSecond) anchor witness port
        hneq hsame hsecond h port).mpr h
    · exact h
    · by_cases hsame : anchor = port
      · subst port
        exact second.iseqv.refl anchor
      exact (hsecondThird anchor witness port
        hneq hsame hsecond h port).mpr h
  · exact fun h => Or.inr (Or.inl h)

/-- The same class equality holds for the third partition. -/
theorem caiFuCommonThree_class_eq_third_of_nontrivial
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {anchor witness : Port}
    (hneq : anchor ≠ witness)
    (hthird : third.r anchor witness) :
    ∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
        third.r anchor port := by
  intro port
  constructor
  · intro hcommon
    rcases hcommon with h | h | h
    · by_cases hsame : anchor = port
      · subst port
        exact third.iseqv.refl anchor
      exact ((caiFuPrimitivePartitionsCompatible_symm
        first third hfirstThird) anchor witness port
        hneq hsame hthird h port).mpr h
    · by_cases hsame : anchor = port
      · subst port
        exact third.iseqv.refl anchor
      exact ((caiFuPrimitivePartitionsCompatible_symm
        second third hsecondThird) anchor witness port
        hneq hsame hthird h port).mpr h
    · exact h
  · exact fun h => Or.inr (Or.inr h)

/-- Every non-singleton common block is exactly a non-singleton
block of one original partition, not a new union of several blocks. -/
theorem caiFuCommonThree_nontrivialClass_fromSource
    {Port : Type}
    (first second third : Setoid Port)
    (hfirstSecond : CaiFuPrimitivePartitionsCompatible
      first second)
    (hfirstThird : CaiFuPrimitivePartitionsCompatible
      first third)
    (hsecondThird : CaiFuPrimitivePartitionsCompatible
      second third)
    {anchor witness : Port}
    (hneq : anchor ≠ witness)
    (hcommon :
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r
          anchor witness) :
    (∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
          first.r anchor port) ∨
    (∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
          second.r anchor port) ∨
    (∀ port : Port,
      (caiFuCommonThreePrimitivePartitions first second third
        hfirstSecond hfirstThird hsecondThird).r anchor port ↔
          third.r anchor port) := by
  rcases hcommon with h | h | h
  · exact Or.inl (caiFuCommonThree_class_eq_first_of_nontrivial
      first second third hfirstSecond hfirstThird hsecondThird
      hneq h)
  · exact Or.inr (Or.inl
      (caiFuCommonThree_class_eq_second_of_nontrivial
        first second third hfirstSecond hfirstThird hsecondThird
        hneq h))
  · exact Or.inr (Or.inr
      (caiFuCommonThree_class_eq_third_of_nontrivial
        first second third hfirstSecond hfirstThird hsecondThird
        hneq h))

/-- Within a fixed coarse block, a finer primitive partition either
has one whole non-singleton block or is discrete on every port of
that coarse block. This is the geometric dichotomy used when forming
one common factor in Cai–Fu Lemma 2.25. -/
theorem caiFuRefinement_class_wholeOrDiscrete
    {Port : Type} (fine coarse : Setoid Port)
    (hwhole : ∀ {first second : Port},
      first ≠ second → fine.r first second →
        ∀ port, coarse.r first port ↔ fine.r first port)
    (anchor : Port) :
    (∃ witness : Port,
      anchor ≠ witness ∧ fine.r anchor witness ∧
        ∀ port, coarse.r anchor port ↔
          fine.r anchor port) ∨
    (∀ (first second : Port),
      coarse.r anchor first →
      coarse.r anchor second →
      fine.r first second → first = second) := by
  by_cases hexists : ∃ witness : Port,
      anchor ≠ witness ∧ fine.r anchor witness
  · obtain ⟨witness, hneq, hrel⟩ := hexists
    exact Or.inl ⟨witness, hneq, hrel,
      hwhole hneq hrel⟩
  · right
    intro first second hfirst hsecond hrel
    by_contra hneq
    have hfirstAnchor : fine.r first anchor :=
      (hwhole hneq hrel anchor).mp
        (coarse.iseqv.symm hfirst)
    have hanchorFirst : fine.r anchor first :=
      fine.iseqv.symm hfirstAnchor
    by_cases hanchor : anchor = first
    · subst first
      exact hexists ⟨second, hneq, hrel⟩
    · exact hexists ⟨first, hanchor, hanchorFirst⟩

/-- A refinement of port equivalences induces a map from its
primitive blocks to the coarser blocks. -/
def caiFuPartitionQuotientMap
    {Port : Type} (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second) :
    Quotient fine → Quotient coarse :=
  Quotient.lift (fun port => Quotient.mk coarse port)
    (fun _first _second hrelated =>
      Quotient.sound (hcontains hrelated))

/-- The quotient map from a finer to a coarser partition sends the class of a port to its class. -/
@[simp] theorem caiFuPartitionQuotientMap_mk
    {Port : Type} (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (port : Port) :
    caiFuPartitionQuotientMap fine coarse hcontains
      (Quotient.mk fine port) =
        Quotient.mk coarse port :=
  rfl

/-- Every coarser block contains a port and is hit by a finer
block, so refinement maps are surjective. -/
theorem caiFuPartitionQuotientMap_surjective
    {Port : Type} (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second) :
    Function.Surjective
      (caiFuPartitionQuotientMap fine coarse hcontains) := by
  intro block
  induction block using Quotient.inductionOn with
  | _ port =>
      exact ⟨Quotient.mk fine port, rfl⟩

end SymPlGH.Bridge
