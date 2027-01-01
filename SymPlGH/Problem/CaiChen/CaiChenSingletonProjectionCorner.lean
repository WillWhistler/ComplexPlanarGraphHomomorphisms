module

public import SymPlGH.Problem.CaiChen.CaiChenBlockRankOneSupport

/-!
# Singleton corners after ordering and hiding coordinates

The finite operation-table splice uses one displayed coordinate after
a block of already fixed coordinates. An arbitrary ordering of the
remaining coordinates gives an equality-free projection of a generated
support relation. The block-rank-one purification resource fills its
missing singleton corner.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d arity visible hidden : ℕ}

/-- The first visible block of a full assignment in a specified
coordinate order. -/
def orderedSingletonRow
    (order : Fin ((visible + 1) + hidden) ≃ Fin arity)
    (assignment : Fin arity → Fin d) :
    Fin visible → Fin d :=
  fun i => assignment
    (order (Fin.castAdd hidden (Fin.castAdd 1 i)))

/-- The selected coordinate after the first visible block. -/
def orderedSingletonValue
    (order : Fin ((visible + 1) + hidden) ≃ Fin arity)
    (assignment : Fin arity → Fin d) : Fin d :=
  assignment
    (order (Fin.castAdd hidden
      (Fin.natAdd visible (0 : Fin 1))))

/-- The hidden suffix in the specified coordinate order. -/
def orderedSingletonTail
    (order : Fin ((visible + 1) + hidden) ≃ Fin arity)
    (assignment : Fin arity → Fin d) :
    Fin hidden → Fin d :=
  fun i => assignment
    (order (Fin.natAdd (visible + 1) i))

/-- The ordered visible row, selected value and hidden suffix
reassemble the original assignment. -/
theorem orderedSingleton_reassemble
    (order : Fin ((visible + 1) + hidden) ≃ Fin arity)
    (assignment : Fin arity → Fin d) :
    (Fin.append
      (Fin.snoc
        (orderedSingletonRow order assignment)
        (orderedSingletonValue order assignment))
      (orderedSingletonTail order assignment)) ∘
        order.symm = assignment := by
  have hcast (i : Fin visible) :
      Fin.castAdd 1 i = i.castSucc := rfl
  have hlast :
      Fin.natAdd visible (0 : Fin 1) =
        Fin.last visible := rfl
  have hvisible :
      Fin.snoc
          (orderedSingletonRow order assignment)
          (orderedSingletonValue order assignment) =
        fun i : Fin (visible + 1) =>
          assignment (order (Fin.castAdd hidden i)) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [orderedSingletonValue, hlast]
    · simp [orderedSingletonRow, hcast]
  have hsplit :=
    Fin.append_castAdd_natAdd
      (f := assignment ∘ order)
  funext i
  have h := congrFun hsplit (order.symm i)
  calc
    (Fin.append
      (Fin.snoc
        (orderedSingletonRow order assignment)
        (orderedSingletonValue order assignment))
      (orderedSingletonTail order assignment))
        (order.symm i) =
      (Fin.append
        (fun j => assignment
          (order (Fin.castAdd hidden j)))
        (fun j => assignment
          (order (Fin.natAdd (visible + 1) j))))
        (order.symm i) := by
          rw [hvisible]
          rfl
    _ = assignment i := by simpa using h

/-- A fourth corner for any primitive-positive generated support
relation after ordering its coordinates into a visible row, one
selected value and a hidden suffix. -/
theorem NonplanarPPRelation.orderedSingletonCorner_of_blockRankOne
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation)
    (order : Fin ((visible + 1) + hidden) ≃ Fin arity)
    (first second third : Fin arity → Fin d)
    (hfirst : relation first)
    (hsecond : relation second)
    (hthird : relation third)
    (hrow : orderedSingletonRow order second =
      orderedSingletonRow order third)
    (hvalue : orderedSingletonValue order first =
      orderedSingletonValue order second) :
    ∃ fourth : Fin arity → Fin d,
      relation fourth ∧
      orderedSingletonRow order fourth =
        orderedSingletonRow order first ∧
      orderedSingletonValue order fourth =
        orderedSingletonValue order third := by
  let reordered :
      (Fin ((visible + 1) + hidden) → Fin d) → Prop :=
    fun assignment => relation (assignment ∘ order.symm)
  have hreordered : NonplanarPPRelation P L
      ((visible + 1) + hidden) reordered :=
    hrelation.reindex order.symm
  let projected : (Fin (visible + 1) → Fin d) → Prop :=
    fun assignment =>
      ∃ tail : Fin hidden → Fin d,
        reordered (Fin.append assignment tail)
  have hprojected : NonplanarPPRelation P L
      (visible + 1) projected :=
    hreordered.existsSuffix_charZero P L
  have hrect :=
    hprojected.lastColumn_rectangular_of_blockRankOne
      P L hblock
  have hcorner (assignment : Fin arity → Fin d)
      (hassignment : relation assignment) :
      projected
        (Fin.snoc
          (orderedSingletonRow order assignment)
          (orderedSingletonValue order assignment)) := by
    refine ⟨orderedSingletonTail order assignment, ?_⟩
    simpa only [reordered,
      orderedSingleton_reassemble] using hassignment
  have hfourth := hrect
    (orderedSingletonRow order first)
    (orderedSingletonRow order second)
    (orderedSingletonValue order first)
    (orderedSingletonValue order third)
    (hcorner first hfirst)
    (by rw [hvalue]; exact hcorner second hsecond)
    (by rw [hrow]; exact hcorner third hthird)
  obtain ⟨tail, htail⟩ := hfourth
  let fourth : Fin arity → Fin d :=
    (Fin.append
      (Fin.snoc
        (orderedSingletonRow order first)
        (orderedSingletonValue order third))
      tail) ∘ order.symm
  refine ⟨fourth, htail, ?_, ?_⟩
  · funext i
    have hcast : Fin.castAdd 1 i = i.castSucc := rfl
    simp [fourth, orderedSingletonRow, hcast]
  · have hlast :
        Fin.natAdd visible (0 : Fin 1) =
          Fin.last visible := rfl
    simp [fourth, orderedSingletonValue, hlast]

end SymPlGH.Problem
