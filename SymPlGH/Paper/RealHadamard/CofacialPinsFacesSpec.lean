module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramRows

/-!
# The evaluation with pins on several faces

A pin of a code with `64 k` states carries the colour `s mod 64` and the face
`s / 64`. Forgetting the faces gives a code with sixty-four states, whose pinned
graph value is the target. Under the promise (pins on distinct vertices, the face
apex graph plane) the numeric evaluator with `k` faces returns it: the solution
sum splits into the sector sums, each sector system has the sector as solution
set, and the sector phase has degree two.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured

variable {k : ℕ}

/-- The code with the faces of the pins forgotten. -/
def colourOnlyCode (source : PinnedGraphCode (64 * k)) : PinnedGraphCode 64 :=
  ⟨(source.val.1, colourPins source.val.2), fun pin hpin => by
    simp only [colourPins, List.mem_map] at hpin
    obtain ⟨p, hp, rfl⟩ := hpin
    exact ⟨(source.property p hp).1, Nat.mod_lt _ (by norm_num)⟩⟩

/-- The face of a pinned vertex: its state divided by sixty-four. -/
def pinFace (hk : 0 < k) (source : PinnedGraphCode (64 * k))
    (v : Fin source.val.1.val.variableCount) :
    Fin k :=
  ⟨(pinState (by omega) source v).val / 64, by
    have := (pinState (by omega) source v).isLt
    omega⟩

/-- The promise with `k` faces: every vertex is pinned at most once, and the pins
lie on their faces. -/
def FacesPromise (hk : 0 < k) (source : PinnedGraphCode (64 * k)) : Prop :=
  (source.pins.map Prod.fst).Nodup ∧
    (faceApexGraph (codeGraph source.val.1) (pinnedSet source) (pinFace hk source)).IsPlane

theorem nodup_pins_iff {d : ℕ} (source : PinnedGraphCode d) :
    (source.pins.map Prod.fst).Nodup ↔ (source.val.2.map Prod.fst).Nodup := by
  have h := pinnedGraphCode_pins_raw source
  have e : source.val.2.map Prod.fst = (source.pins.map Prod.fst).map Fin.val := by
    rw [← h, List.map_map, List.map_map]; rfl
  rw [e, List.nodup_map_iff Fin.val_injective]

theorem mem_pinnedSet_iff {d : ℕ} (source : PinnedGraphCode d)
    (v : Fin source.val.1.val.variableCount) :
    v ∈ pinnedSet source ↔ ∃ s, (v.val, s) ∈ source.val.2 := by
  have h := pinnedGraphCode_pins_raw source
  simp only [pinnedSet, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨pin, hpin, rfl⟩
    exact ⟨pin.2.val, by rw [← h]; exact List.mem_map.mpr ⟨pin, hpin, rfl⟩⟩
  · rintro ⟨s, hs⟩
    rw [← h] at hs
    obtain ⟨pin, hpin, he⟩ := List.mem_map.mp hs
    exact ⟨pin, hpin, Fin.ext (congrArg Prod.fst he)⟩

theorem colourOnlyCode_nodup (source : PinnedGraphCode (64 * k))
    (hnodup : (source.pins.map Prod.fst).Nodup) :
    ((colourOnlyCode source).pins.map Prod.fst).Nodup := by
  rw [nodup_pins_iff] at hnodup ⊢
  have : (colourOnlyCode source).val.2.map Prod.fst = source.val.2.map Prod.fst := by
    simp [colourOnlyCode, colourPins, Function.comp_def]
  rw [this]
  exact hnodup

theorem colourOnlyCode_pinnedSet (source : PinnedGraphCode (64 * k))
    (v : Fin source.val.1.val.variableCount) :
    v ∈ pinnedSet (colourOnlyCode source) ↔ v ∈ pinnedSet source := by
  refine (mem_pinnedSet_iff (colourOnlyCode source) v).trans
      (Iff.trans ?_ (mem_pinnedSet_iff source v).symm)
  change (∃ s, (v.val, s) ∈ colourPins source.val.2) ↔ ∃ s, (v.val, s) ∈ source.val.2
  simp only [colourPins, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, p, hp, h1, -⟩
    exact ⟨p.2, by rw [← h1]; exact hp⟩
  · rintro ⟨s, hs⟩
    exact ⟨s % 64, (v.val, s), hs, rfl, rfl⟩

end SymPlGH.Paper.RealHadamard
