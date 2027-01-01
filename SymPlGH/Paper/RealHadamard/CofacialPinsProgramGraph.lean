module

public import SymPlGH.Paper.RealHadamard.CofacialPinsTwist
public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedCode

/-!
# Pinned graph codes for the twinned double of the twist

The input of the polynomial-time evaluation is a checked graph word with an
ordered row of vertex/state pins. The sixty-four states are the colours
`(shore, index, twin bit)` of the twinned double `M(H)` of the twist of order
sixteen, read as `32 · shore + 2 · index + twin bit`. With each vertex pinned at
most once, the pinned graph value is the pinned partition function of the
multigraph of the code, the pins being the pinned vertices with their colours.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix

/-- The colour of a state: `s = 32 · shore + 2 · index + twin bit`. -/
def twistColour : Fin 64 ≃ Colour 16 where
  toFun s := (decide (32 ≤ s.val), ⟨s.val / 2 % 16, Nat.mod_lt _ (by norm_num)⟩,
    decide (s.val % 2 = 1))
  invFun c := ⟨32 * c.1.toNat + 2 * c.2.1.val + c.2.2.toNat, by
    rcases c with ⟨a, i, b⟩
    have hi := i.isLt
    cases a <;> cases b <;> simp <;> omega⟩
  left_inv s := by revert s; decide
  right_inv c := by
    rcases c with ⟨a, i, b⟩
    revert a i b; decide

/-- The table of the twinned double of the twist on the sixty-four states. -/
def twistDoubleTable (a b : Fin 64) : ℤ :=
  twinnedDouble twist16 (twistColour a) (twistColour b)

/-- The multigraph of a checked graph code: one edge occurrence per stored
binary constraint, from its first to its second entry. -/
def codeGraph (code : Code) : MultiGraph (Fin code.val.variableCount)
    (Fin code.val.constraints.length) where
  src e := code.val.variableAt code.prop e ⟨0, by simp [binaryFamily]⟩
  dst e := code.val.variableAt code.prop e ⟨1, by simp [binaryFamily]⟩

/-- The numeric edge occurrences of a pinned graph code. -/
def codeEdges {d : ℕ} (source : PinnedGraphCode d) : List (ℕ × ℕ) :=
  (edgesOfCode source.val.1).map fun e => (e.1.val, e.2.val)

/-- The pinned vertices. -/
def pinnedSet {d : ℕ} (source : PinnedGraphCode d) : Finset (Fin source.val.1.val.variableCount) :=
  (source.pins.map Prod.fst).toFinset

/-- The state of the first pin at a vertex (`0` at a free vertex). -/
def pinState {d : ℕ} (hd : 0 < d) (source : PinnedGraphCode d)
    (v : Fin source.val.1.val.variableCount) :
    Fin d :=
  ((source.pins.find? fun pin => pin.1 = v).map Prod.snd).getD ⟨0, hd⟩

/-- The promise of the evaluation: every vertex is pinned at most once, and the
pinned vertices lie on one face of the multigraph of the code. -/
def CofacialPinsPromise (source : PinnedGraphCode 64) : Prop :=
  (source.pins.map Prod.fst).Nodup ∧ (apexGraph (codeGraph source.val.1) (pinnedSet source)).IsPlane

theorem pinState_of_mem {d : ℕ} (hd : 0 < d) (source : PinnedGraphCode d)
    (hnodup : (source.pins.map Prod.fst).Nodup) {pin : Fin source.val.1.val.variableCount × Fin d}
    (hpin : pin ∈ source.pins) : pinState hd source pin.1 = pin.2 := by
  unfold pinState
  generalize source.pins = pins at hnodup hpin
  induction pins with
  | nil => simp at hpin
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rcases List.mem_cons.mp hpin with rfl | htail
    · simp
    · have hne : head.1 ≠ pin.1 := fun h => hnodup.1 ⟨pin, htail, h.symm⟩
      simp only [List.find?_cons, hne, decide_false]
      exact ih hnodup.2 htail

theorem compatible_iff {d : ℕ} (hd : 0 < d) (source : PinnedGraphCode d)
    (hnodup : (source.pins.map Prod.fst).Nodup) (a : Fin source.val.1.val.variableCount → Fin d) :
    ExponentPinCompatible source.pins a ↔ ∀ v ∈ pinnedSet source, a v = pinState hd source v := by
  constructor
  · intro h v hv
    simp only [pinnedSet, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨pin, hpin, rfl⟩ := hv
    rw [h pin hpin, pinState_of_mem hd source hnodup hpin]
  · intro h pin hpin
    have hv : pin.1 ∈ pinnedSet source := by
      simp only [pinnedSet, List.mem_toFinset, List.mem_map]
      exact ⟨pin, hpin, rfl⟩
    rw [h pin.1 hv, pinState_of_mem hd source hnodup hpin]

/-- With each vertex pinned at most once, the pinned graph value of the twinned
double is its pinned partition function on the multigraph of the code. -/
theorem pinnedGraphValue_twistDoubleTable (source : PinnedGraphCode 64)
    (hnodup : (source.pins.map Prod.fst).Nodup) :
    pinnedGraphValue twistDoubleTable source =
      pinnedPartitionFunction (codeGraph source.val.1) (twinnedDouble twist16) (pinnedSet source)
        (fun v => twistColour (pinState (by norm_num) source v)) := by
  classical
  unfold pinnedGraphValue pinnedPartitionFunction
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) twistColour) _ _ fun a => ?_
  have hc := compatible_iff (by norm_num) source hnodup a
  have hc' : (∀ v ∈ pinnedSet source, a v = pinState (by norm_num) source v) ↔
      ∀ v ∈ pinnedSet source, (Equiv.arrowCongr (Equiv.refl _) twistColour a) v =
        twistColour (pinState (by norm_num) source v) := by
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id,
      EmbeddingLike.apply_eq_iff_eq]
  rw [if_congr (hc.trans hc') rfl rfl]
  congr 1
  unfold edgeWeight edgesOfCode
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

end SymPlGH.Paper.RealHadamard
