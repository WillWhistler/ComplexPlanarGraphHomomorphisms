module

public import SymPlGH.Paper.Witnesses.PinnedMachines
public import SymPlGH.Paper.Witnesses.SupportSplit

/-!
# Computing a proper shore of a pinned input

Section 48: the bipartite case of the support split needs a proper
two-colouring of the input graph, or the certainty that none exists. The
machine reads the multigraph code of a pinned plane input, runs the parity
solver of the bipartite colouring test
(`PlanarHom.BipartiteRankTwoTractability.coloring`), and writes the side of
every vertex, in the order of the vertices, when the test succeeds.

* `optionBits e d`: optional values, as a success bit followed by a payload
  (the payload `d` when there is no value).
* `properShore`: the shore list of a pinned input, or `none`.
* `fp_properShore`: `properShore` is computed in polynomial time on
  `pinnedBits`.
* `properShore_sound`, `properShore_complete`: a returned list is a proper
  shore of the input graph, and `none` is returned only when the graph has no
  proper shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.BipartiteRankTwoTractability PlanarHom.PlanarityParitySolver

/-! ### Optional values in bits -/

/-- The encoding of optional values: `some a` as the bit `true` with the code
of `a`, and `none` as the bit `false` with the code of the fixed payload `d`. -/
def optionBits {α : Type} (e : PlanarHom.Complexity.BitEncoding α) (d : α) :
    PlanarHom.Complexity.BitEncoding (Option α) :=
  (PlanarHom.Complexity.BitEncoding.bool.prod e).retract
    (fun o => match o with
      | none => (false, d)
      | some a => (true, a))
    (fun p => if p.1 then some p.2 else none)
    (by intro o; cases o <;> rfl)

/-- A machine writing the success bit and the payload computes the optional
value. -/
theorem fp_optionBits_of_tagged {α β : Type} {ea : PlanarHom.Complexity.BitEncoding α}
    {e : PlanarHom.Complexity.BitEncoding β} (d : β)
    {f : α → Option β}
    (h : FP ea (BitEncoding.bool.prod e)
      (fun a => match f a with
        | none => (false, d)
        | some b => (true, b))) :
    FP ea (optionBits e d) f :=
  tm2_pullback h id (fun _ => rfl) (fun _ => rfl)

/-! ### The program -/

/-- The sides read from the assignment of the parity solver, one per vertex
of the multigraph code. -/
def shoreList (g : MixedCode) : List Bool :=
  (List.range g.vertices).map (lookup (coloring g).2)

/-- The proper shore computed from the multigraph code: the side of every
vertex when the code has a proper two-colouring, and `none` otherwise. -/
def codeShore (g : MixedCode) : Option (List Bool) :=
  if (coloring g).1 = true then some (shoreList g) else none

/-- **The proper-shore program.** The sides of the vertices of a pinned input,
in the order of the vertices, under a proper two-colouring of its graph, or
`none` when the graph has no proper two-colouring. -/
def properShore {q : ℕ} (input : PinnedFaceInput q) : Option (List Bool) :=
  codeShore input.graph.toPlanarHomMixedCode

theorem fp_shoreList : FP MixedCode.encoding BitEncoding.bool.list shoreList := by
  have hasg : FP MixedCode.encoding assignmentCode (fun g => (coloring g).2) :=
    fp_coloring.comp (fp_snd BitEncoding.bool assignmentCode)
  have hrange : FP MixedCode.encoding BitEncoding.nat.list (fun g => List.range g.vertices) :=
    ((MixedCode.fp_vertices.comp PlanarHom.UnaryRangeMachines.fp_range).comp
      (PlanarHom.ListReverseMachines.fp_reverse BitEncoding.nat)).congr
      fun g => List.reverse_reverse _
  have hstep : FP (assignmentCode.prod BitEncoding.nat) BitEncoding.bool
      (fun p : PlanarHom.PlanarityParitySolver.Assignment × ℕ => lookup p.1 p.2) :=
    ((fp_snd assignmentCode BitEncoding.nat).pair (fp_fst assignmentCode BitEncoding.nat)).comp
      PlanarHom.PlanarityParitySolver.fp_lookup
  exact ((hasg.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext assignmentCode BitEncoding.nat
      BitEncoding.bool _ hstep)).congr fun g => rfl

theorem fp_codeShore : FP MixedCode.encoding (optionBits BitEncoding.bool.list []) codeShore := by
  apply fp_optionBits_of_tagged
  have hok : FP MixedCode.encoding BitEncoding.bool (fun g => decide ((coloring g).1 = true)) :=
    (fp_coloring.comp (fp_fst BitEncoding.bool assignmentCode)).congr fun g => by simp
  have hsome := (fp_const MixedCode.encoding BitEncoding.bool true).pair fp_shoreList
  have hnone := fp_const MixedCode.encoding (BitEncoding.bool.prod BitEncoding.bool.list)
    (false, ([] : List Bool))
  refine (hok.ite hsome hnone).congr fun g => ?_
  unfold codeShore
  by_cases h : (coloring g).1 = true
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Reading the multigraph code of a pinned input from its bitized word. -/
theorem fp_pinnedMixedCode {q : ℕ} :
    FP (pinnedBits q) MixedCode.encoding
      (fun input : PinnedFaceInput q => input.graph.toPlanarHomMixedCode) := by
  have hparse := tm2_pullback pinnedRecord_parse_polytime (PinnedFaceInput.record (q := q))
    (ea' := encodePinnedFaceInput)
    (f' := fun input : PinnedFaceInput q => (input.graph.toPlanarHomMixedCode, input.pinPairs))
    encodePinnedFaceInput_eq_record (fun _ => rfl)
  have h₁ := SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
    ⟨SymPlGH.Bridge.AlphabetDecodeMachine.unbitizeInputWitness encodePinnedFaceInput
      encodePinnedFaceInput_injective⟩ hparse
  have h₂ : FP (pinnedBits q) (MixedCode.encoding.prod pinPairBits.list)
      (fun input : PinnedFaceInput q => (input.graph.toPlanarHomMixedCode, input.pinPairs)) :=
    tm2_pullback h₁ id (fun _ => rfl) (fun _ => rfl)
  exact h₂.comp (fp_fst MixedCode.encoding pinPairBits.list)

/-- **The proper shore in polynomial time.** A polynomial-time machine reads a
pinned plane input and writes its proper shore, or reports that there is
none. -/
theorem fp_properShore {q : ℕ} :
    FP (pinnedBits q) (optionBits BitEncoding.bool.list []) (properShore (q := q)) :=
  fp_pinnedMixedCode.comp fp_codeShore

/-! ### Correctness -/

theorem codeGraph_edge_mem {q : ℕ} (input : PinnedFaceInput q) (e : Fin input.graph.edges.length) :
    (((codeGraph input.graph input.valid).src e).val,
      (((codeGraph input.graph input.valid).dst e).val, 0)) ∈
      input.graph.toPlanarHomMixedCode.edges := by
  unfold PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode
  exact List.mem_map.mpr ⟨input.graph.edges.get e, List.get_mem _ _, rfl⟩

theorem proper_of_isProperShore {q : ℕ} (input : PinnedFaceInput q)
    {s : Fin input.graph.vertices → Bool}
    (h : IsProperShore (codeGraph input.graph input.valid) s) :
    Proper input.graph.toPlanarHomMixedCode
      (fun i => if hi : i < input.graph.vertices then s ⟨i, hi⟩ else false) := by
  intro t ht
  unfold PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode at ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨e, rfl⟩ := List.get_of_mem hp
  have hv := input.valid e
  have he := h e
  simp only [dite_eq_left hv.1, dite_eq_left hv.2]
  exact he

/-- **A returned list is a proper shore.** Its length is the number of
vertices, and the side it gives to each vertex is a proper two-colouring of
the input graph. -/
theorem properShore_sound {q : ℕ} (input : PinnedFaceInput q) {l : List Bool}
    (h : properShore input = some l) :
    ∃ hl : l.length = input.graph.vertices,
      IsProperShore (codeGraph input.graph input.valid)
          (fun v => l.get ⟨v.val, v.isLt.trans_eq hl.symm⟩) := by
  unfold properShore codeShore at h
  by_cases hok : (coloring input.graph.toPlanarHomMixedCode).1 = true
  · rw [ite_eq_left hok, Option.some.injEq] at h
    subst h
    have hl : (shoreList input.graph.toPlanarHomMixedCode).length = input.graph.vertices := by
      simp [shoreList, PlanarCounting.Statement.GraphCode.toPlanarHomMixedCode]
    refine ⟨hl, fun e => ?_⟩
    have hp := coloring_sound _ hok _ (codeGraph_edge_mem input e)
    simpa [shoreList] using hp
  · rw [ite_eq_right hok] at h
    exact absurd h (by simp)

/-- **`none` only without a proper shore.** When the program reports no
shore, the input graph has no proper two-colouring. -/
theorem properShore_complete {q : ℕ} (input : PinnedFaceInput q) (h : properShore input = none) :
    ¬ ∃ s, IsProperShore (codeGraph input.graph input.valid) s := by
  rintro ⟨s, hs⟩
  unfold properShore codeShore at h
  have hok : (coloring input.graph.toPlanarHomMixedCode).1 = true :=
    (coloring_complete _).mpr ⟨_, proper_of_isProperShore input hs⟩
  rw [ite_eq_left hok] at h
  exact absurd h (by simp)

end SymPlGH.Paper.Witnesses
