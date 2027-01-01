module

public import SymPlGH.Paper.Witnesses.PinnedShoresOfDouble
public import SymPlGH.Paper.Witnesses.PinnedShores
public import SymPlGH.Paper.Witnesses.RankOneProgram

/-!
# Pinned evaluation with shores from pinned evaluation of the double

The value of a block on a pinned input with shores is computed from the
pinned values of its bipartite double (`shorePinnedValue_eq_sum_addFacePin`):
the machine reads the edges and the shore pairs, tests that the shore is
proper, reads the shore of the face vertex, and sums the double's pinned
values with each colour of that shore prescribed at the face vertex
(`shorePinnedEvaluation_of_double`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Bridge
open scoped BigOperators

abbrev natPairsE := BitEncoding.nat.prod BitEncoding.nat

/-! ### Reading the record of a pinned input -/

theorem fp_ofRecord {q : ℕ} {β : Type} {eb : PlanarHom.Complexity.BitEncoding β} {f : PinRecord → β}
    (h : FP (bz recordWord recordWord_injective) eb f) :
    FP (pinnedBits q) eb (fun input => f input.record) := by
  refine tm2_pullback h PinnedFaceInput.record (fun input => ?_) (fun _ => rfl)
  change SymPlGH.Bridge.encodeAlphabetWord (encodePinnedFaceInput input) =
    SymPlGH.Bridge.encodeAlphabetWord (recordWord input.record)
  rw [encodePinnedFaceInput_eq_record]

theorem fp_recordGraphEdges :
    FP (bz recordWord recordWord_injective) natPairsE.list (fun r : PinRecord => r.1.edges) :=
  (fp_recordGraphWord.comp fp_graphEdges).congr fun _ => rfl

theorem fp_recordFaceSource :
    FP (bz recordWord recordWord_injective) BitEncoding.nat
      (fun r : PinRecord => edgeSource r.1.edges r.2.2.1.1) :=
  ((fp_recordGraphEdges.pair (fp_recordDartWord.comp fp_dartEdge)).comp
    (PlanarHom.PfaffianList.fp_at natPairsE (0, 0))).comp
    (fp_fst BitEncoding.nat BitEncoding.nat)

theorem faceSource_record {q : ℕ} (input : PinnedFaceInput q) :
    edgeSource input.record.1.edges input.record.2.2.1.1 = input.faceVertex.val := by
  unfold edgeSource PinnedFaceInput.record PinnedFaceInput.faceVertex
    PlanarHom.PfaffianList.lookup
  simp only
  rw [List.getElem?_eq_getElem input.face.1.isLt]
  rfl

/-! ### The shore of a vertex and the test of a proper shore -/

/-- The shore read from a list of shore pairs at a vertex. -/
def sideAt (pairs : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  decide ((PlanarHom.PfaffianList.lookup (0, 0) pairs v).2 = 1)

/-- The shore pairs give a proper shore of an edge list. -/
def properTest (edges pairs : List (ℕ × ℕ)) : Bool :=
  !(edges.any fun e => sideAt pairs e.1 == sideAt pairs e.2)

theorem sideAt_shorePairs {n : ℕ} (s : Fin n → Bool) (v : Fin n) : sideAt (shorePairs s) v.val =
    s v := by
  unfold sideAt shorePairs PlanarHom.PfaffianList.lookup
  rw [List.getElem?_ofFn]
  simp only [v.isLt, dite_true, Option.getD_some]
  by_cases h : s v <;> simp [h]

theorem properTest_iff {q : ℕ} (input : PinnedFaceInput q) (s : Fin input.graph.vertices → Bool) :
    properTest input.graph.edges (shorePairs s) = true ↔
      IsProperShore (codeGraph input.graph input.valid) s := by
  unfold properTest IsProperShore
  rw [Bool.not_eq_true', List.any_eq_false]
  constructor
  · intro h e
    have hmem : input.graph.edges.get e ∈ input.graph.edges := List.get_mem _ _
    have := h _ hmem
    have hsrc := sideAt_shorePairs s ((codeGraph input.graph input.valid).src e)
    have hdst := sideAt_shorePairs s ((codeGraph input.graph input.valid).dst e)
    intro heq
    apply this
    rw [show (input.graph.edges.get e).1 = ((codeGraph input.graph input.valid).src e).val from rfl,
      show (input.graph.edges.get e).2 = ((codeGraph input.graph input.valid).dst e).val from rfl,
      hsrc, hdst, heq, beq_self_eq_true]
  · intro h ed hed
    obtain ⟨e, he⟩ := List.mem_iff_get.mp hed
    have hsrc := sideAt_shorePairs s ((codeGraph input.graph input.valid).src e)
    have hdst := sideAt_shorePairs s ((codeGraph input.graph input.valid).dst e)
    rw [← he, show (input.graph.edges.get e).1 =
        ((codeGraph input.graph input.valid).src e).val from rfl,
      show (input.graph.edges.get e).2 = ((codeGraph input.graph input.valid).dst e).val from rfl,
      hsrc, hdst]
    simpa using h e

theorem fp_sideAt : FP (natPairsE.list.prod BitEncoding.nat) BitEncoding.bool
    (fun p : List (ℕ × ℕ) × ℕ => sideAt p.1 p.2) :=
  (((PlanarHom.PfaffianList.fp_at natPairsE (0, 0)).comp
    (fp_snd BitEncoding.nat BitEncoding.nat)).pair
    (fp_const _ BitEncoding.nat 1)).comp PlanarHom.NatListSumMachines.fp_equal

theorem fp_properTest : FP (natPairsE.list.prod natPairsE.list) BitEncoding.bool
    (fun p : List (ℕ × ℕ) × List (ℕ × ℕ) => properTest p.1 p.2) := by
  have hpair : FP (natPairsE.list.prod natPairsE) BitEncoding.bool
      (fun c : List (ℕ × ℕ) × (ℕ × ℕ) => sideAt c.1 c.2.1 == sideAt c.1 c.2.2) :=
    ((((fp_fst natPairsE.list natPairsE).pair ((fp_snd natPairsE.list natPairsE).comp
        (fp_fst BitEncoding.nat BitEncoding.nat))).comp fp_sideAt).pair
      (((fp_fst natPairsE.list natPairsE).pair ((fp_snd natPairsE.list natPairsE).comp
        (fp_snd BitEncoding.nat BitEncoding.nat))).comp fp_sideAt)).comp
      (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_gate fun b => b.1 == b.2)
  have hmap := ((fp_snd natPairsE.list natPairsE.list).pair
      (fp_fst natPairsE.list natPairsE.list)).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext natPairsE.list natPairsE BitEncoding.bool _
        hpair)
  have hany := hmap.comp (PlanarHom.ListPredicateMachines.fp_any BitEncoding.bool id (fp_id _))
  refine (hany.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
      not)).congr
    fun p => ?_
  unfold properTest
  simp [List.any_map, Function.comp_def]

/-! ### The machine -/

variable {l r : ℕ}

/-- **Pinned evaluation with shores from pinned one-face evaluation of the
double.** -/
theorem shorePinnedEvaluation_of_double (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (hD : PinnedSheetEvaluation (.sorted F B)) : ShorePinnedEvaluation F B := by
  classical
  let P := (SymPlGH.Assembly.EdgeProblem.sorted F B).member.2
  have hP : P.interaction.table = SymPlGH.TwoSorted.symmetricBlock B := rfl
  rw [shorePinnedEvaluation_iff_fp]
  let basis := F.planarHomBasis
  have hin := fp_shoreInput (l := l) (r := r)
  have hpairs := fp_shorePairs (l := l) (r := r)
  have hdouble : FP (pinnedBits (l + r)) (numberFieldEncoding basis) (pinnedValue P) :=
    fp_of_hasPolynomialTimeAlgorithm F hD
  have hedges : FP (shoreBits l r) natPairsE.list
      (fun si : PinnedShoreInput l r => si.input.graph.edges) :=
    (hin.comp (fp_ofRecord fp_recordGraphEdges)).congr fun _ => rfl
  have hv₀ : FP (shoreBits l r) BitEncoding.nat
      (fun si : PinnedShoreInput l r => si.input.faceVertex.val) :=
    (hin.comp (fp_ofRecord fp_recordFaceSource)).congr fun si => faceSource_record si.input
  have hproper : FP (shoreBits l r) BitEncoding.bool
      (fun si : PinnedShoreInput l r => decide
          (properTest si.input.graph.edges (shorePairs si.shore) = true)) :=
    ((hedges.pair hpairs).comp fp_properTest).congr fun si => by simp
  have hside : FP (shoreBits l r) BitEncoding.bool
      (fun si : PinnedShoreInput l r => sideAt (shorePairs si.shore) si.input.faceVertex.val) :=
    (hpairs.pair hv₀).comp fp_sideAt
  have hterm : ∀ c : Fin (l + r), FP (shoreBits l r) (numberFieldEncoding basis)
      (fun si : PinnedShoreInput l r =>
        if isLeftColour c = sideAt (shorePairs si.shore) si.input.faceVertex.val then
          pinnedValue P (si.input.addFacePin c) else 0) := fun c =>
    FP.ite ((hside.comp (PlanarHom.ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool
        fun b => decide (isLeftColour c = b))).congr fun _ => rfl)
      ((hin.comp (fp_addFacePin c)).comp hdouble) (fp_const _ _ 0)
  have hsum := fp_finsetSum basis (shoreBits l r) Finset.univ _ fun c _ => hterm c
  refine (FP.ite hproper hsum (fp_const _ _ 0)).congr fun si => ?_
  by_cases hp : properTest si.input.graph.edges (shorePairs si.shore) = true
  · rw [ite_eq_left hp]
    have hs := (properTest_iff si.input si.shore).mp hp
    refine Eq.trans ?_ (shorePinnedValue_eq_sum_addFacePin P B hP si hs).symm
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sideAt_shorePairs]
    exact ite_eq_of_iff Iff.rfl rfl rfl
  · rw [ite_eq_right hp]
    obtain ⟨e, he⟩ : ∃ e, si.shore ((codeGraph si.input.graph si.input.valid).src e) =
        si.shore ((codeGraph si.input.graph si.input.valid).dst e) := by
      by_contra hne
      apply hp
      refine (properTest_iff si.input si.shore).mpr fun e heq => hne ⟨e, heq⟩
    exact (shorePinnedValue_eq_zero_of_edge B si he).symm

end SymPlGH.Paper.Witnesses
