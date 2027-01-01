module

public import SymPlGH.Problem.Planar.PlanarHomGraphPromise
public import PlanarHom.PromisedSharpPHardness

/-!
# Promised hardness transfer to the binary GH graph oracle

The one-label mixed source and the binary planar graph oracle have the
same exact value. A normalizer followed by the physical underlying-graph
projection supplies a one-query charged promised reduction, including
noncanonical mixed input words.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.MachineComposition
open PlanarHom.Complexity.PairProjectionMachines

abbrev HomGraph := PlanarHom.Complexity.GraphCode
abbrev homCode : PlanarHom.Complexity.BitEncoding HomGraph :=
  PlanarHom.Complexity.GraphCode.encoding

def mixedRawView (raw : Bits) (h : MixedCode.PlanarInput 1 0 raw) :
    BitEncoding.ValidWord MixedCode.encoding :=
  ⟨raw, by obtain ⟨g, hd, _⟩ := h; exact ⟨g, hd⟩⟩

theorem mixedRawView_planar (raw : Bits)
    (h : MixedCode.PlanarInput 1 0 raw) :
    (mixedRawView raw h).value.PlanarValid 1 0 := by
  obtain ⟨g, hd, hg⟩ := h
  have he : (mixedRawView raw ⟨g, hd, hg⟩).value = g :=
    BitEncoding.ValidWord.value_eq hd
  simpa only [he] using hg

def prepareGraph (view : BitEncoding.ValidWord MixedCode.encoding) :
    Bits × List HomGraph := ([], [view.value.underlying])

theorem fp_prepareGraph :
    FP (BitEncoding.ValidWord.encoding MixedCode.encoding)
      (BitEncoding.bits.prod homCode.list) prepareGraph := by
  have hsingle : FP MixedCode.encoding homCode.list
      (fun g : MixedCode => [g.underlying]) :=
    MixedCode.fp_underlying.comp
      (PlanarHom.FisherCodeMachines.fp_singleton homCode)
  have htyped : FP MixedCode.encoding
      (BitEncoding.bits.prod homCode.list)
      (fun g : MixedCode => ([], [g.underlying])) :=
    (fp_const MixedCode.encoding BitEncoding.bits []).pair hsingle
  have hnormal : FP
      (BitEncoding.ValidWord.encoding MixedCode.encoding)
      MixedCode.encoding BitEncoding.ValidWord.value :=
    ⟨MixedCode.normalizer⟩
  exact (hnormal.comp htyped).congr (fun _ => rfl)

def graphAnswer {q : ℕ} (P : Presentation q)
    (g : HomGraph) : P.field.K :=
  if h : g.PlanarValid then
    value P (PlaneGraphInput.ofPlanarHomPlanarValid g h)
  else 0

def recoverGraph {q : ℕ} (P : Presentation q)
    (pair : Bits × List P.field.K) : P.field.K :=
  pair.2.headD 0

theorem fp_recoverGraph {q : ℕ} (P : Presentation q) :
    FP (BitEncoding.bits.prod
        (numberFieldEncoding P.field.planarHomBasis).list)
      (numberFieldEncoding P.field.planarHomBasis)
      (recoverGraph P) := by
  have h := (fp_snd BitEncoding.bits
      (numberFieldEncoding P.field.planarHomBasis).list).comp
    (PlanarHom.ListDecompositionMachines.fp_headD
      (numberFieldEncoding P.field.planarHomBasis) 0)
  exact h.congr (fun _ => rfl)

/-- The planar one-label mixed problem reduces by one promised, charged
query to the binary planar GH graph oracle. -/
noncomputable def mixedToGraphOracle {q : ℕ} (P : Presentation q) :
    PromisePolyTimeTuringReduction
      (MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1))
      (graphOracleProblem P) := by
  let bound := Classical.choose (graphOracleProblem_answer_bound P)
  have hbound := Classical.choose_spec (graphOracleProblem_answer_bound P)
  apply nonadaptiveReduction (p := bound)
    (BitEncoding.ValidWord.encoding MixedCode.encoding)
    BitEncoding.bits homCode
    (numberFieldEncoding P.field.planarHomBasis)
    (numberFieldEncoding P.field.planarHomBasis)
    (MixedCode.evaluationProblem P.field.planarHomBasis
      (fun _ : Fin 1 => P.interaction.table)
      (fun u : Fin 0 => Fin.elim0 u)
      (fun _ => 1))
    (graphOracleProblem P)
    prepareGraph (graphAnswer P) (recoverGraph P)
    (Classical.choice fp_prepareGraph)
    (Classical.choice (fp_recoverGraph P))
    mixedRawView (fun _ _ => rfl)
  · intro raw h query hquery
    have hp := mixedRawView_planar raw h
    have he : query = (mixedRawView raw h).value.underlying := by
      simpa only [prepareGraph, List.mem_singleton] using hquery
    subst query
    exact ⟨_, homCode.decode_encode _, hp.2⟩
  · intro query hquery
    have hp : query.PlanarValid := by
      simpa only [graphOracleProblem, GraphCode.planarPromise_valid,
        GraphCode.planarInput_encode_iff] using hquery
    change graphOracleValue P (homCode.encode query) =
      (numberFieldEncoding P.field.planarHomBasis).encode
        (graphAnswer P query)
    rw [graphOracleValue_encode P query hp]
    simp [graphAnswer, hp]
  · intro raw h
    let view := mixedRawView raw h
    have hp : view.value.PlanarValid 1 0 := mixedRawView_planar raw h
    have heval :
        graphAnswer P view.value.underlying =
          view.value.evaluate hp.1
            (fun _ : Fin 1 => P.interaction.table)
            (fun u : Fin 0 => Fin.elim0 u)
            (fun _ => 1) := by
      have hv := planarHomMixed_value_eq_public P ⟨view.value, hp⟩
      simpa only [graphAnswer, dite_eq_left hp.2,
        PlaneGraphInput.ofPlanarHomMixedInput] using hv.symm
    change (numberFieldEncoding P.field.planarHomBasis).encode
      (recoverGraph P (prepareGraph view |>.1,
        (prepareGraph view).2.map (graphAnswer P))) =
      MixedCode.evaluationValue P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1) raw
    simp only [prepareGraph, recoverGraph, List.map_singleton,
      List.headD_cons]
    rw [heval]
    exact (MixedCode.evaluationValue_decode
      P.field.planarHomBasis _ _ _ raw view.value
      (BitEncoding.ValidWord.decode_raw view) hp.1).symm
  · exact hbound

/-- PlanarHom promised hardness transfers to the graph oracle carrying
the same fixed-field GH values. -/
theorem graphOracle_promisedSharpPHard_of_mixed
    {q : ℕ} (P : Presentation q)
    (hard : PromisedSharpPHard
      (MixedCode.evaluationProblem P.field.planarHomBasis
        (fun _ : Fin 1 => P.interaction.table)
        (fun u : Fin 0 => Fin.elim0 u)
        (fun _ => 1))) :
    PromisedSharpPHard (graphOracleProblem P) :=
  hard.trans (mixedToGraphOracle P)

end SymPlGH.GHStatement
