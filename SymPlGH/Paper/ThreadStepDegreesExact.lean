module

public import SymPlGH.Paper.ThreadStep.Degrees
public import SymPlGH.Paper.ThreadStep.MapDegrees

/-!
# One step of a thread: drawing and degrees (Lemma 29.3 (i))

Lemma 29.3 (i) of the paper: if the conditions of Lemma 51.1 (a) hold at a step, the step can be
drawn and the map stays plane; and in every case the new column vertex `c*` has degree `2h`, the
new row `r'` has degree `h`, the degree of the row `r` grows by `h`, and the degree of the column
vertex `c` does not change (an equality of degrees, not a congruence modulo the period `h`).

`one_step_plane_and_degrees` states the two readings in one declaration:

* on the plane map of the step (`ThreadMap.stage`, under the conditions `StageHyp`): the map
  after the step is plane, and the degrees of `c*`, `c`, `r'` and `r` are as stated
  (`stage_plane`, `stage_degrees`);
* on the column parts of the network (`Thread.Step`, every step): the part of `c*` has degree
  `2h`, the part of `c` keeps its degree exactly, the degree of `r` grows by `h` and the new row
  `r'` has degree `h` (`step_degrees`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ThreadStepDegreesExact

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadParts
  SymPlGH.Hardness.Sorted.Thread SymPlGH.Paper.ThreadStep SymPlGH.Source

/-- **Lemma 29.3 (i)**: a step under the conditions of Lemma 51.1 (a) can be drawn and the map
stays plane, the new column vertex `c*` has degree `2h`, the column vertex `c` has exactly the
degree it had, the new row `r'` has degree `h`, and the row `r` has degree `h` at the first step
and gains `h` at a later one; and at every step of the network the same four degree statements
hold on the column parts, the degree of `c` unchanged exactly. -/
theorem one_step_plane_and_degrees {α : Type} [Fintype α] [DecidableEq α]
    {S : PermutationSystem α} {d : α} {bm : Option α} {vc : α → ℕ} {nx : ℕ}
    (hS : StageHyp S d bm) (hvc : ∀ a b, S.left.SameCycle a b ↔ vc a = vc b)
    (hnx : ∀ z, vc z < nx) {isK sg : α → Bool} (hKf : isK (fOf S d) = true)
    (hKt : isK (tOf S d) = true) (h : ℕ) (hh : 1 ≤ h) :
    ((stage S d bm).planarEulerMeasure = 0 ∧
      vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl (tOf S d)) = 2 * h ∧
      vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 5 false) =
        vertexDeg h S isK sg (tOf S d) ∧
      vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 4 true) = h ∧
      (bm = none → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (nd 1 true) = h) ∧
      (∀ b0, bm = some b0 → vertexDeg h (stage S d bm) (newK isK) (newSg S d sg) (.inl b0) =
        vertexDeg h S isK sg b0 + h)) ∧
    ∀ {ι κ : Type} {N N' : List (Part ι κ)} {f t : Edge} {r r' : ℕ}, Step N N' f t r r' → r ≠ r' →
      (∀ p ∈ N, ∀ y ∈ edges p, y.1 ≠ r') →
      (∃ (p p' : Part ι κ) (rest : List (Part ι κ)) (col : κ) (fz : Bool),
        N.Perm (p :: rest) ∧ N' = p' :: .empty col fz t (r, !t.2) (r', !f.2) f :: rest ∧
        colOf p = col ∧ colOf p' = col ∧
        partDeg h (Part.empty (ι := ι) col fz t (r, !t.2) (r', !f.2) f) = 2 * h ∧
        partDeg h p' = partDeg h p) ∧
      rowDeg h N' r = rowDeg h N r + h ∧ rowDeg h N' r' = h :=
  ⟨⟨stage_plane hS, stage_degrees hS hvc hnx hKf hKt h hh⟩,
    fun hs hrr hnew => step_degrees h hh hs hrr hnew⟩

end SymPlGH.Paper.ThreadStepDegreesExact
