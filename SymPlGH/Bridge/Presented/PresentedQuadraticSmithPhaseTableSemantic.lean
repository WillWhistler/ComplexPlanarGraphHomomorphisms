module

public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithPhaseTableProgram

/-!
# Semantic value of a framed Smith quadratic phase table

The field table compiler reads left-major phase triples.  This file
transports its rows and generator phases through an embedding into
the complex numbers, without assuming that the printed Smith
generators are independent.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured

private theorem splitLengths_map
    {α β : Type*} (sizes : List ℕ) (xs : List α)
    (f : α → β) :
    sizes.splitLengths (xs.map f) =
      (sizes.splitLengths xs).map (List.map f) := by
  induction sizes generalizing xs with
  | nil => rfl
  | cons size sizes ih =>
      simp only [List.splitLengths_cons, List.map_cons,
        ← List.map_take, ← List.map_drop, ih]

private theorem firstRow_phases
    {K : Type*} (n : ℕ)
    (sumPhase : Fin n → Fin n → K)
    (phase : Fin n → K) :
    (((List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second))).take n).map
              (fun triple => triple.2.2) =
      (List.finRange n).map phase := by
  cases hindices : List.finRange n with
  | nil =>
      have hn : n = 0 := by
        have hlength := congrArg List.length hindices
        simpa using hlength
      subst n
      simp
  | cons first rest =>
      have hfirstLength :
          ((first :: rest).map fun second =>
            (sumPhase first second,
              (phase first, phase second))).length = n := by
        have hlength := congrArg List.length hindices
        simpa using hlength.symm
      let firstRow := (first :: rest).map fun second =>
        (sumPhase first second,
          (phase first, phase second))
      let restRows := rest.flatMap fun first' =>
        (first :: rest).map fun second =>
          (sumPhase first' second,
            (phase first', phase second))
      have htake : (firstRow ++ restRows).take n =
          firstRow := by
        have hlen : firstRow.length = n := by
          simpa [firstRow] using hfirstLength
        simpa only [hlen] using
          (List.take_append_length
            (l₁ := firstRow) (l₂ := restRows))
      change ((firstRow ++ restRows).take n).map
          (fun triple => triple.2.2) =
        (first :: rest).map phase
      rw [htake]
      simp [firstRow, List.map_map, Function.comp_def]

/-- A complete source phase square embeds to the exact complex
polarization square and normalized one-generator phase row.  The
source may have redundant Smith generators: only its physical
left-major triple equation is used. -/
theorem Presentation.quadraticSmithPhaseTableProgram_embeds_leftMajor
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (n : ℕ) (generators : List (List ℕ))
    (hgenerators : generators.length = n)
    (triples : List (P.K × (P.K × P.K)))
    (sumPhase : Fin n → Fin n → ℂ)
    (phase : Fin n → ℂ)
    (htriples : triples.map (fun triple =>
      (embedding triple.1,
        (embedding triple.2.1, embedding triple.2.2))) =
      (List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second))) :
    let output := P.quadraticSmithPhaseTableProgram.run
      (generators, triples)
    (output.1.map (List.map embedding),
      output.2.map embedding) =
      ((List.finRange n).map fun first =>
        (List.finRange n).map fun second =>
          sumPhase first second /
            (phase first * phase second),
        (List.finRange n).map phase) := by
  let embeddedTriples : List (ℂ × (ℂ × ℂ)) :=
    triples.map fun triple =>
      (embedding triple.1,
        (embedding triple.2.1, embedding triple.2.2))
  have hsemantic : embeddedTriples =
      (List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second)) := htriples
  rw [P.quadraticSmithPhaseTableProgram_run]
  simp only [List.map_map, Function.comp_def,
    ← splitLengths_map]
  have hpolar :
      (triples.map fun triple =>
        embedding (triple.1 /
          (triple.2.1 * triple.2.2))) =
      embeddedTriples.map fun triple =>
        triple.1 / (triple.2.1 * triple.2.2) := by
    simp [embeddedTriples, List.map_map, map_div₀,
      map_mul]
  have hphase :
      ((triples.take generators.length).map fun triple =>
        triple.2.2).map embedding =
      (embeddedTriples.take n).map fun triple =>
        triple.2.2 := by
    simp [embeddedTriples, hgenerators, List.map_take,
      List.map_map, Function.comp_def]
  simp only [List.map_map, Function.comp_def] at hphase
  rw [hpolar, hphase]
  rw [hsemantic]
  let polarRows : List (List ℂ) :=
    (List.finRange n).map fun first =>
      (List.finRange n).map fun second =>
        sumPhase first second /
          (phase first * phase second)
  have hpolarWidth : ∀ row ∈ polarRows,
      row.length = n := by
    intro row hrow
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp hrow
    simp
  have hpolarFlat :
      (((List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second))).map fun triple =>
              triple.1 / (triple.2.1 * triple.2.2)) =
        polarRows.flatten := by
    simp [polarRows, List.map_map,
      List.flatMap_def, Function.comp_def]
  rw [hgenerators, hpolarFlat]
  have hsplit := fixedWidth_splitLengths_flatten
    polarRows n hpolarWidth
  have hpolarLength : polarRows.length = n := by
    simp [polarRows]
  have hsplit' :
      (List.replicate n n).splitLengths polarRows.flatten =
        polarRows := by
    simpa [hpolarLength] using hsplit
  rw [hsplit']
  exact congrArg (fun row => (polarRows, row))
    (firstRow_phases n sumPhase phase)

end SymPlGH.Statement
