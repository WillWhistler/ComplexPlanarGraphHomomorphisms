module

public import SymPlGH.Core.MalTsevFramePrefixProjection
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge
public import SymPlGH.Complexity.Structured.FramedListDropLast
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical projection of a common-prefix frame

The printer removes the final cell from every supplied frame row.
At a certified source arity, its result frames the existential
projection of the source relation.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- Drop the final cell of every physically framed row. -/
noncomputable def malTsevDropLastFrameProgram (d : ℕ) :
    Program (List (List (Fin d)))
      (List (List (Fin d)))
      (listBitEncoding
        (listBitEncoding (finBitEncoding d)))
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  mapFramedList (dropLastFramedList (finBitEncoding d))

/-- The program removes the last cell from every frame row. -/
@[simp] theorem malTsevDropLastFrameProgram_run
    (d : ℕ) (rows : List (List (Fin d))) :
    (malTsevDropLastFrameProgram d).run rows =
      rows.map List.dropLast := by
  simp [malTsevDropLastFrameProgram]

private theorem ofFn_init_eq_dropLast
    {d n : ℕ} (tuple : Fin (n + 1) → Fin d) :
    List.ofFn (fun i : Fin n => tuple i.castSucc) =
      (List.ofFn tuple).dropLast := by
  rw [List.ofFn_succ']
  simp

/-- The costed row printer turns a typed common-prefix frame into a
frame of the existentially projected relation. -/
theorem malTsevDropLastFrameProgram_isFrame_of_typed
    {d n : ℕ}
    (relation : (Fin (n + 1) → Fin d) → Prop)
    (frames : List (Fin (n + 1) → Fin d))
    (hframe : MalTsevFrame relation
      (fun tuple => tuple ∈ frames)) :
    MalTsevFrame
      (lastCoordinateProjection relation)
      (fun pre => List.ofFn pre ∈
        (malTsevDropLastFrameProgram d).run
          (frames.map List.ofFn)) := by
  have hprojected := hframe.lastCoordinateProjection
  have hequiv : ∀ pre : Fin n → Fin d,
      lastCoordinateProjection
          (fun tuple => tuple ∈ frames) pre ↔
        List.ofFn pre ∈
          (malTsevDropLastFrameProgram d).run
            (frames.map List.ofFn) := by
    intro pre
    rw [malTsevDropLastFrameProgram_run]
    constructor
    · rintro ⟨tuple, htuple, hpre⟩
      apply List.mem_map.mpr
      refine ⟨List.ofFn tuple,
        List.mem_map.mpr ⟨tuple, htuple, rfl⟩, ?_⟩
      rw [← ofFn_init_eq_dropLast]
      exact congrArg List.ofFn (funext hpre)
    · intro hrow
      obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hrow
      obtain ⟨tuple, htuple, rfl⟩ :=
        List.mem_map.mp hrow
      refine ⟨tuple, htuple, ?_⟩
      have hlist :
          List.ofFn (fun i : Fin n => tuple i.castSucc) =
            List.ofFn pre := by
        rw [ofFn_init_eq_dropLast]
        exact heq
      exact fun i => congrFun
        (List.ofFn_injective hlist) i
  refine ⟨?_, ?_, ?_⟩
  · intro pre hpre
    exact hprojected.subset pre
      ((hequiv pre).2 hpre)
  · intro pre hpre
    obtain ⟨witness, hwitness⟩ :=
      hprojected.nonempty_of_nonempty pre hpre
    exact ⟨witness, (hequiv witness).1 hwitness⟩
  · intro index first second hfirst hsecond hprefix
    obtain ⟨firstWitness, secondWitness,
      hfirstWitness, hsecondWitness,
      hfirstAt, hsecondAt, hshared⟩ :=
      hprojected.commonPrefix index first second
        hfirst hsecond hprefix
    exact ⟨firstWitness, secondWitness,
      (hequiv firstWitness).1 hfirstWitness,
      (hequiv secondWitness).1 hsecondWitness,
      hfirstAt, hsecondAt, hshared⟩

/-- The same frame theorem accepts the raw rows printed by a source
program, provided their declared arity is certified. -/
theorem malTsevDropLastFrameProgram_isFrame_of_raw
    {d n : ℕ} (default : Fin d)
    (relation : (Fin (n + 1) → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n + 1)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows)) :
    MalTsevFrame
      (lastCoordinateProjection relation)
      (fun pre => List.ofFn pre ∈
        (malTsevDropLastFrameProgram d).run rows) := by
  let frames := malTsevTypedRows default (n + 1) rows
  have htyped : MalTsevFrame relation
      (fun tuple => tuple ∈ frames) :=
    malTsevFrame_typedRows default relation rows hrows hframe
  have hresult :=
    malTsevDropLastFrameProgram_isFrame_of_typed
      relation frames htyped
  simpa only [frames,
    malTsevTypedRows_map_ofFn default rows hrows]
    using hresult

end SymPlGH.Complexity.Structured
