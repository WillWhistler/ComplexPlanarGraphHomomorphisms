module

public import SymPlGH.Core.MalTsevFrameGeneration

/-!
# Prefix projection of a common-prefix frame

For a relation with one final coordinate, dropping that coordinate
from every frame tuple leaves a common-prefix frame of the projected
relation. This is the witness-frame projection used at the base of
the Cai–Chen descending construction.
-/

@[expose] public section

namespace SymPlGH.Core

variable {D : Type*} {n : ℕ}

/-- The relation obtained by forgetting the last coordinate. -/
def lastCoordinateProjection
    (relation : (Fin (n + 1) → D) → Prop)
    (pre : Fin n → D) : Prop :=
  ∃ tuple, relation tuple ∧
    ∀ index : Fin n, tuple index.castSucc = pre index

/-- Coordinatewise preservation passes to existential final
coordinate projection. -/
theorem PreservesRelation.lastCoordinateProjection
    (operation : D → D → D → D)
    {relation : (Fin (n + 1) → D) → Prop}
    (hpreserves : PreservesRelation operation relation) :
    PreservesRelation operation
      (lastCoordinateProjection relation) := by
  intro first second third hfirst hsecond hthird
  obtain ⟨a, ha, havalues⟩ := hfirst
  obtain ⟨b, hb, hbvalues⟩ := hsecond
  obtain ⟨c, hc, hcvalues⟩ := hthird
  refine ⟨fun index => operation (a index) (b index) (c index),
    hpreserves a b c ha hb hc, ?_⟩
  intro index
  simp only [havalues index, hbvalues index, hcvalues index]

/-- Transport coordinatewise preservation across an equality of
finite coordinate counts. -/
theorem PreservesRelation.castArity
    {m n : ℕ} (h : m = n)
    (operation : D → D → D → D)
    {relation : (Fin m → D) → Prop}
    (hpreserves : PreservesRelation operation relation) :
    PreservesRelation operation
      (fun tuple : Fin n → D =>
        relation (fun index => tuple (Fin.cast h index))) := by
  cases h
  simpa using hpreserves

/-- Transport a common-prefix frame across an equality of finite
coordinate counts. The coordinate order is unchanged. -/
theorem MalTsevFrame.castArity
    {m n : ℕ} (h : m = n)
    {relation frame : (Fin m → D) → Prop}
    (hframe : MalTsevFrame relation frame) :
    MalTsevFrame
      (fun tuple : Fin n → D =>
        relation (fun index => tuple (Fin.cast h index)))
      (fun tuple : Fin n → D =>
        frame (fun index => tuple (Fin.cast h index))) := by
  cases h
  simpa using hframe

/-- A common-prefix frame remains a frame after forgetting its final
coordinate. The proof does not enumerate projected tuples. -/
theorem MalTsevFrame.lastCoordinateProjection
    {relation frame : (Fin (n + 1) → D) → Prop}
    (hframe : MalTsevFrame relation frame) :
    MalTsevFrame
      (lastCoordinateProjection relation)
      (lastCoordinateProjection frame) := by
  refine ⟨?_, ?_, ?_⟩
  · intro pre hprefix
    obtain ⟨tuple, htuple, hvalues⟩ := hprefix
    exact ⟨tuple, hframe.subset tuple htuple, hvalues⟩
  · intro pre hprefix
    obtain ⟨tuple, htuple, _⟩ := hprefix
    obtain ⟨witness, hwitness⟩ :=
      hframe.nonempty_of_nonempty tuple htuple
    exact ⟨fun index => witness index.castSucc,
      witness, hwitness, by intro index; rfl⟩
  · intro index first second hfirst hsecond hprefix
    obtain ⟨firstFull, hfirstFull, hfirstValues⟩ := hfirst
    obtain ⟨secondFull, hsecondFull, hsecondValues⟩ := hsecond
    have hfullPrefix : ∀ j : Fin (n + 1),
        j.val < index.castSucc.val →
          firstFull j = secondFull j := by
      intro j hj
      let k : Fin n := ⟨j.val, by omega⟩
      have hjk : j = k.castSucc := by
        apply Fin.ext
        rfl
      rw [hjk, hfirstValues k, hsecondValues k]
      exact hprefix k (by simpa [k] using hj)
    obtain ⟨firstWitness, secondWitness,
      hfirstWitness, hsecondWitness,
      hfirstAt, hsecondAt, hshared⟩ :=
      hframe.commonPrefix index.castSucc firstFull
        secondFull hfirstFull hsecondFull hfullPrefix
    refine ⟨(fun j => firstWitness j.castSucc),
      (fun j => secondWitness j.castSucc),
      ⟨firstWitness, hfirstWitness, by intro j; rfl⟩,
      ⟨secondWitness, hsecondWitness, by intro j; rfl⟩,
      ?_, ?_, ?_⟩
    · exact hfirstAt.trans (hfirstValues index)
    · exact hsecondAt.trans (hsecondValues index)
    · intro j hj
      exact hshared j.castSucc (by simpa using hj)

end SymPlGH.Core
