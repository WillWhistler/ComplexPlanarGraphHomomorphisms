module

public import SymPlGH.Problem.DartArcGerms
public import PlanarHom.PolygonalArc
public import PlanarHom.PlanarExternalArcFaces

/-!
# A numbered path in the literal original drawing

The incidence rows retain each directed occurrence. Concatenating
them gives the whole drawn path and keeps the germs at its two
named ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Kasteleyn Set unitInterval PlanarityLRRealization

variable {V E : Type} {G : MultiGraph V E}

/-- A simple vertex path with its actual directed edge occurrences. -/
structure NumberedOccurrencePath (G : MultiGraph V E) (n : ℕ) where
  vertex : Fin (n+1) → V
  step : Fin n → Dart E
  simple : Function.Injective vertex
  endpoints : ∀ i, G.dartPair (step i) = (vertex i.castSucc,vertex i.succ)

namespace NumberedOccurrencePath

variable {n : ℕ}

/-- The numbered occurrence path with its first vertex and step removed. -/
abbrev tail (P : NumberedOccurrencePath G (n+1)) : NumberedOccurrencePath G n where
  vertex i := P.vertex i.succ
  step i := P.step i.succ
  simple := P.simple.comp (Fin.succ_injective (n+1))
  endpoints i := P.endpoints i.succ

/-- No step of a numbered occurrence path is a loop. -/
theorem step_nonloop (P : NumberedOccurrencePath G n) (i : Fin n) :
    G.src (P.step i).1 ≠ G.dst (P.step i).1 := by
  intro equal
  have same : (G.dartPair (P.step i)).1 = (G.dartPair (P.step i)).2 := by
    unfold dartPair
    split
    · exact equal
    · exact equal.symm
  rw [P.endpoints] at same
  have index : i.castSucc = i.succ := P.simple same
  have value := congrArg Fin.val index
  change i.val = i.val+1 at value
  omega

/-- The steps of a numbered occurrence path are distinct. -/
theorem step_injective (P : NumberedOccurrencePath G n) :
    Function.Injective (fun i => (P.step i).1) := by
  intro i j same
  change (P.step i).1 = (P.step j).1 at same
  have physical : G.dartPair (P.step i) = G.dartPair (P.step j) ∨
      G.dartPair (P.step i) = (G.dartPair (P.step j)).swap := by
    unfold dartPair
    rw [same]
    cases (P.step i).2 <;> cases (P.step j).2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [P.endpoints,P.endpoints] at physical
  rcases physical with first | backward
  · exact Fin.ext (congrArg (fun k : Fin (n+1) => k.val) (P.simple (congrArg Prod.fst first)))
  · have one := congrArg Fin.val (P.simple (congrArg Prod.fst backward))
    have two := congrArg Fin.val (P.simple (congrArg Prod.snd backward))
    change i.val = j.val + 1 at one
    change i.val + 1 = j.val at two
    omega

variable (D : PlaneDrawing G)

def NumberedNumberedOccurrencePath.firstArc (P : NumberedOccurrencePath G (n+1)) :
    Path (D.point (P.vertex 0)) (D.point (P.vertex 1)) :=
  (D.dartArc (P.step 0)).cast (congrArg D.point (congrArg Prod.fst (P.endpoints 0)).symm)
    (congrArg D.point (congrArg Prod.snd (P.endpoints 0)).symm)
open NumberedNumberedOccurrencePath

private theorem firstArc_range (P : NumberedOccurrencePath G (n+1)) :
    range (firstArc D P) = range (D.curve (P.step 0).1) := D.dartArc_range (P.step 0)

private theorem firstArc_simple (P : NumberedOccurrencePath G (n+1)) :
    Function.Injective (firstArc D P) := D.dartArc_injective (P.step 0) (P.step_nonloop 0)

theorem tail_first (P : NumberedOccurrencePath G (n+2)) : P.tail.vertex 0 = P.vertex 1 := rfl

theorem tail_last (P : NumberedOccurrencePath G (n+2)) :
    P.tail.vertex (Fin.last (n+1)) = P.vertex (Fin.last (n+2)) := rfl

def tailCast (P : NumberedOccurrencePath G (n+2))
    (path : Path (D.point (P.tail.vertex 0)) (D.point (P.tail.vertex (Fin.last (n+1))))) :
    Path (D.point (P.vertex 1)) (D.point (P.vertex (Fin.last (n+2)))) :=
  path.cast (congrArg D.point (tail_first P).symm) (congrArg D.point (tail_last P).symm)

private theorem tailCast_range (P : NumberedOccurrencePath G (n+2))
    (path : Path (D.point (P.tail.vertex 0)) (D.point (P.tail.vertex (Fin.last (n+1))))) :
    range (tailCast D P path) = range path := rfl

/-- Concatenate the original oriented curves in numbered order. -/
def arc : ∀ {n : ℕ} (P : NumberedOccurrencePath G (n+1)),
    Path (D.point (P.vertex 0)) (D.point (P.vertex (Fin.last (n+1))))
  | 0, P => firstArc D P
  | _+1, P => (firstArc D P).trans (tailCast D P (arc P.tail))

/-- The arc of a path is the union of its step curves. -/
theorem arc_range : ∀ {n : ℕ} (P : NumberedOccurrencePath G (n+1)),
    range (P.arc D) = ⋃ i : Fin (n+1), range (D.curve (P.step i).1)
  | 0, P => by
    rw [arc,firstArc_range]
    ext x
    simp only [mem_iUnion]
    constructor
    · intro h
      exact ⟨0,h⟩
    · rintro ⟨i,h⟩
      have read : i = 0 := by fin_cases i; rfl
      exact read ▸ h
  | _+1, P => by
    rw [arc,Path.trans_range,firstArc_range,tailCast_range,arc_range]
    ext x
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (first | ⟨i,later⟩)
      · exact ⟨0,first⟩
      · exact ⟨i.succ,later⟩
    · rintro ⟨i,onArc⟩
      refine Fin.cases ?_ (fun j => ?_) i onArc
      · exact Or.inl
      · exact fun onArc => Or.inr ⟨j,onArc⟩

/-- The curves of distinct edges meet only at endpoints. -/
theorem different_occurrences_meet_at_endpoints {e f : E}
    (distinct : e ≠ f) {z : Plane} (first : z ∈ range (D.curve e)) (second : z ∈ range (D.curve f)) :
    ∃ v : V, z = D.point v ∧ (G.src e = v ∨ G.dst e = v) ∧ (G.src f = v ∨ G.dst f = v) := by
  obtain ⟨t,rfl⟩ := first
  by_cases atZero : t = 0
  · rw [atZero,D.curve_zero] at second ⊢
    exact ⟨G.src e,rfl,Or.inl rfl,((D.point_mem_curve_range_iff _ _).mp second).imp Eq.symm Eq.symm⟩
  by_cases atOne : t = 1
  · rw [atOne,D.curve_one] at second ⊢
    exact ⟨G.dst e,rfl,Or.inr rfl,((D.point_mem_curve_range_iff _ _).mp second).imp Eq.symm Eq.symm⟩
  exact (D.interior_notMem_other_range distinct (PlaneDrawing.inside_of_ne_endpoints atZero atOne) second).elim

/-- Each endpoint of the edge of step `i` of a numbered occurrence path is one of the two vertices
    visited before and after that step. -/
theorem step_endpoint (P : NumberedOccurrencePath G n) (i : Fin n) {v : V} :
    G.src (P.step i).1 = v ∨ G.dst (P.step i).1 = v →
      P.vertex i.castSucc = v ∨ P.vertex i.succ = v := by
  intro edgeEnd
  have either : (G.dartPair (P.step i)).1 = v ∨ (G.dartPair (P.step i)).2 = v := by
    unfold dartPair
    split
    · exact edgeEnd
    · exact edgeEnd.symm
  rwa [P.endpoints] at either

/-- The arc of a numbered occurrence path is injective. -/
theorem arc_injective : ∀ {n : ℕ} (P : NumberedOccurrencePath G (n+1)), Function.Injective (P.arc D)
  | 0, P => firstArc_simple D P
  | n+1, P => by
    apply Polygonal.path_trans_injective (firstArc D P) (tailCast D P (P.tail.arc D)) (firstArc_simple D P)
      (arc_injective P.tail)
    intro z onFirst onTail
    rw [firstArc_range] at onFirst
    rw [tailCast_range,arc_range] at onTail
    obtain ⟨j,later⟩ := mem_iUnion.mp onTail
    have apart : (P.step 0).1 ≠ (P.step j.succ).1 :=
      (P.step_injective).ne (by
        intro equal
        have value := congrArg Fin.val equal
        change 0 = j.val + 1 at value
        omega)
    obtain ⟨v,atPoint,firstEnd,laterEnd⟩ := different_occurrences_meet_at_endpoints D apart onFirst later
    rcases P.step_endpoint 0 firstEnd with first | next
    · rcases P.step_endpoint j.succ laterEnd with endAt | endAt
      · have wrong := congrArg Fin.val (P.simple (first.trans endAt.symm))
        change 0 = j.val + 1 at wrong
        omega
      · have wrong := congrArg Fin.val (P.simple (first.trans endAt.symm))
        change 0 = j.val + 1 + 1 at wrong
        omega
    · exact atPoint.trans (congrArg D.point next.symm)

variable (rays : Dart E → Plane)
variable (germs : ∀ a, StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (rays a))

include germs in
/-- The arc of a nonempty occurrence path leaves its first vertex straight along the ray of its
    first step. -/
theorem arc_source_germ : ∀ {n : ℕ} (P : NumberedOccurrencePath G (n+1)),
    StraightGerm (P.arc D) (D.point (P.vertex 0)) (rays (P.step 0))
  | 0, P => by
    have read := germs (P.step 0)
    rw [P.endpoints] at read
    exact read
  | _+1, P => by
    have read := germs (P.step 0)
    rw [P.endpoints] at read
    exact StraightGerm.trans_source (path := firstArc D P) read

include germs in
/-- The reversed arc of a nonempty occurrence path leaves its last vertex straight along the ray of
    the reversed last step. -/
theorem arc_target_germ : ∀ {n : ℕ} (P : NumberedOccurrencePath G (n+1)),
    let last := P.step (Fin.last n)
    StraightGerm (P.arc D).symm (D.point (P.vertex (Fin.last (n+1)))) (rays (last.1,!last.2))
  | 0, P => by
    obtain ⟨ε,k,pos,speed,read⟩ := D.dartArc_target_germ (P.step 0) _ (germs _)
    refine ⟨ε,k,pos,speed,fun t early => (read t early).trans ?_⟩
    rw [congrArg Prod.snd (P.endpoints 0)]
    rfl
  | _+1, P => by
    apply StraightGerm.trans_target
    obtain ⟨ε,k,pos,speed,read⟩ := arc_target_germ P.tail
    refine ⟨ε,k,pos,speed,fun t early => (read t early).trans ?_⟩
    rw [tail_last]
    rfl

end NumberedOccurrencePath

end PlanarHom.MultiGraph
