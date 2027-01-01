module

public import SymPlGH.Problem.Body.BodyContourAdjacentCap
public import PlanarHom.OrderedPortTransport

/-!
# Close all cut pairs while keeping the exterior word

At every step the remaining pairs are read at their original names.
The order on survivors is the restriction of the original contour
order, so each step preserves the hypotheses for the next cap.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.BodyContour

open Kasteleyn

variable {E B : Type*} [DecidableEq E] [DecidableEq B]

def BodyContourCapSchedule.keep (e : E) : Dart E ⊕ B → Bool
  | .inl d => decide (d.1 ≠ e)
  | .inr _ => true
open BodyContourCapSchedule

theorem filter_order {word : List (Dart E ⊕ B)} (nodup : word.Nodup) (e : E)
    {a b : Dart E ⊕ B} (ha : a ∈ word.filter (keep e)) (hb : b ∈ word.filter (keep e)) :
    (word.filter (keep e)).idxOf a < (word.filter (keep e)).idxOf b ↔ word.idxOf a < word.idxOf b := by
  have sorted : word.Pairwise (fun x y => word.idxOf x < word.idxOf y) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj before
    simpa only [List.Nodup.idxOf_getElem nodup] using before
  have forward := sorted_key_idxOf_lt _ _ (sorted.sublist List.filter_sublist) ha hb
  refine ⟨?_,forward⟩
  intro less
  rcases lt_trichotomy (word.idxOf a) (word.idxOf b) with original | same | reverse
  · exact original
  · have names := (List.idxOf_inj (List.mem_of_mem_filter ha)).mp same
    exact (lt_irrefl _ (names ▸ less)).elim
  · have back := sorted_key_idxOf_lt _ _ (sorted.sublist List.filter_sublist) hb ha reverse
    exact (lt_asymm less back).elim

/-- Remove just the two ports of the specified occurrence. -/
def erasePair (W : BodyContour E B) (e : E) : BodyContour E B where
  ports := W.ports.filter (keep e)
  remaining := W.remaining.erase e
  nodup := W.nodup.filter _
  atPair := by simp [keep,W.atPair,Finset.mem_erase,and_comm]
  noncrossing := by
    intro f hf g hg distinct
    have inWf := (Finset.mem_erase.mp hf).2
    have inWg := (Finset.mem_erase.mp hg).2
    let alive := {p : Dart E ⊕ B // p ∈ W.ports.filter (keep e)}
    have named (s : Bool) : Sum.inl (f,s) ∈ W.ports.filter (keep e) := by
      simp [keep,W.atPair,inWf,(Finset.mem_erase.mp hf).1]
    have other (s : Bool) : Sum.inl (g,s) ∈ W.ports.filter (keep e) := by
      simp [keep,W.atPair,inWg,(Finset.mem_erase.mp hg).1]
    exact PortNoncrossing.map_with (fun p : alive => W.ports.idxOf p.val)
      (fun p : alive => (W.ports.filter (keep e)).idxOf p.val)
      (fun {a b} h => (filter_order W.nodup e a.property b.property).mpr h)
      (a := ⟨_,named true⟩) (b := ⟨_,named false⟩) (c := ⟨_,other true⟩) (d := ⟨_,other false⟩)
      (W.noncrossing f inWf g inWg distinct)
  exterior := by
    intro f hf b hb inside
    have inW := (Finset.mem_erase.mp hf).2
    have named (s : Bool) : Sum.inl (f,s) ∈ W.ports.filter (keep e) := by
      simp [keep,W.atPair,inW,(Finset.mem_erase.mp hf).1]
    have lower (s : Bool) := filter_order W.nodup e (named s) hb
    have upper (s : Bool) := filter_order W.nodup e hb (named s)
    apply W.exterior f inW b (List.mem_of_mem_filter hb)
    exact ⟨min_lt_iff.mpr ((min_lt_iff.mp inside.1).imp (lower true).mp (lower false).mp),
      lt_max_iff.mpr ((lt_max_iff.mp inside.2).imp (upper true).mp (upper false).mp)⟩

omit [DecidableEq B] in
private theorem keep_of_away {e : E} {s : Bool} {d : Dart E ⊕ B}
    (first : d ≠ .inl (e,s)) (second : d ≠ .inl (e,!s)) : keep e d = true := by
  rcases d with ⟨f,side⟩ | b
  · change decide (f ≠ e) = true
    apply decide_eq_true
    rintro rfl
    cases side <;> cases s <;> simp_all
  · rfl

/-- Erasing an adjacent cut pair removes its two darts from the ports. -/
theorem erasePair_ports_of_adjacent (W : BodyContour E B) (e : E) (s : Bool)
    (front back : List (Dart E ⊕ B))
    (read : W.ports = front ++ Sum.inl (e,s) :: Sum.inl (e,!s) :: back) :
    (W.erasePair e).ports = front ++ back := by
  have nodup := read ▸ W.nodup
  obtain ⟨_,tail,apart⟩ := List.nodup_append.mp nodup
  have headKept : front.filter (keep e) = front := by
    apply List.filter_eq_self.mpr
    intro p seen
    exact keep_of_away (s := s) (fun same => apart p seen _ (List.mem_cons_self ..) same)
      (fun same => apart p seen _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) same)
  have tailKept : back.filter (keep e) = back := by
    apply List.filter_eq_self.mpr
    intro p seen
    exact keep_of_away (s := s) (fun same => (List.nodup_cons.mp tail).1 (by simp [← same,seen]))
      (fun same => (List.nodup_cons.mp (List.nodup_cons.mp tail).2).1 (same ▸ seen))
  change W.ports.filter (keep e) = _
  rw [read,List.filter_append,headKept]
  simp [keep,tailKept]

/-- Read the surviving exterior ports in their original order. -/
def exteriorWord (W : BodyContour E B) : List B :=
  W.ports.filterMap (Sum.elim (fun _ => none) some)

/-- Erasing a cut pair keeps the exterior word. -/
@[simp] theorem exteriorWord_erasePair (W : BodyContour E B) (e : E) :
    (W.erasePair e).exteriorWord = W.exteriorWord := by
  unfold exteriorWord
  change (W.ports.filter (keep e)).filterMap _ = _
  induction W.ports with
  | nil => rfl
  | cons p word ih =>
    cases p with
    | inl d =>
      cases live : keep e (.inl d : Dart E ⊕ B) <;> simp only [List.filter_cons,live,
        Bool.false_eq_true,↓reduceIte,List.filterMap_cons,Sum.elim_inl,ih]
    | inr b => simp only [List.filter_cons,keep,↓reduceIte,List.filterMap_cons,Sum.elim_inr,ih]

/-- A cap step consumes one original edge name and exposes the exact
surviving word for the next step. The terminal row has only exterior ports. -/
inductive AdjacentCaps : BodyContour E B → ℕ → Prop
  | done (W : BodyContour E B) (empty : W.remaining = ∅) : AdjacentCaps W 0
  | close (W : BodyContour E B) (e : E) (live : e ∈ W.remaining) (side : Bool)
      (front back : List (Dart E ⊕ B))
      (read : W.ports = front ++ Sum.inl (e,side) :: Sum.inl (e,!side) :: back) {n : ℕ}
      (after : AdjacentCaps (W.erasePair e) n) : AdjacentCaps W (n+1)

end PlanarHom.MultiGraph.BodyContour
