module

public import SymPlGH.Geometry.PlaneTreeReadCorrect
public import SymPlGH.Geometry.ContourNoncrossing
public import SymPlGH.Geometry.ContourCode
public import SymPlGH.Problem.Public.PublicComputedMap
public import SymPlGH.Problem.ConnectedSourceBridge
public import SymPlGH.Problem.ComputedRotationPlane

/-!
# The plane tree code computed from the tables, for one-sorted graphs

Lemmas 15.7 and 17.22 and Section 13.

The plane tree code is written from number lists alone (`treeCodeOf`): the sources and targets
of the edge occurrences, the rotation table of the computed map and a contour code. The walk
of the component is the numeric orbit tour of the contour table (`contourTableN`) from the
root dart, and the step at position `k` of the walk is read by comparing the first position of
the mate with `k` (`stepAt`). For a connected nonempty plane graph and a correct contour code
of its computed map, the code is correct for the one-sorted far ends and legs
(`planeTreeCorrectOn_treeCodeOf`); the vertex `i` is named `(false, i)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Geometry

open SymPlGH.Source PlanarHom.Complexity SymPlGH.Medial TreeWalk Equiv
open SymPlGH.Algorithm.Pfaffian

/-- The contour table: across the tree edge from a tree dart, past an off-tree dart. -/
def contourTableN (flags : List Bool) (rot : List ℕ) : List ℕ :=
  (List.range rot.length).map fun d =>
    if flags.getD d false then rot.getD (mateN d) 0 else rot.getD d 0

/-- The step at position `k` of a walk: up when the mate of a tree dart occurs before `k`. -/
def stepAt (flags : List Bool) (walk : List ℕ) (k x : ℕ) : WalkStep :=
  if flags.getD x false then (if walk.idxOf (mateN x) < k then (1, 0) else (0, x / 2))
  else (2, x / 2)

/-- **The plane tree code from number lists**: sources and targets of the edges, the rotation
table and a contour code. -/
def treeCodeOf (srcs dsts : List ℕ) (rot : List ℕ) (cc : ContourCode) : PlaneTreeCode :=
  let c := cc.2.headD (0, 0, [], [])
  let walk := numericOrbitTour (contourTableN cc.1 rot) c.1
  ((false, if c.1 % 2 = 1 then srcs.getD (c.1 / 2) 0 else dsts.getD (c.1 / 2) 0),
    walk.mapIdx (fun k x => stepAt cc.1 walk k x), c.2.2.1.map (· / 2))

/-- The far ends of a one-sorted graph, the vertex `i` named `(false, i)`. -/
def farOne (edges : List (ℕ × ℕ)) (e : ℕ) (v : VertexCode) : Option VertexCode :=
  match edges[e]? with
  | some (a, b) =>
      if v = (false, a) then some (false, b) else if v = (false, b) then some (false, a) else none
  | none => none

/-- The two ends of an edge of a one-sorted graph as legs. -/
def legsOne (edges : List (ℕ × ℕ)) (e : ℕ) : List (ℕ × VertexCode) :=
  match edges[e]? with
  | some (a, b) => [(e, (false, a)), (e, (false, b))]
  | none => []

/-- An element is found in the prefix exactly when it lies in the prefix. -/
theorem idxOf_append_lt_iff (pre w : List ℕ) (y : ℕ) :
    (pre ++ w).idxOf y < pre.length ↔ y ∈ pre := by
  constructor
  · intro h
    by_contra hn
    rw [List.idxOf_append_of_notMem hn] at h
    omega
  · intro h
    rw [List.idxOf_append_of_mem h]
    exact List.idxOf_lt_length_of_mem h

/-- The steps read by positions are the steps read with the met darts. -/
theorem stepsAux_eq_mapIdx (flags : List Bool) : ∀ (w pre : List ℕ),
    stepsAux mateN (flagN flags) (· / 2) pre.reverse w =
      w.mapIdx (fun k x => stepAt flags (pre ++ w) (pre.length + k) x)
  | [], _ => rfl
  | x :: w, pre => by
    simp only [stepsAux, List.mapIdx_cons]
    have ih := stepsAux_eq_mapIdx flags w (pre ++ [x])
    simp only [List.reverse_append, List.reverse_singleton,
      List.append_assoc, List.cons_append, List.nil_append, List.length_append,
      List.length_singleton] at ih
    rw [ih]
    congr 1
    · simp only [stepOf, stepAt, flagN, List.mem_reverse, Nat.add_zero,
        idxOf_append_lt_iff]
    · congr 1
      funext k x
      congr 1
      omega

/-- Two lengths of one orbit walk without repetition that both return are equal. -/
theorem period_unique {α : Type} (c : Perm α) (r : α) {k₁ k₂ : ℕ} (h₁ : 0 < k₁) (h₂ : 0 < k₂)
    (e₁ : (c ^ k₁) r = r) (e₂ : (c ^ k₂) r = r)
    (n₁ : ((List.range k₁).map fun t => (c ^ t) r).Nodup)
    (n₂ : ((List.range k₂).map fun t => (c ^ t) r).Nodup) : k₁ = k₂ := by
  have key : ∀ {a b : ℕ}, 0 < a → a < b → (c ^ a) r = r →
      ((List.range b).map fun t => (c ^ t) r).Nodup → False := by
    intro a b ha hab ea nb
    have := (List.Nodup.getElem_inj_iff nb (i := a) (j := 0) (hi := by simpa using hab)
      (hj := by simp; omega)).mp (by simp [ea])
    omega
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · exact (key h₁ h e₁ n₂).elim
  · exact h
  · exact (key h₂ h e₂ n₁).elim

/-- **The orbit tour of the contour table is the contour walk.** -/
theorem tour_eq_contourWalk (M : MapCode) (hM : M.WellFormed) (f : Fin M.dartCount → Bool)
    (hf : ∀ a, f (M.pairing a) = f a) (r : Fin M.dartCount) (k : ℕ) (hk : 0 < k)
    (hcl : (contourStep M f)^[k] r = r) (hnd : (contourWalk M f r k).Nodup) :
    numericOrbitTour (numericSuccessorTable (contourStep M f)) r.val =
      (contourWalk M f r k).map Fin.val := by
  set c := contourPerm M hM f hf
  have hcf : (c : Fin M.dartCount → Fin M.dartCount) = contourStep M f :=
    funext (contourPerm_apply M hM f hf)
  rw [← hcf, tour_eq_walk c r, contourWalk_eq M hM f hf]
  obtain ⟨hL, hLr, hLnd, -⟩ := tour_facts c r
  rw [contourWalk_eq M hM f hf] at hnd
  have hck : (c ^ k) r = r := by
    rw [Perm.coe_pow, hcf]
    exact hcl
  rw [period_unique c r hL hk hLr hck hLnd hnd]

end SymPlGH.Geometry
