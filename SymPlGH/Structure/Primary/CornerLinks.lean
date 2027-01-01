module

public import SymPlGH.Bridge.RotationContourStarRim

/-!
# Explicit rows for the corner links

Lemma 10.3: at each old vertex, consecutive incident midpoints are joined in a chain
around the vertex. `StarCentres` adds, around every selected centre, one edge
between the far ends of each two consecutive darts (the rim). Its planarity theorem
`StarCentres.planar` builds the rows of the rim graph inside its proof; here they are named,
with their rotation (`rimRows_rotation`) and Euler measure (`rimRows_plane`).

The index of rim darts, the transported rotation and the step lemma below repeat the
private definitions `index`, `graphRotation`, `graphRotation_step`, `host_read`,
`index_pairing` of `SymPlGH/Bridge/RotationContourStarRim.lean` (this repository, revision
0954df3a), which are needed outside that file.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open Equiv PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Bridge.RotationContour
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq E]

namespace RimRows

variable (C : StarCentres G) [Fintype V] [Fintype E]

/-- The darts of the rim graph read as darts of the expanded permutation system. -/
def index (rows : RotationRows G) : Dart (E ⊕ C.Spoke) ≃ (C.rim rows).Darts where
  toFun
    | (.inl e,b) => .inl (e,b)
    | (.inr a,true) => (C.rim rows).outgoing a
    | (.inr a,false) => (C.rim rows).incoming ((C.rim rows).activeTurn a)
  invFun
    | .inl (e,b) => (.inl e,b)
    | .inr (.inl a) => (.inr a,true)
    | .inr (.inr a) => (.inr ((C.rim rows).activeTurn.symm a),false)
  left_inv := by rintro ⟨(e | a), b⟩ <;> cases b <;> simp
  right_inv := by rintro (⟨e,b⟩ | (a | a)) <;> simp

/-- The rim index of the reversed dart is the rim pairing of the index. -/
theorem index_pairing (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    index C rows (reversePerm (E ⊕ C.Spoke) d) = (C.rim rows).pairing (index C rows d) := by
  rcases d with ⟨(e | a), b⟩ <;> cases b <;> try rfl
  change (C.rim rows).outgoing a =
    (C.rim rows).outgoing ((C.rim rows).activeTurn.symm ((C.rim rows).activeTurn a))
  rw [symm_apply_apply]

/-- The host end of a dart of the corner-link graph is the host end of the original dart it
    indexes. -/
theorem host_read (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    ((C.graph rows).dartPair d).1 = (G.dartPair ((C.rim rows).originalDart (index C rows d))).1 := by
  rcases d with ⟨(e | a), b⟩ <;> cases b <;> rfl

/-- The rotation of the rim graph. -/
def rotation (rows : RotationRows G) : Equiv.Perm (Dart (E ⊕ C.Spoke)) :=
  (index C rows).symm.permCongr (C.rim rows).rotation

/-- The rim index intertwines the corner rotation with the rim rotation. -/
theorem rotation_step (rows : RotationRows G) (d : Dart (E ⊕ C.Spoke)) :
    index C rows (rotation C rows d) = (C.rim rows).rotation (index C rows d) :=
  (index C rows).apply_symm_apply _

/-- Two darts lie in the same rotation cycle exactly when they have the same host end. -/
theorem reads (rows : RotationRows G) (a b : Dart (E ⊕ C.Spoke)) :
    (rotation C rows).SameCycle a b ↔ ((C.graph rows).dartPair a).1 = ((C.graph rows).dartPair b).1 := by
  rw [PlanarHom.FinitePermutationCycles.sameCycle_iff_of_step _ _ (index C rows) (rotation_step C rows),
    (C.rim rows).rotation_sameCycle_iff, host_read, host_read]
  exact rows.sameCycle_iff_host _ _

omit [Fintype V] [Fintype E] in
/-- Adding corner links keeps every vertex incident to a dart. -/
theorem still_incident (rows : RotationRows G) (incident : ∀ v, ∃ d : Dart E, (G.dartPair d).1 = v)
    (v : V) : ∃ a : Dart (E ⊕ C.Spoke), ((C.graph rows).dartPair a).1 = v := by
  obtain ⟨⟨e,b⟩,read⟩ := incident v
  exact ⟨(.inl e,b),by cases b <;> exact read⟩

/-- **The rows of the rim graph.** -/
def rimRows (rows : RotationRows G) (incident : ∀ v, ∃ d : Dart E, (G.dartPair d).1 = v) :
    RotationRows (C.graph rows) :=
  RotationRows.ofHostPermutation (rotation C rows) (reads C rows) (still_incident C rows incident)

/-- The rotation of the rim rows is the corner rotation. -/
theorem rimRows_rotation (rows : RotationRows G) (incident : ∀ v, ∃ d : Dart E, (G.dartPair d).1 = v) :
    (rimRows C rows incident).rotation = rotation C rows :=
  RotationRows.ofHostPermutation_rotation _ _ _

/-- The rim rows have Euler measure zero when the original rows have. -/
theorem rimRows_plane (rows : RotationRows G) (incident : ∀ v, ∃ d : Dart E, (G.dartPair d).1 = v)
    (zero : (rotationSystem rows).planarEulerMeasure = 0) :
    (rotationSystem (rimRows C rows incident)).planarEulerMeasure = 0 := by
  let changeNames : (rotationSystem (rimRows C rows incident)).Isomorphism (C.rim rows).expanded := {
    pointEquiv := index C rows
    left_commutes := fun d => by
      change index C rows ((rimRows C rows incident).rotation d) = _
      rw [rimRows_rotation, rotation_step]
      rfl
    right_commutes := index_pairing C rows }
  rw [changeNames.planarEulerMeasure_eq, (C.rim rows).planarEulerMeasure, zero]

end RimRows

/-- **Darts reached by a fixed number of rotation steps lie in order in a rotation of the row.**
If `c` rotation steps lead from each listed dart at `v` to the next, and the row of `v` has at
least `c n` darts, the listed darts form a sublist of a rotation of the row. -/
theorem sublist_of_iterates {W A : Type} [DecidableEq A] {H : MultiGraph W A} (R : RotationRows H)
    (v : W) {n : ℕ} (o : Fin n → Dart A) (c : ℕ) (cPos : 0 < c)
    (host : ∀ i, (H.dartPair (o i)).1 = v)
    (step : ∀ (i : Fin n) (h : i.val + 1 < n), (R.rotation ^ c) (o i) = o ⟨i.val + 1, h⟩)
    (len : c * n ≤ (R.row v).length) :
    ∃ k, (List.ofFn o).Sublist ((R.row v).rotate k) := by
  rcases Nat.eq_zero_or_pos n with rfl | nPos
  · exact ⟨0, by simp⟩
  let o0 := o ⟨0, nPos⟩
  have mem0 : o0 ∈ R.row v := (R.mem v o0).mpr (host _)
  obtain ⟨k, hk, at0⟩ := List.getElem_of_mem mem0
  let l := (R.row v).rotate k
  have lenL : l.length = (R.row v).length := List.length_rotate _ _
  have nodup_l : l.Nodup := List.nodup_rotate.mpr (R.nodup v)
  have lPos : 0 < l.length := lenL ▸ (List.length_pos_of_mem mem0)
  have head : l[0]'lPos = o0 := by
    rw [List.getElem_rotate]
    simp only [zero_add, Nat.mod_eq_of_lt hk]
    exact at0
  have perm : l.formPerm = (R.row v).formPerm := List.formPerm_rotate _ (R.nodup v) k
  have iter (j : ℕ) : (R.rotation ^ j) o0 = (l.formPerm ^ j) o0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        have stays : (H.dartPair ((l.formPerm ^ j) o0)).1 = v := by
          have : (l.formPerm ^ j) o0 ∈ l := by
            rw [← head, List.formPerm_pow_apply_getElem _ nodup_l]
            exact List.getElem_mem _
          rw [← R.mem v, ← List.mem_rotate (n := k)]
          exact this
        rw [RotationRows.rotation_apply, stays, perm]
  have reach (i : ℕ) (hi : i < n) : o ⟨i, hi⟩ = l[c * i]'(by
      have : c * i < c * n := Nat.mul_lt_mul_of_pos_left hi cPos
      omega) := by
    have orbit : o ⟨i, hi⟩ = (R.rotation ^ (c * i)) o0 := by
      induction i with
      | zero => simp [o0]
      | succ i ih =>
          rw [show c * (i + 1) = c + c * i by ring, pow_add, Perm.mul_apply, ← ih (by omega)]
          exact (step ⟨i, by omega⟩ hi).symm
    rw [orbit, iter, ← head, List.formPerm_pow_apply_getElem _ nodup_l]
    congr 1
    have : c * i < l.length := by
      have : c * i < c * n := Nat.mul_lt_mul_of_pos_left hi cPos
      omega
    simp [Nat.mod_eq_of_lt this]
  refine ⟨k, List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr ?_⟩
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨c * i.val, ?_⟩) ?_, fun i => ?_⟩
  · have hi : i.val < n := by simpa using i.isLt
    have : c * i.val < c * n := Nat.mul_lt_mul_of_pos_left hi cPos
    simp only [l] at lenL ⊢
    omega
  · intro i j hij
    exact Nat.mul_lt_mul_of_pos_left hij cPos
  · simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact reach i.val (by simpa using i.isLt)

end SymPlGH.Structure.Primary
