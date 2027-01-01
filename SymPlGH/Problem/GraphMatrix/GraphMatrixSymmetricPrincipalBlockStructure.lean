module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricPrincipalBlockAlphabet

/-!
# Structure of a numbered principal support component

Numbering a symmetric matrix's rooted support component preserves
the principal rank. Every numbered state is reachable from the
numbered root. A bipartite colouring of that numbered matrix would
pull back to a bipartite colouring of the original rooted component.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical

/-- Reindexing a principal component by its fixed numbering does
not change its rank. -/
theorem symmetricPrincipalBlockMatrix_rank
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d) :
    (symmetricPrincipalBlockMatrix M root).rank =
      (symmetricPrincipalSupportMatrix M root).rank := by
  let e := symmetricPrincipalBlockNumbering M root
  change ((symmetricPrincipalSupportMatrix M root).submatrix e e).rank =
    (symmetricPrincipalSupportMatrix M root).rank
  exact Matrix.rank_submatrix _ e e

/-- Every state of the numbered principal block is in the support
component of its numbered root. -/
theorem symmetricPrincipalBlockMatrix_supportComponent_univ
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d) :
    let e := symmetricPrincipalBlockNumbering M root
    let B := symmetricPrincipalBlockMatrix M root
    let rootB := e.symm
      (⟨root, symmetricSupportComponent_root M root⟩ :
        symmetricSupportComponent M root)
    symmetricSupportComponent B rootB = Set.univ := by
  dsimp only
  let S := symmetricSupportComponent M root
  let e := symmetricPrincipalBlockNumbering M root
  let B := symmetricPrincipalBlockMatrix M root
  let rootState : S := ⟨root, symmetricSupportComponent_root M root⟩
  let rootB := e.symm rootState
  have hlift : ∀ {b : Fin d},
      Relation.ReflTransGen (SymmetricSupportAdj M) root b →
        ∃ hb : b ∈ S,
          Relation.ReflTransGen
            (fun x y : S => M x.val y.val ≠ 0)
            rootState (⟨b, hb⟩ : S) := by
    intro b hpath
    induction hpath with
    | refl =>
        exact ⟨symmetricSupportComponent_root M root,
          Relation.ReflTransGen.refl⟩
    | @tail middle endpoint hfirst hedge ih =>
        obtain ⟨hm, hmPath⟩ := ih
        have he : endpoint ∈ S := hm.tail hedge
        exact ⟨he, hmPath.tail hedge⟩
  have hmap : ∀ {a b : S},
      Relation.ReflTransGen
        (fun x y : S => M x.val y.val ≠ 0) a b →
      Relation.ReflTransGen (SymmetricSupportAdj B)
        (e.symm a) (e.symm b) := by
    intro a b hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail middle endpoint hfirst hedge ih =>
        apply ih.tail
        change B (e.symm middle) (e.symm endpoint) ≠ 0
        change M (e (e.symm middle)).val
          (e (e.symm endpoint)).val ≠ 0
        simpa only [Equiv.apply_symm_apply] using hedge
  apply Set.eq_univ_of_forall
  intro i
  let state := e i
  obtain ⟨hb, hpath⟩ := hlift state.property
  have hindex : e.symm (⟨state.val, hb⟩ : S) = i := by
    change e.symm (e i) = i
    exact e.symm_apply_apply i
  have hB := hmap hpath
  change Relation.ReflTransGen (SymmetricSupportAdj B) rootB i
  simpa only [hindex] using hB

/-- A nonbipartite rooted principal component remains
nonbipartite after its fixed numbering. -/
theorem symmetricPrincipalBlockMatrix_not_bipartite
    {d : ℕ} {K : Type*} [Field K]
    (M : Fin d → Fin d → K) (root : Fin d)
    (hnot : ¬ IsBipartiteSymmetricSupportComponent M root) :
    let e := symmetricPrincipalBlockNumbering M root
    let B := symmetricPrincipalBlockMatrix M root
    let rootB := e.symm
      (⟨root, symmetricSupportComponent_root M root⟩ :
        symmetricSupportComponent M root)
    ¬ IsBipartiteSymmetricSupportComponent B rootB := by
  dsimp only
  let S := symmetricSupportComponent M root
  let e := symmetricPrincipalBlockNumbering M root
  let B := symmetricPrincipalBlockMatrix M root
  let rootB := e.symm
    (⟨root, symmetricSupportComponent_root M root⟩ : S)
  have hconnected : symmetricSupportComponent B rootB = Set.univ :=
    symmetricPrincipalBlockMatrix_supportComponent_univ M root
  intro hbip
  apply hnot
  obtain ⟨colour, hcolour⟩ := hbip
  let pullback (i : Fin d) : Bool :=
    if hi : i ∈ S then colour (e.symm ⟨i, hi⟩) else false
  refine ⟨pullback, ?_⟩
  intro i j hi hj hij
  let iB := e.symm (⟨i, hi⟩ : S)
  let jB := e.symm (⟨j, hj⟩ : S)
  have hiB : iB ∈ symmetricSupportComponent B rootB := by
    rw [hconnected]
    trivial
  have hjB : jB ∈ symmetricSupportComponent B rootB := by
    rw [hconnected]
    trivial
  have hijB : B iB jB ≠ 0 := by
    change M (e (e.symm ⟨i, hi⟩)).val
      (e (e.symm ⟨j, hj⟩)).val ≠ 0
    simpa only [Equiv.apply_symm_apply] using hij
  have hcol := hcolour iB jB hiB hjB hijB
  have hleft : pullback i = colour iB := by
    dsimp [pullback]
    split_ifs with hp
    · rfl
    · exact False.elim (hp hi)
  have hright : pullback j = colour jB := by
    dsimp [pullback]
    split_ifs with hp
    · rfl
    · exact False.elim (hp hj)
  rw [hleft, hright]
  exact hcol

end SymPlGH.Problem.GraphMatrix
