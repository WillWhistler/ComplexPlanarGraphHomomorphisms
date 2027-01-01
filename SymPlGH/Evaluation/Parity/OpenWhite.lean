module

public import SymPlGH.Problem.Reverse.ReverseFaceWhiteBoundary

/-!
# Two marks on one white face

See Lemma 16.7: the same construction gives its open class tensor, since the marked
sectors are on the white exterior. For the open face
comparison the two marks must be visited, in order, by one white face of the
rotation rows of the graph. Whatever the rows, an edge between the two marks
has its two darts on faces of opposite colours; the white one visits both
ends (`exists_whiteRoot_visits`). Its walk, rooted at the corner arriving at
the first mark, visits the first mark at step `0` and the second at step `1`
(or at the last step, when the white dart runs from the second mark to the
first).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open Function

variable {V E : Type} [Fintype E] {G : MultiGraph V E} [DecidableEq (Dart E)] (R : RotationRows G)

omit [Fintype E] [DecidableEq (Dart E)] in
/-- The first face of a reversed dart is the second face of the dart. -/
theorem dartPair_reverse_fst (a : Dart E) :
    (G.dartPair (reversePerm E a)).1 = (G.dartPair a).2 := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

omit [Fintype E] [DecidableEq (Dart E)] in
/-- The second face of a reversed dart is the first face of the dart. -/
theorem dartPair_reverse_snd (a : Dart E) :
    (G.dartPair (reversePerm E a)).2 = (G.dartPair a).1 := by
  rcases a with ⟨e, b⟩
  cases b <;> rfl

omit [Fintype E] in
/-- The face successor of a dart starts where the dart ends. -/
theorem face_tail (a : Dart E) :
    (G.dartPair ((R.rotation * reversePerm E) a)).1 = (G.dartPair a).2 := by
  rw [Equiv.Perm.mul_apply, R.rotation_host, dartPair_reverse_fst]

omit [Fintype E] in
/-- The `i`-th vertex visited around a white face is the second face of the dart reached from
    `root` after `i` face steps. -/
theorem visit_eq (root : Dart E) (i : Fin (minimalPeriod (R.rotation * reversePerm E) root)) :
    whiteFaceVisitVertex (R := R) root i =
      (G.dartPair ((R.rotation * reversePerm E)^[i.val] root)).2 := by
  unfold whiteFaceVisitVertex
  exact dartPair_reverse_fst _

/-- Every dart is periodic under the face permutation. -/
theorem face_periodic (a : Dart E) : a ∈ periodicPts (R.rotation * reversePerm E) := by
  refine mk_mem_periodicPts (orderOf_pos (R.rotation * reversePerm E)) ?_
  change (⇑(R.rotation * reversePerm E))^[orderOf (R.rotation * reversePerm E)] a = a
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

/-- A moved root dart has face period at least two. -/
theorem two_le_period {root : Dart E} (moved : (R.rotation * reversePerm E) root ≠ root) :
    2 ≤ minimalPeriod (R.rotation * reversePerm E) root := by
  have pos := minimalPeriod_pos_of_mem_periodicPts (face_periodic R root)
  by_contra small
  have one : minimalPeriod (R.rotation * reversePerm E) root = 1 := by omega
  have fixed := iterate_minimalPeriod (f := ⇑(R.rotation * reversePerm E)) (x := root)
  rw [one, iterate_one] at fixed
  exact moved fixed

/-- **An edge between the two marks gives a white face visiting both**, in
order, from a white root. -/
theorem exists_whiteRoot_visits (black : Dart E → Bool)
    (faces : ∀ a, black ((R.rotation * reversePerm E) a) = black a)
    (contrasts : ∀ a, black (reversePerm E a) = !black a)
    (d : Dart E) (hne : (G.dartPair d).1 ≠ (G.dartPair d).2) :
    ∃ root, black root = false ∧
      ∃ pick : Fin 2 → Fin (minimalPeriod (R.rotation * reversePerm E) root), StrictMono pick ∧
        whiteFaceVisitVertex (R := R) root (pick 0) = (G.dartPair d).1 ∧
        whiteFaceVisitVertex (R := R) root (pick 1) = (G.dartPair d).2 := by
  have strict (p : ℕ) (a b : Fin p) (hab : a.val < b.val) :
      StrictMono (![a, b] : Fin 2 → Fin p) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hab
  cases hd : black d
  · -- the white dart runs from the first mark to the second
    refine ⟨(R.rotation * reversePerm E).symm d, ?_, ?_⟩
    · rw [← faces, Equiv.apply_symm_apply, hd]
    set root := (R.rotation * reversePerm E).symm d
    have froot : (R.rotation * reversePerm E) root = d := Equiv.apply_symm_apply _ d
    have moved : (R.rotation * reversePerm E) root ≠ root := by
      intro fixed
      apply hne
      have this : d = root := froot.symm.trans fixed
      have h := face_tail R d
      rw [this, fixed] at h
      rw [this]
      exact h
    have two := two_le_period R moved
    refine ⟨![⟨0, by omega⟩, ⟨1, by omega⟩], strict _ _ _ (by simp), ?_, ?_⟩
    · rw [visit_eq]
      change (G.dartPair root).2 = _
      rw [← face_tail R root, froot]
    · rw [visit_eq]
      change (G.dartPair ((R.rotation * reversePerm E) root)).2 = _
      rw [froot]
  · -- the white dart runs from the second mark to the first
    refine ⟨reversePerm E d, by rw [contrasts, hd]; rfl, ?_⟩
    set root := reversePerm E d
    have moved : (R.rotation * reversePerm E) root ≠ root := by
      intro fixed
      apply hne
      have := face_tail R root
      rw [fixed, dartPair_reverse_fst, dartPair_reverse_snd] at this
      exact this.symm
    have two := two_le_period R moved
    set p := minimalPeriod (R.rotation * reversePerm E) root
    have back : (R.rotation * reversePerm E)^[p - 1] root = (R.rotation * reversePerm E).symm root := by
      apply (R.rotation * reversePerm E).injective
      rw [Equiv.apply_symm_apply, ← iterate_succ_apply' (f := ⇑(R.rotation * reversePerm E)),
        show (p - 1).succ = p by omega]
      exact iterate_minimalPeriod
    refine ⟨![⟨0, by omega⟩, ⟨p - 1, by omega⟩], strict _ _ _ (by simp; omega), ?_, ?_⟩
    · rw [visit_eq]
      change (G.dartPair root).2 = _
      exact dartPair_reverse_snd d
    · rw [visit_eq]
      change (G.dartPair ((R.rotation * reversePerm E)^[p - 1] root)).2 = _
      rw [back, ← face_tail R, Equiv.apply_symm_apply]
      exact dartPair_reverse_fst d

end SymPlGH.Evaluation.Parity
