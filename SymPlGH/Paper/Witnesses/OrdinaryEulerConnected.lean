module

public import SymPlGH.Paper.Witnesses.OrdinaryEulerGeometry
public import SymPlGH.Paper.Witnesses.MapSurgery

/-!
# The replacement of a connected source is connected

In the paid face graph every old vertex is joined to the right vertex of each visit arriving
at it, that right vertex to the left copy of the visit, and every left copy of a black face to
the copy of its first visit through a side column. Both ends of an old edge arrive at visits of
its black face. So the replacement of a connected source is connected (Lemma 16.6:
the fan of a black face is joined at its first corner).
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open SymPlGH SymPlGH.ProjectingSpider PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped Classical

section Paid

variable {O : Type} [Fintype O] {n : ℕ} {tail : O → ℕ} (negative : ∀ o : O, Fin (tail o + 1) → Bool)
  (arrive : ReverseFaceVisit tail → Fin n)

private theorem edge_conn (e : ReversePaidFaceEdge negative) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
        ((reversePaidFaceGraph negative arrive).graph.src e)
      ((reversePaidFaceGraph negative arrive).graph.dst e) :=
  Relation.EqvGen.rel _ _ ⟨e, Finset.mem_univ _, rfl, rfl⟩

private theorem old_conn_visit (a : ReverseFaceVisit tail) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
        (.inl (.inl (arrive a))) (.inr (.inl a)) :=
  edge_conn negative arrive (.inl (a, false))

private theorem copy_conn_visit (a : ReverseFaceVisit tail) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ (.inl (.inr a))
        (.inr (.inl a)) :=
  edge_conn negative arrive (.inl (a, true))

private theorem copy_conn_column (c : ReversePaidFaceColumn negative) (i : Fin 3) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
        (.inl (.inr ⟨c.1, c.2.1.corner i⟩)) (.inr (.inr c)) :=
  edge_conn negative arrive (.inr (c, i))

/-- The old vertex of a visit is joined to its left copy. -/
private theorem old_conn_copy (a : ReverseFaceVisit tail) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
        (.inl (.inl (arrive a))) (.inl (.inr a)) :=
  Setoid.trans' _ (old_conn_visit negative arrive a)
      (Setoid.symm' _ (copy_conn_visit negative arrive a))

variable (keep : ∀ o (j : Fin (tail o)), ReverseFaceKeepsColumn (negative o) (.inl j))

include keep in
/-- Every left copy of a black face is joined to the copy of its first visit. -/
private theorem copy_conn_first (o : O) (i : Fin (tail o + 1)) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ (.inl (.inr ⟨o, i⟩))
        (.inl (.inr ⟨o, 0⟩)) := by
  refine Fin.cases (Setoid.refl' _ _) (fun j => ?_) i
  let c : ReversePaidFaceColumn negative := ⟨o, ⟨.inl j, keep o j⟩⟩
  have h1 := copy_conn_column negative arrive c 1
  have h0 := copy_conn_column negative arrive c 0
  exact Setoid.trans' _ h1 (Setoid.symm' _ h0)

include keep in
/-- Old vertices arriving at visits of one black face are joined. -/
theorem paid_old_conn (o : O) (i j : Fin (tail o + 1)) :
    (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
        (.inl (.inl (arrive ⟨o, i⟩))) (.inl (.inl (arrive ⟨o, j⟩))) :=
  Setoid.trans' _ (Setoid.trans' _ (old_conn_copy negative arrive ⟨o, i⟩)
    (copy_conn_first negative arrive keep o i))
    (Setoid.symm' _ (Setoid.trans' _ (old_conn_copy negative arrive ⟨o, j⟩)
      (copy_conn_first negative arrive keep o j)))

include keep in
/-- **The paid face graph of a connected source is connected**, when both ends of every old edge
arrive at visits of one black face. -/
theorem paid_connected {E : Type} [Fintype E] (G : PlanarHom.MultiGraph (Fin n) E)
    (connected : ∀ u v, G.componentSetoid Finset.univ u v)
    (cover : ∀ e, ∃ o i j, G.src e = arrive ⟨o, i⟩ ∧ G.dst e = arrive ⟨o, j⟩) :
    ∀ u v, (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ u v := by
  have old : ∀ u v : Fin n, (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ
      (.inl (.inl u)) (.inl (.inl v)) := by
    intro u v
    induction connected u v with
    | rel x y h =>
      obtain ⟨e, -, rfl, rfl⟩ := h
      obtain ⟨o, i, j, hi, hj⟩ := cover e
      rw [hi, hj]
      exact paid_old_conn negative arrive keep o i j
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
  -- every vertex is joined to an old vertex
  have toOld : ∀ w : ReversePaidFaceVertex (V := Fin n) negative,
      ∃ u : Fin n, (reversePaidFaceGraph negative arrive).graph.componentSetoid Finset.univ w
          (.inl (.inl u)) := by
    rintro ((u | a) | (a | c))
    · exact ⟨u, Setoid.refl' _ _⟩
    · exact ⟨arrive a, Setoid.symm' _ (old_conn_copy negative arrive a)⟩
    · exact ⟨arrive a, Setoid.symm' _ (old_conn_visit negative arrive a)⟩
    · exact ⟨arrive ⟨c.1, c.2.1.corner 0⟩, Setoid.trans' _
        (Setoid.symm' _ (copy_conn_column negative arrive c 0))
        (Setoid.symm' _ (old_conn_copy negative arrive _))⟩
  intro w w'
  obtain ⟨u, hu⟩ := toOld w
  obtain ⟨u', hu'⟩ := toOld w'
  exact Setoid.trans' _ (Setoid.trans' _ hu (old u u')) (Setoid.symm' _ hu')

end Paid

section Black

variable {n : ℕ} {E : Type} [Fintype E] {G : PlanarHom.MultiGraph (Fin n) E} [DecidableEq (Dart E)]
  (R : RotationRows G) (black : Dart E → Bool)
  [DisplacedBlackOrbitRoots (R.rotation * reversePerm E) black]
  (stable : ∀ a, black ((R.rotation * reversePerm E) a) = black a)
  (contrasts : ∀ a, black (reversePerm E a) = !black a)

include contrasts in
/-- Both ends of every edge arrive at visits of the black face of its black dart. -/
theorem blackFace_cover (e : E) :
    ∃ o i j, G.src e = reverseBlackFaceArrival (R := R) black stable ⟨o, i⟩ ∧
      G.dst e = reverseBlackFaceArrival (R := R) black stable ⟨o, j⟩ := by
  classical
  let face := R.rotation * reversePerm E
  let rd := displacedBlackVisitRead face black stable
  have rd_inj : Function.Injective rd := (displacedBlackVisitRead_bijective face black stable).1
  have rd_surj : Function.Surjective rd := (displacedBlackVisitRead_bijective face black stable).2
  -- the head and the tail of a black dart arrive at visits of one face
  have ends : ∀ d : Dart E, black d = true →
      ∃ o i j, (G.dartPair d).1 = reverseBlackFaceArrival (R := R) black stable ⟨o, i⟩ ∧
        (G.dartPair d).2 = reverseBlackFaceArrival (R := R) black stable ⟨o, j⟩ := by
    intro d hd
    obtain ⟨v, hv⟩ := rd_surj ⟨d, hd⟩
    have hp : black (face.symm d) = true := by
      rw [← stable (face.symm d)]
      change black (face (face.symm d)) = true
      rw [Equiv.apply_symm_apply]; exact hd
    obtain ⟨v', hv'⟩ := rd_surj ⟨face.symm d, hp⟩
    have adv := displacedBlackVisitRead_advance R black stable v'.1 v'.2
    have hsame : (⟨v'.1, reverseFaceAdvance v'.2⟩ : DisplacedBlackVisit face black) = v := by
      apply rd_inj
      apply Subtype.ext
      change (rd ⟨v'.1, reverseFaceAdvance v'.2⟩).val = (rd v).val
      rw [hv]
      change (displacedBlackVisitRead face black stable ⟨v'.1, reverseFaceAdvance v'.2⟩).val = d
      rw [adv]
      change face (rd v').val = d
      rw [hv']
      exact Equiv.apply_symm_apply face d
    obtain ⟨o, i⟩ := v
    obtain ⟨o', i'⟩ := v'
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp hsame
    refine ⟨o', i', i, ?_, ?_⟩
    · change _ = (G.dartPair ((reversePerm E) (rd ⟨o', i'⟩).val)).1
      rw [hv', dartPair_reverse_fst]
      have := R.rotation_host (reversePerm E (face.symm d))
      rw [dartPair_reverse_fst] at this
      change (G.dartPair (face (face.symm d))).1 = _ at this
      rw [Equiv.apply_symm_apply] at this
      exact this
    · change _ = (G.dartPair ((reversePerm E) (rd ⟨o', i⟩).val)).1
      rw [hv, dartPair_reverse_fst]
  by_cases h : black (e, true) = true
  · obtain ⟨o, i, j, hi, hj⟩ := ends (e, true) h
    exact ⟨o, i, j, by simpa [dartPair] using hi, by simpa [dartPair] using hj⟩
  · have h' : black (e, false) = true := by
      have := contrasts (e, true)
      simp only [reversePerm, Equiv.coe_fn_mk, Bool.not_true] at this
      simpa [this] using h
    obtain ⟨o, i, j, hi, hj⟩ := ends (e, false) h'
    exact ⟨o, j, i, by simpa [dartPair] using hj, by simpa [dartPair] using hi⟩

end Black

end SymPlGH.Paper.Witnesses
