module

public import SymPlGH.Problem.Ordered.OrderedBoundarySeam
public import SymPlGH.Problem.TypedBoundaryPadding

/-!
# Typed values of an ordered interval join

Each joined vertex is summed once in the common declared sort.
The two private colourings remain independent. Surviving ports are
read in their original left order and reversed right order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators

variable {a b c : ℕ} {V W E F C K S : Type}

variable (L : Fin a ⊕ (Fin b ⊕ V) → S) (R : Fin c ⊕ (Fin b ⊕ W) → S)

/-- The tags at retained and private vertices follow the piece that
owns them. The shared interval takes the common tag once. -/
def boundarySeamSort : Fin (a+c) ⊕ (Fin b ⊕ (V ⊕ W)) → S
  | .inl i => Fin.addCases (fun j => L (.inl j)) (fun j => R (.inl j.rev)) i
  | .inr (.inl j) => L (.inr (.inl j))
  | .inr (.inr (.inl v)) => L (.inr (.inr v))
  | .inr (.inr (.inr w)) => R (.inr (.inr w))

/-- The seam sort of a left vertex is its left sort. -/
@[simp] theorem boundarySeamSort_left (u : Fin a ⊕ (Fin b ⊕ V)) :
    boundarySeamSort L R (seamLeft u) = L u := by
  rcases u with i | (j | v)
  · simp [boundarySeamSort,seamLeft,Fin.addCases_left]
  · rfl
  · rfl

/-- The seam sort of a right vertex is its right sort, when the shared sorts match. -/
theorem boundarySeamSort_right
    (matched : ∀ j, L (.inr (.inl j)) = R (.inr (.inl j))) (u : Fin c ⊕ (Fin b ⊕ W)) :
    boundarySeamSort L R (seamRight u) = R u := by
  rcases u with i | (j | w)
  · simp only [boundarySeamSort,seamRight,Fin.addCases_right,Fin.rev_rev]
  · exact matched j
  · rfl

section Values

variable [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] [CommSemiring K]

/-- Treat the kept colours and seam colours as two pinned lists
before taking the product or summing over the seam. -/
def splitTypedSeamValue (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E)
    (A : E → Matrix C C K) (tag : C → S)
    (sort : Fin a ⊕ (Fin b ⊕ V) → S) (x : Fin a → C) (z : Fin b → C) : K :=
  let e := Equiv.sumAssoc (Fin a) (Fin b) V
  typedBoundaryGraphValue (G.reindex e.symm (Equiv.refl E)) A tag (sort ∘ e) (Sum.elim x z)

omit [Fintype W] [Fintype F] in
private theorem splitTypedSeamValue_pinned
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (A : E → Matrix C C K) (tag : C → S)
    (sort : Fin a ⊕ (Fin b ⊕ V) → S) (x : Fin a → C) (z : Fin b → C)
    (hx : ∀ i, tag (x i) = sort (.inl i)) (hz : ∀ j, tag (z j) = sort (.inr (.inl j))) :
    splitTypedSeamValue G A tag sort x z =
      ∑ f : V → C, (∏ v, if tag (f v) = sort (.inr (.inr v)) then (1 : K) else 0) *
        ∏ e : E, A e (Sum.elim x (Sum.elim z f) (G.src e)) (Sum.elim x (Sum.elim z f) (G.dst e)) := by
  unfold splitTypedSeamValue
  rw [typedBoundaryGraphValue_eq_pinned]
  · congr 1
    funext f
    have read (u : Fin a ⊕ (Fin b ⊕ V)) :
        Sum.elim (Sum.elim x z) f ((Equiv.sumAssoc (Fin a) (Fin b) V).symm u) =
          Sum.elim x (Sum.elim z f) u := by
      rcases u with i | (j | v) <;> rfl
    simp only [MultiGraph.reindex,Function.comp_apply,Equiv.refl_symm,Equiv.refl_apply,read]
    rfl
  · rintro (i | j)
    · exact hx i
    · exact hz j

omit [Fintype W] [Fintype F] in
private theorem splitTypedSeamValue_bad
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (A : E → Matrix C C K) (tag : C → S)
    (sort : Fin a ⊕ (Fin b ⊕ V) → S) (x : Fin a → C) (z : Fin b → C)
    (j : Fin b) (wrong : tag (z j) ≠ sort (.inr (.inl j))) :
    splitTypedSeamValue G A tag sort x z = 0 :=
  typedBoundaryGraphValue_zero_of_wrongPin _ A tag _ (Sum.elim x z) (.inr j) wrong

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] in
private theorem seam_colour_left
    (x : Fin a → C) (y : Fin c → C) (z : Fin b → C) (f : V → C) (g : W → C)
    (v : Fin a ⊕ (Fin b ⊕ V)) :
    Sum.elim (Fin.append x (y ∘ Fin.rev)) (Sum.elim z (Sum.elim f g)) (seamLeft v) =
      Sum.elim x (Sum.elim z f) v := by
  rcases v with i | (j | v)
  · exact Fin.append_left _ _ i
  · rfl
  · rfl

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] [Fintype C] in
private theorem seam_colour_right
    (x : Fin a → C) (y : Fin c → C) (z : Fin b → C) (f : V → C) (g : W → C)
    (v : Fin c ⊕ (Fin b ⊕ W)) :
    Sum.elim (Fin.append x (y ∘ Fin.rev)) (Sum.elim z (Sum.elim f g)) (seamRight v) =
      Sum.elim y (Sum.elim z g) v := by
  rcases v with i | (j | v)
  · change Fin.append x (y ∘ Fin.rev) (Fin.natAdd a i.rev) = y i
    rw [Fin.append_right,Function.comp_apply,Fin.rev_rev]
  · rfl
  · rfl

/-- The physical join is an exact tensor contraction, with no
division by the size of any shore. Both isolated and incident
seam vertices are summed over their prescribed colours. -/
theorem typedBoundaryGraphValue_boundarySeam
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F)
    (A : E → Matrix C C K) (B : F → Matrix C C K) (tag : C → S)
    (matched : ∀ j, L (.inr (.inl j)) = R (.inr (.inl j)))
    (x : Fin a → C) (y : Fin c → C)
    (hx : ∀ i, tag (x i) = L (.inl i)) (hy : ∀ j, tag (y j) = R (.inl j)) :
    typedBoundaryGraphValue (boundarySeamGraph G H) (Sum.elim A B) tag (boundarySeamSort L R)
      (Fin.append x (y ∘ Fin.rev)) =
      ∑ z : Fin b → C, splitTypedSeamValue G A tag L x z * splitTypedSeamValue H B tag R y z := by
  rw [typedBoundaryGraphValue_eq_pinned]
  · rw [sum_colorings_sum (I := Fin b) (J := V ⊕ W)]
    apply Finset.sum_congr (by ext; simp)
    intro z _
    by_cases good : ∀ j : Fin b, tag (z j) = L (.inr (.inl j))
    · rw [splitTypedSeamValue_pinned _ _ _ _ _ _ hx good,
        splitTypedSeamValue_pinned _ _ _ _ _ _ hy (fun j => (good j).trans (matched j))]
      rw [sum_colorings_sum (I := V) (J := W), Finset.sum_mul_sum]
      apply Finset.sum_congr (by ext; simp)
      intro f _
      apply Finset.sum_congr (by ext; simp)
      intro g _
      simp only [Fintype.prod_sum_type, boundarySeamSort, boundarySeamGraph, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, seam_colour_left, seam_colour_right,
        good, ite_true, Finset.prod_const_one, one_mul]
      ac_rfl
    · obtain ⟨j,wrong⟩ := not_forall.mp good
      rw [splitTypedSeamValue_bad _ _ _ _ _ _ j wrong,zero_mul]
      apply Finset.sum_eq_zero
      intro k _
      apply Eq.trans (congrArg (· * _) ?_) (zero_mul _)
      apply Finset.prod_eq_zero (Finset.mem_univ (.inl j))
      change (if tag (z j) = L (.inr (.inl j)) then (1 : K) else 0) = 0
      exact ite_eq_right wrong
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left,boundarySeamSort,Fin.addCases_left] using hx j
    · simpa only [Fin.append_right,Function.comp_apply,boundarySeamSort,Fin.addCases_right] using hy j.rev

/-- Ports of the wrong declared sort force zero on both sides of
the contraction formula, even at isolated ports. -/
theorem typedBoundaryGraphValue_boundarySeam_all
    (G : MultiGraph (Fin a ⊕ (Fin b ⊕ V)) E) (H : MultiGraph (Fin c ⊕ (Fin b ⊕ W)) F)
    (A : E → Matrix C C K) (B : F → Matrix C C K) (tag : C → S)
    (matched : ∀ j, L (.inr (.inl j)) = R (.inr (.inl j)))
    (x : Fin a → C) (y : Fin c → C) :
    typedBoundaryGraphValue (boundarySeamGraph G H) (Sum.elim A B) tag (boundarySeamSort L R)
      (Fin.append x (y ∘ Fin.rev)) =
      ∑ z : Fin b → C, splitTypedSeamValue G A tag L x z * splitTypedSeamValue H B tag R y z := by
  by_cases hx : ∀ i, tag (x i) = L (.inl i)
  · by_cases hy : ∀ i, tag (y i) = R (.inl i)
    · exact typedBoundaryGraphValue_boundarySeam L R G H A B tag matched x y hx hy
    · obtain ⟨i,bad⟩ := not_forall.mp hy
      rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ (Fin.natAdd a i.rev)
        (by simpa only [Fin.append_right,Function.comp_apply,boundarySeamSort,Fin.addCases_right,
          Fin.rev_rev] using bad)]
      symm
      apply Finset.sum_eq_zero
      intro z _
      have badPiece : splitTypedSeamValue H B tag R y z = 0 :=
        typedBoundaryGraphValue_zero_of_wrongPin _ B tag _ (Sum.elim y z) (.inl i) bad
      rw [badPiece,mul_zero]
  · obtain ⟨i,bad⟩ := not_forall.mp hx
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ (Fin.castAdd c i)
      (by simpa only [Fin.append_left,boundarySeamSort,Fin.addCases_left] using bad)]
    symm
    apply Finset.sum_eq_zero
    intro z _
    have badPiece : splitTypedSeamValue G A tag L x z = 0 :=
      typedBoundaryGraphValue_zero_of_wrongPin _ A tag _ (Sum.elim x z) (.inl i) bad
    rw [badPiece,zero_mul]

omit [Fintype V] in
/-- The split boundary equivalence sends the kept port `i` to boundary position `i`. -/
@[simp] theorem splitBoundaryVertexEquiv_kept (i : Fin a) :
    (splitBoundaryVertexEquiv (V := V) (b := b)) (.inl i) = .inl (Fin.castAdd b i) := by
  simp [splitBoundaryVertexEquiv]

omit [Fintype V] in
/-- The split boundary equivalence sends the shared port `j` to boundary position `a + j`. -/
@[simp] theorem splitBoundaryVertexEquiv_shared (j : Fin b) :
    (splitBoundaryVertexEquiv (V := V) (a := a)) (.inr (.inl j)) = .inl (Fin.natAdd a j) := by
  simp [splitBoundaryVertexEquiv]

omit [Fintype V] in
/-- The split boundary vertex equivalence fixes private vertices. -/
@[simp] theorem splitBoundaryVertexEquiv_private (v : V) :
    (splitBoundaryVertexEquiv (a := a) (b := b)) (.inr (.inr v)) = .inr v := by
  simp [splitBoundaryVertexEquiv]

omit [Fintype W] [Fintype F] in
/-- Splitting an ordered word into two named intervals keeps the
original typed value. -/
theorem splitTypedSeamValue_splitBoundaryGraph
    (G : MultiGraph (Fin (a+b) ⊕ V) E) (A : E → Matrix C C K) (tag : C → S)
    (sort : Fin (a+b) ⊕ V → S) (x : Fin a → C) (z : Fin b → C) :
    splitTypedSeamValue (splitBoundaryGraph G) A tag (sort ∘ splitBoundaryVertexEquiv) x z =
      typedBoundaryGraphValue G A tag sort (Fin.append x z) := by
  by_cases fits : ∀ i, tag (Fin.append x z i) = sort (.inl i)
  · have hx (i : Fin a) : tag (x i) = sort (splitBoundaryVertexEquiv (.inl i)) := by
      simpa only [Fin.append_left,splitBoundaryVertexEquiv_kept] using fits (Fin.castAdd b i)
    have hz (j : Fin b) : tag (z j) = sort (splitBoundaryVertexEquiv (.inr (.inl j))) := by
      simpa only [Fin.append_right,splitBoundaryVertexEquiv_shared] using fits (Fin.natAdd a j)
    rw [splitTypedSeamValue_pinned _ _ _ _ _ _ hx hz, typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
    have read (f : V → C) (v : Fin (a+b) ⊕ V) :
        Sum.elim x (Sum.elim z f) (splitBoundaryVertexEquiv.symm v) =
          Sum.elim (Fin.append x z) f v := by
      rcases v with i | v
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · rw [show (splitBoundaryVertexEquiv (V := V)).symm (.inl (Fin.castAdd b j)) =
              .inl j from (Equiv.symm_apply_eq _).mpr (splitBoundaryVertexEquiv_kept j).symm]
          exact (Fin.append_left x z j).symm
        · rw [show (splitBoundaryVertexEquiv (V := V)).symm (.inl (Fin.natAdd a j)) =
              .inr (.inl j) from (Equiv.symm_apply_eq _).mpr (splitBoundaryVertexEquiv_shared j).symm]
          exact (Fin.append_right x z j).symm
      · rw [show (splitBoundaryVertexEquiv (a := a) (b := b)).symm (.inr v) =
              .inr (.inr v) from (Equiv.symm_apply_eq _).mpr (splitBoundaryVertexEquiv_private v).symm]
        rfl
    simp only [splitBoundaryGraph,MultiGraph.reindex,Equiv.refl_symm,Equiv.refl_apply,
      Function.comp_apply,read,splitBoundaryVertexEquiv_private]
  · obtain ⟨i,bad⟩ := not_forall.mp fits
    rw [typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i bad]
    exact Fin.addCases
      (motive := fun j => (tag (Fin.append x z j) ≠ sort (.inl j)) →
        splitTypedSeamValue (splitBoundaryGraph G) A tag (sort ∘ splitBoundaryVertexEquiv) x z = 0)
      (fun j bad => typedBoundaryGraphValue_zero_of_wrongPin _ A tag _ (Sum.elim x z) (.inl j)
        (by simpa [Function.comp_apply] using bad))
      (fun j bad => typedBoundaryGraphValue_zero_of_wrongPin _ A tag _ (Sum.elim x z) (.inr j)
        (by simpa [Function.comp_apply] using bad))
      i bad

end Values

end SymPlGH
