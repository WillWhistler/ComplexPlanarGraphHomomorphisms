module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDartContourRotation
public import SymPlGH.Source.Permutation.PermutationContractContourHeads
public import PlanarHom.ListRotationFilterTransport

/-!
# Contracting two heads of a partitioned contour

The source permutation theorem for a nonloop contraction is phrased as
a product of two cyclic words and a residual permutation. Here the
residual permutation is itself the product of the other physical rows.
This gives the exact ordered concatenation of the two tails, including
empty tails, for every surviving dart.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source.Permutation

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A nonloop contraction of the first two contour heads joins their
surviving tails in source cyclic order and leaves all other rows in
place. The equality is on actual surviving darts, without a separate
rotation-system isomorphism hypothesis. -/
theorem rightEquality_contractContourHeads_apply_val
    (a b : A) (left right : List A) (other : List (List A))
    (hab : a ≠ b)
    (hnodup : ((a :: left) :: (b :: right) :: other).flatten.Nodup)
    (dart : PairSurvivor a b) :
    (contractNonloopRotation
      (contourRowsRotation ((a :: left) :: (b :: right) :: other))
      a b hab dart).val =
      contourRowsRotation ((left ++ right) :: other) dart.val := by
  have hflat : (((a :: left) ++ (b :: right)) ++ other.flatten).Nodup := by
    simpa only [List.flatten_cons, List.append_assoc] using hnodup
  have hpair : ((a :: left) ++ (b :: right)).Nodup :=
    (List.nodup_append.mp hflat).1
  have hotherA : a ∉ other.flatten := by
    have hdisj := List.disjoint_of_nodup_append hflat
    exact fun ha => hdisj (by simp) ha
  have hotherB : b ∉ other.flatten := by
    have hdisj := List.disjoint_of_nodup_append hflat
    exact fun hb => hdisj (by simp) hb
  have ha : contourRowsRotation other a = a :=
    contourRowsRotation_apply_of_notMem_flatten hotherA
  have hb : contourRowsRotation other b = b :=
    contourRowsRotation_apply_of_notMem_flatten hotherB
  simpa only [contourRowsRotation_cons, mul_assoc] using
    contractNonloopRotation_apply_val_of_contour_heads
      left right a b hab hpair (contourRowsRotation other) ha hb dart

/-- A source point is retained exactly when it is distinct from the
two contracted row heads. -/
def rightEqualityContourSurvivorOption (a b x : A) :
    Option (PairSurvivor a b) :=
  if h : x ≠ a ∧ x ≠ b then some ⟨x, h⟩ else none

/-- Apply the two-head deletion to every contour word, preserving the
row roster and all empty rows. -/
def rightEqualityContourSurvivorRows (a b : A)
    (rows : List (List A)) : List (List (PairSurvivor a b)) :=
  rows.map (List.filterMap (rightEqualityContourSurvivorOption a b))

omit [Fintype A] in
private theorem rightEqualityContourSurvivorWord_val
    (a b : A) (word : List A)
    (havoid : ∀ x ∈ word, x ≠ a ∧ x ≠ b) :
    (word.filterMap (rightEqualityContourSurvivorOption a b)).map
        Subtype.val = word := by
  induction word with
  | nil => rfl
  | cons x xs ih =>
      have hx := havoid x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ≠ a ∧ y ≠ b :=
        fun y hy => havoid y (List.mem_cons_of_mem _ hy)
      simp [rightEqualityContourSurvivorOption, hx, ih hxs]

omit [Fintype A] in
private theorem rightEqualityContourSurvivorRows_val
    (a b : A) (rows : List (List A))
    (havoid : ∀ row ∈ rows, ∀ x ∈ row, x ≠ a ∧ x ≠ b) :
    (rightEqualityContourSurvivorRows a b rows).map
        (List.map Subtype.val) = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      have hr := havoid row List.mem_cons_self
      have hrest : ∀ word ∈ rest, ∀ x ∈ word, x ≠ a ∧ x ≠ b :=
        fun word hw => havoid word (List.mem_cons_of_mem _ hw)
      change
        (row.filterMap (rightEqualityContourSurvivorOption a b)).map
            Subtype.val ::
          (rightEqualityContourSurvivorRows a b rest).map
            (List.map Subtype.val) = row :: rest
      rw [rightEqualityContourSurvivorWord_val a b row hr, ih hrest]

private theorem rightEquality_contourRowsRotation_map_apply
    {B C : Type} [DecidableEq B] [DecidableEq C]
    (f : B → C) (hf : Function.Injective f)
    (rows : List (List B)) (x : B) :
    contourRowsRotation (rows.map (List.map f)) (f x) =
      f (contourRowsRotation rows x) := by
  induction rows generalizing x with
  | nil => rfl
  | cons word rest ih =>
      simp only [List.map_cons, contourRowsRotation_cons,
        Equiv.Perm.mul_apply, ih]
      exact PlanarHom.ListRotationErasure.formPerm_map_apply f hf word _

omit [Fintype A] in
/-- The surviving contour rotation, transported to old dart names,
agrees with the original contour rotation with the deleted heads
omitted from every row. -/
theorem rightEqualityContourSurvivorRows_rotation_val
    (a b : A) (rows : List (List A))
    (havoid : ∀ row ∈ rows, ∀ x ∈ row, x ≠ a ∧ x ≠ b)
    (dart : PairSurvivor a b) :
    (contourRowsRotation
      (rightEqualityContourSurvivorRows a b rows) dart).val =
      contourRowsRotation rows dart.val := by
  have hmap := rightEquality_contourRowsRotation_map_apply
    (Subtype.val : PairSurvivor a b → A)
    (fun x y h => Subtype.ext h)
    (rightEqualityContourSurvivorRows a b rows) dart
  rw [rightEqualityContourSurvivorRows_val a b rows havoid] at hmap
  exact hmap.symm

/-- The first physical contraction is the literal row-wise cyclic
rotation on the surviving carrier. This form can be passed directly
to a second contour-head contraction. -/
theorem rightEquality_contractContourHeads_eq_survivorRows
    (a b : A) (left right : List A) (other : List (List A))
    (hab : a ≠ b)
    (hnodup : ((a :: left) :: (b :: right) :: other).flatten.Nodup) :
    contractNonloopRotation
        (contourRowsRotation ((a :: left) :: (b :: right) :: other))
        a b hab =
      contourRowsRotation
        (rightEqualityContourSurvivorRows a b
          ((left ++ right) :: other)) := by
  have hfirst : (a :: left ++ b :: right ++ other.flatten).Nodup := by
    simpa only [List.flatten_cons, List.append_assoc] using hnodup
  have haTail : a ∉ left ++ b :: right ++ other.flatten :=
    (List.nodup_cons.mp hfirst).1
  have hrest : (b :: right ++ other.flatten).Nodup := by
    have htail : (left ++ b :: right ++ other.flatten).Nodup :=
      (List.nodup_cons.mp hfirst).2
    have htail' : (left ++ (b :: (right ++ other.flatten))).Nodup := by
      simpa only [List.cons_append, List.append_assoc] using htail
    exact (List.nodup_append.mp htail').2.1
  have hbTail : b ∉ right ++ other.flatten :=
    (List.nodup_cons.mp hrest).1
  have hbLeft : b ∉ left := by
    intro h
    have hpair : ((a :: left) ++ (b :: right)).Nodup := by
      have hflat : (((a :: left) ++ (b :: right)) ++ other.flatten).Nodup := by
        simpa only [List.flatten_cons, List.append_assoc] using hnodup
      exact (List.nodup_append.mp hflat).1
    exact (List.disjoint_of_nodup_append hpair)
      (List.mem_cons_of_mem _ h) List.mem_cons_self
  have havoid :
      ∀ row ∈ (left ++ right) :: other,
        ∀ x ∈ row, x ≠ a ∧ x ≠ b := by
    intro row hrow x hx
    have hmem : x ∈ left ++ right ++ other.flatten := by
      exact List.mem_flatten.mpr ⟨row, hrow, hx⟩
    have hna : x ≠ a := by
      intro heq
      apply haTail
      subst x
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      tauto
    have hnb : x ≠ b := by
      intro heq
      subst x
      simp only [List.mem_append] at hmem hbTail
      tauto
    exact ⟨hna, hnb⟩
  ext dart
  calc
    (contractNonloopRotation
      (contourRowsRotation ((a :: left) :: (b :: right) :: other))
      a b hab dart).val =
        contourRowsRotation ((left ++ right) :: other) dart.val :=
      rightEquality_contractContourHeads_apply_val a b left right other
        hab hnodup dart
    _ = (contourRowsRotation
        (rightEqualityContourSurvivorRows a b
          ((left ++ right) :: other)) dart).val :=
      (rightEqualityContourSurvivorRows_rotation_val
        a b ((left ++ right) :: other) havoid dart).symm

omit [Fintype A] in
/-- Filtering the two removed row heads preserves the complete
duplicate-free contour partition on the survivor carrier. -/
theorem rightEquality_contractContourHeads_survivorRows_nodup
    (a b : A) (left right : List A) (other : List (List A))
    (hnodup : ((a :: left) :: (b :: right) :: other).flatten.Nodup) :
    (rightEqualityContourSurvivorRows a b
      ((left ++ right) :: other)).flatten.Nodup := by
  have htail : (left ++ b :: right ++ other.flatten).Nodup := by
    have hflat : (a :: left ++ b :: right ++ other.flatten).Nodup := by
      simpa only [List.flatten_cons, List.append_assoc] using hnodup
    exact (List.nodup_cons.mp hflat).2
  have hpost : (left ++ right ++ other.flatten).Nodup := by
    have hsub : (left ++ right ++ other.flatten).Sublist
        (left ++ b :: right ++ other.flatten) := by
      simpa only [List.cons_append, List.append_assoc] using
        (List.sublist_cons_self b (right ++ other.flatten)).append_left left
    exact hsub.nodup htail
  have hflat : (rightEqualityContourSurvivorRows a b
      ((left ++ right) :: other)).flatten =
      (left ++ right ++ other.flatten).filterMap
        (rightEqualityContourSurvivorOption a b) := by
    simp [rightEqualityContourSurvivorRows, List.filterMap_flatten]
  rw [hflat]
  apply PlanarHom.ListRotationErasure.filterMap_nodup _ ?_ _ hpost
  intro x y point hx hy
  unfold rightEqualityContourSurvivorOption at hx hy
  split_ifs at hx hy
  exact congrArg Subtype.val (Option.some_injective _ (hx.trans hy.symm))

end SymPlGH.Bridge
