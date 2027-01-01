module

public import SymPlGH.Problem.BoundaryGraphValue
public import SymPlGH.Problem.IsolateWeightTransfer
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Core.Finite.FinitePinnedAssignmentSum

/-!
# Typed colour sums and zero-extended edge tables

Every incident vertex must have the declared sort for an assignment
to contribute. At a private isolate the ambient colour count is
replaced by the count of its declared sort. The explicit products of
these counts account for the difference between the two sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarCounting.Statement PlanarHom.TwoTerminal
open scoped Matrix Classical

variable {I V E C S K : Type} [Fintype I] [Fintype V] [Fintype E] [Fintype C]
  [CommSemiring K]

def TypedBoundaryPadding.pinWeight (x : I → C) : I ⊕ V → C → K
  | .inl i, c => if c = x i then 1 else 0
  | .inr _, _ => 1
open TypedBoundaryPadding

def sortWeight (tag : C → S) (s : S) (c : C) : K :=
  if tag c = s then 1 else 0

/-- The original incidence data in the vocabulary of vertex weights. -/
def boundaryWeightGraph (G : PlanarHom.MultiGraph (I ⊕ V) E) :
    MultiGraph (I ⊕ V) E := ⟨G.src,G.dst⟩

/-- Pin each exposed vertex while summing only colours of the
declared sort at every vertex. The tables may be padded with zeros
in the ambient domain. -/
def typedBoundaryGraphValue (G : PlanarHom.MultiGraph (I ⊕ V) E)
    (W : E → Matrix C C K) (tag : C → S) (sort : I ⊕ V → S) (x : I → C) : K :=
  SymPlGH.GHStatement.vertexWeightedGraphSum (boundaryWeightGraph G) (fun e c d => W e c d)
    (fun v c => sortWeight tag (sort v) c * pinWeight x v c)

set_option backward.isDefEq.respectTransparency false in
/-- Restrict the full colouring sum to the declared sorts while
keeping a separate indicator at the exposed vertices. -/
theorem typedBoundaryGraphValue_eq_taggedSum
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (tag : C → S) (sort : I ⊕ V → S) (x : I → C) :
    typedBoundaryGraphValue G W tag sort x =
      ∑ f : {f : I ⊕ V → C // ∀ v, tag (f v) = sort v},
        (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) *
          ∏ e, W e (f.val (G.src e)) (f.val (G.dst e)) := by
  let selected (f : I ⊕ V → C) : Prop := ∀ v, tag (f v) = sort v
  let _ : DecidablePred selected := fun f => Classical.propDecidable (selected f)
  let weight (f : I ⊕ V → C) : K :=
    (∏ i, if f (.inl i) = x i then (1 : K) else 0) *
      ∏ e, W e (f (G.src e)) (f (G.dst e))
  simp only [typedBoundaryGraphValue,SymPlGH.GHStatement.vertexWeightedGraphSum,boundaryWeightGraph]
  calc
    _ = ∑ f : I ⊕ V → C,
        @ite K (selected f) (Classical.propDecidable (selected f)) (weight f) 0 := by
      refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
      intro f _
      by_cases good : ∀ v, tag (f v) = sort v
      · rw [ite_eq_left (show selected f from good)]
        simp only [good,ite_true,one_mul,Fintype.prod_sum_type,sortWeight,pinWeight,Finset.prod_const_one,mul_one,weight]
      · obtain ⟨v,wrong⟩ := not_forall.mp good
        have zero : (∏ v, sortWeight (K := K) tag (sort v) (f v) * pinWeight x v (f v)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ v) (by simp [sortWeight,wrong])
        rw [zero,zero_mul,ite_eq_right (show ¬ selected f from good)]
    _ = ∑ f : {f : I ⊕ V → C // selected f}, weight f.val :=
      SymPlGH.Core.finite_predicate_sum selected weight
    _ = _ := by
      refine Finset.sum_congr (Finset.ext fun f => by simp only [Finset.mem_univ]) ?_
      intro f _
      apply congrArg (· * ∏ e, W e (f.val (G.src e)) (f.val (G.dst e)))
      apply Finset.prod_congr rfl
      intro i _
      by_cases same : f.val (.inl i) = x i <;> simp [same]

omit [Fintype V] [Fintype E] [Fintype C] in
private theorem pinWeight_prod (x y : I → C) :
    (∏ i, pinWeight (V := V) (K := K) x (.inl i) (y i)) =
      if y = x then 1 else 0 := by
  rcases eq_or_ne y x with rfl | ne
  · simp [pinWeight]
  · obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, y i = x i from fun h => ne (funext h))
    simp only [ite_eq_right ne]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pinWeight,hi])

private theorem boundaryGraphValue_eq_pinnedSum (G : PlanarHom.MultiGraph (I ⊕ V) E)
    (W : E → Matrix C C K) (x : I → C) :
    boundaryGraphValue G W (fun _ => 1) x =
      SymPlGH.GHStatement.vertexWeightedGraphSum (boundaryWeightGraph G) (fun e c d => W e c d) (pinWeight x) := by
  classical
  unfold SymPlGH.GHStatement.vertexWeightedGraphSum
  rw [sum_colorings_sum]
  simp only [Fintype.prod_sum_type,Sum.elim_inl]
  simp_rw [pinWeight_prod (V := V) (K := K)]
  simp only [pinWeight,Finset.prod_const_one,mul_one,boundaryWeightGraph]
  simp_rw [← Finset.mul_sum,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ x)]
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul]

/-- Sort support is checked occurrence by occurrence. -/
def RespectsVertexSorts (G : PlanarHom.MultiGraph (I ⊕ V) E)
    (W : E → Matrix C C K) (tag : C → S) (sort : I ⊕ V → S) : Prop :=
  ∀ e x y, W e x y ≠ 0 → tag x = sort (G.src e) ∧ tag y = sort (G.dst e)

open SymPlGH.GHStatement in
omit [Fintype I] [Fintype V] [Fintype C] in
private theorem edgeProduct_eq_zero_of_wrongSort
    (G : PlanarHom.MultiGraph (I ⊕ V) E)
    (W : E → Matrix C C K) (tag : C → S) (sort : I ⊕ V → S)
    (typed : RespectsVertexSorts G W tag sort)
    (colours : {v // GraphIncident (boundaryWeightGraph G) v} → C)
    (wrong : ∃ v : {v // GraphIncident (boundaryWeightGraph G) v}, tag (colours v) ≠ sort v) :
    (∏ e, W e (colours ⟨G.src e,⟨e,Or.inl rfl⟩⟩) (colours ⟨G.dst e,⟨e,Or.inr rfl⟩⟩)) = 0 := by
  obtain ⟨⟨v,incident⟩,bad⟩ := wrong
  obtain ⟨e,he | he⟩ := incident
  · change G.src e = v at he
    subst v
    exact Finset.prod_eq_zero (Finset.mem_univ e)
      (not_not.mp fun nonzero => bad (typed e _ _ nonzero).1)
  · change G.dst e = v at he
    subst v
    exact Finset.prod_eq_zero (Finset.mem_univ e)
      (not_not.mp fun nonzero => bad (typed e _ _ nonzero).2)

open SymPlGH.GHStatement in
/-- Colour choices contributed by the isolated private vertices.
Pinned isolates contribute a factor of one. -/
def isolatedPrivateColourProduct
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (count : V → ℕ) : ℕ :=
  ∏ v : {v // ¬GraphIncident (boundaryWeightGraph G) v},
    Sum.elim (fun _ => 1) count v.val

omit [Fintype I] [Fintype V] [Fintype E] in
private theorem sum_sortWeight (tag : C → S) (s : S) :
    (∑ c : C, sortWeight (K := K) tag s c) = (Fintype.card {c // tag c = s} : K) := by
  simp only [sortWeight, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul,mul_one]
  congr 1
  exact (Fintype.card_of_subtype (Finset.univ.filter (fun c => tag c = s)) (by simp)).symm

open SymPlGH.GHStatement in
/-- On a correctly typed boundary, the typed and ambient values have
one common active-vertex sum. Their separate isolate factors are
given exactly, including graphs with no incident vertices. -/
theorem typedBoundaryGraphValue_mul_isolateCounts
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (tag : C → S) (sort : I ⊕ V → S) (typed : RespectsVertexSorts G W tag sort)
    (x : I → C) (fits : ∀ i, tag (x i) = sort (.inl i)) :
    (isolatedPrivateColourProduct G (fun _ => Fintype.card C) : K) *
        typedBoundaryGraphValue G W tag sort x =
      (isolatedPrivateColourProduct G (fun v => Fintype.card {c // tag c = sort (.inr v)}) : K) *
        boundaryGraphValue G W (fun _ => 1) x := by
  classical
  rw [boundaryGraphValue_eq_pinnedSum,typedBoundaryGraphValue,
    vertexWeightedGraphSum_isolate_factor,vertexWeightedGraphSum_isolate_factor]
  have plainMass : (isolatedPrivateColourProduct G (fun _ => Fintype.card C) : K) =
      ∏ v : {v // ¬GraphIncident (boundaryWeightGraph G) v},
        ∑ c : C, pinWeight x v.val c := by
    rw [isolatedPrivateColourProduct,Nat.cast_prod]
    apply Finset.prod_congr rfl
    rintro ⟨i | v,_⟩ _
    · simp [pinWeight]
    · simp [pinWeight]
  have typedMass :
      (isolatedPrivateColourProduct G (fun v => Fintype.card {c // tag c = sort (.inr v)}) : K) =
      ∏ v : {v // ¬GraphIncident (boundaryWeightGraph G) v},
        ∑ c : C, sortWeight tag (sort v.val) c * pinWeight x v.val c := by
    rw [isolatedPrivateColourProduct,Nat.cast_prod]
    apply Finset.prod_congr rfl
    rintro ⟨i | v,_⟩ _
    · simp [pinWeight,sortWeight,fits i]
    · simp only [Sum.elim_inr,pinWeight,mul_one,sum_sortWeight]
  rw [← plainMass,← typedMass]
  rw [← mul_assoc,← mul_assoc,mul_comm
    (isolatedPrivateColourProduct G (fun _ => Fintype.card C) : K)]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases good : ∀ v : {v // GraphIncident (boundaryWeightGraph G) v}, tag (f v) = sort v
  · simp only [sortWeight,good,ite_true,one_mul]
  · have zero := edgeProduct_eq_zero_of_wrongSort G W tag sort typed f (not_forall.mp good)
    change (∏ e,
        W e (f ⟨(boundaryWeightGraph G).src e, _⟩)
          (f ⟨(boundaryWeightGraph G).dst e, _⟩)) = 0 at zero
    rw [zero,mul_zero,mul_zero]

/-- At compatible pins, summing the typed vertex weights fixes
the exposed colours and sums over the private domains. -/
theorem typedBoundaryGraphValue_eq_pinned
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (tag : C → S) (sort : I ⊕ V → S) (x : I → C)
    (fits : ∀ i, tag (x i) = sort (.inl i)) :
    typedBoundaryGraphValue G W tag sort x =
      ∑ f : V → C, (∏ v : V, if tag (f v) = sort (.inr v) then (1 : K) else 0) *
        ∏ e : E, W e (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) := by
  unfold typedBoundaryGraphValue SymPlGH.GHStatement.vertexWeightedGraphSum
  rw [sum_colorings_sum,Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro f _
    rw [Fintype.prod_sum_type]
    simp [pinWeight,sortWeight,fits,boundaryWeightGraph]
    rfl
  · intro y _ different
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, y i = x i from fun eq => different (funext eq))
    apply Finset.sum_eq_zero
    intro f _
    rw [Finset.prod_eq_zero (Finset.mem_univ (.inl i)) (by simp [pinWeight,hi]),zero_mul]
  · simp

/-- A pin of the wrong sort forces zero even at an isolated port. -/
theorem typedBoundaryGraphValue_zero_of_wrongPin
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C K)
    (tag : C → S) (sort : I ⊕ V → S) (x : I → C) (i : I)
    (wrong : tag (x i) ≠ sort (.inl i)) :
    typedBoundaryGraphValue G W tag sort x = 0 := by
  unfold typedBoundaryGraphValue SymPlGH.GHStatement.vertexWeightedGraphSum
  apply Finset.sum_eq_zero
  intro f _
  have entry : sortWeight (K := K) tag (sort (.inl i)) (f (.inl i)) *
      pinWeight (V := V) x (.inl i) (f (.inl i)) = 0 := by
    rcases eq_or_ne (f (.inl i)) (x i) with same | different
    · simp [pinWeight,sortWeight,same,wrong]
    · simp [pinWeight,different]
  rw [Finset.prod_eq_zero (Finset.mem_univ (.inl i)) entry,zero_mul]

omit [CommSemiring K] [Fintype E] in
/-- The isolated private colour product is positive. -/
theorem isolatedPrivateColourProduct_pos
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (count : V → ℕ)
    (positive : ∀ v, 0 < count v) :
    0 < isolatedPrivateColourProduct G count := by
  unfold isolatedPrivateColourProduct
  apply Finset.prod_pos
  rintro ⟨i | v,_⟩ _
  · exact Nat.zero_lt_one
  · exact positive v

section Field

variable {F : Type} [Field F] [CharZero F]

/-- A typed read only observes the designated rectangular part of
each edge table. -/
theorem typedBoundaryGraphValue_congrOnSort
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W Z : E → Matrix C C K)
    (tag : C → S) (sort : I ⊕ V → S)
    (agree : ∀ e x y, tag x = sort (G.src e) → tag y = sort (G.dst e) → W e x y = Z e x y) :
    typedBoundaryGraphValue G W tag sort = typedBoundaryGraphValue G Z tag sort := by
  funext pins
  by_cases fits : ∀ i, tag (pins i) = sort (.inl i)
  · rw [typedBoundaryGraphValue_eq_pinned G W tag sort pins fits,
      typedBoundaryGraphValue_eq_pinned G Z tag sort pins fits]
    apply Finset.sum_congr rfl
    intro f _
    by_cases conforms : ∀ v, tag (f v) = sort (.inr v)
    · have colours (v : I ⊕ V) : tag (Sum.elim pins f v) = sort v := by
        rcases v with i | v
        · exact fits i
        · exact conforms v
      simp only [agree _ _ _ (colours (G.src _)) (colours (G.dst _))]
    · obtain ⟨v,bad⟩ := not_forall.mp conforms
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right bad),zero_mul,zero_mul]
  · obtain ⟨i,bad⟩ := not_forall.mp fits
    rw [typedBoundaryGraphValue_zero_of_wrongPin G W tag sort pins i bad,
      typedBoundaryGraphValue_zero_of_wrongPin G Z tag sort pins i bad]

/-- Zero extend a tensor restricted to the indicated boundary word. -/
def boundarySortRestriction (tag : C → S) (word : I → S) :
    ((I → C) → F) →ₗ[F] ((I → C) → F) where
  toFun f x := if ∀ i, tag (x i) = word i then f x else 0
  map_add' f g := by
    funext x
    by_cases fits : ∀ i, tag (x i) = word i <;> simp [fits]
  map_smul' r f := by
    funext x
    by_cases fits : ∀ i, tag (x i) = word i <;> simp [fits]

omit [Fintype C] [CharZero F] in
/-- The boundary sort restriction keeps the tensor on correctly sorted pins and is 0 otherwise. -/
theorem boundarySortRestriction_apply (tag : C → S) (word : I → S)
    (f : (I → C) → F) (x : I → C) :
    boundarySortRestriction tag word f x =
      if ∀ i, tag (x i) = word i then f x else 0 := rfl

omit [CommSemiring K] in
/-- The typed tensor lies on the ray of the restricted ambient
tensor. Both isolate counts are positive under the stated size
hypotheses. -/
theorem typedBoundaryGraphValue_ray_eq_restriction
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (W : E → Matrix C C F)
    (tag : C → S) (sort : I ⊕ V → S) (typed : RespectsVertexSorts G W tag sort)
    (ambient : 0 < Fintype.card C)
    (inhabited : ∀ v : V, 0 < Fintype.card {c // tag c = sort (.inr v)}) :
    SymPlGH.projectiveRay F (typedBoundaryGraphValue G W tag sort) =
      SymPlGH.projectiveRay F
        (boundarySortRestriction tag (sort ∘ Sum.inl) (boundaryGraphValue G W (fun _ => 1))) := by
  let a : F := isolatedPrivateColourProduct G (fun _ => Fintype.card C)
  let b : F := isolatedPrivateColourProduct G (fun v => Fintype.card {c // tag c = sort (.inr v)})
  have al : a ≠ 0 := Nat.cast_ne_zero.mpr
    (isolatedPrivateColourProduct_pos G _ (fun _ => ambient)).ne'
  have bl : b ≠ 0 := Nat.cast_ne_zero.mpr (isolatedPrivateColourProduct_pos G _ inhabited).ne'
  have eq : typedBoundaryGraphValue G W tag sort = (b / a) •
      boundarySortRestriction tag (sort ∘ Sum.inl) (boundaryGraphValue G W (fun _ => 1)) := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,boundarySortRestriction_apply,Function.comp_apply]
    by_cases fits : ∀ i, tag (x i) = sort (.inl i)
    · rw [ite_eq_left fits]
      apply mul_left_cancel₀ al
      rw [typedBoundaryGraphValue_mul_isolateCounts G W tag sort typed x fits]
      change b * boundaryGraphValue G W (fun _ => 1) x =
        a * (b / a * boundaryGraphValue G W (fun _ => 1) x)
      field_simp
    · obtain ⟨i,bad⟩ := not_forall.mp fits
      rw [typedBoundaryGraphValue_zero_of_wrongPin G W tag sort x i bad,ite_eq_right fits,mul_zero]
  rw [eq,SymPlGH.projectiveRay_smul_nonzero F (b/a) (div_ne_zero bl al)]

end Field

end SymPlGH
