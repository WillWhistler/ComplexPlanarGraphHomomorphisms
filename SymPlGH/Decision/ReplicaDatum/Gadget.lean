module

public import SymPlGH.Decision.ReplicaDatum.Tables
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays

/-!
# Replica gadgets and the transfer of finite raw type

Lemma 41.2: for any diagram with table `f`, separating the sums over the `d` coordinates shows that the
replica table on assignments `(x_1,…,x_d)` is `∏_i f(x_i)`. Conversely a replica diagram has an original with
the same incidences, by choosing an original for every generator with its label, so finite type passes to the
replica.

Here a presentation `Q` on `l ^ d` and `r ^ d` colours is a replica of a presentation `P` through a
field homomorphism `φ` when its block is `φ` of the replica of the block of `P`; its field labels
are related to those of `P` by label maps along which each field is the replica of the other.

* `carry`: the same plane graph and ordered ports with other mark rows (the same incidences).
* `tensor_carry`: if the vertex tables of the two mark rows are related by replication, the tensor
  of the carried gadget is the replica of the tensor (`repTensor`): "separating the sums over the
  `d` coordinates".
* `replicaGadget`, `tensor_replicaGadget`: every gadget of `P` has a replica gadget of `Q` with the
  same incidences, whose tensor is the replica of its tensor.
* `originGadget`, `tensor_originGadget`: every gadget of `Q` has an original gadget of `P` with the
  same incidences, whose tensor has the given tensor as its replica.
* `finite_projectiveRay_image_of_homogeneous`: a map scaling by `d`-th powers of scalars carries
  finitely many rays to finitely many rays.
* `finite_unmarkedRays_of_origins`: finite raw type passes from `P` to its replica `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH
open scoped BigOperators

section Rays

/-- **A homogeneous map carries finitely many rays to finitely many rays.** If `Φ (c • v)` is
`φ c ^ d • Φ v`, the ray of `Φ v` depends only on the ray of `v`. -/
theorem finite_projectiveRay_image_of_homogeneous {K L V W : Type*} [Field K] [Field L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] (φ : K →+* L) (d : ℕ)
    (Φ : V → W) (hΦ : ∀ (c : K) v, Φ (c • v) = φ c ^ d • Φ v) (S : Set V)
    (hS : (projectiveRay K '' S).Finite) : (projectiveRay L '' (Φ '' S)).Finite := by
  classical
  let g : Submodule K V → Submodule L W := fun ρ =>
    if h : ∃ v, projectiveRay K v = ρ then projectiveRay L (Φ (Classical.choose h)) else ⊥
  have hg : ∀ v, projectiveRay L (Φ v) = g (projectiveRay K v) := by
    intro v
    have h : ∃ w, projectiveRay K w = projectiveRay K v := ⟨v, rfl⟩
    simp only [g, dite_eq_left h]
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff K _ _).mp (Classical.choose_spec h)
    calc projectiveRay L (Φ v) = projectiveRay L (Φ ((c : K) • Classical.choose h)) := by
          rw [← Units.smul_def, hc]
      _ = projectiveRay L (φ c ^ d • Φ (Classical.choose h)) := by rw [hΦ]
      _ = projectiveRay L (Φ (Classical.choose h)) :=
          projectiveRay_smul_nonzero L _ (pow_ne_zero _ ((map_ne_zero φ).mpr c.ne_zero)) _
  have himage : projectiveRay L '' (Φ '' S) = g '' (projectiveRay K '' S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun v _ => hg v
  rw [himage]
  exact hS.image g

end Rays

section Tensor

variable {K L : Type*} {d n l r : ℕ}

/-- The colour of coordinate `i` of a replica boundary colour. -/
def coordColour (d : ℕ) {l r : ℕ} (i : Fin d) : Fin (l ^ d) ⊕ Fin (r ^ d) → Fin l ⊕ Fin r :=
  Sum.map (fun x => digits l d x i) (fun y => digits r d y i)

/-- The coordinate colour keeps the shore side. -/
@[simp] theorem shoreSide_coordColour (i : Fin d) (c : Fin (l ^ d) ⊕ Fin (r ^ d)) :
    shoreSide (coordColour d i c) = shoreSide c := by
  cases c <;> rfl

/-- **The replica of a boundary tensor** read through `φ` (Lemma 41.2): at a boundary
assignment of replica colours, the product over the `d` coordinates of `φ` of the tensor at the
coordinate assignments. -/
def repTensor [CommMonoid L] (φ : K → L) (d : ℕ) (T : (Fin n → Fin l ⊕ Fin r) → K) :
    (Fin n → Fin (l ^ d) ⊕ Fin (r ^ d)) → L :=
  fun c => ∏ i, φ (T (coordColour d i ∘ c))

/-- The replica scales by the `d`-th power of a scalar. -/
theorem repTensor_smul [CommSemiring K] [CommSemiring L] (φ : K →+* L) (c : K)
    (T : (Fin n → Fin l ⊕ Fin r) → K) :
    repTensor φ d (c • T) = φ c ^ d • repTensor φ d T := by
  funext x
  simp [repTensor, Finset.prod_mul_distrib, Finset.prod_const]

/-- The replica of the zero tensor is zero at a positive order. -/
theorem repTensor_zero [CommSemiring K] [CommSemiring L] (φ : K →+* L) (hd : 0 < d) :
    repTensor φ d (0 : (Fin n → Fin l ⊕ Fin r) → K) = 0 := by
  funext x
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (by simp)

end Tensor

section Gadgets

variable {d n l r l' r' : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}

/-- **The same incidences in another palette**: the plane graph and the ordered ports of `G` with
other mark rows, legal for the target palette. -/
def carry {Q : Presentation l' r'} {S : ResiduePalette Q} (G : ResidueBoundaryGadget R word)
    (left : Fin G.input.graph.val.leftVertices → List (Fin Q.leftFields.length))
    (right : Fin G.input.graph.val.rightVertices → List (Fin Q.rightFields.length))
    (legal : S.LawOffBoundary ⟨G.input.graph, left, right⟩ (Set.range G.ports)) :
    ResidueBoundaryGadget S word :=
  ⟨⟨G.input.graph, left, right⟩, G.ports, G.typed, G.ordered, legal⟩

variable {Q : Presentation (l ^ d) (r ^ d)} {S : ResiduePalette Q}

/-- **Products of related fields.** If the labels of two mark rows are related so that each field
of `Q` is `φ` of the replica of the corresponding field of `P`, the vertex tables are related in
the same way. -/
theorem gradedProductTable_of_forall₂ {Kp Kq : Type*} [Field Kp] [Field Kq] (φ : Kp →+* Kq)
    {m : ℕ} {fieldsP : List (Fin m → Kp)} {fieldsQ : List (Fin (m ^ d) → Kq)}
    {marksQ : List (Fin fieldsQ.length)} {marksProgram : List (Fin fieldsP.length)}
    (h : List.Forall₂ (fun μ ν => ∀ x, fieldsQ.get μ x = ∏ i, φ (fieldsP.get ν (digits m d x i)))
      marksQ marksProgram) (x : Fin (m ^ d)) :
    gradedProductTable fieldsQ marksQ x =
      ∏ i, φ (gradedProductTable fieldsP marksProgram (digits m d x i)) := by
  induction h with
  | nil => simp [gradedProductTable]
  | @cons μ ν mQ mP hμν _ ih =>
    rw [gradedProductTable_apply, List.map_cons, List.prod_cons, ← gradedProductTable_apply, ih,
      hμν x]
    simp only [gradedProductTable_apply, List.map_cons, List.prod_cons, map_mul,
      Finset.prod_mul_distrib]

/-- **Separating the sums over the `d` coordinates** (Lemma 41.2): if the block of `Q` is `φ`
of the replica of the block of `P` and the vertex tables of the given mark rows are `φ` of the
replicas of those of `G`, the tensor of the carried gadget is the replica of the tensor of `G`. -/
theorem tensor_carry (φ : P.field.K →+* Q.field.K) (hd : 0 < d) (G : ResidueBoundaryGadget R word)
    (left : Fin G.input.graph.val.leftVertices → List (Fin Q.leftFields.length))
    (right : Fin G.input.graph.val.rightVertices → List (Fin Q.rightFields.length))
    (legal : S.LawOffBoundary ⟨G.input.graph, left, right⟩ (Set.range G.ports))
    (hblock : ∀ x y, Q.block x y = ∏ i, φ (P.block (digits l d x i) (digits r d y i)))
    (hleft : ∀ v x, gradedProductTable Q.leftFields (left v) x =
      ∏ i, φ (gradedProductTable P.leftFields (G.input.leftMarks v) (digits l d x i)))
    (hright : ∀ v y, gradedProductTable Q.rightFields (right v) y =
      ∏ i, φ (gradedProductTable P.rightFields (G.input.rightMarks v) (digits r d y i))) :
    (carry G left right legal).tensor = repTensor φ d G.tensor := by
  classical
  funext c
  have hQ : Q.block = fun x y => ∏ i, φ (P.block (digits l d x i) (digits r d y i)) :=
    funext fun x => funext fun y => hblock x y
  simp only [repTensor, ResidueBoundaryGadget.tensor_eq_weightedRead,
    ResidueBoundaryGadget.weightedRead]
  by_cases typed : ∀ j, shoreSide (c j) = word j
  · have typed' : ∀ i : Fin d, ∀ j, shoreSide ((coordColour d i ∘ c) j) = word j := by
      intro i j
      simp [typed j]
    simp only [ite_eq_left typed, ite_eq_left (typed' _)]
    change (G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) Q.block
        (fun v x => gradedProductTable Q.leftFields (left v) x *
          pinIndicator (boundaryLeftPin G.ports c v) x)
        (fun v y => gradedProductTable Q.rightFields (right v) y *
          pinIndicator (boundaryRightPin G.ports c v) y)) = _
    have hl : ∀ v x, gradedProductTable Q.leftFields (left v) x *
        pinIndicator (boundaryLeftPin G.ports c v) x =
        ∏ i, (φ (gradedProductTable P.leftFields (G.input.leftMarks v) (digits l d x i)) *
          pinIndicator ((boundaryLeftPin G.ports c v).map fun a => digits l d a i) (digits l d x i)) := by
      intro v x
      rw [hleft, pinIndicator_pi (digits l d), Finset.prod_mul_distrib]
    have hr : ∀ w y, gradedProductTable Q.rightFields (right w) y *
        pinIndicator (boundaryRightPin G.ports c w) y =
        ∏ i, (φ (gradedProductTable P.rightFields (G.input.rightMarks w) (digits r d y i)) *
          pinIndicator ((boundaryRightPin G.ports c w).map fun a => digits r d a i)
            (digits r d y i)) := by
      intro w y
      rw [hright, pinIndicator_pi (digits r d), Finset.prod_mul_distrib]
    simp only [hl, hr, hQ]
    rw [weightedBaseValue_pi G.input.graph.val _ (digits l d) (digits r d)
      (fun a b => φ (P.block a b))
      (fun i v a => φ (gradedProductTable P.leftFields (G.input.leftMarks v) a) *
        pinIndicator ((boundaryLeftPin G.ports c v).map fun x => digits l d x i) a)
      (fun i w b => φ (gradedProductTable P.rightFields (G.input.rightMarks w) b) *
        pinIndicator ((boundaryRightPin G.ports c w).map fun y => digits r d y i) b)]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_weightedBaseValue]
    simp only [map_mul, map_pinIndicator]
    unfold coordColour
    simp only [boundaryLeftPin_mapClass, boundaryRightPin_mapClass]
  · have typed' : ∀ i : Fin d, ¬ ∀ j, shoreSide ((coordColour d i ∘ c) j) = word j := by
      intro i h
      exact typed fun j => by simpa using h j
    simp only [ite_eq_right typed, ite_eq_right (typed' _), map_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) rfl).symm

/-- **The original gadget** (Section 42: a replica diagram has an original with the same
incidences, by an original for every generator with its label): the same incidences with
every mark replaced by its chosen original `σ`, legal when `σ` keeps the grades and the orders
agree. -/
def originGadget (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ) (H : ResidueBoundaryGadget S word) :
    ResidueBoundaryGadget R word :=
  carry H (fun v => (H.input.leftMarks v).map σL) (fun w => (H.input.rightMarks w).map σR)
    ⟨fun v off => by
      have h := H.legal.1 v off
      simpa only [List.map_map, Function.comp_def, hgradeL, horderL] using h,
     fun w off => by
      have h := H.legal.2 w off
      simpa only [List.map_map, Function.comp_def, hgradeR, horderR] using h⟩

/-- **The given tensor is the replica of the tensor of the original gadget** (Lemma 41.2). -/
theorem tensor_originGadget (φ : P.field.K →+* Q.field.K) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, φ (P.block (digits l d x i) (digits r d y i)))
    (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (hσL : ∀ μ x, Q.leftFields.get μ x = ∏ i, φ (P.leftFields.get (σL μ) (digits l d x i)))
    (hσR : ∀ μ y, Q.rightFields.get μ y = ∏ i, φ (P.rightFields.get (σR μ) (digits r d y i)))
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ) (H : ResidueBoundaryGadget S word) :
    H.tensor = repTensor φ d (originGadget σL σR horderL horderR hgradeL hgradeR H).tensor := by
  refine tensor_carry φ hd (originGadget σL σR horderL horderR hgradeL hgradeR H)
    H.input.leftMarks H.input.rightMarks H.legal hblock (fun v x => ?_) (fun w y => ?_)
  · refine gradedProductTable_of_forall₂ φ ?_ x
    change List.Forall₂ _ (H.input.leftMarks v) ((H.input.leftMarks v).map σL)
    induction H.input.leftMarks v with
    | nil => exact List.Forall₂.nil
    | cons μ rest ih => exact List.Forall₂.cons (hσL μ) ih
  · refine gradedProductTable_of_forall₂ φ ?_ y
    change List.Forall₂ _ (H.input.rightMarks w) ((H.input.rightMarks w).map σR)
    induction H.input.rightMarks w with
    | nil => exact List.Forall₂.nil
    | cons μ rest ih => exact List.Forall₂.cons (hσR μ) ih

/-- The original gadget has unmarked terminals when the given one has. -/
theorem originGadget_unmarked (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ) {H : ResidueBoundaryGadget S word}
    (hH : H.UnmarkedTerminals) :
    (originGadget σL σR horderL horderR hgradeL hgradeR H).UnmarkedTerminals :=
  ⟨fun v hv => by
      change (H.input.leftMarks v).map σL = []
      rw [hH.1 v hv, List.map_nil],
   fun w hw => by
      change (H.input.rightMarks w).map σR = []
      rw [hH.2 w hw, List.map_nil]⟩

/-- **Finite raw type passes to the replica** (Section 42): if every field label of `Q` has an original label of `P`
with the same grade whose
replica it carries, finitely many unmarked rays of `P` at a boundary word give finitely many
unmarked rays of `Q` there. -/
theorem finite_unmarkedRays_of_origins (φ : P.field.K →+* Q.field.K) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, φ (P.block (digits l d x i) (digits r d y i)))
    (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (hσL : ∀ μ x, Q.leftFields.get μ x = ∏ i, φ (P.leftFields.get (σL μ) (digits l d x i)))
    (hσR : ∀ μ y, Q.rightFields.get μ y = ∏ i, φ (P.rightFields.get (σR μ) (digits r d y i)))
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ)
    (finite : (ResidueBoundaryGadget.unmarkedRays R word).Finite) :
    (ResidueBoundaryGadget.unmarkedRays S word).Finite := by
  unfold ResidueBoundaryGadget.unmarkedRays at finite ⊢
  refine (finite_projectiveRay_image_of_homogeneous φ d (repTensor φ d)
    (fun c T => repTensor_smul φ c T) _ finite).subset ?_
  apply Set.image_mono
  rintro _ ⟨H, unmarked, live, rfl⟩
  have read := tensor_originGadget φ hd hblock σL σR hσL hσR horderL horderR hgradeL hgradeR H
  refine ⟨(originGadget σL σR horderL horderR hgradeL hgradeR H).tensor,
    ⟨_, originGadget_unmarked σL σR horderL horderR hgradeL hgradeR unmarked, fun zero => live ?_, rfl⟩,
    read.symm⟩
  rw [read, zero, repTensor_zero φ hd]

end Gadgets

end SymPlGH.Decision.ReplicaDatum
