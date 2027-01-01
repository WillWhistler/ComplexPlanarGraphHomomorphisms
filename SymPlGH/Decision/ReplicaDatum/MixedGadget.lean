module

public import SymPlGH.Decision.ReplicaDatum.MixedFrame
public import SymPlGH.Decision.ReplicaDatum.TwoPort
public import SymPlGH.Decision.ReplicaDatum.Odd
public import SymPlGH.FiniteType.Rays

/-!
# Mixed replica gadgets and the transfer of finite raw type

Lemma 41.2, the synchronised power: every new diagram comes from an old one with the same incidences, and the
replica table of a table `f` at any typed boundary is `R_λ(f)(x_1,…,x_d) = ∏_i σ_{λ_i}(f(x_i))`, since the sum
over internal tuples separates into `d` sums and each embedding preserves sums and products. If two nonzero
`K`-tables are proportional, their multiplier belongs to `K`, as one nonzero coordinate shows, and
`R_λ(cf) = (∏_i σ_{λ_i}(c)) R_λ(f)`; this homogeneity gives a well-defined map on rays without any additivity
assumption. Zero is preserved as well, so finite type passes to the replica at every fixed boundary.

The original presentation `P` has its block in `μ_N` and its fields in `μ_N ∪ {0}` (`RootsAt`), so every gadget
tensor, read in `ℂ` through `ι`, lies in `ℚ(ζ_N)` (`fieldTensor`). A presentation `Q` on `l ^ d`, `r ^ d` colours
whose block and fields read, through `ι'`, as the digit products of the `λ_i`-th powers of those of `P`:

* `tensor_carryBy`: the same plane graph and ordered ports with related mark rows has the tensor
  `ι'(T') = ∏_i σ_{λ_i}(T(c_i))` (`weightedBaseValue_piBy`, `weightedBaseValue_twist`).
* `tensor_replicaGadgetBy`, `tensor_originGadgetBy`: both directions, with the original label choice in every digit.
* `finite_unmarkedRays_of_originsBy`: the ray of a replica gadget tensor is determined by the ray of the original
  (by the two-coordinate minors of the originals, digit by digit, and the zero test on the constant tuples), so
  finitely many unmarked rays of `P` give finitely many unmarked rays of `Q`; no extension of a twist to arbitrary
  complex scalars is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.ReplicaDatum

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.Arithmetic
open scoped BigOperators

/-! ### Roots and field readings of gadget tensors -/

section Roots

variable {l r n : ℕ}

/-- **The block in `μ_N` and the fields in `μ_N ∪ {0}`** (Section 41: the positive even period `N` is chosen
as specified, and one works over `K=ℚ(ζ_N)` before external normalization). -/
structure RootsAt (P : Presentation l r) (N : ℕ) : Prop where
  pos : 0 < N
  block : ∀ x y, P.block x y ^ N = 1
  left : ∀ (m : Fin P.leftFields.length) x, P.leftFields.get m x = 0 ∨ P.leftFields.get m x ^ N = 1
  right : ∀ (m : Fin P.rightFields.length) y, P.rightFields.get m y = 0 ∨ P.rightFields.get m y ^ N = 1

/-- A ring map keeps being zero or a root of unity of order dividing `N`. -/
theorem rootOrZero_ringHom {K L : Type*} [Semiring K] [Semiring L] (ι : K →+* L) {N : ℕ} {z : K}
    (h : z = 0 ∨ z ^ N = 1) : ι z = 0 ∨ ι z ^ N = 1 := by
  rcases h with h | h
  · exact Or.inl (by rw [h, map_zero])
  · exact Or.inr (by rw [← map_pow, h, map_one])

/-- A pin indicator is zero or a root of unity. -/
theorem pinIndicator_rootOrZero {K : Type*} [CommSemiring K] {X : Type*} [DecidableEq X] {N : ℕ}
    (p : Option X) (x : X) : (pinIndicator p x : K) = 0 ∨ (pinIndicator p x : K) ^ N = 1 := by
  unfold pinIndicator
  split
  · exact Or.inr (one_pow N)
  · split_ifs
    · exact Or.inr (one_pow N)
    · exact Or.inl rfl

/-- A pin indicator is fixed by every positive power. -/
theorem pinIndicator_pow {K : Type*} [CommSemiring K] {X : Type*} [DecidableEq X] {a : ℕ} (ha : 0 < a)
    (p : Option X) (x : X) : (pinIndicator p x : K) ^ a = pinIndicator p x := by
  unfold pinIndicator
  split
  · exact one_pow a
  · split_ifs
    · exact one_pow a
    · exact zero_pow ha.ne'

variable {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool} {N : ℕ}

/-- **Every gadget tensor is read in `ℚ(ζ_N)`** at a block of `N`-th roots of unity and fields of `N`-th power one or
zero. -/
theorem tensor_mem_cycField (ι : P.field.K →+* ℂ) (hP : RootsAt P N) (G : ResidueBoundaryGadget R word)
    (c : Fin n → Fin l ⊕ Fin r) : ι (G.tensor c) ∈ cycField N := by
  rw [G.tensor_eq_weightedRead]
  unfold ResidueBoundaryGadget.weightedRead
  split_ifs
  · rw [map_weightedBaseValue]
    refine weightedBaseValue_mem_cycField _ _ _ _ _ (fun x y => ?_) (fun v x => ?_) (fun v y => ?_)
    · exact mem_cycField hP.pos (by rw [← map_pow, hP.block, map_one])
    · exact mem_cycField_of_rootOrZero hP.pos (rootOrZero_ringHom ι
        (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hP.left _ _)
          (pinIndicator_rootOrZero (boundaryLeftPin G.ports c v) x)))
    · exact mem_cycField_of_rootOrZero hP.pos (rootOrZero_ringHom ι
        (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hP.right _ _)
          (pinIndicator_rootOrZero (boundaryRightPin G.ports c v) y)))
  · rw [map_zero]
    exact zero_mem _

/-- **The field reading of a gadget tensor**: the tensor read through `ι`, as an element of `ℚ(ζ_N)`. -/
def fieldTensor (ι : P.field.K →+* ℂ) (hP : RootsAt P N) (G : ResidueBoundaryGadget R word)
    (c : Fin n → Fin l ⊕ Fin r) : cycField N :=
  ⟨ι (G.tensor c), tensor_mem_cycField ι hP G c⟩

/-- The field tensor of a gadget is its embedded tensor. -/
@[simp] theorem coe_fieldTensor (ι : P.field.K →+* ℂ) (hP : RootsAt P N) (G : ResidueBoundaryGadget R word)
    (c : Fin n → Fin l ⊕ Fin r) : (fieldTensor ι hP G c : ℂ) = ι (G.tensor c) := rfl

/-- The field tensor vanishes exactly when the tensor does. -/
theorem fieldTensor_eq_zero_iff (ι : P.field.K →+* ℂ) (hP : RootsAt P N) (G : ResidueBoundaryGadget R word)
    (c : Fin n → Fin l ⊕ Fin r) : fieldTensor ι hP G c = 0 ↔ G.tensor c = 0 := by
  rw [← (map_eq_zero_iff ι ι.injective), ← coe_fieldTensor ι hP]
  exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩

end Roots

/-! ### The tensor of a carried gadget -/

section Carry

variable {d n l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  {Q : Presentation (l ^ d) (r ^ d)} {S : ResiduePalette Q} {N : ℕ}

/-- **Separating the sums over the `d` coordinates, with twists** (for Theorem 41.3): if the block and the vertex
tables of the given mark rows read, through `ι'`, as the digit products of the `λ_i`-th powers of those of `G`, the
tensor of the carried gadget reads `∏_i σ_{λ_i}` of the field readings of the tensor of `G` at the coordinates. -/
theorem tensor_carryBy (ι : P.field.K →+* ℂ) (ι' : Q.field.K →+* ℂ) (hP : RootsAt P N) (lam : Fin d → ℕ)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d) (G : ResidueBoundaryGadget R word)
    (left : Fin G.input.graph.val.leftVertices → List (Fin Q.leftFields.length))
    (right : Fin G.input.graph.val.rightVertices → List (Fin Q.rightFields.length))
    (legal : S.LawOffBoundary ⟨G.input.graph, left, right⟩ (Set.range G.ports))
    (hblock : ∀ x y, ι' (Q.block x y) = ∏ i, ι (P.block (digits l d x i) (digits r d y i)) ^ lam i)
    (hleft : ∀ v x, ι' (gradedProductTable Q.leftFields (left v) x) =
      ∏ i, ι (gradedProductTable P.leftFields (G.input.leftMarks v) (digits l d x i)) ^ lam i)
    (hright : ∀ v y, ι' (gradedProductTable Q.rightFields (right v) y) =
      ∏ i, ι (gradedProductTable P.rightFields (G.input.rightMarks v) (digits r d y i)) ^ lam i)
    (c : Fin n → Fin (l ^ d) ⊕ Fin (r ^ d)) :
    ι' ((carry G left right legal).tensor c) =
      ∏ i, ((cycTwist N (lam i) (fieldTensor ι hP G (coordColour d i ∘ c)) : cycField N) : ℂ) := by
  classical
  rw [ResidueBoundaryGadget.tensor_eq_weightedRead]
  unfold ResidueBoundaryGadget.weightedRead
  by_cases typed : ∀ j, shoreSide (c j) = word j
  · have typed' : ∀ i : Fin d, ∀ j, shoreSide ((coordColour d i ∘ c) j) = word j := by
      intro i j
      simp [typed j]
    rw [ite_eq_left typed]
    change ι' (G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) Q.block
        (fun v x => gradedProductTable Q.leftFields (left v) x * pinIndicator (boundaryLeftPin G.ports c v) x)
        (fun v y => gradedProductTable Q.rightFields (right v) y *
          pinIndicator (boundaryRightPin G.ports c v) y)) = _
    rw [map_weightedBaseValue]
    have hl : ∀ v x, ι' (gradedProductTable Q.leftFields (left v) x *
        pinIndicator (boundaryLeftPin G.ports c v) x) =
        ∏ i, (ι (gradedProductTable P.leftFields (G.input.leftMarks v) (digits l d x i)) *
          pinIndicator ((boundaryLeftPin G.ports c v).map fun a => digits l d a i) (digits l d x i)) ^ lam i := by
      intro v x
      rw [map_mul, hleft, map_pinIndicator, pinIndicator_pi (digits l d), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, pinIndicator_pow (hpos i)]
    have hr : ∀ w y, ι' (gradedProductTable Q.rightFields (right w) y *
        pinIndicator (boundaryRightPin G.ports c w) y) =
        ∏ i, (ι (gradedProductTable P.rightFields (G.input.rightMarks w) (digits r d y i)) *
          pinIndicator ((boundaryRightPin G.ports c w).map fun b => digits r d b i) (digits r d y i)) ^ lam i := by
      intro w y
      rw [map_mul, hright, map_pinIndicator, pinIndicator_pi (digits r d), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, pinIndicator_pow (hpos i)]
    simp only [hblock, hl, hr]
    rw [weightedBaseValue_piBy G.input.graph.val _ (digits l d) (digits r d)
      (fun i a b => ι (P.block a b) ^ lam i)
      (fun i v a => (ι (gradedProductTable P.leftFields (G.input.leftMarks v) a) *
        pinIndicator ((boundaryLeftPin G.ports c v).map fun x => digits l d x i) a) ^ lam i)
      (fun i w b => (ι (gradedProductTable P.rightFields (G.input.rightMarks w) b) *
        pinIndicator ((boundaryRightPin G.ports c w).map fun y => digits r d y i) b) ^ lam i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    symm
    refine weightedBaseValue_twist hP.pos (hcop i) (hpos i) _ _ (fun a b => ι (P.block a b))
      (fun v a => ι (gradedProductTable P.leftFields (G.input.leftMarks v) a) *
        pinIndicator ((boundaryLeftPin G.ports c v).map fun x => digits l d x i) a)
      (fun w b => ι (gradedProductTable P.rightFields (G.input.rightMarks w) b) *
        pinIndicator ((boundaryRightPin G.ports c w).map fun y => digits r d y i) b)
      (fun a b => Or.inr (by rw [← map_pow, hP.block, map_one]))
      (fun v a => by
        rw [← map_pinIndicator ι, ← map_mul]
        exact rootOrZero_ringHom ι
          (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hP.left _ _) (pinIndicator_rootOrZero _ _)))
      (fun w b => by
        rw [← map_pinIndicator ι, ← map_mul]
        exact rootOrZero_ringHom ι
          (zeroOrRoot_mul (gradedProductTable_zeroOrRoot hP.right _ _) (pinIndicator_rootOrZero _ _)))
      _ ?_
    rw [coe_fieldTensor, G.tensor_eq_weightedRead]
    unfold ResidueBoundaryGadget.weightedRead
    rw [ite_eq_left (typed' i), map_weightedBaseValue]
    simp only [map_mul, map_pinIndicator]
    unfold coordColour
    simp only [boundaryLeftPin_mapClass, boundaryRightPin_mapClass]
  · have typed' : ¬ ∀ j, shoreSide ((coordColour d ⟨0, hd⟩ ∘ c) j) = word j := by
      intro h
      exact typed fun j => by simpa using h j
    rw [ite_eq_right typed, map_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) ?_
    have h0 : fieldTensor ι hP G (coordColour d ⟨0, hd⟩ ∘ c) = 0 := by
      rw [fieldTensor_eq_zero_iff, G.tensor_eq_weightedRead]
      unfold ResidueBoundaryGadget.weightedRead
      rw [ite_eq_right typed']
    rw [h0, map_zero]
    rfl

/-- **Products of related fields through digit maps.** If each field of `Q` is the digit product of the digit maps
of the corresponding field of `P`, so are the vertex tables of related mark rows. -/
theorem gradedProductTable_of_forall₂By {Kp Kq : Type*} [Field Kp] [Field Kq] (ψ : Fin d → Kp →*₀ Kq)
    {m : ℕ} {fieldsP : List (Fin m → Kp)} {fieldsQ : List (Fin (m ^ d) → Kq)}
    {marksQ : List (Fin fieldsQ.length)} {marksProgram : List (Fin fieldsP.length)}
    (h : List.Forall₂ (fun μ ν => ∀ x, fieldsQ.get μ x = ∏ i, ψ i (fieldsP.get ν (digits m d x i)))
      marksQ marksProgram) (x : Fin (m ^ d)) :
    gradedProductTable fieldsQ marksQ x = ∏ i, ψ i (gradedProductTable fieldsP marksProgram (digits m d x i)) := by
  induction h with
  | nil => simp [gradedProductTable]
  | @cons μ ν mQ mP hμν _ ih =>
    rw [gradedProductTable_apply, List.map_cons, List.prod_cons, ← gradedProductTable_apply, ih, hμν x]
    simp only [gradedProductTable_apply, List.map_cons, List.prod_cons, map_mul, Finset.prod_mul_distrib]

/-- The reading of a digit product of digit maps that read as powers. -/
theorem read_prod_digitMaps {Kp Kq : Type*} [Field Kp] [Field Kq] (ψ : Fin d → Kp →*₀ Kq) (ι : Kp →+* ℂ)
    (ι' : Kq →+* ℂ) (lam : Fin d → ℕ) (read : ∀ i z, ι' (ψ i z) = ι z ^ lam i) (z : Fin d → Kp) :
    ι' (∏ i, ψ i (z i)) = ∏ i, ι (z i) ^ lam i := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => read i _

/-- **The given tensor reads the twisted field readings of the tensor of the original gadget** (Lemma 41.2:
every new diagram comes from an old one with the same incidences). -/
theorem tensor_originGadgetBy (ψ : Fin d → P.field.K →*₀ Q.field.K) (ι : P.field.K →+* ℂ)
    (ι' : Q.field.K →+* ℂ) (hP : RootsAt P N) (lam : Fin d → ℕ) (read : ∀ i z, ι' (ψ i z) = ι z ^ lam i)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, ψ i (P.block (digits l d x i) (digits r d y i)))
    (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (hσL : ∀ μ x, Q.leftFields.get μ x = ∏ i, ψ i (P.leftFields.get (σL μ) (digits l d x i)))
    (hσR : ∀ μ y, Q.rightFields.get μ y = ∏ i, ψ i (P.rightFields.get (σR μ) (digits r d y i)))
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ) (H : ResidueBoundaryGadget S word)
    (c : Fin n → Fin (l ^ d) ⊕ Fin (r ^ d)) :
    ι' (H.tensor c) = ∏ i, ((cycTwist N (lam i)
      (fieldTensor ι hP (originGadget σL σR horderL horderR hgradeL hgradeR H) (coordColour d i ∘ c)) :
        cycField N) : ℂ) := by
  refine tensor_carryBy ι ι' hP lam hcop hpos hd (originGadget σL σR horderL horderR hgradeL hgradeR H)
    H.input.leftMarks H.input.rightMarks H.legal (fun x y => ?_) (fun v x => ?_) (fun w y => ?_) c
  · rw [hblock, read_prod_digitMaps ψ ι ι' lam read]
  · rw [gradedProductTable_of_forall₂By ψ (marksProgram := (H.input.leftMarks v).map σL) ?_ x,
      read_prod_digitMaps ψ ι ι' lam read]
    · rfl
    induction H.input.leftMarks v with
    | nil => exact List.Forall₂.nil
    | cons μ rest ih => exact List.Forall₂.cons (hσL μ) ih
  · rw [gradedProductTable_of_forall₂By ψ (marksProgram := (H.input.rightMarks w).map σR) ?_ y,
      read_prod_digitMaps ψ ι ι' lam read]
    · rfl
    induction H.input.rightMarks w with
    | nil => exact List.Forall₂.nil
    | cons μ rest ih => exact List.Forall₂.cons (hσR μ) ih

end Carry

/-! ### Rays -/

section Rays

/-- **Rays determined by rays have a finite image.** If the ray of `t a` depends only on the ray of `o a`, finitely
many rays of the `o a` give finitely many rays of the `t a`. -/
theorem finite_rays_of_determined {K L V W α : Type*} [Field K] [Field L] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W] (o : α → V) (t : α → W)
    (h : ∀ a b, projectiveRay K (o a) = projectiveRay K (o b) → projectiveRay L (t a) = projectiveRay L (t b))
    (hfin : (projectiveRay K '' Set.range o).Finite) : (projectiveRay L '' Set.range t).Finite := by
  classical
  let g : Submodule K V → Submodule L W := fun ρ =>
    if hρ : ∃ a, projectiveRay K (o a) = ρ then projectiveRay L (t (Classical.choose hρ)) else ⊥
  have hg : ∀ a, projectiveRay L (t a) = g (projectiveRay K (o a)) := by
    intro a
    have hρ : ∃ b, projectiveRay K (o b) = projectiveRay K (o a) := ⟨a, rfl⟩
    simp only [g, dite_eq_left hρ]
    exact (h _ _ (Classical.choose_spec hρ)).symm
  refine (hfin.image g).subset ?_
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, (hg a).symm⟩

variable {d n l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  {Q : Presentation (l ^ d) (r ^ d)} {S : ResiduePalette Q} {N : ℕ}

/-- **The ray of a twisted replica tensor is determined by the ray of the original** (Lemma 41.2: this
homogeneity gives a well-defined map on rays without any additivity assumption, and zero is preserved): if
two tensors of `Q` read the twisted field readings of two tensors of `P` with one ray, they have one ray. The
two-coordinate minors of the replicas are products of minors of the originals digit by digit, and the zero test
reads the constant tuples. -/
theorem projectiveRay_eq_of_twisted (ι : P.field.K →+* ℂ) (ι' : Q.field.K →+* ℂ) (hP : RootsAt P N)
    (lam : Fin d → ℕ) (hd : 0 < d) {G₁ G₂ : ResidueBoundaryGadget R word} {T₁ T₂ : (Fin n → Fin (l ^ d) ⊕ Fin (r ^ d)) → Q.field.K}
    (h₁ : ∀ c, ι' (T₁ c) = ∏ i, ((cycTwist N (lam i) (fieldTensor ι hP G₁ (coordColour d i ∘ c)) : cycField N) : ℂ))
    (h₂ : ∀ c, ι' (T₂ c) = ∏ i, ((cycTwist N (lam i) (fieldTensor ι hP G₂ (coordColour d i ∘ c)) : cycField N) : ℂ))
    (hray : projectiveRay P.field.K G₁.tensor = projectiveRay P.field.K G₂.tensor) :
    projectiveRay Q.field.K T₁ = projectiveRay Q.field.K T₂ := by
  rw [SymPlGH.FiniteType.projectiveRay_eq_iff_minors] at hray ⊢
  obtain ⟨hz, hm⟩ := hray
  -- the minors of the field readings
  have hmF : ∀ a b, fieldTensor ι hP G₁ a * fieldTensor ι hP G₂ b = fieldTensor ι hP G₁ b * fieldTensor ι hP G₂ a := by
    intro a b
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, coe_fieldTensor, ← map_mul, hm a b]
  -- zero tests
  have zero_iff : ∀ (G : ResidueBoundaryGadget R word) (T : (Fin n → Fin (l ^ d) ⊕ Fin (r ^ d)) → Q.field.K),
      (∀ c, ι' (T c) = ∏ i, ((cycTwist N (lam i) (fieldTensor ι hP G (coordColour d i ∘ c)) : cycField N) : ℂ)) →
        (T = 0 ↔ G.tensor = 0) := by
    intro G T hT
    constructor
    · intro h0
      funext a
      have e := hT (diagColour d ∘ a)
      rw [h0, Pi.zero_apply, map_zero] at e
      have hc : ∀ i : Fin d, coordColour d i ∘ (diagColour d ∘ a) = a := fun i => by
        funext j
        exact coordColour_diagColour i (a j)
      simp only [hc] at e
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp e.symm
      have hi' : cycTwist N (lam i) (fieldTensor ι hP G a) = 0 := Subtype.ext hi
      rw [map_eq_zero, fieldTensor_eq_zero_iff] at hi'
      exact hi'
    · intro h0
      funext c
      apply ι'.injective
      rw [hT c, Pi.zero_apply, map_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) ?_
      have : fieldTensor ι hP G (coordColour d ⟨0, hd⟩ ∘ c) = 0 := by
        rw [fieldTensor_eq_zero_iff, h0]
        rfl
      rw [this, map_zero]
      rfl
  refine ⟨(zero_iff G₁ T₁ h₁).trans (hz.trans (zero_iff G₂ T₂ h₂).symm), fun a b => ι'.injective ?_⟩
  rw [map_mul, map_mul, h₁, h₁, h₂, h₂, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← IntermediateField.coe_mul, ← IntermediateField.coe_mul, ← map_mul, ← map_mul, hmF]

/-- **Finite raw type passes to the mixed replica** (Lemma 41.2: finite raw type passes to the replica at
every fixed boundary): if every field label of `Q` has an original label of `P` with the same grade whose replica
through the digit maps it carries, finitely many unmarked rays of `P` at a boundary word give finitely many unmarked
rays of `Q` there. -/
theorem finite_unmarkedRays_of_originsBy (ψ : Fin d → P.field.K →*₀ Q.field.K) (ι : P.field.K →+* ℂ)
    (ι' : Q.field.K →+* ℂ) (hP : RootsAt P N) (lam : Fin d → ℕ) (read : ∀ i z, ι' (ψ i z) = ι z ^ lam i)
    (hcop : ∀ i, (lam i).Coprime N) (hpos : ∀ i, 0 < lam i) (hd : 0 < d)
    (hblock : ∀ x y, Q.block x y = ∏ i, ψ i (P.block (digits l d x i) (digits r d y i)))
    (σL : Fin Q.leftFields.length → Fin P.leftFields.length)
    (σR : Fin Q.rightFields.length → Fin P.rightFields.length)
    (hσL : ∀ μ x, Q.leftFields.get μ x = ∏ i, ψ i (P.leftFields.get (σL μ) (digits l d x i)))
    (hσR : ∀ μ y, Q.rightFields.get μ y = ∏ i, ψ i (P.rightFields.get (σR μ) (digits r d y i)))
    (horderL : S.leftOrder = R.leftOrder) (horderR : S.rightOrder = R.rightOrder)
    (hgradeL : ∀ μ, R.left_grade (σL μ) = S.left_grade μ)
    (hgradeR : ∀ μ, R.right_grade (σR μ) = S.right_grade μ)
    (finite : (ResidueBoundaryGadget.unmarkedRays R word).Finite) :
    (ResidueBoundaryGadget.unmarkedRays S word).Finite := by
  classical
  let α := {H : ResidueBoundaryGadget S word // H.UnmarkedTerminals ∧ H.tensor ≠ 0}
  let orig : α → ResidueBoundaryGadget R word := fun H =>
    originGadget σL σR horderL horderR hgradeL hgradeR H.1
  have hread : ∀ (H : α) c, ι' (H.1.tensor c) =
      ∏ i, ((cycTwist N (lam i) (fieldTensor ι hP (orig H) (coordColour d i ∘ c)) : cycField N) : ℂ) :=
    fun H c => tensor_originGadgetBy ψ ι ι' hP lam read hcop hpos hd hblock σL σR hσL hσR horderL horderR
      hgradeL hgradeR H.1 c
  have hdet : ∀ a b : α, projectiveRay P.field.K (orig a).tensor = projectiveRay P.field.K (orig b).tensor →
      projectiveRay Q.field.K a.1.tensor = projectiveRay Q.field.K b.1.tensor :=
    fun a b h => projectiveRay_eq_of_twisted ι ι' hP lam hd (hread a) (hread b) h
  have himg : ResidueBoundaryGadget.unmarkedRays S word = projectiveRay Q.field.K '' Set.range fun H : α => H.1.tensor := by
    unfold ResidueBoundaryGadget.unmarkedRays ResidueBoundaryGadget.unmarkedNonzeroTensors
    congr 1
    ext f
    constructor
    · rintro ⟨H, hu, hl, rfl⟩
      exact ⟨⟨H, hu, hl⟩, rfl⟩
    · rintro ⟨H, rfl⟩
      exact ⟨H.1, H.2.1, H.2.2, rfl⟩
  rw [himg]
  refine finite_rays_of_determined (fun H : α => (orig H).tensor) (fun H : α => H.1.tensor) hdet
    (finite.subset ?_)
  rintro _ ⟨_, ⟨H, rfl⟩, rfl⟩
  refine ⟨(orig H).tensor, ⟨orig H, originGadget_unmarked σL σR horderL horderR hgradeL hgradeR H.2.1, ?_, rfl⟩,
    rfl⟩
  intro h0
  apply H.2.2
  funext c
  apply ι'.injective
  rw [hread H c, Pi.zero_apply, map_zero]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd⟩) ?_
  have : fieldTensor ι hP (orig H) (coordColour d ⟨0, hd⟩ ∘ c) = 0 := by
    rw [fieldTensor_eq_zero_iff, h0]
    rfl
  rw [this, map_zero]
  rfl

end Rays

end SymPlGH.Decision.ReplicaDatum
