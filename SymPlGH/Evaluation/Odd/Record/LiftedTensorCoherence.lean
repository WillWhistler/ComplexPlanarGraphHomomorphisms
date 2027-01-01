module

public import SymPlGH.Evaluation.Odd.Record.LiftedProbeRows
public import SymPlGH.Evaluation.Odd.Record.RightLinVectors
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PermittedPath

/-!
# The tensor rule at the lifts is coherent

Lemma 13.19 (successive passages through a word; the relative tensor product is associative; the twist of the second
factor acts on the first), read in the labelled frame of Section 14.

The relative tensor product of two vectors on untyped words at a lift (`LiftedLetters.relL`) is the relative tensor
product over the passage of the first word at that lift, on the coordinates of the concatenation. It is associative
across the reassociation of the coordinates (`relL_assoc`, `relL_assoc'`, read on equal words through `castVec`), a
stored list `α_g A_t` passes into both factors from the lift `b` to the lift `d` with `d⁻¹ b = t` (`storedList_relL`),
and the basis vectors of a concatenation are the relative tensor products of a basis vector of the first word with the
unit vectors of the second (`relL_single_unitVec`). So two matrices on a concatenation agree when they agree on the
relative tensor products (`matrix_eq_of_relL`, `heq_of_relL`).

The value of a tensor product at the lifts sends a relative tensor product of two vectors to the relative tensor
product of their images: the second factor under the second arm, the first under the first arm after the stored list
of the second arm (`unitL_tensor_relL`, the case of the list `1` of `unitL_tensor_relTensorP`). For a map between two
identities (a sandwich) this reads the middle factor under the map and the left factor after its stored list
(`unitL_sandwich_relL`). Hence, at the lifts:

* `unitL_sandwich_comp`: the sandwiches of two composable maps compose, when their values and their stored lists do
  (the interchange law);
* `heq_unitL_sandwich`: a sandwich depends on its middle map only through its value and its top label;
* `heq_unitL_sandwich_assoc`: the identities of `l₁ l₂` and `r₂ r₁` around a map are the identities of `l₁` and `r₁`
  around the sandwich of the map between the identities of `l₂` and `r₂`;
* `heq_unitL_sandwich_nil`: the identities of the empty word around a map drop;
* `sandLab`, `sandLab_consistent`: the consistent labels of a sandwich from those of its middle map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (laws : R.Laws)

/-! ## The relative tensor product of vectors at a lift -/

/-- **The relative tensor product of two vectors of untyped words at a lift** (Lemma 13.19, Section 14): the relative
tensor product over the passage of the first word at the lift `l`, on the coordinates of the concatenation. -/
def relL (u u' : List (Fin n)) (l : H) (x₁ : R.Reg × WordIdx T.dim u → L.K) (x₂ : R.Reg × WordIdx T.dim u' → L.K) :
    R.Reg × WordIdx T.dim (u ++ u') → L.K :=
  fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) x₁ x₂
    (q.1, appendEquiv T.dim u u' q.2)

omit laws in
/-- The unit vector of a coordinate of a word: the unit of the reference at the coordinate. -/
def unitVec (u : List (Fin n)) (j : WordIdx T.dim u) : R.Reg × WordIdx T.dim u → L.K :=
  fun q => R.unit q.1 * if q.2 = j then 1 else 0

/-- **A relative tensor product with a unit vector** is the tensor product with the coordinate. -/
theorem relL_unitVec (u u' : List (Fin n)) (l : H) (x : R.Reg × WordIdx T.dim u → L.K) (j : WordIdx T.dim u')
    (q : R.Reg × WordIdx T.dim (u ++ u')) :
    T.relL laws u u' l x (T.unitVec u' j) q =
      x (q.1, (appendEquiv T.dim u u' q.2).1) * if (appendEquiv T.dim u u' q.2).2 = j then 1 else 0 := by
  simp only [relL, relTensorP, unitVec]
  have hsum : ∑ t, (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (Pi.single t 1) *ᵥ x)
        (q.1, (appendEquiv T.dim u u' q.2).1) * (R.unit t) =
      (passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) R.unit *ᵥ x)
        (q.1, (appendEquiv T.dim u u' q.2).1) := by
    rw [RightLinVec.passRightAct_eq_sum laws _ R.unit, Matrix.sum_mulVec]
    simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  rw [RightLinVec.passRightAct_unit laws, Matrix.one_mulVec] at hsum
  rw [← hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **A basis vector of a concatenation** is the relative tensor product of a basis vector of the first word with a
unit vector of the second. -/
theorem relL_single_unitVec (u u' : List (Fin n)) (l : H) (p : R.Reg) (i : WordIdx T.dim u) (j : WordIdx T.dim u') :
    T.relL laws u u' l (Pi.single (p, i) 1) (T.unitVec u' j) =
      Pi.single (p, (appendEquiv T.dim u u').symm (i, j)) 1 := by
  funext q
  rw [T.relL_unitVec laws]
  obtain ⟨q₁, q₂⟩ := q
  by_cases hq : q₂ = (appendEquiv T.dim u u').symm (i, j)
  · subst hq
    by_cases hp : q₁ = p <;> simp [hp]
  · by_cases h1 : (appendEquiv T.dim u u' q₂).1 = i
    · by_cases h2 : (appendEquiv T.dim u u' q₂).2 = j
      · exact absurd (by rw [← h1, ← h2, Prod.mk.eta, Equiv.symm_apply_apply]) hq
      · simp [Pi.single_apply, h2, hq]
    · simp [h1, hq]

/-- **The unit vector of a concatenation** is the relative tensor product of the unit vectors of the two words. -/
theorem relL_unitVec_unitVec (u u' : List (Fin n)) (l : H) (i : WordIdx T.dim u) (j : WordIdx T.dim u') :
    T.relL laws u u' l (T.unitVec u i) (T.unitVec u' j) =
      T.unitVec (u ++ u') ((appendEquiv T.dim u u').symm (i, j)) := by
  funext q
  rw [T.relL_unitVec laws]
  obtain ⟨q₁, q₂⟩ := q
  simp only [unitVec]
  by_cases hq : q₂ = (appendEquiv T.dim u u').symm (i, j)
  · subst hq
    simp
  · by_cases h1 : (appendEquiv T.dim u u' q₂).1 = i
    · by_cases h2 : (appendEquiv T.dim u u' q₂).2 = j
      · exact absurd (by rw [← h1, ← h2, Prod.mk.eta, Equiv.symm_apply_apply]) hq
      · simp [h2, hq]
    · simp [h1, hq]

/-- **Two matrices on a concatenation agree when they agree on the relative tensor products** of the basis vectors of
the first word with the unit vectors of the second. -/
theorem matrix_eq_of_relL {Z : Type} {u u' : List (Fin n)} (l : H)
    (M M' : Matrix Z (R.Reg × WordIdx T.dim (u ++ u')) L.K)
    (h : ∀ p i j, M *ᵥ T.relL laws u u' l (Pi.single (p, i) 1) (T.unitVec u' j) =
      M' *ᵥ T.relL laws u u' l (Pi.single (p, i) 1) (T.unitVec u' j)) : M = M' := by
  ext z ⟨p, w⟩
  have hw := h p (appendEquiv T.dim u u' w).1 (appendEquiv T.dim u u' w).2
  rw [T.relL_single_unitVec laws, Prod.mk.eta, Equiv.symm_apply_apply] at hw
  have := congrFun hw z
  simpa [Matrix.mulVec_single_one] using this

/-- **The relative tensor product of vectors at a lift is associative** (Section 14), across the reassociation of the
coordinates: the second word passes at the lift after the first. -/
theorem relL_assoc (u u' u'' : List (Fin n)) (l : H) (x : R.Reg × WordIdx T.dim u → L.K)
    (y : R.Reg × WordIdx T.dim u' → L.K) (z : R.Reg × WordIdx T.dim u'' → L.K)
    (q : R.Reg × WordIdx T.dim ((u ++ u') ++ u'')) :
    T.relL laws (u ++ u') u'' l (T.relL laws u u' l x y) z q =
      T.relL laws u (u' ++ u'') l x (T.relL laws u' u'' (wordPerm T.σ u * l) y z)
        (q.1, assocIdx T.dim u u' u'' q.2) := by
  obtain ⟨p, k⟩ := q
  set w := appendEquiv T.dim (u ++ u') u'' k with hw
  set m := appendEquiv T.dim u u' w.1 with hm
  have hcomp : T.relL laws u u' l x y ∘ (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')).symm =
      relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) x y := by
    funext r
    simp [relL]
  have hL : T.relL laws (u ++ u') u'' l (T.relL laws u u' l x y) z (p, k) =
      relTensorP (R.regAlgebra laws) ((wordPassageAt T.σ (T.passage laws) u l).cable
          (wordPassageAt T.σ (T.passage laws) u' (wordPerm T.σ u * l)))
        (relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) x y) z (p, (m, w.2)) := by
    change relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) (u ++ u') l)
      (T.relL laws u u' l x y) z (p, w) = _
    unfold relTensorP
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [T.passRightAct_wordPassageAt_append, submatrix_mulVec_equiv, hcomp]
    rfl
  rw [hL, relTensorP_assoc (R.regAlgebra laws) (R.regAlgebra_assoc laws) _ _
    (passLeft_wordPassageAt T.σ (R.regAlgebra laws) (T.passage laws) (T.passLeft_passage laws) u' _)]
  simp only [relL, relTensorP]
  rw [appendEquiv_assocIdx]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [← hw, ← hm]

variable {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **A stored list passes into both factors of a relative tensor product** (Lemma 13.27 and Section 14): the list
`α_g A_t` takes the relative tensor product at the lift `b` to the one at the lift `d` with `d⁻¹ b = t`. -/
theorem storedList_relL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (u u' : List (Fin n)) (b d : H)
    (g : R.Perms) (x : R.Reg × WordIdx T.dim u → L.K) (y : R.Reg × WordIdx T.dim u' → L.K) :
    (storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim (u ++ u')) (WordIdx T.dim (u ++ u')) L.K)) *ᵥ
        T.relL laws u u' b x y =
      T.relL laws u u' d ((storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ x)
        ((storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim u') (WordIdx T.dim u') L.K)) *ᵥ y) := by
  have hP : (wordPassageAt T.σ (T.passage laws) u d).c *
      (storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ storedList R A g (d⁻¹ * b)) *
        (wordPassageAt T.σ (T.passage laws) u b).c := by
    rw [← wordPassageAt_twist hT hA u b d g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, RefPassage.c_cinv,
      Matrix.one_mul]
  have hφ : storedList R A g (d⁻¹ * b) * R.mul =
      R.mul * (storedList R A g (d⁻¹ * b) ⊗ₖ storedList R A g (d⁻¹ * b)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws g) (hA.mul_hom _)
  have key := twist_relTensorP (laws := laws) hP hφ x y
  funext q
  rw [kron_one_right_mulVec]
  have hq := congrFun key (q.1, appendEquiv T.dim u u' q.2)
  rw [kron_one_right_mulVec] at hq
  exact hq

variable {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The lifted tensor rule on relative tensor products** (Sections 12 and 14), at the list `1`: the second arm
reads the second factor, and the first arm reads the first factor at the left lift of the output of the second after
the stored list `α_(top g) A_t` of the second arm, `t` its twist. -/
theorem unitL_tensor_relL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (x₁ : R.Reg × WordIdx T.dim u → L.K) (x₂ : R.Reg × WordIdx T.dim u' → L.K) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ *ᵥ
        T.relL laws u u' (leftLift T.σ (u ++ u') ρ) x₁ x₂ =
      T.relL laws v v' (leftLift T.σ (v ++ v') ρ)
        (T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *ᵥ
          ((storedList R A (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) ⊗ₖ
            (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ x₁))
        (T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *ᵥ x₂) := by
  have h := T.unitL_tensor_relTensorP (hreaders := hreaders) hA hT ρ f g ℓ hc 1 1 x₁ x₂
  simp only [laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one, mul_one,
    RecordDatum.act_one_right laws hA] at h
  rw [← Matrix.mulVec_mulVec, ← leftLift_append] at h
  exact h

/-! ## Vectors on equal words -/

omit laws in
/-- **A vector on a word read on an equal word.** -/
def castVec {u u' : List (Fin n)} (h : u = u') (x : R.Reg × WordIdx T.dim u → L.K) :
    R.Reg × WordIdx T.dim u' → L.K :=
  fun q => x (q.1, cast (congrArg (WordIdx T.dim) h.symm) q.2)

omit laws in
/-- Casting a vector twice is casting it along the composite equality. -/
theorem castVec_castVec {u u' u'' : List (Fin n)} (h : u = u') (h' : u' = u'') (x : R.Reg × WordIdx T.dim u → L.K) :
    T.castVec h' (T.castVec h x) = T.castVec (h.trans h') x := by
  subst h h'
  rfl

omit laws in
/-- Casting a vector along a reflexive equality is the identity. -/
theorem castVec_self {u : List (Fin n)} (h : u = u) (x : R.Reg × WordIdx T.dim u → L.K) : T.castVec h x = x :=
  rfl

omit laws in
/-- A matrix acting on the reference commutes with reading on an equal word. -/
theorem kron_mulVec_castVec {u u' : List (Fin n)} (h : u = u') (B : Matrix R.Reg R.Reg L.K)
    (x : R.Reg × WordIdx T.dim u → L.K) :
    (B ⊗ₖ (1 : Matrix (WordIdx T.dim u') (WordIdx T.dim u') L.K)) *ᵥ T.castVec h x =
      T.castVec h ((B ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ x) := by
  subst h
  rfl

/-- The relation map commutes with casting its right input. -/
theorem relL_castVec_right (u : List (Fin n)) {u' u'' : List (Fin n)} (h : u' = u'') (l : H)
    (x : R.Reg × WordIdx T.dim u → L.K) (y : R.Reg × WordIdx T.dim u' → L.K) :
    T.relL laws u u'' l x (T.castVec h y) = T.castVec (congrArg (u ++ ·) h) (T.relL laws u u' l x y) := by
  subst h
  rfl

/-- **Associativity of the relative tensor product at a lift**, as an equality of vectors on equal words. -/
theorem relL_assoc' (u u' u'' : List (Fin n)) (l : H) (x : R.Reg × WordIdx T.dim u → L.K)
    (y : R.Reg × WordIdx T.dim u' → L.K) (z : R.Reg × WordIdx T.dim u'' → L.K) :
    T.relL laws (u ++ u') u'' l (T.relL laws u u' l x y) z =
      T.castVec (List.append_assoc u u' u'').symm
        (T.relL laws u (u' ++ u'') l x (T.relL laws u' u'' (wordPerm T.σ u * l) y z)) := by
  funext q
  rw [T.relL_assoc laws]
  simp only [castVec]
  rw [cast_assoc_eq T.dim u u' u'' (List.append_assoc u u' u'')]

/-- The relative tensor product with the unit vector of the empty word is the vector read on `u []`. -/
theorem relL_unitVec_nil (u : List (Fin n)) (l : H) (x : R.Reg × WordIdx T.dim u → L.K) :
    T.relL laws u [] l x (T.unitVec [] ()) = T.castVec (List.append_nil u).symm x := by
  funext q
  rw [T.relL_unitVec laws]
  simp only [castVec]
  rw [appendEquiv_nil_right, cast_nil_eq T.dim u (List.append_nil u)]
  simp

/-- **The relative tensor product over the empty word** is the left multiplication by the first factor. -/
theorem relL_nil_left (u : List (Fin n)) (l : H) (x : R.Reg × WordIdx T.dim [] → L.K)
    (y : R.Reg × WordIdx T.dim u → L.K) :
    T.relL laws [] u l x y =
      (leftMulR (R.regAlgebra laws) (fun a => x (a, ())) ⊗ₖ
        (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ y := by
  funext q
  rw [kron_one_right_mulVec]
  simp only [relL, relTensorP]
  refine Finset.sum_congr rfl fun t _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique]
  change ∑ s, passRightAct (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (Pi.single t 1) (q.1, ()) (s, ()) *
    x (s, ()) = _
  simp only [RightLinVec.passRightAct_trivial laws, RecordDatum.rightMul, leftMulR, Matrix.of_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- **Two matrices on equal words agree** when they agree, up to reading on the equal words, on the relative tensor
products of the basis vectors of the first part with the unit vectors of the second. -/
theorem heq_of_relL {u u' a' b b' : List (Fin n)} (ha : u ++ u' = a') (hb : b = b') (l : H)
    (M : Matrix (R.Reg × WordIdx T.dim b) (R.Reg × WordIdx T.dim (u ++ u')) L.K)
    (M' : Matrix (R.Reg × WordIdx T.dim b') (R.Reg × WordIdx T.dim a') L.K)
    (h : ∀ p i j, T.castVec hb (M *ᵥ T.relL laws u u' l (Pi.single (p, i) 1) (T.unitVec u' j)) =
      M' *ᵥ T.castVec ha (T.relL laws u u' l (Pi.single (p, i) 1) (T.unitVec u' j))) : HEq M M' := by
  subst ha hb
  exact heq_of_eq (T.matrix_eq_of_relL laws l M M' h)

/-- The unit vector of a concatenation at a coordinate, split at its two words. -/
theorem unitVec_split (u u' : List (Fin n)) (l : H) (j : WordIdx T.dim (u ++ u')) :
    T.unitVec (u ++ u') j =
      T.relL laws u u' l (T.unitVec u (appendEquiv T.dim u u' j).1) (T.unitVec u' (appendEquiv T.dim u u' j).2) := by
  rw [T.relL_unitVec_unitVec laws, Prod.mk.eta, Equiv.symm_apply_apply]

/-- The basis vector of a concatenation, split at its two words. -/
theorem single_split (u u' : List (Fin n)) (l : H) (p : R.Reg) (j : WordIdx T.dim (u ++ u')) :
    (Pi.single (p, j) 1 : R.Reg × WordIdx T.dim (u ++ u') → L.K) =
      T.relL laws u u' l (Pi.single (p, (appendEquiv T.dim u u' j).1) 1)
        (T.unitVec u' (appendEquiv T.dim u u' j).2) := by
  rw [T.relL_single_unitVec laws, Prod.mk.eta, Equiv.symm_apply_apply]

/-! ## The sandwich of a map between identities -/

omit laws in
/-- The twist of a node with a word appended on the right is the twist at the left lift of the word. -/
theorem nodeTwist_append_right (u v r : List (Fin n)) (ρ : H) :
    nodeTwist T.σ (u ++ r) (v ++ r) ρ = nodeTwist T.σ u v (leftLift T.σ r ρ) := by
  simp only [nodeTwist, leftLift_append]

omit laws in
/-- The twist of a node with a word prepended on the left is the twist of the node. -/
theorem nodeTwist_append_left (l u v : List (Fin n)) (ρ : H) :
    nodeTwist T.σ (l ++ u) (l ++ v) ρ = nodeTwist T.σ u v ρ := by
  rw [nodeTwist_eq, nodeTwist_eq, wordPerm_append, wordPerm_append]
  group

/-- The top label of a map followed by an identity on the right is that of the map, at consistent labels. -/
theorem top_tensor_id_right (hA : TwistLaws R A act) (ρ : H) {c e : List (Fin n)} (X : Expr S c e) (r : List (Fin n))
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor X (Expr.id r)))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor X (Expr.id r)) ℓ) :
    Expr.top (Expr.tensor X (Expr.id r)) ℓ = Expr.top X ℓ.2.1 := by
  change ℓ.1 = _
  rw [hc.2.2]
  change Expr.top X ℓ.2.1 * act _ ℓ.2.2 = _
  rw [hc.2.1, RecordDatum.act_one_right laws hA, mul_one]

/-- **The top label of a sandwich is that of its middle map**, at consistent labels. -/
theorem top_sandwich (hA : TwistLaws R A act) (ρ : H) (l r : List (Fin n)) {c e : List (Fin n)} (X : Expr S c e)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X (Expr.id r))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) ℓ) :
    Expr.top (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X (Expr.id r))) ℓ = Expr.top X ℓ.2.2.2.1 := by
  change ℓ.1 = _
  rw [hc.2.2]
  change ℓ.2.1 * act _ (Expr.top (Expr.tensor X (Expr.id r)) ℓ.2.2) = _
  rw [hc.1, T.top_tensor_id_right laws hA ρ X r ℓ.2.2 hc.2.1, nodeTwist_self, RecordDatum.one_act laws hA, one_mul]

/-- **The value of a sandwich on relative tensor products** (Sections 12 and 14): the identities of the outer
words read their factors, the outer left factor after the stored list of the middle map at its lift. -/
theorem unitL_sandwich_relL (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (l r : List (Fin n))
    {c e : List (Fin n)} (X : Expr S c e)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X (Expr.id r))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) ℓ)
    (x : R.Reg × WordIdx T.dim l → L.K) (y : R.Reg × WordIdx T.dim c → L.K) (z : R.Reg × WordIdx T.dim r → L.K) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) ℓ *ᵥ
        T.relL laws l (c ++ r) (leftLift T.σ (l ++ (c ++ r)) ρ) x (T.relL laws c r (leftLift T.σ (c ++ r) ρ) y z) =
      T.relL laws l (e ++ r) (leftLift T.σ (l ++ (e ++ r)) ρ)
        ((storedList R A (Expr.top X ℓ.2.2.2.1) (nodeTwist T.σ c e (leftLift T.σ r ρ)) ⊗ₖ
          (1 : Matrix (WordIdx T.dim l) (WordIdx T.dim l) L.K)) *ᵥ x)
        (T.relL laws e r (leftLift T.σ (e ++ r) ρ)
          (T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) X ℓ.2.2.2.1 *ᵥ y) z) := by
  rw [T.unitL_tensor_relL laws hA hT ρ (Expr.id l) (Expr.tensor X (Expr.id r)) ℓ hc,
    T.unitL_id hA _ l ℓ.2.1 hc.1, Matrix.one_mulVec, T.unitL_tensor_relL laws hA hT ρ X (Expr.id r) ℓ.2.2 hc.2.1,
    T.unitL_id hA ρ r ℓ.2.2.2.2 hc.2.1.2.1, Matrix.one_mulVec, T.top_tensor_id_right laws hA ρ X r ℓ.2.2 hc.2.1,
    nodeTwist_append_right]
  have h1 : storedList R A (Expr.top (Expr.id (S := S) r) ℓ.2.2.2.2) (nodeTwist T.σ r r ρ) = 1 := by
    change storedList R A ℓ.2.2.2.2 _ = 1
    rw [hc.2.1.2.1, nodeTwist_self, storedList, laws.slotAction_one, hA.one, Matrix.mul_one]
  rw [h1, Matrix.one_kronecker_one, Matrix.one_mulVec]

/-- **Maps between identities compose between them at the lifts** (the interchange law; Lemma 13.25): when the middle
maps compose and their stored lists compose, the sandwiches compose. -/
theorem unitL_sandwich_comp (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (l r : List (Fin n))
    {c m e : List (Fin n)} (X₁ : Expr S c e) (X₂ : Expr S m e) (X₃ : Expr S c m)
    (ℓ₁ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X₁ (Expr.id r))))
    (ℓ₂ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X₂ (Expr.id r))))
    (ℓ₃ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X₃ (Expr.id r))))
    (hc₁ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X₁ (Expr.id r))) ℓ₁)
    (hc₂ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X₂ (Expr.id r))) ℓ₂)
    (hc₃ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X₃ (Expr.id r))) ℓ₃)
    (hU : T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) X₁ ℓ₁.2.2.2.1 =
      T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) X₂ ℓ₂.2.2.2.1 *
        T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) X₃ ℓ₃.2.2.2.1)
    (hφ : storedList R A (Expr.top X₁ ℓ₁.2.2.2.1) (nodeTwist T.σ c e (leftLift T.σ r ρ)) =
      storedList R A (Expr.top X₂ ℓ₂.2.2.2.1) (nodeTwist T.σ m e (leftLift T.σ r ρ)) *
        storedList R A (Expr.top X₃ ℓ₃.2.2.2.1) (nodeTwist T.σ c m (leftLift T.σ r ρ))) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X₁ (Expr.id r))) ℓ₁ =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X₂ (Expr.id r))) ℓ₂ *
        T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X₃ (Expr.id r))) ℓ₃ := by
  refine T.matrix_eq_of_relL laws (leftLift T.σ (l ++ (c ++ r)) ρ) _ _ fun p i j => ?_
  rw [← Matrix.mulVec_mulVec, T.unitVec_split laws c r (leftLift T.σ (c ++ r) ρ) j,
    T.unitL_sandwich_relL laws hA hT ρ l r X₁ ℓ₁ hc₁, T.unitL_sandwich_relL laws hA hT ρ l r X₃ ℓ₃ hc₃,
    T.unitL_sandwich_relL laws hA hT ρ l r X₂ ℓ₂ hc₂, hU, hφ]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **A sandwich depends on its middle map only through its value and its top label** (on equal words). -/
theorem heq_unitL_sandwich (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) (l r : List (Fin n))
    {a b a' b' : List (Fin n)} (ha : a = a') (hb : b = b') (Y : Expr S a b) (Y' : Expr S a' b')
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor Y (Expr.id r))))
    (ℓ' : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor Y' (Expr.id r))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor Y (Expr.id r))) ℓ)
    (hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor Y' (Expr.id r))) ℓ')
    (hY : HEq (T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) Y ℓ.2.2.2.1)
      (T.unitL laws mat A readers hreaders (leftLift T.σ r ρ) Y' ℓ'.2.2.2.1))
    (htop : Expr.top Y ℓ.2.2.2.1 = Expr.top Y' ℓ'.2.2.2.1) :
    HEq (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor Y (Expr.id r))) ℓ)
      (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor Y' (Expr.id r))) ℓ') := by
  subst ha hb
  refine heq_of_eq (T.matrix_eq_of_relL laws (leftLift T.σ (l ++ (a ++ r)) ρ) _ _ fun p i j => ?_)
  rw [T.unitVec_split laws a r (leftLift T.σ (a ++ r) ρ) j, T.unitL_sandwich_relL laws hA hT ρ l r Y ℓ hc,
    T.unitL_sandwich_relL laws hA hT ρ l r Y' ℓ' hc', eq_of_heq hY, htop]

/-! ## Reassociating the factors of a sandwich -/

/-- Associativity of the relative tensor product, from the right bracketing to the left one. -/
theorem relL_assoc'' (u u' u'' : List (Fin n)) (l l' : H) (hl : l' = wordPerm T.σ u * l)
    (x : R.Reg × WordIdx T.dim u → L.K) (y : R.Reg × WordIdx T.dim u' → L.K) (z : R.Reg × WordIdx T.dim u'' → L.K) :
    T.relL laws u (u' ++ u'') l x (T.relL laws u' u'' l' y z) =
      T.castVec (List.append_assoc u u' u'') (T.relL laws (u ++ u') u'' l (T.relL laws u u' l x y) z) := by
  subst hl
  rw [T.relL_assoc' laws, castVec_castVec]
  rfl

/-- **The factors of a sandwich reassociated** (Section 14): the relative tensor products of five factors on
`(l₁ l₂)(c (r₂ r₁))` are those on `l₁ ((l₂ (c r₂)) r₁)`, read on the equal word, with the lifts of the successive
passages. -/
theorem relL_reassoc (l₁ l₂ c r₂ r₁ : List (Fin n)) (b₁ b₂ b₃ κ₁ κ₂ μ μ' ν : H) (h₂ : b₂ = b₁) (h₃ : b₃ = b₁)
    (hκ₁ : κ₁ = wordPerm T.σ l₁ * b₁) (hκ₂ : κ₂ = κ₁) (hμ : μ = wordPerm T.σ l₂ * κ₁) (hμ' : μ' = μ)
    (hν : ν = wordPerm T.σ c * μ) (x₁ : R.Reg × WordIdx T.dim l₁ → L.K) (x₂ : R.Reg × WordIdx T.dim l₂ → L.K)
    (y : R.Reg × WordIdx T.dim c → L.K) (z₂ : R.Reg × WordIdx T.dim r₂ → L.K)
    (z₁ : R.Reg × WordIdx T.dim r₁ → L.K) :
    T.relL laws (l₁ ++ l₂) (c ++ (r₂ ++ r₁)) b₁ (T.relL laws l₁ l₂ b₂ x₁ x₂)
        (T.relL laws c (r₂ ++ r₁) μ y (T.relL laws r₂ r₁ ν z₂ z₁)) =
      T.castVec (by simp only [List.append_assoc])
        (T.relL laws l₁ ((l₂ ++ (c ++ r₂)) ++ r₁) b₃ x₁
          (T.relL laws (l₂ ++ (c ++ r₂)) r₁ κ₁ (T.relL laws l₂ (c ++ r₂) κ₂ x₂ (T.relL laws c r₂ μ' y z₂)) z₁)) := by
  subst h₂ h₃ hκ₂ hμ' hκ₁ hμ hν
  rw [T.relL_assoc' laws l₁ l₂, T.relL_assoc'' laws c r₂ r₁ _ _ rfl, T.relL_castVec_right laws,
    T.relL_assoc'' laws l₂ (c ++ r₂) r₁ _ _ rfl, T.relL_castVec_right laws, T.relL_castVec_right laws,
    castVec_castVec, castVec_castVec]

/-- **The outer identities of a sandwich split along their words** (Lemma 13.25 at the lifts): the identities of
`l₁ l₂` and `r₂ r₁` around a map have the value of the identities of `l₁` and `r₁` around the sandwich of the map
between the identities of `l₂` and `r₂`, on the equal words. -/
theorem heq_unitL_sandwich_assoc (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (l₁ l₂ r₂ r₁ : List (Fin n)) {l r : List (Fin n)} (hl : l = l₁ ++ l₂) (hr : r = r₂ ++ r₁) {c e : List (Fin n)}
    (X : Expr S c e) (ℓF : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X (Expr.id r))))
    (hF : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) ℓF)
    (ℓN : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l₁)
      (Expr.tensor (Expr.tensor (Expr.id l₂) (Expr.tensor X (Expr.id r₂))) (Expr.id r₁))))
    (hN : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l₁) (Expr.tensor (Expr.tensor (Expr.id l₂) (Expr.tensor X (Expr.id r₂))) (Expr.id r₁))) ℓN)
    (hX : ℓF.2.2.2.1 = ℓN.2.2.2.1.2.2.2.1) :
    HEq (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) ℓF)
      (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id l₁)
        (Expr.tensor (Expr.tensor (Expr.id l₂) (Expr.tensor X (Expr.id r₂))) (Expr.id r₁))) ℓN) := by
  subst hl hr
  refine T.heq_of_relL laws (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
    (leftLift T.σ ((l₁ ++ l₂) ++ (c ++ (r₂ ++ r₁))) ρ) _ _ fun p i j => ?_
  have hφ : nodeTwist T.σ c e (leftLift T.σ (r₂ ++ r₁) ρ) =
      (leftLift T.σ ((l₁ ++ l₂) ++ (e ++ (r₂ ++ r₁))) ρ)⁻¹ * leftLift T.σ ((l₁ ++ l₂) ++ (c ++ (r₂ ++ r₁))) ρ := by
    rw [← nodeTwist_append_right, ← T.nodeTwist_append_left (l₁ ++ l₂)]
    rfl
  rw [T.unitVec_split laws c (r₂ ++ r₁) (leftLift T.σ (c ++ (r₂ ++ r₁)) ρ) j,
    T.unitL_sandwich_relL laws hA hT ρ (l₁ ++ l₂) (r₂ ++ r₁) X ℓF hF,
    T.single_split laws l₁ l₂ (leftLift T.σ ((l₁ ++ l₂) ++ (c ++ (r₂ ++ r₁))) ρ) p i, hφ,
    T.storedList_relL laws hA hT l₁ l₂,
    T.unitVec_split laws r₂ r₁ (leftLift T.σ (r₂ ++ r₁) ρ) (appendEquiv T.dim c (r₂ ++ r₁) j).2]
  rw [T.relL_reassoc laws l₁ l₂ e r₂ r₁ _ _ (leftLift T.σ (l₁ ++ ((l₂ ++ (e ++ r₂)) ++ r₁)) ρ)
      (leftLift T.σ ((l₂ ++ (e ++ r₂)) ++ r₁) ρ) (leftLift T.σ (l₂ ++ (e ++ r₂)) (leftLift T.σ r₁ ρ)) _
      (leftLift T.σ (e ++ r₂) (leftLift T.σ r₁ ρ)) _ rfl
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group)
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group)
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group),
    T.relL_reassoc laws l₁ l₂ c r₂ r₁ _ _ (leftLift T.σ (l₁ ++ ((l₂ ++ (c ++ r₂)) ++ r₁)) ρ)
      (leftLift T.σ ((l₂ ++ (c ++ r₂)) ++ r₁) ρ) (leftLift T.σ (l₂ ++ (c ++ r₂)) (leftLift T.σ r₁ ρ)) _
      (leftLift T.σ (c ++ r₂) (leftLift T.σ r₁ ρ)) _ rfl
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group)
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group)
      (by simp only [leftLift, wordPerm_append]; group) (by simp only [leftLift, wordPerm_append]; group),
    castVec_castVec, castVec_castVec, castVec_self, castVec_self,
    T.unitL_sandwich_relL laws hA hT ρ l₁ r₁ _ ℓN hN,
    T.unitL_sandwich_relL laws hA hT (leftLift T.σ r₁ ρ) l₂ r₂ X ℓN.2.2.2.1 hN.2.1.1,
    T.top_sandwich laws hA (leftLift T.σ r₁ ρ) l₂ r₂ X ℓN.2.2.2.1 hN.2.1.1, T.nodeTwist_append_left,
    nodeTwist_append_right, ← hφ, ← leftLift_append T.σ r₂ r₁ ρ, hX]

/-- **The identities of the empty word around a map** have the value of the map (Lemma 13.25 at the lifts), on the
equal words. -/
theorem heq_unitL_sandwich_nil (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {c e : List (Fin n)}
    (X : Expr S c e)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) []) (Expr.tensor X (Expr.id []))))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id []) (Expr.tensor X (Expr.id []))) ℓ) :
    HEq (T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id []) (Expr.tensor X (Expr.id []))) ℓ)
      (T.unitL laws mat A readers hreaders ρ X ℓ.2.2.2.1) := by
  refine T.heq_of_relL laws (u := []) (u' := c ++ []) (List.append_nil c) (List.append_nil e)
    (leftLift T.σ ([] ++ (c ++ [])) ρ) _ _ fun p i j => ?_
  have hx : ∀ (φ : Matrix R.Reg R.Reg L.K) (a : R.Reg),
      ((φ ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) *ᵥ
        (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K)) (a, ()) =
        (φ *ᵥ fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ())) a := by
    intro φ a
    rw [kron_one_right_mulVec]
    rfl
  rw [T.unitVec_split laws c [] (leftLift T.σ (c ++ []) ρ) j,
    T.unitL_sandwich_relL laws hA hT ρ [] [] X ℓ hc, T.relL_unitVec_nil laws, T.relL_unitVec_nil laws,
    T.relL_nil_left laws, T.relL_nil_left laws, T.kron_mulVec_castVec, T.kron_mulVec_castVec, castVec_castVec,
    castVec_castVec, castVec_self, castVec_self]
  simp only [hx]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, leftLift_nil,
    (T.unitL_twistedBy hA ρ X ℓ.2.2.2.1) (fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ()))]
  rfl

/-! ## The labels of a sandwich -/

omit T laws in
/-- **The labels of a sandwich** from the labels of its middle map: the top label of the map at the two tensor
nodes, `1` at the identities. -/
def sandLab (l r : List (Fin n)) {c e : List (Fin n)} (X : Expr S c e) (ℓX : Expr.Labels R.Perms readers X) :
    Expr.Labels R.Perms readers (Expr.tensor (Expr.id (S := S) l) (Expr.tensor X (Expr.id r))) :=
  (Expr.top X ℓX, 1, (Expr.top X ℓX, ℓX, 1))

/-- **The labels of a sandwich are consistent** when those of its middle map are, at the left lift of the right
identity. -/
theorem sandLab_consistent (hA : TwistLaws R A act) (ρ : H) (l r : List (Fin n)) {c e : List (Fin n)} (X : Expr S c e)
    (ℓX : Expr.Labels R.Perms readers X)
    (h : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ r ρ) X ℓX) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id l) (Expr.tensor X (Expr.id r))) (sandLab l r X ℓX) := by
  refine ⟨rfl, ⟨h, rfl, ?_⟩, ?_⟩
  · change Expr.top X ℓX = Expr.top X ℓX * act _ 1
    rw [RecordDatum.act_one_right laws hA, mul_one]
  · change Expr.top X ℓX = 1 * act (nodeTwist T.σ l l _) (Expr.top X ℓX)
    rw [nodeTwist_self, RecordDatum.one_act laws hA, one_mul]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
