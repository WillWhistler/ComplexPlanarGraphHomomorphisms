module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLifted
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus

/-!
# Partial sums of the lifted record at marked labels (Lemma 14.37)

For an expression `e` with some of its labels marked (the coordinates `ps` of the flattened labels, with the values
`y`), the partial sum `liftSum ρ e ps y` is the sum of the lifted terms at the right lift `ρ` over the labellings
agreeing with `y` at the marks. It is computed node by node:

* with no marks it is the completion of the value of `e` (`liftSum_nil`);
* at a composite or a tensor product whose own label is not marked, it is the composition rule or the tensor rule at
  two lifts on the partial sums of the two arms at their marks (`liftSum_comp`, `liftSum_tensor`);
* at a reader whose slot alone is marked it is the reader at that slot, left extended (`liftSum_read`);
* at a coupon whose label is marked, it is the term at that label (`liftSum_coupon`), and the completion of its
  matrix where every other label gives the zero term (`liftSum_coupon_forced`);
* at the root of a closed expansion of a compressed expression, the root reading of the partial sum at the selected
  coordinates is the marginal of the record (`marginal_liftRecord_eq_readRoot`).

Read at the unit, the composition rule is the matrix product (`atUnit_liftSum_comp`) and the tensor rule is the
second branch carried past the left word at two lifts (`atUnit_liftSum_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators Kronecker

/-! ## Marks on the two arms of a node -/

section Marks

variable {d : ℕ}

/-- **The marks of a composite or a tensor product are the marks of its two arms**: the coordinates of the left arm
shifted past the label of the node, those of the right arm past the left arm as well. -/
theorem forall₂_cons_append_iff {A B : List (Fin d)} {k : Fin d} {pf pg : List ℕ} {y : List (Fin d)}
    (bf : ∀ p ∈ pf, p < A.length) :
    List.Forall₂ (fun p t => (k :: (A ++ B))[p]? = some t) (pf.map (· + 1) ++ pg.map (· + (1 + A.length))) y ↔
      List.Forall₂ (fun p t => A[p]? = some t) pf (y.take pf.length) ∧
        List.Forall₂ (fun p t => B[p]? = some t) pg (y.drop pf.length) := by
  constructor
  · exact forall₂_split bf
  · rintro ⟨h1, h2⟩
    rw [← List.take_append_drop pf.length y]
    refine List.rel_append ?_ ?_
    · rw [List.forall₂_map_left_iff]
      refine forall₂_imp_of_mem_left ?_ h1
      intro p t hp hpt
      rwa [SymPlGH.Record.Direct.getElem?_cons_append_left _ _ _ (bf p hp)]
    · rw [List.forall₂_map_left_iff]
      refine h2.imp fun p t hpt => ?_
      rwa [SymPlGH.Record.Direct.getElem?_cons_append_right]

end Marks

section Agree

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

theorem agrees_nil {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e) :
    Agrees code hr e ℓ [] [] := List.Forall₂.nil

/-- The marks of a composite whose own label is not marked. -/
theorem agrees_comp_iff {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) {pf pg : List ℕ} {y : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) :
    Agrees code hr (Expr.comp f g) ℓ (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y ↔
      Agrees code hr f ℓ.2.1 pf (y.take pf.length) ∧ Agrees code hr g ℓ.2.2 pg (y.drop pf.length) := by
  unfold Agrees
  have hl := Expr.length_encode code hr f ℓ.2.1
  rw [← hl]
  exact forall₂_cons_append_iff (fun p hp => by rw [hl]; exact bf p hp)

/-- The marks of a tensor product whose own label is not marked. -/
theorem agrees_tensor_iff {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) {pf pg : List ℕ} {y : List (Fin d)}
    (bf : ∀ p ∈ pf, p < Expr.arity f) :
    Agrees code hr (Expr.tensor f g) ℓ (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y ↔
      Agrees code hr f ℓ.2.1 pf (y.take pf.length) ∧ Agrees code hr g ℓ.2.2 pg (y.drop pf.length) := by
  unfold Agrees
  have hl := Expr.length_encode code hr f ℓ.2.1
  rw [← hl]
  exact forall₂_cons_append_iff (fun p hp => by rw [hl]; exact bf p hp)

/-- The mark of the slot of a reader. -/
theorem agrees_read_iff {a : Fin n} (ℓ : Expr.Labels G readers (Expr.read (S := S) a)) (t : Fin d) :
    Agrees code hr (Expr.read (S := S) a) ℓ [1] [t] ↔ ℓ.2.val = t.val := by
  unfold Agrees
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  change some (Expr.readerLetter hr ℓ.2) = some t ↔ _
  rw [Option.some.injEq, Fin.ext_iff]
  rfl

/-- The mark of the label of a coupon. -/
theorem agrees_coupon_iff {k : Fin S.coupons} (g : Expr.Labels G readers (Expr.coupon (S := S) k)) (t : Fin d) :
    Agrees code hr (Expr.coupon (S := S) k) g [0] [t] ↔ code g = t := by
  unfold Agrees
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  change some (code g) = some t ↔ _
  rw [Option.some.injEq]

end Agree

/-! ## The partial sums -/

section PartialSums

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

open Classical in
/-- **The partial sum of the lifted terms at marked labels**: at the right lift `ρ`, the sum of the terms of `e` over
the labellings whose labels at the coordinates `ps` are `y`. -/
def liftSum (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps : List ℕ) (y : List (Fin d)) :
    Matrix (Λ × WordIdx dim v) ((Λ × Λ) × WordIdx dim u) 𝕜 :=
  ∑ ℓ : Expr.Labels G readers e,
    if Agrees code hr e ℓ ps y then Expr.liftTerm A dim σ P mat Pi readers Θ ρ e ℓ else 0

/-- **With no marks the partial sum is the completion of the value** (`Expr.sum_liftTerm`). -/
theorem liftSum_nil (complete : ∀ t, ∑ g, Pi t g = 1)
    (readers_complete : ∀ l a, ∑ i, Θ l a i = 1) (ρ : H) {u v : List (Fin n)} (e : Expr S u v) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ e [] [] =
      completion A (wordPassageAt σ P u (leftLift σ u ρ)) (wordPassageAt σ P v (leftLift σ v ρ))
        (Expr.value dim mat e) := by
  unfold liftSum
  simp only [agrees_nil, if_true]
  exact Expr.sum_liftTerm A dim σ P mat Pi complete readers Θ readers_complete ρ e

theorem resolve_zero_right {Y V : Type} [Fintype Y] [DecidableEq Y] (Pi' : Matrix (Λ × Λ) (Λ × Λ) 𝕜) :
    Expr.resolve Pi' (0 : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) = 0 := by
  simp [Expr.resolve]

theorem compNode_ite {Y V W : Type} [Fintype V] (p q : Prop) [Decidable p] [Decidable q]
    (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (if p then Z else 0) (if q then X else 0) = if q ∧ p then compNode A Z X else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> ext <;> simp [compNode]

theorem tensorNodeAt_ite {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] (PF PB : RefPassage Λ Y 𝕜)
    (p q : Prop) [Decidable p] [Decidable q]
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB (if p then Z else 0) (if q then X else 0) =
      if p ∧ q then tensorNodeAt A PF PB Z X else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] <;> ext <;>
    simp [tensorNodeAt, tensorConjAt, leftExtend, atUnit, Matrix.mul_apply]

/-- **The partial sum at a composite whose own label is not marked** is the composition rule on the partial sums of
its two arms. -/
theorem liftSum_comp (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g) (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y =
      compNode A (liftSum A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length))
        (liftSum A dim σ P mat Pi readers Θ code hr ρ f pf (y.take pf.length)) := by
  classical
  unfold liftSum
  rw [Expr.compNode_sum]
  simp only [compNode_ite]
  change ∑ ℓ : G × Expr.Labels G readers f × Expr.Labels G readers g, _ = _
  simp only [Fintype.sum_prod_type]
  simp only [agrees_comp_iff code hr f g _ bf, Expr.liftTerm]
  have hres : ∀ (c : Prop) [Decidable c] (g0 : G) (M : Matrix (Λ × WordIdx dim w) ((Λ × Λ) × WordIdx dim u) 𝕜),
      (if c then Expr.resolve (Pi (nodeTwist σ u w ρ) g0) M else 0) =
        Expr.resolve (Pi (nodeTwist σ u w ρ) g0) (if c then M else 0) := by
    intro c _ g0 M
    split_ifs <;> simp [resolve_zero_right]
  simp only [hres, ← Expr.resolve_sum]
  rw [Expr.sum_resolve _ (complete _)]
  rw [Finset.sum_comm]

/-- **The partial sum at a tensor product whose own label is not marked** is the tensor rule at two lifts on the
partial sums of its two arms, the left arm at the right lift of the left lift of the output of the right arm. -/
theorem liftSum_tensor (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f g)
        (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y =
      (tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (liftSum A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf (y.take pf.length))
          (liftSum A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length))).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')) := by
  classical
  unfold liftSum
  rw [tensorNodeAt_sum]
  simp only [tensorNodeAt_ite]
  rw [submatrix_finset_sum]
  simp only [submatrix_finset_sum]
  change ∑ ℓ : G × Expr.Labels G readers f × Expr.Labels G readers g, _ = _
  simp only [Fintype.sum_prod_type]
  simp only [agrees_tensor_iff code hr f g _ bf, Expr.liftTerm]
  have hres : ∀ (c : Prop) [Decidable c] (g0 : G)
      (M : Matrix (Λ × WordIdx dim (v ++ v')) ((Λ × Λ) × WordIdx dim (u ++ u')) 𝕜),
      (if c then Expr.resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) g0) M else 0) =
        Expr.resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) g0) (if c then M else 0) := by
    intro c _ g0 M
    split_ifs <;> simp [resolve_zero_right]
  have hsub : ∀ (c : Prop) [Decidable c]
      (M : Matrix (Λ × (WordIdx dim v × WordIdx dim v')) ((Λ × Λ) × (WordIdx dim u × WordIdx dim u')) 𝕜),
      (if c then M else 0).submatrix (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')) =
        if c then M.submatrix (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
          (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u')) else 0 := by
    intro c _ M
    split_ifs <;> simp
  simp only [hsub]
  simp only [hres, ← Expr.resolve_sum]
  rw [Expr.sum_resolve _ (complete _)]

/-- **The partial sum at a reader whose slot alone is marked** is the reader at that slot, left extended; zero at a
letter which is not a slot of the reader. -/
theorem liftSum_read (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) (a : Fin n) (t : Fin d) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.read (S := S) a) [1] [t] =
      if h : t.val < readers a then leftExtend A (Θ (leftLift σ [a] ρ) a ⟨t.val, h⟩) else 0 := by
  classical
  unfold liftSum
  change ∑ ℓ : G × Fin (readers a), _ = _
  simp only [Fintype.sum_prod_type, agrees_read_iff code hr, Expr.liftTerm]
  rw [Finset.sum_comm]
  have hres : ∀ (i : Fin (readers a)),
      (∑ g0 : G, if i.val = t.val then
          Expr.resolve (Pi (nodeTwist σ [a] [a] ρ) g0) (leftExtend A (Θ (leftLift σ [a] ρ) a i)) else 0) =
        if i.val = t.val then leftExtend A (Θ (leftLift σ [a] ρ) a i) else 0 := by
    intro i
    split_ifs
    · exact Expr.sum_resolve _ (complete _) _
    · simp
  simp only [hres]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨t.val, h⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro hit
      exact hi (Fin.ext hit)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro hit
    exact h (hit ▸ i.isLt)

/-- **The partial sum at a coupon whose label is marked** is its term at that label; zero at a letter which is not a
label. -/
theorem liftSum_coupon (ρ : H) (k : Fin S.coupons) (g₀ : G) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.coupon (S := S) k) [0] [code g₀] =
      Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon k) g₀ := by
  classical
  unfold liftSum
  simp only [agrees_coupon_iff code hr]
  change ∑ g : G, _ = _
  rw [Finset.sum_eq_single g₀]
  · simp
  · intro g _ hg
    rw [if_neg (fun h => hg (code.injective h))]
  · simp

theorem liftSum_coupon_of_not_mem (ρ : H) (k : Fin S.coupons) (t : Fin d) (ht : t ∉ Set.range code) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.coupon (S := S) k) [0] [t] = 0 := by
  classical
  unfold liftSum
  simp only [agrees_coupon_iff code hr]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [if_neg (fun h => ht ⟨g, h⟩)]

/-- **A forced label of a coupon** (an occurrence whose other labels give the zero term at the lift): its partial
sum at the forced label is the completion of its matrix, and zero at any other label. -/
theorem liftSum_coupon_forced (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) (k : Fin S.coupons) (g₀ : G)
    (hzero : ∀ g, g ≠ g₀ → Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g = 0) :
    liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.coupon (S := S) k) [0] [code g₀] =
        completion A (wordPassageAt σ P (S.input k) (leftLift σ (S.input k) ρ))
          (wordPassageAt σ P (S.output k) (leftLift σ (S.output k) ρ)) (mat k) ∧
      ∀ g, g ≠ g₀ → liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.coupon (S := S) k) [0] [code g] = 0 := by
  refine ⟨?_, fun g hg => by rw [liftSum_coupon]; exact hzero g hg⟩
  rw [liftSum_coupon]
  have hs : ∑ g : G, Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g =
      Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.coupon (S := S) k) g₀ :=
    Finset.sum_eq_single g₀ (fun g _ hg => hzero g hg) (by simp)
  rw [← hs]
  exact Expr.sum_resolve _ (complete _) _

/-! ## Read at the unit -/

omit [Fintype G] in
/-- The tensor rule at two lifts read at the unit is the second branch carried past the left word. -/
theorem atUnit_tensorNodeAt {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] (PF PB : RefPassage Λ Y 𝕜)
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    atUnit A (tensorNodeAt A PF PB Z X) = tensorConjAt A PF PB Z X :=
  atUnit_leftExtend A _

/-- **Read at the unit, the partial sum at a composite is the product** of those of its arms. -/
theorem atUnit_liftSum_comp (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.comp f g)
        (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y) =
      atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length)) *
        atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ f pf (y.take pf.length)) := by
  rw [liftSum_comp A dim σ P mat Pi readers Θ code hr complete ρ f g y bf, atUnit_compNode]

/-- **Read at the unit, the partial sum at a tensor product** is the second branch carried past the left word at its
two lifts. -/
theorem atUnit_liftSum_tensor (complete : ∀ t, ∑ g, Pi t g = 1) (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v)
    (g : Expr S u' v') {pf pg : List ℕ} (y : List (Fin d)) (bf : ∀ p ∈ pf, p < Expr.arity f) :
    atUnit A (liftSum A dim σ P mat Pi readers Θ code hr ρ (Expr.tensor f g)
        (pf.map (· + 1) ++ pg.map (· + (1 + Expr.arity f))) y) =
      (tensorConjAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
          (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ)))
          (liftSum A dim σ P mat Pi readers Θ code hr (leftLift σ v' ρ) f pf (y.take pf.length))
          (liftSum A dim σ P mat Pi readers Θ code hr ρ g pg (y.drop pf.length))).submatrix
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
        (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim u u')) := by
  rw [liftSum_tensor A dim σ P mat Pi readers Θ code hr complete ρ f g y bf, atUnit_submatrix A _ (appendEquiv dim v v') (appendEquiv dim u u'),
    atUnit_tensorNodeAt]

/-- The tensor rule at two lifts depends on its two arms only through their readings at the unit. -/
theorem tensorConjAt_congr_atUnit {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [Fintype Y']
    (PF PB : RefPassage Λ Y 𝕜) {Z Z' : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜} {X X' : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜}
    (hZ : atUnit A Z = atUnit A Z') (hX : atUnit A X = atUnit A X') :
    tensorConjAt A PF PB Z X = tensorConjAt A PF PB Z' X' := by
  simp only [tensorConjAt, hZ, hX]

/-- The composition rule depends on its first map only through its reading at the unit. -/
theorem compNode_congr_atUnit {Y V W : Type} [Fintype V] (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜)
    {X X' : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜} (hX : atUnit A X = atUnit A X') :
    compNode A Z X = compNode A Z X' := by
  ext p q
  have h : ∀ (t : Λ) (v : V), (∑ u, A.unit u * X (t, v) ((u, q.1.2), q.2)) =
      ∑ u, A.unit u * X' (t, v) ((u, q.1.2), q.2) := fun t v => congrFun (congrFun hX (t, v)) (q.1.2, q.2)
  simp only [compNode, Matrix.of_apply, h]

/-- A left extension is recovered from its reading at the unit. -/
theorem leftExtend_atUnit_of_eq {Y V : Type} {M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜} {X : Matrix (Λ × V) (Λ × Y) 𝕜}
    (h : M = leftExtend A X) : leftExtend A (atUnit A M) = M := by
  rw [h, atUnit_leftExtend]

end PartialSums

/-! ## The root -/

section Root

variable {n : ℕ} {S : CouponSignature n} {L : ExactFieldPresentation} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G] {d : ℕ}
variable (A : RegAlgebra Λ L.K) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) L.K)
  (code : G ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **The marginal of the lifted record at the selected coordinates is the root reading of the partial sum** at the
tuple. -/
theorem marginal_liftRecord_eq_readRoot {X : CompressedExpansion S} {ws : SymPlGH.Record.Direct.WordProgram}
    {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    (comul : Matrix (Λ × Λ) Λ L.K) (h ζ : Λ → L.K) (ρ : H) (z : Fin ps.length → Fin d) :
    marginal (CExpr.selectOf X ws hE)
        (Expr.tupleRecord code fun ℓ => Expr.readRoot (dim := dim) comul h ζ
          (Expr.liftTerm A dim σ P mat Pi readers Θ ρ e ℓ)) z =
      Expr.readRoot (dim := dim) comul h ζ (liftSum A dim σ P mat Pi readers Θ code hr ρ e ps (List.ofFn z)) := by
  classical
  rw [marginal_selectOf_eq_sum code hr hE, liftSum, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs <;> simp

end Root


end SymPlGH.Paper.Section14Record
