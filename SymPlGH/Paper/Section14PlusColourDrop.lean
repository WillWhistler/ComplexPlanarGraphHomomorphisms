module

public import SymPlGH.Paper.Section14PlusColourReadSum

/-!
# The readers of an expression at given coordinates replaced by identities (proof of Lemma 14.36, the colour summands)

The value of a disc sums the summands of the colour wires inside it as the components of one vector (Section 14.10,
'The value at a station'). In the term of the record with lifts, the sum over the slots of a reader is the identity on
its letter (`liftTerm_read_sum`). So the readers at a set `P` of coordinates of the labels of an expression are replaced
by identities (`dropReads`), the labels are read down accordingly (`dropLab`: a reader at a coordinate of `P` keeps its
list and forgets its slot), and the sum of the lifted term over the labels with a given image is the lifted term of the
expression with these readers replaced (`liftTerm_dropReads_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

section Drop

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- A reader, or the identity on its letter. -/
def readOrId : Bool → (a : Fin n) → Expr S [a] [a]
  | true, a => .id [a]
  | false, a => .read a

/-- The labels of a reader read down to `readOrId`: the list alone for the identity. -/
def readOrIdLab : (b : Bool) → (a : Fin n) → Expr.Labels G readers (Expr.read (S := S) a) →
    Expr.Labels G readers (readOrId (S := S) b a)
  | true, _, ℓ => ℓ.1
  | false, _, ℓ => ℓ

/-- **The expression with the readers at the coordinates `P` of its labels replaced by identities** (the coordinates
of `fillL`: a reader reads its slot at the coordinate `1`). -/
def dropReads : (ℕ → Bool) → ∀ {u v : List (Fin n)}, Expr S u v → Expr S u v
  | _, _, _, .coupon k => .coupon k
  | _, _, _, .id w => .id w
  | P, _, _, .read a => readOrId (P 1) a
  | P, _, _, .comp f g => .comp (dropReads (fun i => P (i + 1)) f) (dropReads (fun i => P (i + (1 + Expr.arity f))) g)
  | P, _, _, .tensor f g =>
      .tensor (dropReads (fun i => P (i + 1)) f) (dropReads (fun i => P (i + (1 + Expr.arity f))) g)

theorem dropReads_comp (P : ℕ → Bool) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) :
    dropReads P (Expr.comp f g) =
      Expr.comp (dropReads (fun i => P (i + 1)) f) (dropReads (fun i => P (i + (1 + Expr.arity f))) g) := rfl

theorem dropReads_tensor (P : ℕ → Bool) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') :
    dropReads P (Expr.tensor f g) =
      Expr.tensor (dropReads (fun i => P (i + 1)) f) (dropReads (fun i => P (i + (1 + Expr.arity f))) g) := rfl

/-- **The labels read down to the expression with the readers at `P` replaced**: a reader at a coordinate of `P`
keeps its list and forgets its slot. -/
def dropLab : (P : ℕ → Bool) → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e →
    Expr.Labels G readers (dropReads P e)
  | _, _, _, .coupon _, g => g
  | _, _, _, .id _, g => g
  | P, _, _, .read a, ℓ => readOrIdLab (P 1) a ℓ
  | P, _, _, .comp f g, ℓ =>
      (ℓ.1, dropLab (fun i => P (i + 1)) f ℓ.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2)
  | P, _, _, .tensor f g, ℓ =>
      (ℓ.1, dropLab (fun i => P (i + 1)) f ℓ.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2)

/-- **The label at the root is kept** by the labels read down. -/
theorem top_dropLab : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels G readers e),
    Expr.top (dropReads P e) (dropLab P e ℓ) = Expr.top e ℓ
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | P, _, _, .read a, ℓ => by
      change Expr.top (readOrId (S := S) (P 1) a) (readOrIdLab (P 1) a ℓ) = ℓ.1
      generalize P 1 = b
      cases b <;> rfl
  | _, _, _, .comp _ _, _ => rfl
  | _, _, _, .tensor _ _, _ => rfl

end Drop

section LiftSum

/-- A sum of an indicator of one point. -/
theorem sum_ite_eq_point {α M : Type} [Fintype α] [AddCommMonoid M] (a : α) (f : α → M)
    (inst : ∀ x, Decidable (x = a)) :
    (∑ x, @ite M (x = a) (inst x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [@ite_eq_right_iff _ _ (inst b)]; exact fun h => absurd h hb)
    (fun h => absurd (Finset.mem_univ _) h), @ite_eq_left_iff _ _ (inst a) |>.mpr fun h => absurd rfl h]

variable {n : ℕ} {S : CouponSignature n} {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {H : Type} [Group H] {G : Type} [Fintype G]

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

theorem dropCompNode_ite {W V Y : Type} [Fintype V] (A : RegAlgebra Λ 𝕜) (p q : Prop) [Decidable p] [Decidable q]
    (Z : Matrix (Λ × W) ((Λ × Λ) × V) 𝕜) (X : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    compNode A (if q then Z else 0) (if p then X else 0) = if p ∧ q then compNode A Z X else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp only [hp, hq, and_self, and_true, and_false,
    ite_true, ite_false] <;> ext x y <;> simp [compNode]

omit [DecidableEq Λ] in
theorem resolve_ite {Y V : Type} [Fintype Y] [DecidableEq Y] (Pi : Matrix (Λ × Λ) (Λ × Λ) 𝕜) (p : Prop) [Decidable p]
    (M : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) :
    Expr.resolve Pi (if p then M else 0) = if p then Expr.resolve Pi M else 0 := by
  split_ifs
  · rfl
  · simp [Expr.resolve]

theorem dropTensorNodeAt_ite {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜)
    (p q : Prop) [Decidable p] [Decidable q]
    (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorNodeAt A PF PB (if p then Z else 0) (if q then X else 0) = if p ∧ q then tensorNodeAt A PF PB Z X else 0 := by
  have e0 : ∀ (Z' : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜) (X' : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜),
      tensorNodeAt A PF PB Z' X' = tensorNodeAt A PF PB (∑ _i : Fin 1, Z') (∑ _j : Fin 1, X') := by
    intro Z' X'; simp
  by_cases hp : p <;> by_cases hq : q
  · simp [hp, hq]
  · have h := tensorNodeAt_sum A PF PB (fun _ : Fin 0 => Z) (fun _ : Fin 1 => X)
    have h' := tensorNodeAt_sum A PF PB (fun _ : Fin 1 => Z) (fun _ : Fin 0 => X)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one] at h h'
    simp [hp, hq, h']
  · have h := tensorNodeAt_sum A PF PB (fun _ : Fin 0 => Z) (fun _ : Fin 1 => X)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Fin.sum_univ_one] at h
    simp [hp, hq, h]
  · have h := tensorNodeAt_sum A PF PB (fun _ : Fin 0 => Z) (fun _ : Fin 0 => X)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    simp [hp, hq, h]

/-- A submatrix of a sum is the sum of the submatrices. -/
theorem sum_submatrix_fin {ι m n' m' n'' R : Type} [Fintype ι] [AddCommMonoid R] (M : ι → Matrix m n' R)
    (e₁ : m' → m) (e₂ : n'' → n') : (∑ i, M i).submatrix e₁ e₂ = ∑ i, (M i).submatrix e₁ e₂ := by
  ext x y
  simp [Matrix.sum_apply]

/-- **A sum over the fibres of a map of triples of a biadditive function**: the sum over the triples whose image is
`(a₀, b₀, c₀)` is the function at `a₀` of the sums over the fibres of the two last coordinates. -/
theorem fiber_sum_triple {α β γ β' γ' M₁ M₂ N : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid N] (B : α → M₁ → M₂ → N)
    (hB : ∀ a (Z : γ → M₁) (X : β → M₂), B a (∑ c, Z c) (∑ b, X b) = ∑ c, ∑ b, B a (Z c) (X b))
    (hB0 : ∀ a z x (p q : Prop), B a (if q then z else 0) (if p then x else 0) = if p ∧ q then B a z x else 0)
    (db : β → β') (dc : γ → γ') (Z : γ → M₁) (X : β → M₂) (a₀ : α) (b₀ : β') (c₀ : γ')
    (inst : ∀ x : α × β × γ, Decidable ((x.1, db x.2.1, dc x.2.2) = (a₀, b₀, c₀))) :
    ∑ x : α × β × γ, @ite N ((x.1, db x.2.1, dc x.2.2) = (a₀, b₀, c₀)) (inst x) (B x.1 (Z x.2.2) (X x.2.1)) 0 =
      B a₀ (∑ c, if dc c = c₀ then Z c else 0) (∑ b, if db b = b₀ then X b else 0) := by
  have e : ∀ x : α × β × γ, @ite N ((x.1, db x.2.1, dc x.2.2) = (a₀, b₀, c₀)) (inst x) (B x.1 (Z x.2.2) (X x.2.1)) 0 =
      if (x.1, db x.2.1, dc x.2.2) = (a₀, b₀, c₀) then B x.1 (Z x.2.2) (X x.2.1) else 0 := fun x => by congr
  rw [Finset.sum_congr rfl fun x _ => e x]
  rw [hB, Fintype.sum_prod_type, Finset.sum_eq_single a₀]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hB0]
    by_cases h1 : db b = b₀ <;> by_cases h2 : dc c = c₀ <;> simp [h1, h2]
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ => ?_
    have : ¬ ((a, db x.1, dc x.2) = (a₀, b₀, c₀)) := fun h => ha (Prod.mk.inj h).1
    exact ite_eq_right_iff.mpr fun h => absurd h this
  · intro h; exact absurd (Finset.mem_univ _) h

variable (A : RegAlgebra Λ 𝕜) (dim : Fin n → ℕ) (σ : Fin n → H)
  (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (Pi : H → G → Matrix (Λ × Λ) (Λ × Λ) 𝕜) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) 𝕜)

omit [Fintype G] in
/-- **The lifted term summed over the labels with a given image is the lifted term of the expression with the readers
at `Q` replaced by identities** (Lemma 15.17, the readers of a letter sum to the identity). -/
theorem liftTerm_dropReads_sum [Fintype G] (hΘ : ∀ l a, ∑ i, Θ l a i = 1) :
    ∀ (Q : ℕ → Bool) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
      (ℓ' : Expr.Labels G readers (dropReads Q e)),
      ∑ ℓ : Expr.Labels G readers e, (if dropLab Q e ℓ = ℓ' then Expr.liftTerm A dim σ P mat Pi readers Θ ρ e ℓ
        else 0) = Expr.liftTerm A dim σ P mat Pi readers Θ ρ (dropReads Q e) ℓ'
  | Q, ρ, _, _, .coupon k, ℓ' => by
      change ∑ ℓ : Expr.Labels G readers (Expr.coupon (S := S) k), (if ℓ = ℓ' then _ else 0) = _
      exact sum_ite_eq_point _ _ _
  | Q, ρ, _, _, .id w, ℓ' => by
      change ∑ ℓ : Expr.Labels G readers (Expr.id (S := S) w), (if ℓ = ℓ' then _ else 0) = _
      exact sum_ite_eq_point _ _ _
  | Q, ρ, _, _, .read a, ℓ' => by
      revert ℓ'
      change ∀ ℓ' : Expr.Labels G readers (readOrId (S := S) (Q 1) a),
        ∑ ℓ : Expr.Labels G readers (Expr.read (S := S) a), (if readOrIdLab (Q 1) a ℓ = ℓ' then
          Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read a) ℓ else 0) =
        Expr.liftTerm A dim σ P mat Pi readers Θ ρ (readOrId (Q 1) a) ℓ'
      generalize Q 1 = b
      cases b with
      | true =>
        intro ℓ'
        change ∑ ℓ : G × Fin (readers a), (if ℓ.1 = ℓ' then
          Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read a) ℓ else 0) =
          Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.id (S := S) [a]) ℓ'
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (show G from ℓ') (fun b _ hb => Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => absurd h hb)
          (fun h => absurd (Finset.mem_univ _) h)]
        refine (Finset.sum_congr rfl fun i _ => ite_eq_left_iff.mpr fun h => absurd rfl h).trans ?_
        exact liftTerm_read_sum A dim σ P mat Pi readers Θ hΘ ρ a ℓ'
      | false =>
        intro ℓ'
        change ∑ ℓ : Expr.Labels G readers (Expr.read (S := S) a), (if ℓ = ℓ' then
          Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read a) ℓ else 0) =
          Expr.liftTerm A dim σ P mat Pi readers Θ ρ (Expr.read (S := S) a) ℓ'
        exact sum_ite_eq_point _ _ _
  | Q, ρ, _, _, .comp (u := u) (w := w) f g, ℓ' => by
      have ihf := liftTerm_dropReads_sum hΘ (fun i => Q (i + 1)) ρ f
      have ihg := liftTerm_dropReads_sum hΘ (fun i => Q (i + (1 + Expr.arity f))) ρ g
      refine (fiber_sum_triple (fun g0 Z X => Expr.resolve (Pi (nodeTwist σ u w ρ) g0) (compNode A Z X))
        (fun g0 Z X => by
          rw [Expr.compNode_sum, ← resolve_sum]
          exact Finset.sum_congr rfl fun c _ => (resolve_sum _ _).symm)
        (fun g0 z x p q => by rw [dropCompNode_ite, resolve_ite])
        (dropLab (fun i => Q (i + 1)) f) (dropLab (fun i => Q (i + (1 + Expr.arity f))) g)
        (fun c => Expr.liftTerm A dim σ P mat Pi readers Θ ρ g c) (fun b => Expr.liftTerm A dim σ P mat Pi readers Θ ρ f b)
        ℓ'.1 ℓ'.2.1 ℓ'.2.2 _).trans ?_
      rw [ihf, ihg]
      rfl
  | Q, ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, ℓ' => by
      have ihf := liftTerm_dropReads_sum hΘ (fun i => Q (i + 1)) (leftLift σ v' ρ) f
      have ihg := liftTerm_dropReads_sum hΘ (fun i => Q (i + (1 + Expr.arity f))) ρ g
      refine (fiber_sum_triple (fun g0 Z X => Expr.resolve (Pi (nodeTwist σ (u ++ u') (v ++ v') ρ) g0)
          ((tensorNodeAt A (wordPassageAt σ P u (leftLift σ (u ++ u') ρ))
            (wordPassageAt σ P u (leftLift σ u (leftLift σ v' ρ))) X Z).submatrix
            (Equiv.prodCongr (Equiv.refl Λ) (appendEquiv dim v v'))
            (Equiv.prodCongr (Equiv.refl (Λ × Λ)) (appendEquiv dim u u'))))
        (fun g0 Z X => by
          rw [tensorNodeAt_sum, Finset.sum_comm, sum_submatrix_fin, ← resolve_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [sum_submatrix_fin, ← resolve_sum])
        (fun g0 z x p q => by
          rw [dropTensorNodeAt_ite]
          by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, Expr.resolve])
        (dropLab (fun i => Q (i + 1)) f) (dropLab (fun i => Q (i + (1 + Expr.arity f))) g)
        (fun c => Expr.liftTerm A dim σ P mat Pi readers Θ ρ g c)
        (fun b => Expr.liftTerm A dim σ P mat Pi readers Θ (leftLift σ v' ρ) f b)
        ℓ'.1 ℓ'.2.1 ℓ'.2.2 _).trans ?_
      rw [ihf, ihg]
      rfl

end LiftSum

end SymPlGH.Paper.Section14Record
