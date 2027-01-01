module

public import SymPlGH.Evaluation.Odd.Record.SelectedNodes
public import SymPlGH.Evaluation.Odd.Record.TwistRootTerm
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.TermAdjoint
public import SymPlGH.Evaluation.Odd.Record.TwistMembership

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of a term with lifts as the term of the adjoint expression

Lemma 12.7 (the port tests use four occurrences of the node and its mirror; the adjoint of a coupon reads the inverse
stored list with the inverse twist), Theorem 15.20 and Lemma 15.23 (the mirror tree; a slot edge reversed by the new
gap uses its inverse twist), read in the labelled frame of Section 14 (the adjoint of the stored list `α_g A_t` is
`α_(t⁻¹ g⁻¹) A_(t⁻¹)`).

* `RecordDatum.twPart`, `RecordDatum.adj_twPart`: the component of a map on the line of the stored list `α_g B`, read
  through the resolution `(1 ⊗ B)^* Π_g (1 ⊗ B)`; its adjoint is the component of the adjoint on the line of the
  adjoint stored list, `(α_g A_t)^* = α_(t⁻¹ g⁻¹) A_(t⁻¹)`.
* `LiftedLetters.unitL_comp_ite`, `unitL_tensor_ite`, `unitL_id_ite`, `unitL_read_ite`, `unitL_coupon`: the value at the
  unit of a term with lifts at any labels: a composite is the product of the values of its maps when its label is the
  consistent one and zero otherwise, a tensor product the tensor rule at two lifts, an identity `1` at the list `1`,
  a reader its reader at the list `1`, a coupon the component of its completion at its label.
* `RecordDatum.act_mul`, `act_one_right`, `act_inv`, `one_act`, `act_act`, `act_injective`, `act_reversed_iff`: the
  twists act on the lists by automorphisms, and the label condition of a reversed composite.
* `LiftMirrors`, `LiftMirrors.adjE`, `LiftMirrors.adjLM`: mirror coupons, the adjoint expression (coupons mirrored,
  composites reversed, `f ⊗ g` replaced by `(f† ⊗ 1) ; (1 ⊗ g†)`) and its labels.
* `tensorConjVal`, `RecordDatum.adj_tensorConjVal`: the tensor rule at two lifts on values at the unit, and its
  adjoint with unitary passages.
* `LiftedLetters.unitL_adjE`: **the value at the unit of the adjoint expression, at the copied labels with every edge
  reversed at its twist, is the adjoint of the value of the expression**, at every right lift.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-! ## Components on the lines of stored lists -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

/-- **The component of a map on the line of the stored list `α_g B`**: the resolution `(1 ⊗ B)^* Π_g (1 ⊗ B)` on its
reference edge, read at the unit. -/
def twPart (B : Matrix R.Reg R.Reg L.K) (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    Matrix (R.Reg × V) (R.Reg × Y) L.K :=
  atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution B g) (leftExtend (R.regAlgebra laws) X))

omit [Fintype V] [DecidableEq V] in
/-- The twisted part is additive over finite sums. -/
theorem twPart_sum {ι : Type} [Fintype ι] (B : Matrix R.Reg R.Reg L.K) (g : R.Perms)
    (X : ι → Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    twPart laws B g (∑ i, X i) = ∑ i, twPart laws B g (X i) := by
  unfold twPart
  rw [Expr.leftExtend_sum, Expr.resolve_sum, atUnit_sum]

omit [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] in
include laws in
/-- The resolutions read through a unitary `B` sum to the identity. -/
theorem sum_conjResolution {B : Matrix R.Reg R.Reg L.K} (hB : R.adj B * B = 1) :
    ∑ g, R.conjResolution B g = 1 := by
  have hres : ∑ g, R.resolution g = 1 := laws.pi_complete
  unfold conjResolution
  rw [← Finset.sum_mul, ← Finset.mul_sum, hres, Matrix.mul_one, R.adj_one_kronecker, ← mul_kronecker_mul,
    Matrix.one_mul, hB, Matrix.one_kronecker_one]

omit [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] in
include laws in
/-- **The slot action is faithful**: the coisometries `π_g` of distinct lists have orthogonal ranges, and the regular
algebra is not zero (its unit is read as `1`). -/
theorem slotAction_injective : Function.Injective R.slotAction := by
  intro g h e
  have hpi : R.pi g = R.pi h := by
    ext i ab
    simp only [RecordDatum.pi, Matrix.of_apply, e]
  have hgg := laws.pi_orth g g
  have hgh := laws.pi_orth g h
  rw [hpi] at hgh
  have hhh := laws.pi_orth h h
  rw [hpi] at hgg
  by_contra hne
  simp only [hne, ↓reduceIte] at hgh
  simp only [↓reduceIte] at hhh
  have hone : (1 : Matrix R.Reg R.Reg L.K) = 0 := hhh.symm.trans hgh
  have h1 : ∑ i, R.reading i * R.unit i ≠ 0 := by
    rw [laws.reading_unit]
    exact one_ne_zero
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have := congrFun (congrFun hone i) i
  simp at this

omit [Fintype V] [DecidableEq V] in
/-- **The components of a map on the lines of the stored lists `α_g B` sum to the map.** -/
theorem sum_twPart {B : Matrix R.Reg R.Reg L.K} (hB : R.adj B * B = 1) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    ∑ g, twPart laws B g X = X := by
  unfold twPart
  rw [← atUnit_sum, Expr.sum_resolve (R.conjResolution B) (sum_conjResolution laws hB), atUnit_leftExtend]

/-- **The component on the line of `α_g B` is twisted by `α_g B`.** -/
theorem twistedBy_twPart {B : Matrix R.Reg R.Reg L.K} (hBm : B * R.mul = R.mul * (B ⊗ₖ B)) (g : R.Perms)
    (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.TwistedBy laws (R.slotAction g * B) (twPart laws B g X) :=
  R.twistedLeft_resolveConj laws hBm g (leftLinear_leftExtend laws _)

/-- **A map twisted by `α_j B` is its own component at `j`, and has no other component.** -/
theorem twPart_of_twistedBy {B : Matrix R.Reg R.Reg L.K} (hB : B * R.adj B = 1) {j : R.Perms}
    {U : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hU : R.TwistedBy laws (R.slotAction j * B) U) (k : R.Perms) :
    twPart laws B k U = if j = k then U else 0 :=
  R.atUnit_resolve_twistedBy hB hU k

variable {H : Type} [Group H] {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

include laws in
/-- The slot permutation `act t⁻¹ (·)⁻¹` is a bijection. -/
theorem act_inv_injective (hA : TwistLaws R A act) (t : H) : Function.Injective fun g : R.Perms => act t⁻¹ g⁻¹ := by
  intro g h e
  have hg := adj_storedList laws hA g t
  have hh := adj_storedList laws hA h t
  simp only at e
  rw [← e] at hh
  have hst : storedList R A g t = storedList R A h t := by
    rw [← R.adj_adj laws (storedList R A g t), ← R.adj_adj laws (storedList R A h t), hg, hh]
  unfold storedList at hst
  have hu : A t * R.adj (A t) = 1 := hA.mul_adj t
  have hs : R.slotAction g = R.slotAction h := by
    calc R.slotAction g = R.slotAction g * A t * R.adj (A t) := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
      _ = R.slotAction h * A t * R.adj (A t) := by rw [hst]
      _ = R.slotAction h := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  exact slotAction_injective laws hs

/-- **The adjoint of the component on the line of `α_g A_t` is the component of the adjoint on the line of the
adjoint stored list** `α_(t⁻¹ g⁻¹) A_(t⁻¹)` (Lemma 13.27: the cap pairs inverse lists). -/
theorem adj_twPart (hA : TwistLaws R A act) (t : H) (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    R.adj (twPart laws (A t) g X) = twPart laws (A t⁻¹) (act t⁻¹ g⁻¹) (R.adj X) := by
  conv_rhs => rw [← sum_twPart laws (hA.adj_mul t) X, adj_sum, twPart_sum]
  have hcomp : ∀ h : R.Perms, twPart laws (A t⁻¹) (act t⁻¹ g⁻¹) (R.adj (twPart laws (A t) h X)) =
      if h = g then R.adj (twPart laws (A t) g X) else 0 := by
    intro h
    have hT := (twistedBy_twPart laws (hA.mul_hom t) h X).adj laws (storedList_mulHom laws hA h t)
      (storedList_adj_mul laws hA h t)
    change R.TwistedBy laws (R.adj (storedList R A h t)) _ at hT
    rw [adj_storedList laws hA h t] at hT
    rw [twPart_of_twistedBy laws (hA.mul_adj t⁻¹) hT]
    by_cases hh : h = g
    · subst hh
      simp
    · have hne : act t⁻¹ h⁻¹ ≠ act t⁻¹ g⁻¹ := fun e => hh (act_inv_injective laws hA t e)
      simp [hne, hh]
  simp only [hcomp, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end RecordDatum

/-! ## The value at the unit of a term with lifts at any labels -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The value of a composite with lifts** at any labels: the product of the values of its maps when its label is the
consistent one, `top g · act t_g (top f)`, and zero otherwise. -/
theorem unitL_comp_ite (hA : TwistLaws R A act) (ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f) (ℓg : Expr.Labels R.Perms readers g) :
    T.unitL laws mat A readers hreaders ρ (Expr.comp f g) (k, ℓf, ℓg) =
      if Expr.top g ℓg * act (nodeTwist T.σ v w ρ) (Expr.top f ℓf) = k then
        T.unitL laws mat A readers hreaders ρ g ℓg * T.unitL laws mat A readers hreaders ρ f ℓf else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (A (nodeTwist T.σ u w ρ)) k)
    (compNode (R.regAlgebra laws)
      (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers
        (T.liftedReader readers hreaders) ρ g ℓg)
      (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g) readers
        (T.liftedReader readers hreaders) ρ f ℓf))) = _
  rw [R.compNode_liftTerm_eq laws T.dim T.σ (T.passage laws) mat A readers (T.liftedReader readers hreaders) ρ g ℓg
    f ℓf]
  exact R.atUnit_resolve_twistedBy (hA.mul_adj _)
    (R.liftComp_twistedBy laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders) hA.mul
      hA.mul_hom hA.slotAction ρ f g ℓf ℓg) k

/-- **The value of a tensor product with lifts** at any labels: the tensor rule at two lifts when its label is the
consistent one, `top f · act t_f (top g)`, and zero otherwise. -/
theorem unitL_tensor_ite (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v u' v' : List (Fin n)}
    (f : Expr S u v) (g : Expr S u' v') (k : R.Perms) (ℓf : Expr.Labels R.Perms readers f)
    (ℓg : Expr.Labels R.Perms readers g) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) (k, ℓf, ℓg) =
      if Expr.top f ℓf * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓg) = k then
        (tensorConjAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
          (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
          (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
            readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf)
          (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
            readers (T.liftedReader readers hreaders) ρ g ℓg)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u')) else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (A (nodeTwist T.σ (u ++ u') (v ++ v') ρ)) k)
    ((tensorNodeAt (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf)
        (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (fun t g => R.conjResolution (A t) g)
          readers (T.liftedReader readers hreaders) ρ g ℓg)).submatrix
      (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v'))
      (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv T.dim u u')))) = _
  rw [tensorNodeAt, R.leftExtend_submatrix laws]
  exact R.atUnit_resolve_twistedBy (hA.mul_adj _)
    (R.liftTensor_twistedBy laws T.dim T.σ (T.passage laws) mat A act readers (T.liftedReader readers hreaders)
      hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
      (fun w b d g => wordPassageAt_twist hT hA w b d g) ρ f g ℓf ℓg) k

/-- **The value of an identity with lifts** at any label: `1` at the list `1`, zero otherwise. -/
theorem unitL_id_ite (hA : TwistLaws R A act) (ρ : H) (w : List (Fin n)) (g : R.Perms) :
    T.unitL laws mat A readers hreaders ρ (Expr.id (S := S) w) g = if 1 = g then 1 else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (A (nodeTwist T.σ w w ρ)) g)
    (leftExtend (R.regAlgebra laws) (conjugate (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ))
      (wordPassageAt T.σ (T.passage laws) w (leftLift T.σ w ρ)) 1))) = _
  rw [conjugate_one, nodeTwist_self, hA.one]
  exact R.atUnit_resolve_twistedBy (B := 1) (by rw [R.adj_one_reg, Matrix.mul_one])
    (by
      rw [laws.slotAction_one, Matrix.one_mul]
      exact twistedBy_one fun x => by rw [Matrix.mul_one, Matrix.one_mul]) g

/-- **The value of a reader with lifts** at any labels: its reader at its lift at the list `1`, zero otherwise. -/
theorem unitL_read_ite (hA : TwistLaws R A act) (ρ : H) (a : Fin n) (ℓ : R.Perms × Fin (readers a)) :
    T.unitL laws mat A readers hreaders ρ (Expr.read (S := S) a) ℓ =
      if 1 = ℓ.1 then T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a ℓ.2 else 0 := by
  change atUnit (R.regAlgebra laws) (Expr.resolve (R.conjResolution (A (nodeTwist T.σ [a] [a] ρ)) ℓ.1)
    (leftExtend (R.regAlgebra laws) (T.liftedReader readers hreaders (leftLift T.σ [a] ρ) a ℓ.2))) = _
  rw [nodeTwist_self, hA.one]
  exact R.atUnit_resolve_twistedBy (B := 1) (by rw [R.adj_one_reg, Matrix.mul_one])
    (by rw [laws.slotAction_one, Matrix.one_mul]; exact T.twistedBy_liftedReader laws readers hreaders _ a ℓ.2) ℓ.1

/-- **The value of a coupon with lifts**: the component of its completion through the passages of its words at their
lifts, on the line of its label at the twist of its node. -/
theorem unitL_coupon (ρ : H) (k : Fin S.coupons) (g : R.Perms) :
    T.unitL laws mat A readers hreaders ρ (Expr.coupon k) g =
      twPart laws (A (nodeTwist T.σ (S.input k) (S.output k) ρ)) g
        (conjugate (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ))
          (wordPassageAt T.σ (T.passage laws) (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k)) :=
  rfl

end LiftedLetters

/-! ## The slot permutations moved by the twists -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {H : Type} [Group H]
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- The slot action of a moved list is the conjugate by the twist. -/
theorem act_slotAction (hA : TwistLaws R A act) (t : H) (g : R.Perms) :
    R.slotAction (act t g) = A t * R.slotAction g * R.adj (A t) := by
  rw [hA.slotAction t g, Matrix.mul_assoc, hA.mul_adj, Matrix.mul_one]

include laws in
/-- **A twist moves the lists by a homomorphism.** -/
theorem act_mul (hA : TwistLaws R A act) (t : H) (g h : R.Perms) : act t (g * h) = act t g * act t h := by
  apply slotAction_injective laws
  rw [laws.slotAction_mul, act_slotAction hA, act_slotAction hA, act_slotAction hA, laws.slotAction_mul]
  have hu : R.adj (A t) * A t = 1 := hA.adj_mul t
  calc A t * (R.slotAction g * R.slotAction h) * R.adj (A t)
      = A t * R.slotAction g * (R.adj (A t) * A t) * R.slotAction h * R.adj (A t) := by
        rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

include laws in
/-- Under twist laws, every twist fixes the identity permutation. -/
theorem act_one_right (hA : TwistLaws R A act) (t : H) : act t 1 = 1 := by
  apply slotAction_injective laws
  rw [act_slotAction hA, laws.slotAction_one, Matrix.mul_one, hA.mul_adj]

include laws in
/-- Under twist laws, a twist commutes with inversion. -/
theorem act_inv (hA : TwistLaws R A act) (t : H) (g : R.Perms) : act t g⁻¹ = (act t g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← act_mul laws hA, inv_mul_cancel, act_one_right laws hA]

include laws in
/-- The trivial twist keeps the lists. -/
theorem one_act (hA : TwistLaws R A act) (g : R.Perms) : act 1 g = g := by
  apply slotAction_injective laws
  rw [act_slotAction hA, hA.one, Matrix.one_mul, R.adj_one_reg, Matrix.mul_one]

include laws in
/-- **The twists act on the lists.** -/
theorem act_act (hA : TwistLaws R A act) (t t' : H) (g : R.Perms) : act t (act t' g) = act (t * t') g := by
  apply slotAction_injective laws
  rw [act_slotAction hA, act_slotAction hA, act_slotAction hA, hA.mul, R.adj_mul]
  simp only [Matrix.mul_assoc]

variable {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]


end RecordDatum

/-! ## Mirror coupons and the adjoint expression -/

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **One coupon retyped along equalities of its words.** -/
def couponCast (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v) : Expr S u v :=
  hv ▸ hu ▸ Expr.coupon k

/-- The label of a retyped coupon. -/
def couponCastLabel (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v) (g : G) :
    Labels G readers (couponCast k hu hv) := by
  subst hu hv
  exact g

/-- The top label of a cast coupon labelled by `g` is `g`. -/
theorem top_couponCastLabel (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v)
    (g : G) : Expr.top (couponCast k hu hv) (couponCastLabel (readers := readers) k hu hv g) = g := by
  subst hu hv
  rfl

/-- A cast coupon has one label. -/
theorem arity_couponCast (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u) (hv : S.output k = v) :
    arity (couponCast k hu hv) = 1 := by
  subst hu hv
  rfl

end Expr

variable {L : ExactFieldPresentation}

/-- **Mirror coupons** (Lemma 12.7: the adjoint of a coupon reads the inverse stored list with the inverse twist;
reflection takes the adjoint, Section 13): for the coupons `k` with `good k`, a coupon on the reversed words whose
matrix is the adjoint of that of `k`. -/
structure LiftMirrors (R : RecordDatum L) {n : ℕ} (dim : Fin n → ℕ) (S : CouponSignature n)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K) where
  good : Fin S.coupons → Prop
  mir : ∀ k, good k → Fin S.coupons
  input_mir : ∀ k hk, S.input (mir k hk) = S.output k
  output_mir : ∀ k hk, S.output (mir k hk) = S.input k
  mat_mir : ∀ k hk, HEq (mat (mir k hk)) (R.adj (mat k))

namespace LiftMirrors

variable {R : RecordDatum L} {n : ℕ} {dim : Fin n → ℕ} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K} (M : LiftMirrors R dim S mat)

/-- The expressions all of whose coupons have mirrors. -/
def Good : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon k => M.good k
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Good f ∧ Good g
  | _, _, .tensor f g => Good f ∧ Good g

/-- **The adjoint expression**: every coupon replaced by its mirror, composites reversed, a tensor product `f ⊗ g`
replaced by `(f† ⊗ 1) ; (1 ⊗ g†)`. -/
def adjE : ∀ {u v : List (Fin n)} (e : Expr S u v), M.Good e → Expr S v u
  | _, _, .coupon k, h => Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h)
  | _, _, .id w, _ => .id w
  | _, _, .read a, _ => .read a
  | _, _, .comp f g, h => .comp (adjE g h.2) (adjE f h.1)
  | _, _, .tensor (u := u) (v' := v') f g, h => .comp (.tensor (adjE f h.1) (.id v')) (.tensor (.id u) (adjE g h.2))

/-- **The labels of the adjoint expression before its edges are reversed**: every label copied, the two new tensor
nodes labelled by the labels at the roots of the factors, the new identities by `1`. Reversing every edge at its twist
(`Expr.twInvAt` with every node masked) gives the adjoint labels. -/
def adjLM {readers : Fin n → ℕ} {G : Type} [One G] : ∀ {u v : List (Fin n)} (e : Expr S u v) (h : M.Good e),
    Expr.Labels G readers e → Expr.Labels G readers (M.adjE e h)
  | _, _, .coupon k, h, g => Expr.couponCastLabel (M.mir k h) (M.input_mir k h) (M.output_mir k h) g
  | _, _, .id _, _, g => show G from g
  | _, _, .read _, _, ℓ => ℓ
  | _, _, .comp f g, h, ℓ => (ℓ.1, adjLM g h.2 ℓ.2.2, adjLM f h.1 ℓ.2.1)
  | _, _, .tensor f g, h, ℓ => (ℓ.1, (Expr.top f ℓ.2.1, adjLM f h.1 ℓ.2.1, (1 : G)),
      (Expr.top g ℓ.2.2, (1 : G), adjLM g h.2 ℓ.2.2))

end LiftMirrors

/-! ## The adjoint of the tensor rule at two lifts -/

section TensorAdjoint

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

/-- **The tensor rule at two lifts on values at the unit**: the left word passed forward by `PF`, the second map
applied, the left word passed back by `PB` and the first map applied. -/
def tensorConjVal (PF PB : RefPassage Λ Y 𝕜) (z : Matrix (Λ × V) (Λ × Y) 𝕜) (x : Matrix (Λ × V') (Λ × Y') 𝕜) :
    Matrix (Λ × (V × V')) (Λ × (Y × Y')) 𝕜 :=
  Matrix.of fun p q => ∑ y₁, ∑ s, ∑ s₂, (z * PB.cinv) (p.1, p.2.1) (y₁, s₂) * x (s₂, p.2.2) (s, q.2.2) *
    PF.c (y₁, s) (q.1, q.2.1)

omit [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] [Fintype V'] [DecidableEq V'] in
/-- The conjugated tensor at the unit is the conjugated tensor value of the two maps placed at the unit. -/
theorem tensorConjAt_eq_val (A : RegAlgebra Λ 𝕜) (PF PB : RefPassage Λ Y 𝕜) (Z : Matrix (Λ × V) ((Λ × Λ) × Y) 𝕜)
    (X : Matrix (Λ × V') ((Λ × Λ) × Y') 𝕜) :
    tensorConjAt A PF PB Z X = tensorConjVal PF PB (atUnit A Z) (atUnit A X) :=
  rfl

omit [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype V'] in
/-- With the identity on the right and one passage, the tensor rule is the extension by the identity. -/
theorem tensorConjVal_one_right (Q : RefPassage Λ V 𝕜) (z : Matrix (Λ × Y) (Λ × V) 𝕜) :
    tensorConjVal Q Q z (1 : Matrix (Λ × V') (Λ × V') 𝕜) =
      Matrix.of fun p q => if p.2.2 = q.2.2 then z (p.1, p.2.1) (q.1, q.2.1) else 0 := by
  ext p q
  simp only [tensorConjVal, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  have h : ∀ y₁ s, ∑ s₂, (z * Q.cinv) (p.1, p.2.1) (y₁, s₂) * (if s₂ = s ∧ p.2.2 = q.2.2 then (1 : 𝕜) else 0) *
      Q.c (y₁, s) (q.1, q.2.1) =
      if p.2.2 = q.2.2 then (z * Q.cinv) (p.1, p.2.1) (y₁, s) * Q.c (y₁, s) (q.1, q.2.1) else 0 := by
    intro y₁ s
    by_cases hv : p.2.2 = q.2.2
    · simp only [hv, and_true]
      rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ s) h)]
      simp
    · simp [hv]
  simp only [h]
  by_cases hv : p.2.2 = q.2.2
  · simp only [hv, ↓reduceIte]
    have e : ∑ y₁, ∑ s, (z * Q.cinv) (p.1, p.2.1) (y₁, s) * Q.c (y₁, s) (q.1, q.2.1) =
        (z * Q.cinv * Q.c) (p.1, p.2.1) (q.1, q.2.1) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [e, Matrix.mul_assoc, Q.cinv_c, Matrix.mul_one]
  · simp [hv]

end TensorAdjoint

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
  [Fintype V'] [DecidableEq V']

omit [Fintype Y'] [DecidableEq Y'] in
include laws in
/-- **The adjoint of the tensor rule at two lifts** (the untyped `(X_f ⊗ I)(c^{-1}(I ⊗ X_g)c)` at two lifts): with
unitary passages, the adjoint of the rule with forward passage `PF` and back passage `PB` is the rule with the
passages exchanged, the identity on the left and the adjoint of the second map, after the extension of the adjoint
of the first map by the identity. -/
theorem adj_tensorConjVal {PF PB : RefPassage R.Reg Y L.K} (hF : PF.cinv = R.adj PF.c) (hB : PB.cinv = R.adj PB.c)
    (Q : RefPassage R.Reg V L.K) (z : Matrix (R.Reg × V) (R.Reg × Y) L.K)
    (x : Matrix (R.Reg × V') (R.Reg × Y') L.K) :
    tensorConjVal PB PF (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (R.adj x) *
        tensorConjVal Q Q (R.adj z) (1 : Matrix (R.Reg × V') (R.Reg × V') L.K) =
      R.adj (tensorConjVal PF PB z x) := by
  rw [tensorConjVal_one_right]
  have hBc : R.adj PB.cinv = PB.c := by rw [hB, R.adj_adj laws]
  have hFc : R.adj PF.c = PF.cinv := hF.symm
  ext p q
  -- the product
  have lhs : (tensorConjVal PB PF (1 : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (R.adj x) *
      Matrix.of fun (p : R.Reg × (Y × V')) (q : R.Reg × (V × V')) =>
        if p.2.2 = q.2.2 then R.adj z (p.1, p.2.1) (q.1, q.2.1) else 0) p q =
      ∑ y₁, ∑ s, ∑ s₂, PF.cinv (p.1, p.2.1) (y₁, s₂) * R.adj x (s₂, p.2.2) (s, q.2.2) *
        (PB.c * R.adj z) (y₁, s) (q.1, q.2.1) := by
    have key : ∀ F : R.Reg → Y → Y → R.Reg → R.Reg → L.K,
        (∑ m₁, ∑ m₂, ∑ y₁, ∑ s, ∑ s₂, F m₁ m₂ y₁ s s₂) = ∑ y₁, ∑ s, ∑ s₂, ∑ m₁, ∑ m₂, F m₁ m₂ y₁ s s₂ := by
      intro F
      calc (∑ m₁, ∑ m₂, ∑ y₁, ∑ s, ∑ s₂, F m₁ m₂ y₁ s s₂)
          = ∑ m : R.Reg × Y, ∑ t : Y × R.Reg × R.Reg, F m.1 m.2 t.1 t.2.1 t.2.2 := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ t : Y × R.Reg × R.Reg, ∑ m : R.Reg × Y, F m.1 m.2 t.1 t.2.1 t.2.2 := Finset.sum_comm
        _ = _ := by simp only [Fintype.sum_prod_type]
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, tensorConjVal, Matrix.one_mul, Finset.sum_mul]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
    rw [key]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s₂ _ =>
      Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    ring
  rw [lhs]
  -- the adjoint
  have rhs : R.adj (tensorConjVal PF PB z x) p q =
      ∑ y₁, ∑ s, ∑ s₂, R.adj PF.c (p.1, p.2.1) (y₁, s) * R.adj x (s, p.2.2) (s₂, q.2.2) *
        R.adj (z * PB.cinv) (y₁, s₂) (q.1, q.2.1) := by
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, tensorConjVal, Matrix.of_apply,
      map_sum, map_mul]
    refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s₂ _ => ?_
    ring
  rw [rhs, hFc, R.adj_mul, hBc]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]

include laws in
/-- A twist moves the lists bijectively. -/
theorem act_injective {H : Type} [Group H] {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
    (hA : TwistLaws R A act) (t : H) : Function.Injective (act t) := by
  intro g h e
  have hg := act_act laws hA t⁻¹ t g
  have hh := act_act laws hA t⁻¹ t h
  rw [inv_mul_cancel, one_act laws hA] at hg hh
  rw [← hg, ← hh, e]

include laws in
/-- **The label condition of a reversed composite** (Section 14): with the edges of the reversed composite reversed
at their twists, its label is consistent exactly when that of the composite is. -/
theorem act_reversed_iff {H : Type} [Group H] {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
    (hA : TwistLaws R A act) (a b : H) (x y k : R.Perms) :
    act a x⁻¹ * act a (act b y⁻¹) = act (a * b) k⁻¹ ↔ y * act b⁻¹ x = k := by
  have h1 : act a x⁻¹ = act (a * b) (act b⁻¹ x⁻¹) := by rw [act_act laws hA, mul_inv_cancel_right]
  have h2 : act a (act b y⁻¹) = act (a * b) y⁻¹ := act_act laws hA a b y⁻¹
  rw [h1, h2, ← act_mul laws hA]
  constructor
  · intro e
    have e' := act_injective laws hA (a * b) e
    rw [act_inv laws hA, ← _root_.mul_inv_rev] at e'
    exact inv_injective e'
  · intro e
    subst e
    rw [_root_.mul_inv_rev, act_inv laws hA]

end RecordDatum

/-! ## The adjoint of a term with lifts -/

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- Inverting the twist of the label of a cast coupon inverts the twist of its node, when the mark is set. -/
theorem twInvAt_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (m : ℕ → Bool) (g : R.Perms) :
    Expr.twInvAt T.σ act ρ (Expr.couponCast k hu hv) m (Expr.couponCastLabel (readers := readers) k hu hv g) =
      Expr.couponCastLabel k hu hv (Expr.twInvIf (act (nodeTwist T.σ u v ρ)) (m 0) g) := by
  subst hu hv
  rfl

/-- The unit reading of a cast coupon at a right lift is the twisted part of its matrix conjugated by the word
passages of its input and output. -/
theorem unitL_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (g : R.Perms) (N : Matrix (WordIdx T.dim v) (WordIdx T.dim u) L.K) (hN : HEq (mat k) N) :
    T.unitL laws mat A readers hreaders ρ (Expr.couponCast k hu hv) (Expr.couponCastLabel k hu hv g) =
      twPart laws (A (nodeTwist T.σ u v ρ)) g
        (conjugate (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
          (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) N) := by
  subst hu hv
  cases hN
  rfl

/-- The readers of the typed letters are self-adjoint. -/
theorem adj_liftedReader (lw : R.Laws) (l : H) (a : Fin n) (i : Fin (readers a)) :
    R.adj (T.liftedReader readers hreaders l a i) = T.liftedReader readers hreaders l a i := by
  unfold liftedReader
  rw [RecordDatum.adj_submatrix, R.adj_wordReader lw]

variable (M : LiftMirrors R T.dim S mat)

/-- **The label at the root of the adjoint expression** with its edges reversed: the label at the root reversed at the
twist of the reversed node. -/
theorem top_adjE (ρ : H) : ∀ {u v : List (Fin n)} (e : Expr S u v) (h : M.Good e) (ℓ : Expr.Labels R.Perms readers e),
    Expr.top (M.adjE e h) (Expr.twInvAt T.σ act ρ (M.adjE e h) (fun _ => true) (M.adjLM e h ℓ)) =
      act (nodeTwist T.σ v u ρ) (Expr.top e ℓ)⁻¹
  | _, _, .coupon k, h, g => by
      change Expr.top (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h))
        (Expr.twInvAt T.σ act ρ (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h)) (fun _ => true)
          (Expr.couponCastLabel (M.mir k h) (M.input_mir k h) (M.output_mir k h) g)) = _
      rw [twInvAt_couponCast, Expr.top_couponCastLabel]
      rfl
  | _, _, .id _, _, _ => rfl
  | _, _, .read _, _, _ => rfl
  | _, _, .comp _ _, _, _ => rfl
  | _, _, .tensor _ _, _, _ => rfl

/-- **The adjoint of a term with lifts is the term of the adjoint expression** (Lemmas 12.7 and 15.23, Theorem 15.20
in the labelled
frame of Section 14): at every right lift, the value at the unit of the adjoint expression at the
copied labels with every edge reversed at its twist (`Expr.twInvAt` with every node masked) is the adjoint of the
value
at the unit of the expression. The mirror of a coupon of twist `t` at the list `g` reads `α_(t⁻¹ g⁻¹) A_(t⁻¹)`, the
adjoint stored list; a composite is reversed; a tensor product `f ⊗ g` becomes `(f† ⊗ 1) ; (1 ⊗ g†)`, whose second
factor passes the left word forward at the back lift of `f ⊗ g` and back at its forward lift. -/
theorem unitL_adjE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : M.Good e) (ℓ : Expr.Labels R.Perms readers e),
      T.unitL laws mat A readers hreaders ρ (M.adjE e h)
          (Expr.twInvAt T.σ act ρ (M.adjE e h) (fun _ => true) (M.adjLM e h ℓ)) =
        R.adj (T.unitL laws mat A readers hreaders ρ e ℓ)
  | ρ, _, _, .coupon k, h, g => by
      change T.unitL laws mat A readers hreaders ρ (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h))
        (Expr.twInvAt T.σ act ρ (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h)) (fun _ => true)
          (Expr.couponCastLabel (M.mir k h) (M.input_mir k h) (M.output_mir k h) g)) = _
      rw [twInvAt_couponCast, T.unitL_couponCast ρ (M.mir k h) (M.input_mir k h) (M.output_mir k h) _
        (R.adj (mat k)) (M.mat_mir k h), unitL_coupon, adj_twPart laws hA,
        adj_conjugate_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _) (T.wordPassageAt_cinv_eq_adj laws _ _),
        nodeTwist_swap]
      rfl
  | ρ, _, _, .id w, _, g => by
      change T.unitL laws mat A readers hreaders ρ (Expr.id w)
        (Expr.twInvIf (act (nodeTwist T.σ w w ρ)) true g) = _
      rw [T.unitL_id_ite hA, T.unitL_id_ite hA, RecordDatum.adj_ite_zero, R.adj_one]
      simp only [Expr.twInvIf, ↓reduceIte, nodeTwist_self, one_act laws hA]
      by_cases hg : (1 : R.Perms) = g
      · subst hg
        simp
      · have hg' : (1 : R.Perms) ≠ g⁻¹ := fun e => hg (by rw [← inv_inv g, ← e, inv_one])
        simp [hg, hg']
  | ρ, _, _, .read a, _, ℓ => by
      change T.unitL laws mat A readers hreaders ρ (Expr.read a)
        (Expr.twInvIf (act (nodeTwist T.σ [a] [a] ρ)) true ℓ.1, ℓ.2) = _
      rw [T.unitL_read_ite hA, T.unitL_read_ite hA, RecordDatum.adj_ite_zero, T.adj_liftedReader laws]
      simp only [Expr.twInvIf, ↓reduceIte, nodeTwist_self, one_act laws hA]
      by_cases hg : (1 : R.Perms) = ℓ.1
      · rw [← hg]
        simp
      · have hg' : (1 : R.Perms) ≠ ℓ.1⁻¹ := fun e => hg (by rw [← inv_inv ℓ.1, ← e, inv_one])
        simp [hg, hg']
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, h, ℓ => by
      change T.unitL laws mat A readers hreaders ρ (Expr.comp (M.adjE g h.2) (M.adjE f h.1))
        (Expr.twInvIf (act (nodeTwist T.σ w u ρ)) true ℓ.1,
          Expr.twInvAt T.σ act ρ (M.adjE g h.2) (fun _ => true) (M.adjLM g h.2 ℓ.2.2),
          Expr.twInvAt T.σ act ρ (M.adjE f h.1) (fun _ => true) (M.adjLM f h.1 ℓ.2.1)) = _
      rw [T.unitL_comp_ite hA, unitL_adjE hA hT ρ f h.1 ℓ.2.1, unitL_adjE hA hT ρ g h.2 ℓ.2.2,
        T.top_adjE M ρ f h.1 ℓ.2.1, T.top_adjE M ρ g h.2 ℓ.2.2, T.unitL_comp_ite hA, RecordDatum.adj_ite_zero,
        R.adj_mul]
      have hc : nodeTwist T.σ w u ρ = nodeTwist T.σ v u ρ * nodeTwist T.σ w v ρ := nodeTwist_comp T.σ w v u ρ
      have hb : nodeTwist T.σ v w ρ = (nodeTwist T.σ w v ρ)⁻¹ := nodeTwist_swap T.σ w v ρ
      simp only [Expr.twInvIf, ↓reduceIte, hc, act_reversed_iff laws hA, hb]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ => by
      change T.unitL laws mat A readers hreaders ρ
          (Expr.comp (Expr.tensor (M.adjE f h.1) (Expr.id v')) (Expr.tensor (Expr.id u) (M.adjE g h.2)))
          (Expr.twInvIf (act (nodeTwist T.σ (v ++ v') (u ++ u') ρ)) true ℓ.1,
            (Expr.twInvIf (act (nodeTwist T.σ (v ++ v') (u ++ v') ρ)) true (Expr.top f ℓ.2.1),
              Expr.twInvAt T.σ act (leftLift T.σ v' ρ) (M.adjE f h.1) (fun _ => true) (M.adjLM f h.1 ℓ.2.1),
              Expr.twInvIf (act (nodeTwist T.σ v' v' ρ)) true (1 : R.Perms)),
            (Expr.twInvIf (act (nodeTwist T.σ (u ++ v') (u ++ u') ρ)) true (Expr.top g ℓ.2.2),
              Expr.twInvIf (act (nodeTwist T.σ u u (leftLift T.σ u' ρ))) true (1 : R.Perms),
              Expr.twInvAt T.σ act ρ (M.adjE g h.2) (fun _ => true) (M.adjLM g h.2 ℓ.2.2))) = _
      simp only [Expr.twInvIf, ↓reduceIte, nodeTwist_self, one_act laws hA, inv_one]
      have ht1 : nodeTwist T.σ (v ++ v') (u ++ v') ρ = nodeTwist T.σ v u (leftLift T.σ v' ρ) := by
        rw [nodeTwist_tensor, nodeTwist_self, mul_one]
      have ht2 : nodeTwist T.σ (u ++ v') (u ++ u') ρ = nodeTwist T.σ v' u' ρ := by
        rw [nodeTwist_tensor, nodeTwist_self, one_mul]
      have htc : nodeTwist T.σ (v ++ v') (u ++ u') ρ =
          nodeTwist T.σ (u ++ v') (u ++ u') ρ * nodeTwist T.σ (v ++ v') (u ++ v') ρ :=
        nodeTwist_comp T.σ (v ++ v') (u ++ v') (u ++ u') ρ
      -- the first factor `f† ⊗ 1`
      have e1 : T.unitL laws mat A readers hreaders ρ (Expr.tensor (M.adjE f h.1) (Expr.id v'))
          (act (nodeTwist T.σ (v ++ v') (u ++ v') ρ) (Expr.top f ℓ.2.1)⁻¹,
            Expr.twInvAt T.σ act (leftLift T.σ v' ρ) (M.adjE f h.1) (fun _ => true) (M.adjLM f h.1 ℓ.2.1),
            (1 : R.Perms)) =
          (tensorConjVal (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
            (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
            (R.adj (T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1))
            (1 : Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim v') L.K)).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u v'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim v v')) := by
        rw [T.unitL_tensor_ite hA hT, T.top_adjE M (leftLift T.σ v' ρ) f h.1 ℓ.2.1]
        have hcond : act (nodeTwist T.σ v u (leftLift T.σ v' ρ)) (Expr.top f ℓ.2.1)⁻¹ *
            act (nodeTwist T.σ v u (leftLift T.σ v' ρ))
              (Expr.top (S := S) (readers := readers) (Expr.id v') (1 : R.Perms)) =
            act (nodeTwist T.σ (v ++ v') (u ++ v') ρ) (Expr.top f ℓ.2.1)⁻¹ := by
          change _ * act _ 1 = _
          rw [act_one_right laws hA, mul_one, ht1]
        rw [ite_eq_left hcond, tensorConjAt_eq_val]
        change (tensorConjVal _ _ (T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) (M.adjE f h.1)
            (Expr.twInvAt T.σ act (leftLift T.σ v' ρ) (M.adjE f h.1) (fun _ => true) (M.adjLM f h.1 ℓ.2.1)))
          (T.unitL laws mat A readers hreaders ρ (Expr.id v') (1 : R.Perms))).submatrix _ _ = _
        rw [unitL_adjE hA hT (leftLift T.σ v' ρ) f h.1 ℓ.2.1, T.unitL_id_ite hA, ite_eq_left rfl, leftLift_append]
      -- the second factor `1 ⊗ g†`
      have e2 : T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id u) (M.adjE g h.2))
          (act (nodeTwist T.σ (u ++ v') (u ++ u') ρ) (Expr.top g ℓ.2.2)⁻¹, (1 : R.Perms),
            Expr.twInvAt T.σ act ρ (M.adjE g h.2) (fun _ => true) (M.adjLM g h.2 ℓ.2.2)) =
          (tensorConjVal (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
            (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ u' ρ)))
            (1 : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K)
            (R.adj (T.unitL laws mat A readers hreaders ρ g ℓ.2.2))).submatrix
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u u'))
          (Equiv.prodCongr (Equiv.refl _) (appendEquiv T.dim u v')) := by
        rw [T.unitL_tensor_ite hA hT, T.top_adjE M ρ g h.2 ℓ.2.2]
        have hcond : Expr.top (S := S) (readers := readers) (Expr.id u) (1 : R.Perms) *
            act (nodeTwist T.σ u u (leftLift T.σ u' ρ)) (act (nodeTwist T.σ v' u' ρ) (Expr.top g ℓ.2.2)⁻¹) =
            act (nodeTwist T.σ (u ++ v') (u ++ u') ρ) (Expr.top g ℓ.2.2)⁻¹ := by
          change 1 * _ = _
          rw [one_mul, nodeTwist_self, one_act laws hA, ht2]
        rw [ite_eq_left hcond, tensorConjAt_eq_val]
        change (tensorConjVal _ _ (T.unitL laws mat A readers hreaders (leftLift T.σ u' ρ) (Expr.id u) (1 : R.Perms))
          (T.unitL laws mat A readers hreaders ρ (M.adjE g h.2)
            (Expr.twInvAt T.σ act ρ (M.adjE g h.2) (fun _ => true) (M.adjLM g h.2 ℓ.2.2)))).submatrix _ _ = _
        rw [unitL_adjE hA hT ρ g h.2 ℓ.2.2, T.unitL_id_ite hA, ite_eq_left rfl, leftLift_append]
      rw [T.unitL_comp_ite hA]
      change (if act (nodeTwist T.σ (u ++ v') (u ++ u') ρ) (Expr.top g ℓ.2.2)⁻¹ *
          act (nodeTwist T.σ (u ++ v') (u ++ u') ρ) (act (nodeTwist T.σ (v ++ v') (u ++ v') ρ) (Expr.top f ℓ.2.1)⁻¹) =
            act (nodeTwist T.σ (v ++ v') (u ++ u') ρ) ℓ.1⁻¹ then _ * _ else 0) = _
      rw [e1, e2, T.unitL_tensor_ite hA hT, RecordDatum.adj_ite_zero]
      simp only [htc, act_reversed_iff laws hA, ht1, nodeTwist_swap T.σ u v (leftLift T.σ v' ρ), inv_inv]
      by_cases hk : Expr.top f ℓ.2.1 * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓ.2.2) = ℓ.1
      · rw [ite_eq_left hk, ite_eq_left hk, Matrix.submatrix_mul_equiv, RecordDatum.adj_submatrix,
          tensorConjAt_eq_val, leftLift_append]
        congr 1
        exact adj_tensorConjVal laws (T.wordPassageAt_cinv_eq_adj laws _ _) (T.wordPassageAt_cinv_eq_adj laws _ _)
          _ _ _
      · rw [ite_eq_right hk, ite_eq_right hk]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
