module

public import SymPlGH.Problem.CaiChen.CaiChenPowerSumNonvanishing
public import SymPlGH.Problem.Nonplanar.NonplanarPPClosure

/-!
# Equality-free support realization in the nonplanar CSP frame

Liu–Meng, arXiv:2608.14845, Lemma 7.2 realizes an existential
conjunction of generated supports by an actual generated table.
The projection step uses a common power of the nonzero summands, so
it requires characteristic zero but no finite-frame assumption.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators Classical

variable {F : Type*} [Field F] [CharZero F]

/-- A single exponent prevents cancellation in every nonempty fiber
of a finite family of finite sums. -/
theorem finite_powerProjection_support
    {A B : Type*} [Fintype A] [Fintype B]
    (f : A → B → F) :
    ∃ exponent : ℕ, 0 < exponent ∧
      ∀ a : A,
        ((∑ b : B, f a b ^ exponent) ≠ 0 ↔
          ∃ b : B, f a b ≠ 0) := by
  classical
  let I := {a : A // ∃ b : B, f a b ≠ 0}
  let J : I → Type _ := fun a => {b : B // f a.1 b ≠ 0}
  haveI : ∀ a : I, Fintype (J a) := by
    intro a
    infer_instance
  haveI : ∀ a : I, Nonempty (J a) := by
    intro a
    obtain ⟨b, hb⟩ := a.2
    exact ⟨⟨b, hb⟩⟩
  obtain ⟨exponent, _, hpositive, hnonzero⟩ :=
    simultaneous_powerSums_nonzero_arbitrarily_late
      (fun a (b : J a) => f a.1 b.1)
      (fun _ b => b.2) 1
  refine ⟨exponent, hpositive, ?_⟩
  intro a
  constructor
  · intro hsum
    by_contra hnone
    push Not at hnone
    have hterm (b : B) : f a b ^ exponent = 0 := by
      rw [hnone b]
      exact zero_pow (Nat.ne_of_gt hpositive)
    have hzero : (∑ b : B, f a b ^ exponent) = 0 := by
      simp [hterm]
    exact hsum hzero
  · rintro ⟨b, hb⟩
    let indexed : I := ⟨a, ⟨b, hb⟩⟩
    have hsum := hnonzero indexed
    have heq :
        (∑ b : B, f a b ^ exponent) =
          ∑ b : J indexed, f a b.1 ^ exponent := by
      calc
        (∑ b : B, f a b ^ exponent) =
            ∑ b ∈ Finset.univ.filter
              (fun b : B => f a b ≠ 0),
                f a b ^ exponent := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro b _
          by_cases hb : f a b = 0 <;> simp [hb, hpositive.ne']
        _ = ∑ b : J indexed, f a b.1 ^ exponent := by
          exact Finset.sum_subtype
            (s := Finset.univ.filter (fun b : B => f a b ≠ 0))
            (by intro x; simp [indexed])
            (fun b : B => f a b ^ exponent)
    exact heq.symm ▸ hsum

end SymPlGH.Problem.CaiChen

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {F : Type*} [Field F] [CharZero F]
variable {d front suffix arity : ℕ}

/-- Existential projection of a generated support is a generated
support over any characteristic-zero field. No finite-frame
hypothesis is needed. -/
theorem NonplanarRealizable.existsSuffixSupport_charZero
    (L : WeightedLanguage F d)
    {f : (Fin (front + suffix) → Fin d) → F}
    (hf : NonplanarRealizable L (front + suffix) f) :
    ∃ projected : (Fin front → Fin d) → F,
      NonplanarRealizable L front projected ∧
      ∀ assignment,
        projected assignment ≠ 0 ↔
          ∃ tail : Fin suffix → Fin d,
            f (Fin.append assignment tail) ≠ 0 := by
  obtain ⟨exponent, _, hsupport⟩ :=
    CaiChen.finite_powerProjection_support
      (fun assignment tail =>
        f (Fin.append assignment tail))
  refine ⟨nonplanarSumSuffix
    (fun assignment => f assignment ^ exponent),
    (hf.pointwisePow L exponent).sum_suffix L, ?_⟩
  exact hsupport

/-- An equality-free primitive-positive relation of generated
supports has an actual generated support, without assuming finite
projective type. -/
theorem NonplanarPPRelation.realizedSupport_charZero
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation) :
    ∃ f : (Fin arity → Fin d) → P.K,
      NonplanarRealizable L arity f ∧
      ∀ assignment, relation assignment ↔ f assignment ≠ 0 := by
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  induction hrelation with
  | support hf =>
      exact ⟨_, hf, fun _ => Iff.rfl⟩
  | intersect hfirst hsecond ihfirst ihsecond =>
      obtain ⟨first, hfirstReal, hfirstSupport⟩ := ihfirst
      obtain ⟨second, hsecondReal, hsecondSupport⟩ := ihsecond
      refine ⟨fun assignment => first assignment * second assignment,
        hfirstReal.mul hsecondReal, ?_⟩
      intro assignment
      simpa only [mul_ne_zero_iff] using
        (and_congr (hfirstSupport assignment)
          (hsecondSupport assignment))
  | reindex hrelation index ih =>
      obtain ⟨f, hf, hsupport⟩ := ih
      exact ⟨fun assignment => f (assignment ∘ index),
        hf.reindex index, fun assignment =>
          hsupport (assignment ∘ index)⟩
  | existsLast hrelation ih =>
      obtain ⟨f, hf, hsupport⟩ := ih
      obtain ⟨projected, hprojected, hprojection⟩ :=
        hf.existsSuffixSupport_charZero (suffix := 1) L
      refine ⟨projected, hprojected, ?_⟩
      intro assignment
      constructor
      · rintro ⟨colour, hcolour⟩
        have hcons :
            (Fin.cons colour Fin.elim0 : Fin 1 → Fin d) =
              fun _ => colour := by
          funext i
          fin_cases i
          rfl
        exact (hprojection assignment).2
          ⟨fun _ => colour, (hsupport _).1
            (by simpa [Fin.snoc_eq_append, hcons] using hcolour)⟩
      · intro hvalue
        obtain ⟨tail, htail⟩ :=
          (hprojection assignment).1 hvalue
        have htailEq :
            (Fin.cons (tail 0) Fin.elim0 : Fin 1 → Fin d) =
              tail := by
          funext i
          fin_cases i
          rfl
        exact ⟨tail 0, (hsupport _).2
          (by simpa [Fin.snoc_eq_append, htailEq] using htail)⟩

/-- Hiding a whole suffix block preserves the equality-free
primitive-positive closure in characteristic zero. -/
theorem NonplanarPPRelation.existsSuffix_charZero
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {relation : (Fin (front + suffix) → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L
      (front + suffix) relation) :
    NonplanarPPRelation P L front
      (fun assignment =>
        ∃ tail : Fin suffix → Fin d,
          relation (Fin.append assignment tail)) := by
  obtain ⟨f, hf, hsupport⟩ :=
    hrelation.realizedSupport_charZero P L
  haveI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  obtain ⟨projected, hprojected, hprojection⟩ :=
    hf.existsSuffixSupport_charZero L
  apply (NonplanarPPRelation.support hprojected).congr P L
  intro assignment
  constructor
  · intro hvalue
    obtain ⟨tail, htail⟩ :=
      (hprojection assignment).1 hvalue
    exact ⟨tail, (hsupport _).2 htail⟩
  · rintro ⟨tail, htail⟩
    exact (hprojection assignment).2
      ⟨tail, (hsupport _).1 htail⟩

/-- Strong rectangularity of actual supports passes to every
equality-free primitive-positive relation in characteristic zero. -/
theorem NonplanarPPRelation.stronglyRectangular_of_actualStrong
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hstrong : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
        IsStronglyRectangular
          (fun assignment => f assignment ≠ 0))
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation) :
    IsStronglyRectangular relation := by
  obtain ⟨f, hf, hsupport⟩ :=
    hrelation.realizedSupport_charZero P L
  have heq : relation = (fun assignment => f assignment ≠ 0) := by
    funext assignment
    exact propext (hsupport assignment)
  rw [heq]
  exact hstrong arity f hf

/-- Any ordered projection of a primitive-positive relation is
rectangular when all actual generated supports are strongly
rectangular. -/
theorem NonplanarPPRelation.rectangular_projected_of_actualStrong
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hstrong : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
        IsStronglyRectangular
          (fun assignment => f assignment ≠ 0))
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation)
    (left right hidden : ℕ)
    (order : Fin ((left + right) + hidden) ≃ Fin arity) :
    IsRectangularBinary
      (fun (x : Fin left → Fin d) (y : Fin right → Fin d) =>
        ∃ tail : Fin hidden → Fin d,
          relation
            ((Fin.append (Fin.append x y) tail) ∘
              order.symm)) := by
  let reordered :
      (Fin ((left + right) + hidden) → Fin d) → Prop :=
    fun assignment => relation (assignment ∘ order.symm)
  have hreordered : NonplanarPPRelation P L
      ((left + right) + hidden) reordered :=
    hrelation.reindex order.symm
  let projected : (Fin (left + right) → Fin d) → Prop :=
    fun assignment =>
      ∃ tail : Fin hidden → Fin d,
        reordered (Fin.append assignment tail)
  have hprojected : NonplanarPPRelation P L
      (left + right) projected :=
    hreordered.existsSuffix_charZero P L
  have hrect :=
    hprojected.stronglyRectangular_of_actualStrong
      P L hstrong
  intro a b c e hac hbc hbe
  have hfourth := hrect.fourth_corner
    (Equiv.refl (Fin (left + right))) b a c e
  exact hfourth hbc hbe hac

/-- Rectangularity after restriction to two disjoint coordinate
blocks and existentially hiding the other coordinates. -/
theorem NonplanarPPRelation.rectangular_blockRestrictions_of_actualStrong
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hstrong : ∀ (n : ℕ)
        (f : (Fin n → Fin d) → P.K),
      NonplanarRealizable L n f →
        IsStronglyRectangular
          (fun assignment => f assignment ≠ 0))
    {relation : (Fin arity → Fin d) → Prop}
    (hrelation : NonplanarPPRelation P L arity relation)
    (partition : FiniteCoordinatePartition (Fin arity)) :
    IsRectangularBinary
      (fun (left : Fin (Fintype.card partition.Left) → Fin d)
          (right : Fin (Fintype.card partition.Right) → Fin d) =>
        ∃ assignment : Fin arity → Fin d,
          relation assignment ∧
          partition.leftValues assignment = left ∧
          partition.rightValues assignment = right) := by
  let a := Fintype.card partition.Left
  let b := Fintype.card partition.Right
  let c := Fintype.card partition.Hidden
  have hrect := hrelation.rectangular_projected_of_actualStrong
    P L hstrong a b c partition.orderedEquiv
  have hproject (left : Fin a → Fin d)
      (right : Fin b → Fin d) :
      (∃ tail : Fin c → Fin d,
        relation (partition.assemble left right tail)) ↔
      (∃ assignment : Fin arity → Fin d,
        relation assignment ∧
        partition.leftValues assignment = left ∧
        partition.rightValues assignment = right) := by
    constructor
    · rintro ⟨tail, htail⟩
      exact ⟨partition.assemble left right tail, htail,
        partition.leftValues_assemble left right tail,
        partition.rightValues_assemble left right tail⟩
    · rintro ⟨assignment, hmember, hleft, hright⟩
      refine ⟨partition.hiddenValues assignment, ?_⟩
      have hassemble : partition.assemble left right
          (partition.hiddenValues assignment) = assignment := by
        rw [← hleft, ← hright]
        exact partition.assemble_values assignment
      rw [hassemble]
      exact hmember
  intro left₁ left₂ right₁ right₂ h11 h21 h22
  apply (hproject left₁ right₂).1
  apply hrect left₁ left₂ right₁ right₂
  · exact (hproject left₁ right₁).2 h11
  · exact (hproject left₂ right₁).2 h21
  · exact (hproject left₂ right₂).2 h22

end SymPlGH.Problem
