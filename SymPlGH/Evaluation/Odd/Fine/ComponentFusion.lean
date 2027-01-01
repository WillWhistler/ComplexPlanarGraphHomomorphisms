module

public import SymPlGH.Evaluation.Odd.Structure.Opened
public import SymPlGH.Evaluation.Structural.FusionTableCore
public import SymPlGH.Core.StrongSiteFusionGroup

/-!
# The positions of an opened strand on a unit component form an abelian group (Lemma 15.16)

Lemma 15.16 and Lemma 17.15, in any `ℂ`-linear monoidal category with a dagger whose closed arrows
are read by a faithful
positive functional (one unit component).

* `frobeniusPairing`: a special dagger Frobenius algebra is self-dual, with cup `m^* e` and cap
  `e^* m`; for it the Frobenius identity of COPY (`frobenius_copy_cap`) and coassociativity of the
  coproduct (`coassoc_copy`) hold.
* `StrandComponent`: an opened strand on a unit component — a special dagger Frobenius algebra `A`
  (the opened fine strand with its product `F′(μ)`), the opened readers `Π_a` (self-adjoint
  orthogonal projections resolving `A`), the vacuum position, and the reader identities of
  Lemma 15.16: the closure, the exposed row, the vacuum row, the unit in the vacuum reader and
  finitely many rays of the pointwise powers of the cup table, of the
  Gram table and of the code-only unary `z` counting commuting positions.
* `bent_of_exposed`: in a Frobenius algebra `m (1 ⊗ mate P) Δ` is the right multiplication by
  `m (P ⊗ 1) Δ η`, so the exposed row gives the bent row (`StrandComponent.bent`).
* `cupVacuum_of_rows`: the exposed and vacuum rows with the unit in the vacuum reader make the vacuum
  reader symmetric under the cup, by faithfulness of the read (`StrandComponent.cupVacuum`).
* `StrandComponent.exists_positionGroup`: the positions carry an abelian group with the vacuum as
  zero, `Π_(a+b)` fixes the split `S_ab = Δ (Π_a ⊗ Π_b)` and `S_ab S_ab^* = Π_(a+b) / s`, by the
  closed-read fusion table (`Symmetric.exists_off_of_reads`) and strong fusion
  (`exists_strongSiteFusionGroup_of_component`); commutativity because the powers of
  `z(a) = (d/s)² #{b | a b = b a}` lie on finitely many rays and `z(0) = (d/s)² s`
  (`mul_comm_of_finite_commutingCounts`). Summing the fusion over the first position gives the
  exposed row with the reader on the second factor (`StrandComponent.exposedRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

section Frobenius

variable (A : FrobeniusAlgebra D)

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv' (X Y Z : C) : D.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← D.adjoint_associator, D.adjoint_adjoint]

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv' (X : C) : D.adjoint (λ_ X).inv = (λ_ X).hom :=
  SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_leftUnitor_inv ..

/-- The adjoint of the inverse right unitor is the right unitor. -/
theorem adjoint_rightUnitor_inv' (X : C) : D.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]

/-- The adjoint form of the Frobenius law: `(m^* ⊗ 1)` then `(1 ⊗ m)` is `m m^*`. -/
theorem frobenius_adjoint_form :
    (D.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul) =
      A.mul ≫ D.adjoint A.mul := by
  have h := congrArg D.adjoint A.frobenius
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_whiskerRight, adjoint_associator_inv',
    D.adjoint_adjoint, Category.assoc] at h
  exact h

/-- The left unit law read through the adjoint: `m^* (e^* ⊗ 1) λ = 1`. -/
theorem copy_counit_left :
    D.adjoint A.mul ≫ (D.adjoint A.unit ▷ A.obj) ≫ (λ_ A.obj).hom = 𝟙 A.obj := by
  have h := congrArg D.adjoint A.unit_mul
  simp only [D.adjoint_comp, D.adjoint_whiskerRight, adjoint_leftUnitor_inv', D.adjoint_id,
    Category.assoc] at h
  exact h

/-- The right unit law read through the adjoint: `m^* (1 ⊗ e^*) ρ = 1`. -/
theorem copy_counit_right :
    D.adjoint A.mul ≫ (A.obj ◁ D.adjoint A.unit) ≫ (ρ_ A.obj).hom = 𝟙 A.obj := by
  have h := congrArg D.adjoint A.mul_unit
  simp only [D.adjoint_comp, D.adjoint_whiskerLeft, adjoint_rightUnitor_inv', D.adjoint_id,
    Category.assoc] at h
  exact h

/-- The coproduct of the unit, multiplied on the right, is the coproduct. -/
theorem copyUnit_left :
    (λ_ A.obj).inv ≫ ((A.unit ≫ D.adjoint A.mul) ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫
      (A.obj ◁ A.mul) = D.adjoint A.mul := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, frobenius_adjoint_form A]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (λ_ A.obj).inv, A.unit_mul,
    Category.id_comp]

/-- The coproduct of the unit, multiplied on the left, is the coproduct. -/
theorem copyUnit_right :
    (ρ_ A.obj).inv ≫ (A.obj ◁ (A.unit ≫ D.adjoint A.mul)) ≫ (α_ A.obj A.obj A.obj).inv ≫
      (A.mul ▷ A.obj) = D.adjoint A.mul := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, A.frobenius]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (ρ_ A.obj).inv, A.mul_unit,
    Category.id_comp]

/-- **A special dagger Frobenius algebra is self-dual**: cup `m^* e`, cap `e^* m`. -/
@[instance_reducible]
def frobeniusPairing : ExactPairing A.obj A.obj where
  coevaluation' := A.unit ≫ D.adjoint A.mul
  evaluation' := A.mul ≫ D.adjoint A.unit
  coevaluation_evaluation' := by
    have h := copyUnit_right A
    calc A.obj ◁ (A.unit ≫ D.adjoint A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫
          (A.mul ≫ D.adjoint A.unit) ▷ A.obj
        = (ρ_ A.obj).hom ≫ ((ρ_ A.obj).inv ≫ A.obj ◁ (A.unit ≫ D.adjoint A.mul) ≫
            (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj)) ≫ (D.adjoint A.unit ▷ A.obj) := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (ρ_ A.obj).hom ≫ (λ_ A.obj).inv := by
          rw [h]
          have e := copy_counit_left A
          rw [← Category.assoc, Iso.comp_hom_eq_id] at e
          rw [e]
  evaluation_coevaluation' := by
    have h := copyUnit_left A
    calc (A.unit ≫ D.adjoint A.mul) ▷ A.obj ≫ (α_ A.obj A.obj A.obj).hom ≫
          A.obj ◁ (A.mul ≫ D.adjoint A.unit)
        = (λ_ A.obj).hom ≫ ((λ_ A.obj).inv ≫ (A.unit ≫ D.adjoint A.mul) ▷ A.obj ≫
            (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul)) ≫ (A.obj ◁ D.adjoint A.unit) := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
      _ = (λ_ A.obj).hom ≫ (ρ_ A.obj).inv := by
          rw [h]
          have e := copy_counit_right A
          rw [← Category.assoc, Iso.comp_hom_eq_id] at e
          rw [e]

/-- **The Frobenius identity of COPY** for the pairing of the algebra: bending the second output of
the coproduct by the cap gives the product. -/
theorem frobenius_copy_cap :
    letI := frobeniusPairing A
    (D.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ ε_ A.obj A.obj) ≫
      (ρ_ A.obj).hom = D.adjoint (D.adjoint A.mul) := by
  let _ := frobeniusPairing A
  rw [D.adjoint_adjoint]
  change (D.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫
    (A.obj ◁ (A.mul ≫ D.adjoint A.unit)) ≫ (ρ_ A.obj).hom = A.mul
  rw [MonoidalCategory.whiskerLeft_comp]
  have h := frobenius_adjoint_form A
  have c := copy_counit_right A
  calc (D.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫
        ((A.obj ◁ A.mul) ≫ (A.obj ◁ D.adjoint A.unit)) ≫ (ρ_ A.obj).hom
      = ((D.adjoint A.mul ▷ A.obj) ≫ (α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul)) ≫
          (A.obj ◁ D.adjoint A.unit) ≫ (ρ_ A.obj).hom := by simp only [Category.assoc]
    _ = A.mul ≫ (D.adjoint A.mul ≫ (A.obj ◁ D.adjoint A.unit) ≫ (ρ_ A.obj).hom) := by
        rw [h]; simp only [Category.assoc]
    _ = A.mul := by rw [c, Category.comp_id]

/-- The coproduct is coassociative. -/
theorem coassoc_copy :
    D.adjoint A.mul ≫ D.adjoint A.mul ▷ A.obj ≫ (α_ A.obj A.obj A.obj).hom =
      D.adjoint A.mul ≫ A.obj ◁ D.adjoint A.mul := by
  have h := congrArg D.adjoint A.mul_assoc
  simp only [D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, D.adjoint_associator,
    Category.assoc] at h
  rw [← Category.assoc, h]
  simp

/-- **The bent row is the exposed row closed on the unit** (Lemma 15.16: `μ(I ⊗ P_bᵗ)μ^* = I / s`):
in a Frobenius algebra, `m (1 ⊗ mate P) Δ` is the right multiplication by `m (P ⊗ 1) Δ η`. With
`Δ = (m ⊗ 1)(1 ⊗ Δη)`, the mate moves to `P` on the first leg of the cup, and associativity
gathers `m (P ⊗ 1) Δ η` on the right. So the exposed row `c • 𝟙` gives the bent row `c • 𝟙`. -/
theorem bent_of_exposed (P : A.obj ⟶ A.obj) (c : ℂ)
    (exposed : D.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = c • 𝟙 A.obj) :
    D.adjoint A.mul ≫ (A.obj ◁ (letI := frobeniusPairing A; pairMate P)) ≫ A.mul =
      c • 𝟙 A.obj := by
  let _ := frobeniusPairing A
  have cup : A.unit ≫ D.adjoint A.mul ≫ (A.obj ◁ pairMate P) =
      A.unit ≫ D.adjoint A.mul ≫ (P ▷ A.obj) := by
    have h := cup_pairMate P
    change (A.unit ≫ D.adjoint A.mul) ≫ _ = (A.unit ≫ D.adjoint A.mul) ≫ _ at h
    simpa only [Category.assoc] using h
  rw [← copyUnit_right A]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, A.mul_assoc,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  have e0 : A.unit ≫ D.adjoint A.mul ≫ (A.obj ◁ pairMate P) ≫ A.mul = c • A.unit := by
    rw [← Category.assoc (D.adjoint A.mul), ← Category.assoc A.unit, cup, Category.assoc,
      Category.assoc, exposed, Linear.comp_smul, Category.comp_id]
  have e : ((A.unit ≫ D.adjoint A.mul) ≫ (A.obj ◁ pairMate P)) ≫ A.mul = c • A.unit := by
    rw [Category.assoc, Category.assoc]
    exact e0
  rw [e, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, A.mul_unit]

/-- **The vacuum reader is symmetric under the cup** (Lemma 15.16: `(Π_0 ⊗ I) F(Ω) = (I ⊗ Π_0) F(Ω)`),
from the rows and a faithful positive read: with `c = Δ η` the cup and
`f = c (Π_0 ⊗ 1) - c (1 ⊗ Π_0)`, the three closed values `c^* (Π_0 ⊗ 1) c`, `c^* (Π_0 ⊗ Π_0) c` and
`c^* (1 ⊗ Π_0) c` are all `η^* η / s`, by the exposed row, the vacuum row with the unit in `Π_0`,
and the vacuum rows summed over the first position. So `f f^* = 0` and `f = 0`. -/
theorem cupVacuum_of_rows (R : PositiveRead D) {ι : Type} [Fintype ι] (P : ι → (A.obj ⟶ A.obj))
    (vac : ι) (c : ℂ) (adj : D.adjoint (P vac) = P vac) (idem : P vac ≫ P vac = P vac)
    (sum : ∑ a, P a = 𝟙 A.obj)
    (exposed : D.adjoint A.mul ≫ (P vac ▷ A.obj) ≫ A.mul = c • 𝟙 A.obj)
    (vacuum : ∀ a, D.adjoint A.mul ≫ (P a ⊗ₘ P vac) ≫ A.mul = c • P a)
    (unit_vac : A.unit ≫ P vac = A.unit) :
    (A.unit ≫ D.adjoint A.mul) ≫ (P vac ▷ A.obj) =
      (A.unit ≫ D.adjoint A.mul) ≫ (A.obj ◁ P vac) := by
  have close : ∀ (X : A.obj ⊗ A.obj ⟶ A.obj ⊗ A.obj) (Y : A.obj ⟶ A.obj),
      D.adjoint A.mul ≫ X ≫ A.mul = Y →
      (A.unit ≫ D.adjoint A.mul) ≫ X ≫ D.adjoint (A.unit ≫ D.adjoint A.mul) =
        A.unit ≫ Y ≫ D.adjoint A.unit := by
    intro X Y h
    rw [D.adjoint_comp, D.adjoint_adjoint, ← h]
    simp only [Category.assoc]
  have right : D.adjoint A.mul ≫ (A.obj ◁ P vac) ≫ A.mul = c • 𝟙 A.obj := by
    rw [← MonoidalCategory.id_tensorHom, ← sum, CategoryTheory.sum_tensor, Preadditive.sum_comp,
      Preadditive.comp_sum]
    simp only [vacuum]
    rw [← Finset.smul_sum, sum]
  have both : D.adjoint A.mul ≫ (P vac ⊗ₘ P vac) ≫ A.mul = c • P vac := vacuum vac
  have vu : A.unit ≫ (c • P vac) ≫ D.adjoint A.unit = A.unit ≫ (c • 𝟙 A.obj) ≫ D.adjoint A.unit := by
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← Category.assoc, unit_vac]
  set cup := A.unit ≫ D.adjoint A.mul
  set f := cup ≫ (P vac ▷ A.obj) - cup ≫ (A.obj ◁ P vac)
  have hLL : (P vac ▷ A.obj) ≫ (P vac ▷ A.obj) = P vac ▷ A.obj := by
    rw [← comp_whiskerRight, idem]
  have hRR : (A.obj ◁ P vac) ≫ (A.obj ◁ P vac) = A.obj ◁ P vac := by
    rw [← whiskerLeft_comp, idem]
  have hLR : (P vac ▷ A.obj) ≫ (A.obj ◁ P vac) = P vac ⊗ₘ P vac :=
    (MonoidalCategory.tensorHom_def _ _).symm
  have hRL : (A.obj ◁ P vac) ≫ (P vac ▷ A.obj) = P vac ⊗ₘ P vac :=
    (MonoidalCategory.tensorHom_def' _ _).symm
  have ff : f ≫ D.adjoint f = 0 := by
    have af : D.adjoint f = (P vac ▷ A.obj) ≫ D.adjoint cup - (A.obj ◁ P vac) ≫ D.adjoint cup := by
      simp only [f, map_sub, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft, adj]
    have t1 := close _ _ (show D.adjoint A.mul ≫ ((P vac ▷ A.obj) ≫ (P vac ▷ A.obj)) ≫ A.mul =
      c • 𝟙 A.obj by rw [hLL]; exact exposed)
    have t2 := close _ _ (show D.adjoint A.mul ≫ ((P vac ▷ A.obj) ≫ (A.obj ◁ P vac)) ≫ A.mul =
      c • P vac by rw [hLR]; exact both)
    have t3 := close _ _ (show D.adjoint A.mul ≫ ((A.obj ◁ P vac) ≫ (P vac ▷ A.obj)) ≫ A.mul =
      c • P vac by rw [hRL]; exact both)
    have t4 := close _ _ (show D.adjoint A.mul ≫ ((A.obj ◁ P vac) ≫ (A.obj ◁ P vac)) ≫ A.mul =
      c • 𝟙 A.obj by rw [hRR]; exact right)
    rw [af]
    simp only [f, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
    simp only [Category.assoc] at t1 t2 t3 t4
    rw [t1, t2, t3, t4, vu]
    abel
  have z := R.faithful f (by rw [ff, map_zero])
  exact sub_eq_zero.mp z

end Frobenius

/-- **A group is abelian when its commuting counts have finite power rays** (Lemma 15.16): if
`z a = c · #{b | a b = b a}` with `c ≠ 0` and the pointwise powers of `z` lie on finitely many rays,
then every ratio `z a / z 1` is a positive root of unity, so every count is the order of the group. -/
theorem mul_comm_of_finite_commutingCounts {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (c : ℂ) (hc : c ≠ 0) (z : G → ℂ)
    (hz : ∀ a, z a = c * ∑ b, if a * b = b * a then (1 : ℂ) else 0)
    (finite : (projectiveRay ℂ '' Set.range (fun n : ℕ => z ^ (n + 1))).Finite) (a b : G) :
    a * b = b * a := by
  let n : G → ℕ := fun a => (Finset.univ.filter fun b => a * b = b * a).card
  have hn (a : G) : z a = c * (n a : ℂ) := by
    rw [hz a, Finset.sum_boole]
  have pos (a : G) : 0 < n a := Finset.card_pos.mpr ⟨1, by simp⟩
  have live (a : G) : z a ≠ 0 := by
    rw [hn a]
    exact mul_ne_zero hc (by exact_mod_cast (pos a).ne')
  obtain ⟨e, he, ratio⟩ := finite_power_tables_nonzero_entry_ratio_has_finite_order
    (Set.range fun k : ℕ => z ^ (k + 1)) finite z id 1 Nat.one_pos (fun k => z ^ (k + 1))
    (fun k => ⟨k, rfl⟩) (fun k p => by simp only [id_eq, mul_one, Pi.pow_apply]) (live a) (live 1)
  have hreal : z a / z 1 = (((n a : ℝ) / (n 1 : ℝ) : ℝ) : ℂ) := by
    rw [hn, hn, mul_div_mul_left _ _ hc]
    push_cast
    rfl
  rw [hreal, ← Complex.ofReal_pow] at ratio
  have one : (n a : ℝ) / (n 1 : ℝ) = 1 :=
    (pow_eq_one_iff_of_nonneg (by positivity) he.ne').mp (by exact_mod_cast ratio)
  have eq : n a = n 1 := by
    have h1 : (n 1 : ℝ) ≠ 0 := by exact_mod_cast (pos 1).ne'
    exact_mod_cast (div_eq_one_iff_eq h1).mp one
  have all : n 1 = Fintype.card G := by
    show (Finset.univ.filter fun b : G => 1 * b = b * 1).card = _
    simp
  have full : (Finset.univ.filter fun b => a * b = b * a) = Finset.univ :=
    Finset.eq_univ_of_card _ (eq.trans all)
  have hb : b ∈ Finset.univ.filter fun b => a * b = b * a := by
    rw [full]
    exact Finset.mem_univ b
  exact (Finset.mem_filter.mp hb).2

/-- **An opened strand on a unit component** (for Lemma 17.27): a special dagger Frobenius
algebra `A` (the opened strand with the opened product), the opened readers `Π_a` at the positions,
the vacuum position, and the reader identities of Lemma 15.16 on the component: closure read `d > 0`, exposed
row `I / s`, vacuum row `Π_a / s`, the unit in the vacuum reader (Lemma 15.16), and finitely many
rays of the pointwise powers of the cup table, of the Gram
table and of the code-only unary `z(a) = ∑_(b,c) G(c, a, b) G(c, b, a)` that counts the positions
commuting with `a`. The bent row, the cup symmetry of the vacuum reader and the exposed row with
the reader on the second factor follow (`StrandComponent.bent`, `StrandComponent.cupVacuum`,
`StrandComponent.exposedRight`). -/
structure StrandComponent (R : PositiveRead D) where
  A : FrobeniusAlgebra D
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  proj : ι → (A.obj ⟶ A.obj)
  vac : ι
  s : ℕ
  d : ℝ
  s_pos : 0 < s
  d_pos : 0 < d
  adj : ∀ a, D.adjoint (proj a) = proj a
  mul : ∀ a b, proj a ≫ proj b = if a = b then proj a else 0
  sum : ∑ a, proj a = 𝟙 A.obj
  closure : ∀ a, (letI := frobeniusPairing A; closureRead R (proj a)) = (d : ℂ)
  exposed : ∀ a, D.adjoint A.mul ≫ (proj a ▷ A.obj) ≫ A.mul = ((s : ℂ))⁻¹ • 𝟙 A.obj
  unit_vac : A.unit ≫ proj vac = A.unit
  vacuum : ∀ a, D.adjoint A.mul ≫ (proj a ⊗ₘ proj vac) ≫ A.mul = ((s : ℂ))⁻¹ • proj a
  powersU : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
    (fun p : ι × ι => (letI := frobeniusPairing A; cupRead R proj p.1 p.2)) ^ (n + 1))).Finite
  powersG : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
    (fun p : ι × ι × ι => (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) p)) ^
      (n + 1))).Finite
  powersZ : (projectiveRay ℂ '' Set.range (fun n : ℕ =>
    (fun a : ι => ∑ b, ∑ c, (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) (c, a, b)) *
      (letI := frobeniusPairing A; gramRead R proj (D.adjoint A.mul) (c, b, a))) ^ (n + 1))).Finite

namespace StrandComponent

attribute [instance] StrandComponent.fin StrandComponent.dec

variable {R : PositiveRead D} (K : StrandComponent R)

/-- **The bent row** (Lemma 15.16: `μ(I ⊗ P_bᵗ)μ^* = I / s`): the exposed row closed on the
unit (`bent_of_exposed`). -/
theorem bent (b : K.ι) : D.adjoint K.A.mul ≫
    (K.A.obj ◁ (letI := frobeniusPairing K.A; pairMate (K.proj b))) ≫ K.A.mul =
      ((K.s : ℂ))⁻¹ • 𝟙 K.A.obj :=
  bent_of_exposed K.A (K.proj b) _ (K.exposed b)

/-- **The vacuum reader is symmetric under the cup** (for Lemma 17.15), from the rows
(`cupVacuum_of_rows`). -/
theorem cupVacuum : (K.A.unit ≫ D.adjoint K.A.mul) ≫ (K.proj K.vac ▷ K.A.obj) =
    (K.A.unit ≫ D.adjoint K.A.mul) ≫ (K.A.obj ◁ K.proj K.vac) :=
  cupVacuum_of_rows K.A R K.proj K.vac _ (K.adj K.vac) ((K.mul K.vac K.vac).trans (ite_eq_left rfl))
    K.sum (K.exposed K.vac) K.vacuum K.unit_vac

/-- The split `S_ab = Δ (Π_a ⊗ Π_b)` of the coproduct at two positions. -/
def split (a b : K.ι) : K.A.obj ⟶ K.A.obj ⊗ K.A.obj :=
  D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b)

/-- The fusion table of the component: `Π_c S_ab = 0` off `c = out a b`. -/
theorem exists_off : ∃ out : K.ι → K.ι → K.ι,
    (∀ a b c, c ≠ out a b → K.proj c ≫ K.split a b = 0) ∧ ∀ a, out a K.vac = a := by
  let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
  have adjm : D.adjoint (D.adjoint K.A.mul) = K.A.mul := D.adjoint_adjoint _
  refine exists_off_of_closureReads R K.proj (D.adjoint K.A.mul) K.s K.d K.vac K.adj K.mul K.sum
    K.s_pos K.d_pos K.closure (fun a => by rw [adjm]; exact K.exposed a)
    (fun a => by rw [adjm]; exact K.vacuum a) (cupVacuum K) (frobenius_copy_cap K.A)
    (fun b => by rw [adjm]; exact bent K b) K.powersU K.powersG

/-- Every position projection of the unit component is nonzero. -/
theorem proj_ne_zero (a : K.ι) : K.proj a ≠ 0 := by
  intro h
  have := K.closure a
  rw [h] at this
  have hd : (K.d : ℂ) ≠ 0 := by exact_mod_cast K.d_pos.ne'
  apply hd
  rw [← this]
  simp [closureRead, Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight]

/-- The splittings out of position `a` sum to `s⁻¹` times the identity. -/
theorem row (a : K.ι) :
    (∑ b, K.split a b ≫ D.adjoint (K.split a b)) = ((K.s : ℂ))⁻¹ • 𝟙 K.A.obj := by
  have e (b : K.ι) : K.split a b ≫ D.adjoint (K.split a b) =
      D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul := by
    let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
    obtain ⟨h1, h2⟩ := tensor_proj_adjoint_idem K.proj K.adj K.mul a b
    simp only [split, D.adjoint_comp, h1, D.adjoint_adjoint, Category.assoc]
    rw [← Category.assoc (K.proj a ⊗ₘ K.proj b) (K.proj a ⊗ₘ K.proj b), h2]
  simp only [e]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.tensor_sum, K.sum,
    MonoidalCategory.tensorHom_id, K.exposed]

/-- **(for Lemma 17.15) on the component**: the positions form an abelian group with the vacuum as zero;
`Π_(a+b)` fixes the split `S_ab` and `S_ab S_ab^* = Π_(a+b) / s`. -/
theorem exists_positionGroup : ∃ G : AddCommGroup K.ι,
    letI : AddCommGroup K.ι := G
    (0 : K.ι) = K.vac ∧ (∀ a b, K.proj (a + b) ≫ K.split a b = K.split a b) ∧
      ∀ a b, K.split a b ≫ D.adjoint (K.split a b) = ((K.s : ℂ))⁻¹ • K.proj (a + b) := by
  obtain ⟨out, off, unit⟩ := K.exists_off
  have hs : ((K.s : ℂ))⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast K.s_pos.ne')
  obtain ⟨G, ⟨one, support, gram⟩, hout⟩ := exists_strongSiteFusionGroup_of_component D
    (D.adjoint K.A.mul) K.proj _ K.vac out hs K.mul K.proj_ne_zero K.sum (coassoc_copy K.A)
    K.row off unit
  let _ : Group K.ι := G
  let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
  have hd : (K.d : ℂ) ≠ 0 := by exact_mod_cast K.d_pos.ne'
  have closeProj (c : K.ι) : closureRead R (K.proj c) = K.d := K.closure c
  have gramVal (c a b : K.ι) : gramRead R K.proj (D.adjoint K.A.mul) (c, a, b) =
      if c = a * b then (K.s : ℂ)⁻¹ * K.d else 0 := by
    have e : (K.proj c ≫ D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b)) ≫
        D.adjoint (K.proj c ≫ D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b)) =
        (K.s : ℂ)⁻¹ • (if c = a * b then K.proj c else 0) := by
      have g := gram a b
      rw [D.adjoint_comp, K.adj, Category.assoc, ← Category.assoc _ _ (K.proj c), g,
        Linear.smul_comp, Linear.comp_smul, K.mul]
      by_cases h : c = a * b
      · subst h; simp [K.mul]
      · simp [h, Ne.symm h]
    change closureRead R ((K.proj c ≫ D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b)) ≫
      D.adjoint (K.proj c ≫ D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b))) = _
    rw [e, closureRead_smul]
    by_cases h : c = a * b
    · simp [h, closeProj]
    · simp [h, closureRead, Limits.zero_comp, Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight]
  have comm (a b : K.ι) : a * b = b * a := by
    refine mul_comm_of_finite_commutingCounts (((K.s : ℂ)⁻¹ * K.d) * ((K.s : ℂ)⁻¹ * K.d))
      (mul_ne_zero (mul_ne_zero hs hd) (mul_ne_zero hs hd)) _ (fun a => ?_) K.powersZ a b
    simp only [gramVal, mul_ite, ite_mul, mul_zero, zero_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (a * b) (fun c _ hc => by simp [hc]) (by simp)]
    by_cases h : a * b = b * a <;> simp [h]
  let _ : CommGroup K.ι := { G with mul_comm := comm }
  refine ⟨(inferInstance : AddCommGroup (Additive K.ι)), ?_⟩
  exact ⟨one, support, gram⟩

/-- **The position group of the component** (for Lemma 17.15). -/
@[instance_reducible]
def positionGroup : AddCommGroup K.ι := Classical.choose K.exists_positionGroup

/-- The positions of an opened strand on a unit component form an abelian group under fusion
    Lemma 15.16. -/
theorem positionGroup_spec :
    letI : AddCommGroup K.ι := K.positionGroup
    (0 : K.ι) = K.vac ∧ (∀ a b, K.proj (a + b) ≫ K.split a b = K.split a b) ∧
      ∀ a b, K.split a b ≫ D.adjoint (K.split a b) = ((K.s : ℂ))⁻¹ • K.proj (a + b) :=
  Classical.choose_spec K.exists_positionGroup

/-- The fusion in product form: `(Π_a ⊗ Π_b) m Π_(a+b) = (Π_a ⊗ Π_b) m`. -/
theorem fusion_mul (a b : K.ι) :
    letI : AddCommGroup K.ι := K.positionGroup
    (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul ≫ K.proj (a + b) = (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul := by
  let _ : AddCommGroup K.ι := K.positionGroup
  let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
  have h := congrArg D.adjoint ((K.positionGroup_spec).2.1 a b)
  simp only [split, D.adjoint_comp, (tensor_proj_adjoint_idem K.proj K.adj K.mul a b).1, K.adj,
    D.adjoint_adjoint, Category.assoc] at h
  exact h

/-- **The exposed row with the reader on the second factor** (Lemma 15.16:
`F(μ)(I ⊗ Π_b)F(μ)^* = I / s`): the sum over `a` of `S_ab S_ab^* = Π_(a+b) / s`. -/
theorem exposedRight (b : K.ι) :
    D.adjoint K.A.mul ≫ (K.A.obj ◁ K.proj b) ≫ K.A.mul = ((K.s : ℂ))⁻¹ • 𝟙 K.A.obj := by
  let _ : AddCommGroup K.ι := K.positionGroup
  let _ : ExactPairing K.A.obj K.A.obj := frobeniusPairing K.A
  have e (a : K.ι) : K.split a b ≫ D.adjoint (K.split a b) =
      D.adjoint K.A.mul ≫ (K.proj a ⊗ₘ K.proj b) ≫ K.A.mul := by
    obtain ⟨h1, h2⟩ := tensor_proj_adjoint_idem K.proj K.adj K.mul a b
    simp only [split, D.adjoint_comp, h1, D.adjoint_adjoint, Category.assoc]
    rw [← Category.assoc (K.proj a ⊗ₘ K.proj b) (K.proj a ⊗ₘ K.proj b), h2]
  have total : ∑ a, K.split a b ≫ D.adjoint (K.split a b) = ((K.s : ℂ))⁻¹ • 𝟙 K.A.obj := by
    rw [Finset.sum_congr rfl fun a _ => K.positionGroup_spec.2.2 a b, ← Finset.smul_sum,
      Fintype.sum_equiv (Equiv.addRight b) (fun a => K.proj (a + b)) K.proj (fun _ => rfl), K.sum]
  rw [← total]
  simp only [e]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.sum_tensor, K.sum,
    MonoidalCategory.id_tensorHom]

end StrandComponent

end SymPlGH.Evaluation.Odd.Fine
