module

public import SymPlGH.Evaluation.Odd.Structure.OuterOpening
public import SymPlGH.Evaluation.Frames.SlotResolutionPositive
public import SymPlGH.Evaluation.Odd.Fine.RegularCorner

/-!
# The numbering algebra of Section 44.4 has dimension `n_L! n_R!`

Section 44.4, "The numbering": the numbering algebra `N = N_L ⊗ N_R` is the algebra of the numberings of the two
coarse label wires, of dimension `n_L! n_R!`. In the formal setting `N` is the reference of the joint opening of the
two outer codes (`OuterOpening`), on as many slots of each sort as the code of that sort has points; it is the
coordinate space `ℂ^k` with the product of the frame, and, as an algebra of left multiplications, `refAlg`.

* `CodeFamily.card_sortedFillings`: with as many slots of each sort as points, the injective fillings of the slots
  by points of the right sorts are the families of bijections, one for each sort, of the slots of that sort with its
  points; there are `∏_s (card X_s)!` of them.
* `CodeFamily.SlotResolution.k_eq_prod_factorial`: the dimension `k` of every slot resolution of a full frame is
  `∏_s (card X_s)!`, the trace of the regular projection.
* `finrank_regularAlg`: the left multiplications of a special dagger Frobenius product on `X` form an algebra of
  dimension `card X`.
* `OuterOpening.finrank_refAlg`: the reference of an opening on its full frame has dimension `∏_s (card X_s)!`;
  `OuterOpening.finrank_refAlg_two`, on the two sorts of the coarse classes of rows and columns,
  `(card X_L)! (card X_R)!`, the number `n_L! n_R!` of the print.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix
open scoped Classical

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The filling of the slots by a family of bijections, one for each sort, of the slots of that sort with the
points of that sort. -/
def fillingOf {N : ℕ} (sort : Fin N → σ) (E : ∀ s, {i : Fin N // sort i = s} ≃ F.X s) : Fin N → F.Pt :=
  fun i => ⟨sort i, E (sort i) ⟨i, rfl⟩⟩

theorem fillingOf_eq {N : ℕ} (sort : Fin N → σ) (E : ∀ s, {i : Fin N // sort i = s} ≃ F.X s) (i : Fin N) {s : σ}
    (hs : sort i = s) : F.fillingOf sort E i = ⟨s, E s ⟨i, hs⟩⟩ := by
  subst hs
  rfl

theorem fillingOf_injective {N : ℕ} (sort : Fin N → σ) (E : ∀ s, {i : Fin N // sort i = s} ≃ F.X s) :
    Function.Injective (F.fillingOf sort E) := by
  intro i j h
  have hs : sort i = sort j := congrArg Sigma.fst h
  rw [F.fillingOf_eq sort E i hs] at h
  have h2 : E (sort j) ⟨i, hs⟩ = E (sort j) ⟨j, rfl⟩ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact congrArg Subtype.val ((E (sort j)).injective h2)

/-- **The sorted fillings are the families of bijections**: with as many slots of each sort as points, the
injective fillings of the slots by points of the right sorts correspond to the families of bijections of the
slots of each sort with the points of that sort. -/
def sortedFillingsEquiv {N : ℕ} (sort : Fin N → σ) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    (∀ s, {i : Fin N // sort i = s} ≃ F.X s) ≃
      {x : Fin N → F.Pt // Function.Injective x ∧ ∀ i, (x i).1 = sort i} :=
  Equiv.ofBijective (fun E => ⟨F.fillingOf sort E, F.fillingOf_injective sort E, fun _ => rfl⟩) (by
    constructor
    · intro E E' h
      have hx : ∀ i, F.fillingOf sort E i = F.fillingOf sort E' i := fun i => congrFun (congrArg Subtype.val h) i
      funext s
      refine Equiv.ext fun ⟨i, hi⟩ => ?_
      have := hx i
      rw [F.fillingOf_eq sort E i hi, F.fillingOf_eq sort E' i hi] at this
      exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    · rintro ⟨x, hinj, hsort⟩
      let f : ∀ s, {i : Fin N // sort i = s} → F.X s := fun s i =>
        cast (congrArg F.X ((hsort i.1).trans i.2)) (x i.1).2
      have hf : ∀ s, Function.Injective (f s) := by
        intro s i j h
        apply Subtype.ext
        apply hinj
        have h1 : HEq (x i.1).2 (x j.1).2 := by
          have := heq_of_eq h
          exact ((cast_heq _ _).symm.trans this).trans (cast_heq _ _)
        exact Sigma.ext (((hsort i.1).trans i.2).trans ((hsort j.1).trans j.2).symm) h1
      have hcard : ∀ s, Fintype.card {i : Fin N // sort i = s} = Fintype.card (F.X s) := by
        intro s
        rw [← full s, Fintype.card_subtype]
        rfl
      let E : ∀ s, {i : Fin N // sort i = s} ≃ F.X s := fun s =>
        Equiv.ofBijective (f s) ((Fintype.bijective_iff_injective_and_card (f s)).2 ⟨hf s, hcard s⟩)
      refine ⟨E, Subtype.ext (funext fun i => ?_)⟩
      change (⟨sort i, f (sort i) ⟨i, rfl⟩⟩ : F.Pt) = x i
      exact Sigma.ext (hsort i).symm (cast_heq _ _))

/-- **The number of sorted fillings**: with as many slots of each sort as points, there are `∏_s (card X_s)!`
injective fillings of the slots by points of the right sorts. -/
theorem card_sortedFillings {N : ℕ} (sort : Fin N → σ) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    Fintype.card {x : Fin N → F.Pt // Function.Injective x ∧ ∀ i, (x i).1 = sort i} =
      ∏ s, (Fintype.card (F.X s)).factorial := by
  rw [← Fintype.card_congr (F.sortedFillingsEquiv sort full), Fintype.card_pi]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hcard : Fintype.card {i : Fin N // sort i = s} = Fintype.card (F.X s) := by
    rw [← full s, Fintype.card_subtype]
    rfl
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard]

/-- **The dimension of a slot resolution of a full frame** is `∏_s (card X_s)!`: it is the trace of the regular
projection, the number of injective fillings of the slots by points of the right sorts. -/
theorem SlotResolution.k_eq_prod_factorial {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)
    (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    k = ∏ s, (Fintype.card (F.X s)).factorial := by
  have h1 : ((k : ℕ) : ℂ) = (F.regularProjectionOn sort).trace := by
    rw [← R.range, Matrix.trace_mul_comm, R.iso, Matrix.trace_one, Fintype.card_fin]
  rw [F.regularProjectionOn_trace sort] at h1
  have h2 : (∑ x : Fin (n + 2) → F.Pt,
      if Function.Injective x then (if ∀ i, (x i).1 = sort i then (1 : ℂ) else 0) else 0) =
      ((Fintype.card {x : Fin (n + 2) → F.Pt // Function.Injective x ∧ ∀ i, (x i).1 = sort i} : ℕ) : ℂ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases a : Function.Injective x <;> by_cases b : ∀ i, (x i).1 = sort i <;> simp [a, b]
  rw [h2, F.card_sortedFillings sort full] at h1
  exact_mod_cast h1

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

/-- **The left multiplications of a special dagger Frobenius product on `X` have dimension `card X`**: `T ↦ T η` is
a linear isomorphism onto the columns, with inverse the left action. -/
theorem finrank_regularAlg {X : Type} [Fintype X] [DecidableEq X] (m : Matrix X (X × X) ℂ) {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η 1) :
    Module.finrank ℂ (regularAlg m laws) = Fintype.card X := by
  let e : regularAlg m laws ≃ₗ[ℂ] Matrix X Unit ℂ :=
    { toFun := fun T => (T : Matrix X X ℂ) * η
      map_add' := fun T S => by
        change ((T : Matrix X X ℂ) + (S : Matrix X X ℂ)) * η = _
        rw [Matrix.add_mul]
      map_smul' := fun a T => by
        change (a • (T : Matrix X X ℂ)) * η = _
        rw [Matrix.smul_mul]
        rfl
      invFun := fun a => ⟨frobeniusLeftAction m a, frobeniusLeftAction_intertwines m a laws.assoc⟩
      left_inv := fun T => by
        apply Subtype.ext
        exact (IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) T.2).symm
      right_inv := fun a => by
        change frobeniusLeftAction m a * η = a
        rw [frobeniusLeftAction_at_unit m a η 1 laws.rightUnit, Matrix.one_mul] }
  rw [e.finrank_eq, Module.finrank_matrix, Fintype.card_unit, mul_one, Module.finrank_self, mul_one]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.OuterOpening

open SymPlGH.Evaluation.Frames

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (O : OuterOpening F)

/-- **The dimension of the reference of an opening on its full frame**: the coordinate space has dimension
`k = ∏_s (card X_s)!`. -/
theorem k_eq_prod_factorial : O.k = ∏ s, (Fintype.card (F.X s)).factorial :=
  CodeFamily.SlotResolution.k_eq_prod_factorial F O.res O.full

/-- **The numbering algebra of an opening on its full frame has dimension `∏_s (card X_s)!`**: the reference, as
the algebra `refAlg` of its left multiplications. -/
theorem finrank_refAlg : Module.finrank ℂ O.refAlg = ∏ s, (Fintype.card (F.X s)).factorial := by
  rw [← O.k_eq_prod_factorial]
  have h := Fine.finrank_regularAlg (F.compMulOf O.sort O.res.ι) O.res.specialDaggerFrobenius
  rw [Fintype.card_fin] at h
  exact h

/-- **Section 44.4, the numbering: `N = N_L ⊗ N_R` has dimension `n_L! n_R!`.** The reference of the joint opening
of two codes on their full frame (the two coarse label wires, with `n_L = card X_L` and `n_R = card X_R` labels), as
the algebra of its left multiplications, has dimension `n_L! n_R!`; so has its coordinate space. -/
theorem finrank_refAlg_two {F₂ : CodeFamily Bool} (O : OuterOpening F₂) :
    Module.finrank ℂ O.refAlg = (Fintype.card (F₂.X false)).factorial * (Fintype.card (F₂.X true)).factorial ∧
      O.k = (Fintype.card (F₂.X false)).factorial * (Fintype.card (F₂.X true)).factorial := by
  rw [O.finrank_refAlg, O.k_eq_prod_factorial, Fintype.prod_bool, mul_comm]
  exact ⟨rfl, rfl⟩

end SymPlGH.Evaluation.Odd.OuterOpening
