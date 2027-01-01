module

public import SymPlGH.Decision.Run.LiftShore

/-!
# The computed lift data of an ordinary edge

Lemma 20.5 in ordinary mode (`OrdinaryLift.Input`): when the moduli
of the entries are the rationals of a code, the levels, the common
denominator, the multiplicities and the bases are the computed ones
(`ord_levQ_eq`, `ord_den_eq`, `ord_nu_eq`, `ord_base_eq`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Structure SymPlGH.Structure.OrdinaryLift SymPlGH.GHStatement

namespace Lift

variable {q : ℕ} (I : OrdinaryLift.Input q) (m : List (List (ℕ × ℕ)))
  (hm : ∀ (x y : Fin q), I.ρ x y = LiftRat.qPair (modAt m x y))

include hm in
/-- The computed levels of the ordinary lift are the rational levels. -/
theorem ord_levQ_eq (x : Fin q) : I.L x = LiftRat.levQ m q x := by
  rw [LiftRat.levQ, foldl_add_eq_sum, zero_add, ← Fin.sum_univ_eq_sum_range
    (fun y => LiftRat.qPair (modAt m x y) * LiftRat.qPair (modAt m x y))]
  unfold Input.L
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hm, sq]

include hm in
/-- The computed denominator of the ordinary lift is the rational denominator. -/
theorem ord_den_eq : I.den = LiftRat.denQ m q q := by
  have hlev : I.levels = (Finset.range q).image (LiftRat.levQ m q) := by
    ext v
    simp only [Input.levels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.isLt, (ord_levQ_eq I m hm x).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, ord_levQ_eq I m hm ⟨x, hx⟩⟩
  rw [LiftRat.denQ_eq, LiftRat.denOf_eq, ← hlev, Input.den]
  unfold Input.value
  rw [← Finset.prod_coe_sort I.levels]
  exact Fintype.prod_equiv I.levels.equivFin.symm _ _ fun _ => rfl

include hm in
/-- The multiplicity of row `x` is the multiplicity of its level. -/
theorem ord_nu_eq (x : Fin q) : LiftRat.nuOf m q q I.k x = I.ν (I.levIdx x) := by
  unfold LiftRat.nuOf LiftRat.natLev Input.ν Input.natLevel
  rw [I.value_levIdx, ord_levQ_eq I m hm, ord_den_eq I m hm]
  congr 2
  have : 0 ≤ (LiftRat.levQ m q x).num := by
    rw [← ord_levQ_eq I m hm]; exact (Rat.num_pos.mpr (I.L_pos x)).le
  omega

/-- **The base from a row proportional to row `0` at the same level.** -/
theorem ord_base_eq (x x' : Fin q) (hp : RowsProportional I.A x' I.y0) (hL : I.L x' = I.L x) :
    I.base x = I.ρ x' I.y0 / I.ρ I.y0 I.y0 := by
  have hc : twinClassOf I.M x' = twinClassOf I.M I.y0 := (I.rowsProportional_iff_class _ _).1 hp
  have hβ : I.β (I.atLevel x) = I.β x' := by
    refine I.β_eq_of (by rw [I.atLevel_L, hL]) ?_
    rw [I.o_eq_of_class (I.atLevel_class x), I.o_eq_of_class hc]
    rfl
  rw [Input.base, hβ, Input.β, Input.β, I.o_eq_of_class hc]
  have h1 : (I.ρ (I.o I.y0) I.y0) ≠ 0 := (I.ρ_pos _ _).ne'
  have h2 : (I.ρ I.y0 I.y0) ≠ 0 := (I.ρ_pos _ _).ne'
  show I.ρ x' I.y0 / I.ρ (I.o I.y0) I.y0 / (I.ρ I.y0 I.y0 / I.ρ (I.o I.y0) I.y0) = _
  field_simp

end Lift

end SymPlGH.Decision.Run
