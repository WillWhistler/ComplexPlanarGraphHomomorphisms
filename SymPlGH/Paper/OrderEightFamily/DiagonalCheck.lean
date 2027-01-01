module

public import SymPlGH.Paper.OrderEightFamily.GroupCheck
public import SymPlGH.Paper.OrderEightFamily.CoreDefs
public import SymPlGH.Paper.OrderEightFamily.Invariance

/-!
# The diagonal factor over a fixed core: a finite check

Let `K` be one of the twelve cores at order `n` and `M = D K D` with `D = diag (i ^ δ)`,
`δ 0 = 0`. Finite type of `M` forces torsion of four gadget values: the pendant edge, the pendant
edge with a loop at the leaf, the pendant double edge and the path with two edges. The last two
depend on `δ` only through `2 δ`, up to units at the terminals. Writing `δ = s + 2 t` with bit
vectors `s, t`, the check runs over `s` (the two tests depending on `2 δ = 2 s`) and then over `t`
(the two other tests); each `δ` that passes is of group type by the test of `GroupCheck`, or is
carried to the representative of an orbit by a recorded renumbering, scalar and conjugation.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH SymPlGH.Paper SymPlGH.FiniteType SymPlGH.Paper.OpeningTorsion SymPlGH.Paper.OrderEight
open scoped ComplexConjugate

variable {n : ℕ}

/-! ### The matrix `D K D` -/

/-- The exponents of `D K D` for core exponents `Kx` and diagonal exponents `δ`. -/
def dkdExponent (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (x y : Fin n) : ZMod 4 :=
  δ x + δ y + Kx x y

/-- `D K D` over `ℤ[i]`. -/
def dkdG (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) : Matrix (Fin n) (Fin n) GaussianInt :=
  fun x y => gpow (dkdExponent Kx δ x y)

theorem ofExponents_eq_map (E : Fin n → Fin n → ZMod 4) :
    ofExponents E = (Matrix.of fun x y => gpow (E x y)).map GaussianInt.toComplex := by
  ext x y; exact cpow_eq_gpow _

/-! ### Torsion of a list of values -/

/-- All nonzero entries of a list are associated with its first nonzero entry. -/
def listTorsion (l : List GaussianInt) : Bool :=
  match l.find? (fun a => a ≠ 0) with
  | none => true
  | some r => l.all fun a => decide (a = 0 ∨ IsAssoc a r)

theorem listTorsion_of {l : List GaussianInt}
    (h : ∀ a ∈ l, ∀ b ∈ l, a ≠ 0 → b ≠ 0 → IsAssoc a b) : listTorsion l = true := by
  unfold listTorsion
  split
  · rfl
  · rename_i r hr
    have hrl := List.mem_of_find?_eq_some hr
    have hr0 : r ≠ 0 := by simpa using List.find?_some hr
    rw [List.all_eq_true]
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · simp [h a ha r hrl ha0 hr0]

/-- The values of a function on the colours, as a list. -/
def valuesList (f : Fin n → GaussianInt) : List GaussianInt := List.ofFn f

/-- The values of a function of two colours, as a list. -/
def valuesList2 (f : Fin n → Fin n → GaussianInt) : List GaussianInt :=
  (List.ofFn fun x => List.ofFn (f x)).flatten

theorem listTorsion_valuesList {f : Fin n → GaussianInt} (h : GaussTorsion f) :
    listTorsion (valuesList f) = true :=
  listTorsion_of fun a ha b hb ha0 hb0 => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact h i j ha0 hb0

theorem listTorsion_valuesList2 {f : Fin n → Fin n → GaussianInt}
    (h : GaussTorsion fun p : Fin n × Fin n => f p.1 p.2) : listTorsion (valuesList2 f) = true :=
  listTorsion_of fun a ha b hb ha0 hb0 => by
    obtain ⟨la, hla, hala⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hla
    obtain ⟨i', rfl⟩ := List.mem_ofFn.mp hala
    obtain ⟨lb, hlb, hblb⟩ := List.mem_flatten.mp hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hlb
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hblb
    exact h (i, i') (j, j') ha0 hb0

/-! ### The four tests -/

/-- The pendant edge (F1). -/
def pendantG (G : Matrix (Fin n) (Fin n) GaussianInt) (x : Fin n) : GaussianInt := ∑ z, G x z

/-- The pendant edge with a loop at the leaf (F2). -/
def pendantLoopG (G : Matrix (Fin n) (Fin n) GaussianInt) (x : Fin n) : GaussianInt :=
  ∑ z, G x z * G z z

/-- The path with two edges (F3), divided by the unit `i ^ (δ x + δ y)`. -/
def pathS (Kx : Fin n → Fin n → ZMod 4) (σ : Fin n → ZMod 4) (x y : Fin n) : GaussianInt :=
  usumO (List.ofFn fun z => some (σ z + Kx x z + Kx y z))

/-- F1, computed from the exponents. -/
def pendantE (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (x : Fin n) : GaussianInt :=
  usumO (List.ofFn fun z => some (dkdExponent Kx δ x z))

/-- F2, computed from the exponents. -/
def pendantLoopE (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) (x : Fin n) : GaussianInt :=
  usumO (List.ofFn fun z => some (dkdExponent Kx δ x z + dkdExponent Kx δ z z))

theorem pendantE_eq (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) :
    pendantE Kx δ = pendantG (dkdG Kx δ) := by
  funext x; simp [pendantE, pendantG, usumO_ofFn, optPow, dkdG]

theorem pendantLoopE_eq (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) :
    pendantLoopE Kx δ = pendantLoopG (dkdG Kx δ) := by
  funext x; simp [pendantLoopE, pendantLoopG, usumO_ofFn, optPow, dkdG, gpow_add]

theorem pathS_eq (Kx : Fin n → Fin n → ZMod 4) (σ : Fin n → ZMod 4) (x y : Fin n) :
    pathS Kx σ x y = ∑ z, gpow (σ z + Kx x z + Kx y z) := by
  simp [pathS, usumO_ofFn, optPow]

/-- The test that depends on `σ = 2 δ` only: F3. -/
def passSigma (Kx : Fin n → Fin n → ZMod 4) (σ : Fin n → ZMod 4) : Bool :=
  listTorsion (valuesList2 (pathS Kx σ))

/-- The two other tests: F1 and F2. -/
def passDelta (Kx : Fin n → Fin n → ZMod 4) (δ : Fin n → ZMod 4) : Bool :=
  listTorsion (valuesList (pendantE Kx δ)) && listTorsion (valuesList (pendantLoopE Kx δ))

theorem isGaussUnit_gpow (k : ZMod 4) : IsGaussUnit (gpow k) := by
  revert k; decide

theorem gaussTorsion_one_terminal {M : Matrix (Fin n) (Fin n) ℂ} (hM : FiniteType M)
    {g : Fin n → GaussianInt} {f : (Fin 1 → Fin n) → ℂ} (hf : f ∈ ordinaryMarkedTensors M 1)
    (hfg : ∀ x, f ![x] = (g x : ℂ)) : GaussTorsion g := by
  have ht := ordinary_oneTerminal_torsion M ((finiteType_iff_ordinaryFRT M).1 hM) f hf
  refine gaussTorsion_of_hasTorsionRatios fun i j hi hj => ?_
  have := ht ![i] ![j] (by rwa [hfg]) (by rwa [hfg])
  rwa [hfg, hfg] at this

theorem gaussTorsion_two_terminals {M : Matrix (Fin n) (Fin n) ℂ} (hM : FiniteType M)
    {g : Fin n → Fin n → GaussianInt} {f : (Fin 2 → Fin n) → ℂ}
    (hf : f ∈ ordinaryMarkedTensors M 2) (hfg : ∀ x y, f ![x, y] = (g x y : ℂ)) :
    GaussTorsion fun p : Fin n × Fin n => g p.1 p.2 := by
  have ht := ordinary_twoTerminal_torsion M ((finiteType_iff_ordinaryFRT M).1 hM) f hf
  refine gaussTorsion_of_hasTorsionRatios fun i j hi hj => ?_
  have := ht ![i.1, i.2] ![j.1, j.2] (by rwa [hfg]) (by rwa [hfg])
  rwa [hfg, hfg] at this

theorem two_mul_eq_of_bits (s t : ZMod 2) : (2 : ZMod 4) * (lift s + 2 * lift t) = 2 * lift s := by
  revert s t; decide

/-- **The tests from finite type.** -/
theorem pass_of_finiteType (Kx : Fin n → Fin n → ZMod 4) (s t : Fin n → ZMod 2)
    (hM : FiniteType (ofExponents (dkdExponent Kx fun x => lift (s x) + 2 * lift (t x)))) :
    passSigma Kx (fun x => 2 * lift (s x)) = true ∧
      passDelta Kx (fun x => lift (s x) + 2 * lift (t x)) = true := by
  set δ : Fin n → ZMod 4 := fun x => lift (s x) + 2 * lift (t x) with hδ
  have hσ : ∀ x, (2 : ZMod 4) * δ x = 2 * lift (s x) := fun x => two_mul_eq_of_bits _ _
  have hmap := ofExponents_eq_map (dkdExponent Kx δ)
  set M := ofExponents (dkdExponent Kx δ)
  have hentry : ∀ x y, M x y = (dkdG Kx δ x y : ℂ) := fun x y => by rw [hmap]; rfl
  refine ⟨?_, ?_⟩
  · simp only [passSigma]
    refine listTorsion_valuesList2 ?_
    refine gaussTorsion_unit_mul (e := fun p => gpow (δ p.1 + δ p.2))
      (fun _ => isGaussUnit_gpow _) ?_
    refine gaussTorsion_two_terminals (g := fun x y => gpow (δ x + δ y) * pathS Kx _ x y) hM
      (star2_mem M 1 1 0) fun x y => ?_
    simp only [hentry, pow_zero, mul_one, pow_one, pathS_eq, map_mul, map_sum, Finset.mul_sum,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [dkdG, ← map_mul, ← gpow_add]
    congr 2
    have := hσ z
    simp only [dkdExponent]
    linear_combination this
  · simp only [passDelta, Bool.and_eq_true, pendantE_eq, pendantLoopE_eq]
    refine ⟨listTorsion_valuesList ?_, listTorsion_valuesList ?_⟩
    · refine gaussTorsion_one_terminal hM (star1_mem M 1 0) fun x => ?_
      simp only [hentry, pow_zero, mul_one, pow_one, pendantG, map_sum, Matrix.cons_val_zero]
    · refine gaussTorsion_one_terminal hM (star1_mem M 1 1) fun x => ?_
      simp only [hentry, pow_one, pendantLoopG, map_sum, map_mul, Matrix.cons_val_zero]

end SymPlGH.Paper.OrderEightFamily
