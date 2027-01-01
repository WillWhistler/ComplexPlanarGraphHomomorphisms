module

public import SymPlGH.Paper.OrderEightFamily.FamilyFiniteTypeParity
public import SymPlGH.Paper.OrderEight.Assembly
public import SymPlGH.Paper.OpeningTorsion

/-!
# The thirty-two matrices: values, torsion and finite type

For each of the thirty-two matrices `N = C^{ε,j,k,l}`:

* (a) on every plane multigraph, loops allowed, `Z_N(G) ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}` in `ℚ(i)`,
  that is `{0} ∪ {u 2^(k/2) : u⁸ = 1}` in `ℂ`;
* (b) every gadget of `N` with one or two terminals has a torsion value;
* (c) `N` has finite type.

For (a): if no vector is supported the value is `0`. Otherwise it is `2^n conj F(λ₀)` times the
sum of `i^ψ` over a coset of the radical `S_l`; `F(λ₀)` is a Gauss sum of a phase of degree two,
and the third differences of `ψ` are `t₃ + 2 t₄ ≡ 0 (mod 4)` on a plane multigraph, so both lie
in the value set. (b) and (c) follow from (a) alone, as for `C`: the entries are fourth roots of
unity, the conjugate of an entry is its cube, and the values of plane graphs labelled by `N` or
its conjugate lie in `{0}` and a finitely generated group.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Paper.OrderEight
open scoped Classical

section Values

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- **Theorem (the thirty-two matrices), (a), in `ℚ(i)`.** On every plane multigraph,
`Z_N(G) ∈ {0} ∪ {u (1 + i)^k : u⁴ = 1}`. -/
theorem family_value (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (hG : G.IsPlane) :
    IsGaussValue (partitionFunction G (familyMatrix e j k l)) := by
  obtain ⟨lam₀, h₀⟩ := exists_cutCharacter G
  by_cases hsupp : ∃ y₀, IsSupported G k l y₀
  swap
  · push Not at hsupp
    rw [partitionFunction_family_eq_phaseSum G h₀ e j k l,
      Finset.filter_false_of_mem fun y _ => hsupp y, Finset.sum_empty, mul_zero]
    exact IsGaussValue.zero
  obtain ⟨y₀, hy₀⟩ := hsupp
  rw [partitionFunction_family_eq_radicalSum G h₀ e j hy₀]
  refine ((IsGaussValue.pow_two _).mul (cutGaussSum_isGaussValue G lam₀).conj).mul ?_
  refine gaussSum_isGaussValue _ (famRadical G l) rfl _ fun s a b c => ?_
  rw [thirdDiff_restrict]
  have hx : IsSupported G k l (y₀ + s) := (isSupported_add_iff G hy₀ s).mpr s.2
  rw [thirdDiff_famPhase G h₀ e j hx a.2 b.2 c.2]
  have h := family_parity hG hx.1 a.2 b.2 c.2
  have hc := natCast_zmod_four_eq_zero h
  push_cast at hc
  exact hc

theorem familyMatrix_map (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (familyMatrix e j k l).map toComplex = family e j k l := by
  ext a b
  simp only [Matrix.map_apply, familyMatrix, ipow, map_pow, toComplex_gaussI, family,
    ofExponents, cpow]

theorem partitionFunction_map {q : ℕ} (M : Matrix (Fin q) (Fin q) GaussianRat) :
    partitionFunction G (M.map toComplex) = toComplex (partitionFunction G M) := by
  simp only [partitionFunction, map_sum, map_prod, Matrix.map_apply]

/-- **Theorem (the thirty-two matrices), (a).** On every plane multigraph, loops and parallel
edges allowed, `Z_N(G) ∈ {0} ∪ {u 2^(k/2) : u⁸ = 1}`. -/
theorem family_value_complex (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (hG : G.IsPlane) :
    IsEighthRootValue (partitionFunction G (family e j k l)) := by
  rw [← familyMatrix_map, partitionFunction_map]
  exact (family_value G e j k l hG).complex

end Values

/-! ### Torsion and finite type -/

theorem familyMatrix_rays (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) (m : ℕ) :
    (SymPlGH.projectiveRay GaussianRat ''
      SymPlGH.FiniteType.ordinaryMarkedTensors (familyMatrix e j k l) m).Finite :=
  finite_rays_of_isGaussValue _ (familyMatrix_symm e j k l) (familyMatrix_pow_four e j k l)
    (fun G hG => family_value G e j k l hG) m

/-- **Theorem (the thirty-two matrices), (b), two terminals**: any two nonzero entries of the
value of a plane gadget of `N` with two terminals on its outer face have a ratio of finite
order. -/
theorem familyMatrix_gadget_torsion_two (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2)
    {f : (Fin 2 → Fin 8) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues (familyMatrix e j k l) 2) (x y : Fin 2 → Fin 8)
    (hx : f x ≠ 0) (hy : f y ≠ 0) : IsOfFinOrder (f x / f y) :=
  torsion_two _ (familyMatrix_rays e j k l 2) hf x y hx hy

/-- **Theorem (the thirty-two matrices), (b), one terminal.** -/
theorem familyMatrix_gadget_torsion_one (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2)
    {f : (Fin 1 → Fin 8) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues (familyMatrix e j k l) 1) (x y : Fin 1 → Fin 8)
    (hx : f x ≠ 0) (hy : f y ≠ 0) : IsOfFinOrder (f x / f y) :=
  torsion_one _ (familyMatrix_rays e j k l 2) hf x y hx hy

/-- Finite type of `N` over `ℚ(i)`. -/
theorem familyMatrix_finiteType (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    SymPlGH.Paper.FiniteType (familyMatrix e j k l) :=
  finiteType_of_isGaussValue _ (familyMatrix_symm e j k l) (familyMatrix_pow_four e j k l)
    (fun G hG => family_value G e j k l hG)

/-- **Theorem (the thirty-two matrices), (c).** Each of the thirty-two matrices `C^{ε,j,k,l}`
has finite type. -/
theorem family_finiteType (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    SymPlGH.Paper.FiniteType (family e j k l) := by
  rw [← familyMatrix_map, SymPlGH.Paper.finiteType_iff_ordinaryFRT]
  exact (SymPlGH.FiniteType.ordinaryFRT_map_iff _ toComplex.toRingHom).2
    ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 (familyMatrix_finiteType e j k l))

/-- **Theorem (the thirty-two matrices), (b), in `ℂ`, two terminals**: the nonzero entries of a
two-terminal value of `C^{ε,j,k,l}` have ratios of finite order. -/
theorem family_twoTerminal_torsion (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    ∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 2,
      SymPlGH.HasTorsionRatios f :=
  SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _
    ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 (family_finiteType e j k l))

/-- **Theorem (the thirty-two matrices), (b), in `ℂ`, one terminal.** -/
theorem family_oneTerminal_torsion (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    ∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 1,
      SymPlGH.HasTorsionRatios f :=
  SymPlGH.Paper.OpeningTorsion.ordinary_oneTerminal_torsion _
    ((SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 (family_finiteType e j k l))

/-- **Theorem (the thirty-two matrices).** For each of the thirty-two matrices
`N = C^{ε,j,k,l}`: (a) its values on plane multigraphs lie in `{0} ∪ {u 2^(k/2) : u⁸ = 1}`;
(b) every gadget with one or two terminals has a torsion value; (c) `N` has finite type. -/
theorem family_thirtyTwo (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) :
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      IsEighthRootValue (partitionFunction G (family e j k l))) ∧
    (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 1,
      SymPlGH.HasTorsionRatios f) ∧
    (∀ f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (family e j k l) 2,
      SymPlGH.HasTorsionRatios f) ∧
    SymPlGH.Paper.FiniteType (family e j k l) :=
  ⟨fun G hG => family_value_complex G e j k l hG, family_oneTerminal_torsion e j k l,
    family_twoTerminal_torsion e j k l, family_finiteType e j k l⟩

end SymPlGH.Paper.OrderEightFamily
