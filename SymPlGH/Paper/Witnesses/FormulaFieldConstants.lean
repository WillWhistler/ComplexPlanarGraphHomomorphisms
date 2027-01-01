module

public import SymPlGH.Paper.Witnesses.FormulaField
public import SymPlGH.Paper.Witnesses.FormulaFieldPeriodic
public import SymPlGH.Paper.Formula.OrdinaryExplicit

/-!
# The constants of the evaluation formula in one exact field

For Theorem 4.1. Let `J(ζ p^u) = ζ g^u` be the map back
from the purification, sending each purified entry to an algebraic number
(the original entry, a value of an exact field). Then, for a presentation of
the lift with scale `λ`, gauges `θ` and parameters `κ_ν`:

* `λ`, `J(λ)`, every `J(κ_ν)` and every `θ` are algebraic, and so is
  `u_x = J(b_{l_x})`, the image of the base of the level of `x`
  (`ExactPurified`, closed under products, inverses, roots of unity and
  moduli);
* the local factor `R(d)` is an exponential polynomial with algebraic data
  (`localFactor_expPoly`).

`ordinary_formulaField` and `sorted_formulaField` place all of them in one
exact field `L` containing the field `F` of the original edge and the field
`F₀` of the sheet: the edge scalar `J(λ)/λ`, the couplings `J(κ_ν)`, the
gauges `θ_p` of the lift, the phases `φ_x = θ_{ι x} u_x` of the original
colours (so the pin factors `φ_{x_v}/θ_{p_v}` are quotients in `L`), and
the local factors `R_s(d)`, which are computable in polynomial time from
the unary degree `d`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Paper.Formula
open SymPlGH.Complexity SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem
open scoped BigOperators

section Purified

variable {U : Type} [CommGroup U] (π : U →* ℚˣ) (γ : U →* ℂˣ)

/-- `z` is in the group of `J`, and both `z` and `J(z)` are algebraic. -/
def ExactPurified (z : ℂ) : Prop :=
  IsPurified π z ∧ z ∈ algNumbers ∧ transport π γ z ∈ algNumbers

variable {π γ} (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
include inj pos

theorem ExactPurified.mul {z w : ℂ} (hz : ExactPurified π γ z) (hw : ExactPurified π γ w) :
    ExactPurified π γ (z * w) :=
  ⟨isPurified_mul π hz.1 hw.1, mul_mem hz.2.1 hw.2.1, by
    rw [transport_mul inj pos hz.1 hw.1]; exact mul_mem hz.2.2 hw.2.2⟩

theorem ExactPurified.inv {z : ℂ} (hz : ExactPurified π γ z) : ExactPurified π γ z⁻¹ :=
  ⟨isPurified_inv π hz.1, inv_mem hz.2.1, by
    rw [transport_inv inj pos hz.1]; exact inv_mem hz.2.2⟩

theorem ExactPurified.div {z w : ℂ} (hz : ExactPurified π γ z) (hw : ExactPurified π γ w) :
    ExactPurified π γ (z / w) := by
  rw [div_eq_mul_inv]
  exact (hz.mul inj pos) (hw.inv inj pos)

theorem exactPurified_of_isOfFinOrder {ζ : ℂ} (hζ : IsOfFinOrder ζ) : ExactPurified π γ ζ :=
  ⟨isPurified_of_isOfFinOrder π hζ, torsion_mem_algNumbers hζ, by
    rw [transport_isOfFinOrder inj pos hζ]; exact torsion_mem_algNumbers hζ⟩

/-- The modulus of an element of the group of `J` is in it, with `J` of the
modulus algebraic when `J` of the element is. -/
theorem ExactPurified.norm {z : ℂ} (hz : ExactPurified π γ z) :
    ExactPurified π γ ((‖z‖ : ℝ) : ℂ) := by
  obtain ⟨⟨ζ, hζ, u, rfl⟩, -, hJ⟩ := hz
  have hn : ((‖ζ * (((π u : ℚˣ) : ℚ) : ℂ)‖ : ℝ) : ℂ) = 1 * (((π u : ℚˣ) : ℚ) : ℂ) := by
    rw [norm_mul, IsOfFinOrder.norm_eq_one hζ, one_mul, Complex.norm_ratCast,
      abs_of_pos (by exact_mod_cast pos u), one_mul]
    push_cast; rfl
  rw [hn]
  refine ⟨⟨1, IsOfFinOrder.one, u, rfl⟩, mul_mem (one_mem _) (SubfieldClass.ratCast_mem _ _), ?_⟩
  rw [transport_eq inj pos IsOfFinOrder.one]
  rw [transport_eq inj pos hζ] at hJ
  have hz0 : ζ ≠ 0 := ne_zero_of_finOrder hζ
  have : 1 * ((γ u : ℂˣ) : ℂ) = ζ⁻¹ * (ζ * ((γ u : ℂˣ) : ℂ)) := by field_simp
  rw [this]
  exact mul_mem (inv_mem (torsion_mem_algNumbers hζ)) hJ

/-- **The scale and the parameters are exact** (for Theorem 4.1): a pair of word zero shows that
`λ` belongs to the group, and a single flip compared with zero shows the same for each `κ_ν`. For a
presentation of a table whose
entries are in the group of `J` with algebraic values and images, the scale
and every parameter are too. -/
theorem exactPurified_scale_axis {m n : ℕ} {D : Fin m → Fin n → ℂ} (G : GridPresentation D)
    (hm : 0 < m) (hD : ∀ i j, ExactPurified π γ (D i j)) :
    ExactPurified π γ G.scale ∧ ∀ ν, ExactPurified π γ (G.axis ν) := by
  classical
  have tor := fun {ζ : ℂ} (h : IsOfFinOrder ζ) => exactPurified_of_isOfFinOrder (γ := γ) inj pos h
  obtain ⟨i, -, hi⟩ := G.left_onto (G.leftCore ⟨0, hm⟩) (fun _ => false)
  obtain ⟨j, -, hj⟩ := G.right_onto (G.leftCore ⟨0, hm⟩) (fun _ => false)
  have e := G.entry i j
  rw [hi, hj, wordFactor_self, mul_one] at e
  have rest := ((tor (G.leftPhase_torsion i)).mul inj pos (tor (G.rightPhase_torsion j))).mul inj
      pos
    (tor (G.core_torsion (G.leftCore i) (G.rightCore j)))
  have hne : G.leftPhase i * G.rightPhase j * G.core (G.leftCore i) (G.rightCore j) ≠ 0 :=
    isPurified_ne_zero π pos rest.1
  have hscale : ExactPurified π γ G.scale := by
    have : G.scale = D i j / (G.leftPhase i * G.rightPhase j * G.core (G.leftCore i)
        (G.rightCore j)) := by
      rw [e, eq_div_iff hne]; ring
    rw [this]
    exact (hD i j).div inj pos rest
  refine ⟨hscale, fun ν => ?_⟩
  obtain ⟨j', -, hj'⟩ := G.right_onto (G.leftCore ⟨0, hm⟩)
    (Function.update (fun _ => false) ν true)
  have flip : wordFactor G.axis (fun _ => false) (Function.update (fun _ => false) ν true) =
      G.axis ν := by
    unfold wordFactor
    rw [Finset.prod_eq_single ν]
    · simp
    · intro b _ hb
      simp [Function.update_of_ne hb]
    · simp
  have e' := G.entry i j'
  rw [hi, hj', flip] at e'
  have rest' := ((hscale.mul inj pos (tor (G.leftPhase_torsion i))).mul inj pos
    (tor (G.rightPhase_torsion j'))).mul inj pos
        (tor (G.core_torsion (G.leftCore i) (G.rightCore j')))
  have hne' := isPurified_ne_zero π pos rest'.1
  have : G.axis ν = D i j' / (G.scale * G.leftPhase i * G.rightPhase j' *
      G.core (G.leftCore i) (G.rightCore j')) := by
    rw [e', eq_div_iff hne']; ring
  rw [this]
  exact (hD i j').div inj pos rest'

end Purified

/-! ### Assembly in one field -/

/-- The data of an exponential polynomial with algebraic constants. -/
def IsAlgExpPoly (R : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a β : ι → ℂ), (∀ i, IsAlgebraic ℚ (a i)) ∧
    (∀ i, IsAlgebraic ℚ (β i)) ∧ ∀ d, R d = ∑ i, a i * β i ^ d

/-- Finitely many algebraic constants and finitely many exponential
polynomials with algebraic data lie in one exact field with `F` and `F₀`;
the exponential polynomials are computable there in polynomial time from the
unary exponent. -/
theorem exists_formulaField_expPoly (F F₀ : ExactFieldPresentation) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → ℂ) (hc : ∀ i, IsAlgebraic ℚ (c i)) (R : κ → ℕ → ℂ)
    (hR : ∀ s, IsAlgExpPoly (R s)) :
    ∃ (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : F₀.K →+* L.K) (k : ι → L.K)
      (RL : κ → ℕ → L.K),
      (∀ x, L.complexEmbedding (e x) = F.complexEmbedding x) ∧
      (∀ x, L.complexEmbedding (e₀ x) = F₀.complexEmbedding x) ∧
      (∀ i, L.complexEmbedding (k i) = c i) ∧
      (∀ s d, L.complexEmbedding (RL s d) = R s d) ∧
      (∀ s, ∃ (τ : Type) (_ : Fintype τ) (a β : τ → L.K), ∀ d, RL s d = ∑ i, a i * β i ^ d) ∧
      ∀ s, PolytimeComputable unaryNatBitEncoding (exactValueBits L) (RL s) := by
  classical
  choose T hT a β ha hβ hRe using hR
  let J := ι ⊕ (Σ s, T s) ⊕ (Σ s, T s)
  let c' : J → ℂ := fun j => match j with
    | .inl i => c i
    | .inr (.inl ⟨s, t⟩) => a s t
    | .inr (.inr ⟨s, t⟩) => β s t
  have hc' : ∀ j, IsAlgebraic ℚ (c' j) := by
    rintro (i | ⟨s, t⟩ | ⟨s, t⟩)
    · exact hc i
    · exact ha s t
    · exact hβ s t
  obtain ⟨L, e, e₀, k, he, he₀, hk⟩ := exists_formulaField F F₀ c' hc'
  let RL : κ → ℕ → L.K := fun s d =>
    ∑ t, k (.inr (.inl ⟨s, t⟩)) * k (.inr (.inr ⟨s, t⟩)) ^ d
  refine ⟨L, e, e₀, fun i => k (.inl i), RL, he, he₀, fun i => hk (.inl i), fun s d => ?_,
    fun s => ⟨T s, hT s, _, _, fun _ => rfl⟩, fun s => expPoly_polytime L _ _⟩
  simp only [RL, map_sum, map_mul, map_pow, hk, hRe s d]
  rfl

/-! ### Ordinary mode -/

section Ordinary

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **The constants of (5) in ordinary mode are algebraic.** At the data of
`ordinary_formula_explicit_of_transport`, with algebraic original entries,
the scale `λ`, `J(λ)`, `J(κ_ν)`, the gauges, the images `u_x = J(b_{l_x})`
are algebraic and the local factor is an exponential polynomial with
algebraic data. -/
theorem ordinary_constants_algebraic {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin q → Fin q → ℂ)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧ transport π γ (I.A x y) = A x y)
    (hA : ∀ x y, IsAlgebraic ℚ (A x y)) :
    IsAlgebraic ℚ (transport π γ G.scale / G.scale) ∧
      (∀ ν, IsAlgebraic ℚ (transport π γ (G.axis ν))) ∧
      (∀ p, IsAlgebraic ℚ (G.leftPhase p)) ∧
      (∀ x, IsAlgebraic ℚ ((transport π γ (I.w x))⁻¹)) ∧
      IsAlgExpPoly (ordinaryFactor π γ I) := by
  have hAx : ∀ x y, ExactPurified π γ (I.A x y) := fun x y =>
    ⟨(hcoord x y).1, mem_algNumbers.mpr (ExactFieldPresentation.isAlgebraic_complexEmbedding _ _),
      by rw [(hcoord x y).2]; exact mem_algNumbers.mpr (hA x y)⟩
  have hρ : ∀ x y, ExactPurified π γ ((I.ρ x y : ℚ) : ℂ) := by
    intro x y
    have h := (hAx x y).norm inj pos
    rwa [I.norm_A, Complex.ofReal_ratCast] at h
  have hβ : ∀ z, ExactPurified π γ ((I.β z : ℚ) : ℂ) := by
    intro z
    simp only [OrdinaryLift.Input.β, Rat.cast_div]
    exact (hρ _ _).div inj pos (hρ _ _)
  have hbase : ∀ z, ExactPurified π γ ((I.base z : ℚ) : ℂ) := by
    intro z
    simp only [OrdinaryLift.Input.base, Rat.cast_div]
    exact (hβ _).div inj pos (hβ _)
  have hw : ∀ x, ExactPurified π γ (I.w x) := fun x => (hbase x).inv inj pos
  have hD : ∀ i j, ExactPurified π γ ((EdgeProblem.ordinary I.lift).entry i j) := by
    intro i j
    rw [I.lift_entry]
    exact ((hAx _ _).mul inj pos (hw _)).mul inj pos (hw _)
  obtain ⟨i0, -⟩ := I.E_surjective ⟨0, I.positive⟩
  obtain ⟨hs, hκ⟩ := exactPurified_scale_axis inj pos G (Fin.pos i0) hD
  have hu : ∀ x, IsAlgebraic ℚ ((transport π γ (I.w x))⁻¹) := fun x =>
    mem_algNumbers.mp (inv_mem (hw x).2.2)
  refine ⟨mem_algNumbers.mp (div_mem hs.2.2 hs.2.1), fun ν => mem_algNumbers.mp (hκ ν).2.2,
    fun p => mem_algNumbers.mp (torsion_mem_algNumbers (G.leftPhase_torsion p)), hu, ?_⟩
  exact localFactor_expPoly I.A I.pass.1 I.power.2.1 (by exact_mod_cast I.den_pos) _
    (rowPhase_isOfFinOrder I.A I.positive I.zeroFree I.specialized)
    (fun x y => ExactFieldPresentation.isAlgebraic_complexEmbedding _ _)
    (by rw [Complex.ofReal_natCast]; exact mem_algNumbers.mp (natCast_mem _ _))
    hu

/-- **The constants of the formula of Theorem 4.1 in one exact field, ordinary mode**. At the data
of `ordinary_formula_explicit_of_transport`, with
`A = F.complexEmbedding ∘ M` the table of an exact field `F`, and any exact
field `F₀` (the field of the sheet), there are an exact field `L` with maps
from `F` and `F₀` keeping complex values, and elements of `L` reading the
edge scalar `J(λ)/λ`, the couplings `J(κ_ν)`, the gauges `θ_p` of the lift,
the phases `φ_x = θ_{ι x} J(b_{l_x})` of the original colours, and the local
factor `R(d)` at every degree. In `L` the local factor is an exponential
polynomial `R(d) = ∑_i a_i β_i^d`, computable in polynomial time from the
unary degree. -/
theorem ordinary_formulaField {q : ℕ} (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (F F₀ : ExactFieldPresentation) (M : Fin q → Fin q → F.K)
    (hcoord : ∀ x y, IsPurified π (I.A x y) ∧
      transport π γ (I.A x y) = F.complexEmbedding (M x y)) :
    ∃ (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : F₀.K →+* L.K) (scalar : L.K)
      (coupling : G.Axis → L.K) (gauge : Fin (EdgeProblem.ordinary I.lift).rows → L.K)
      (phase : Fin q → L.K) (R : ℕ → L.K),
      (∀ x, L.complexEmbedding (e x) = F.complexEmbedding x) ∧
      (∀ x, L.complexEmbedding (e₀ x) = F₀.complexEmbedding x) ∧
      L.complexEmbedding scalar = transport π γ G.scale / G.scale ∧
      (∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν)) ∧
      (∀ p, L.complexEmbedding (gauge p) = G.leftPhase p) ∧
      (∀ x, L.complexEmbedding (phase x) =
        G.leftPhase (Function.surjInv I.E_surjective x) * (transport π γ (I.w x))⁻¹) ∧
      (∀ d, L.complexEmbedding (R d) = ordinaryFactor π γ I d) ∧
      (∃ (τ : Type) (_ : Fintype τ) (a β : τ → L.K), ∀ d, R d = ∑ i, a i * β i ^ d) ∧
      PolytimeComputable unaryNatBitEncoding (exactValueBits L) R := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ordinary_constants_algebraic I G inj pos _ hcoord
    (fun x y => ExactFieldPresentation.isAlgebraic_complexEmbedding F (M x y))
  let c : Unit ⊕ G.Axis ⊕ Fin (EdgeProblem.ordinary I.lift).rows ⊕ Fin q → ℂ := fun j =>
    match j with
    | .inl _ => transport π γ G.scale / G.scale
    | .inr (.inl ν) => transport π γ (G.axis ν)
    | .inr (.inr (.inl p)) => G.leftPhase p
    | .inr (.inr (.inr x)) =>
        G.leftPhase (Function.surjInv I.E_surjective x) * (transport π γ (I.w x))⁻¹
  have hc : ∀ j, IsAlgebraic ℚ (c j) := by
    rintro (_ | ν | p | x)
    · exact h1
    · exact h2 ν
    · exact h3 p
    · exact mem_algNumbers.mp (mul_mem (mem_algNumbers.mpr (h3 _)) (mem_algNumbers.mpr (h4 x)))
  obtain ⟨L, e, e₀, k, RL, he, he₀, hk, hR, hform, hfp⟩ :=
    exists_formulaField_expPoly F F₀ c hc (fun _ : Unit => ordinaryFactor π γ I) (fun _ => h5)
  exact ⟨L, e, e₀, k (.inl ()), fun ν => k (.inr (.inl ν)), fun p => k (.inr (.inr (.inl p))),
    fun x => k (.inr (.inr (.inr x))), RL (), he, he₀, hk _, fun ν => hk _, fun p => hk _,
    fun x => hk _, hR (), hform (), hfp ()⟩

end Ordinary

/-! ### Sorted mode -/

section Sorted

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- On one sorted shore whose entries are in the group of `J` with algebraic
images, the weights `u_x = J(b_{l_x})` are algebraic, the inverse bases are in
the group with algebraic images, and the local factor of the shore is an
exponential polynomial with algebraic data. -/
theorem shore_constants_algebraic {l r : ℕ} (S : SortedLift.Shore l r) (k : ℕ)
    (power : ∀ x d, RowActive S.A x d → rowProfileValue S.A x d k ≠ 0)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hS : ∀ x y, IsPurified π (S.A x y)) (hJ : ∀ x y, IsAlgebraic ℚ (transport π γ (S.A x y))) :
    (∀ x, ExactPurified π γ (S.w x)) ∧ IsAlgExpPoly (shoreFactor π γ S k) := by
  have hAx : ∀ x y, ExactPurified π γ (S.A x y) := fun x y =>
    ⟨hS x y,
      mem_algNumbers.mpr (ExactFieldPresentation.isAlgebraic_complexEmbedding _ _),
      mem_algNumbers.mpr (hJ x y)⟩
  have hρ : ∀ x y, ExactPurified π γ ((S.ρ x y : ℚ) : ℂ) := by
    intro x y
    have h := (hAx x y).norm inj pos
    rwa [S.norm_A, Complex.ofReal_ratCast] at h
  have hβ : ∀ z, ExactPurified π γ ((S.β z : ℚ) : ℂ) := by
    intro z
    simp only [SortedLift.Shore.β, Rat.cast_div]
    exact (hρ _ _).div inj pos (hρ _ _)
  have hw : ∀ x, ExactPurified π γ (S.w x) := fun x => by
    simp only [SortedLift.Shore.w, SortedLift.Shore.base]
    exact (hβ _).inv inj pos
  refine ⟨hw, ?_⟩
  exact localFactor_expPoly S.A S.law power (by exact_mod_cast S.den_pos) _
    (rowPhase_isOfFinOrder S.A S.posR S.zeroFree S.specialized)
    (fun x y => ExactFieldPresentation.isAlgebraic_complexEmbedding _ _)
    (by rw [Complex.ofReal_natCast]; exact mem_algNumbers.mp (natCast_mem _ _))
    (fun x => mem_algNumbers.mp (inv_mem (hw x).2.2))

/-- **The constants of the formula of Theorem 4.1 in one exact field, sorted mode**. At the data of
`sorted_formula_of_transport`, with `A` the complex
block of an exact field `F` (here the field of the sorted input), and any
exact field `F₀`, there are an exact field `L` with maps from `F` and `F₀`
keeping complex values, and elements of `L` reading the edge scalar
`J(λ)/λ`, the couplings `J(κ_ν)`, the gauges of the lift on both shores,
the phases `θ_{ι x} J(b_{l_x})` of the original rows and columns, and the
local factors `R_L(d)`, `R_R(d)` of the two shores. In `L` each is an
exponential polynomial `∑_i a_i β_i^d`, computable in polynomial time from
the unary degree. -/
theorem sorted_formulaField {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (F F₀ : ExactFieldPresentation) (M : Fin l → Fin r → F.K)
    (hA : ∀ x y, IsPurified π (I.rows.A x y) ∧
      transport π γ (I.rows.A x y) = F.complexEmbedding (M x y)) :
    ∃ (L : ExactFieldPresentation) (e : F.K →+* L.K) (e₀ : F₀.K →+* L.K) (scalar : L.K)
      (coupling : G.Axis → L.K) (gaugeL : Fin (I.lift k).rows → L.K)
      (gaugeR : Fin (I.lift k).cols → L.K) (phaseL : Fin l → L.K) (phaseR : Fin r → L.K)
      (RL RR : ℕ → L.K),
      (∀ x, L.complexEmbedding (e x) = F.complexEmbedding x) ∧
      (∀ x, L.complexEmbedding (e₀ x) = F₀.complexEmbedding x) ∧
      L.complexEmbedding scalar = transport π γ G.scale / G.scale ∧
      (∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν)) ∧
      (∀ p, L.complexEmbedding (gaugeL p) = G.leftPhase p) ∧
      (∀ p, L.complexEmbedding (gaugeR p) = G.rightPhase p) ∧
      (∀ x, L.complexEmbedding (phaseL x) =
        G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
          (transport π γ (I.rows.w x))⁻¹) ∧
      (∀ y, L.complexEmbedding (phaseR y) =
        G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
          (transport π γ (I.cols.w y))⁻¹) ∧
      (∀ d, L.complexEmbedding (RL d) = shoreFactor π γ I.rows k d) ∧
      (∀ d, L.complexEmbedding (RR d) = shoreFactor π γ I.cols k d) ∧
      (∃ (τ : Type) (_ : Fintype τ) (a β : τ → L.K), ∀ d, RL d = ∑ i, a i * β i ^ d) ∧
      (∃ (τ : Type) (_ : Fintype τ) (a β : τ → L.K), ∀ d, RR d = ∑ i, a i * β i ^ d) ∧
      PolytimeComputable unaryNatBitEncoding (exactValueBits L) RL ∧
      PolytimeComputable unaryNatBitEncoding (exactValueBits L) RR := by
  have hJ : ∀ x y, IsAlgebraic ℚ (transport π γ (I.rows.A x y)) := fun x y => by
    rw [(hA x y).2]; exact ExactFieldPresentation.isAlgebraic_complexEmbedding F (M x y)
  obtain ⟨hwL, hRL⟩ := shore_constants_algebraic I.rows k hk.2.1 inj pos (fun x y => (hA x y).1) hJ
  obtain ⟨hwR, hRR⟩ := shore_constants_algebraic I.cols k hk.2.2 inj pos
    (fun y x => (hA x y).1) (fun y x => hJ x y)
  have hD : ∀ i j, ExactPurified π γ ((I.lift k).entry i j) := by
    intro i j
    change ExactPurified π γ (I.F.complexEmbedding ((I.liftPres k 0).block i j))
    rw [I.lift_block k i j]
    have hx : ∀ x y, ExactPurified π γ (I.rows.A x y) := fun x y =>
      ⟨(hA x y).1,
        mem_algNumbers.mpr (ExactFieldPresentation.isAlgebraic_complexEmbedding _ _),
        mem_algNumbers.mpr (hJ x y)⟩
    exact ExactPurified.mul inj pos (ExactPurified.mul inj pos (hx _ _) (hwL _)) (hwR _)
  obtain ⟨i0, -⟩ := I.rows.E_surjective k (I.copiesL k) ⟨0, I.posL⟩
  obtain ⟨hs, hκ⟩ := exactPurified_scale_axis inj pos G (Fin.pos i0) hD
  let c : Unit ⊕ G.Axis ⊕ Fin (I.lift k).rows ⊕ Fin (I.lift k).cols ⊕ Fin l ⊕ Fin r → ℂ :=
    fun j => match j with
    | .inl _ => transport π γ G.scale / G.scale
    | .inr (.inl ν) => transport π γ (G.axis ν)
    | .inr (.inr (.inl p)) => G.leftPhase p
    | .inr (.inr (.inr (.inl p))) => G.rightPhase p
    | .inr (.inr (.inr (.inr (.inl x)))) =>
        G.leftPhase (Function.surjInv (I.rows.E_surjective k (I.copiesL k)) x) *
          (transport π γ (I.rows.w x))⁻¹
    | .inr (.inr (.inr (.inr (.inr y)))) =>
        G.rightPhase (Function.surjInv (I.cols.E_surjective k (I.copiesR k)) y) *
          (transport π γ (I.cols.w y))⁻¹
  have hc : ∀ j, IsAlgebraic ℚ (c j) := by
    rintro (_ | ν | p | p | x | y) <;> rw [← mem_algNumbers]
    · exact div_mem hs.2.2 hs.2.1
    · exact (hκ ν).2.2
    · exact torsion_mem_algNumbers (G.leftPhase_torsion p)
    · exact torsion_mem_algNumbers (G.rightPhase_torsion p)
    · exact mul_mem (torsion_mem_algNumbers (G.leftPhase_torsion _)) (inv_mem (hwL x).2.2)
    · exact mul_mem (torsion_mem_algNumbers (G.rightPhase_torsion _)) (inv_mem (hwR y).2.2)
  obtain ⟨L, e, e₀, kk, RS, he, he₀, hkk, hR, hform, hfp⟩ :=
    exists_formulaField_expPoly F F₀ c hc
      (fun s : Bool => if s then shoreFactor π γ I.cols k else shoreFactor π γ I.rows k)
      (fun s => by cases s <;> assumption)
  exact ⟨L, e, e₀, kk (.inl ()), fun ν => kk (.inr (.inl ν)), fun p => kk (.inr (.inr (.inl p))),
    fun p => kk (.inr (.inr (.inr (.inl p)))), fun x => kk (.inr (.inr (.inr (.inr (.inl x))))),
    fun y => kk (.inr (.inr (.inr (.inr (.inr y))))), RS false, RS true, he, he₀, hkk _,
    fun _ => hkk _, fun _ => hkk _, fun _ => hkk _, fun _ => hkk _, fun _ => hkk _,
    hR false, hR true, hform false, hform true, hfp false, hfp true⟩

end Sorted

end SymPlGH.Paper.Witnesses
