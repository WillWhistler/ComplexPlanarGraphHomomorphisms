module

public import SymPlGH.Structure.Sheet.Exact

/-!
# The evaluation formula on vertex-dependent colour types

Theorem 4.1, the step from the twin sums to the formula. Every
vertex `v` of a finite multigraph carries two finite colour types: the
colours `X v` of the original edge and the colours `Y v` of the lift. Both
carry core labels and words of one grid presentation. The original edge is

  `A(x, y) = Λ φ_x φ_y H(a_x, a_y) ∏_ν κ_ν^{s_ν(x) ⊕ s_ν(y)}`

and the zero sheet of the lift is `D₀(x, y) = μ θ_x θ_y H(a_x, a_y)` on the
colours of word zero. If at every vertex the moments of `φ` on a class are
`R(v, d)` times the moments of `θ` on the same class, and the moments of `θ`
obey a sign character law with characters `b(v, d)`, then

  `Z_A(G) = (Λ/μ)^{|E|} ∏_v R(v, deg v) · Z_{D₀}(G) · ∏_ν I(G, S_ν; κ_ν)`

with `S_ν = {v : b(v, deg v)_ν = 1}`: a scalar per edge, a local factor per
vertex, the value of the zero sheet on the same graph, and one signed Ising
sum per bit. The proof is `gridSum_factor` read for the original edge, with
the moments of the lift in place of its own, and `coreSum_eq` for the sheet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators

/-- The moment `∑_{x ∈ (a, s)} φ_x^d` over a finite colour type. -/
def classMoment {X Cr Ax : Type} [Fintype X] [DecidableEq Cr] (label : X → Cr)
    (word : X → Ax → Bool) (φ : X → ℂ) (a : Cr) (s : Ax → Bool) (d : ℕ) : ℂ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x => label x = a ∧ word x = s), φ x ^ d

theorem classMoment_eq_of_iff {X Cr Ax : Type} [Fintype X] [DecidableEq Cr] (label : X → Cr)
    (word : X → Ax → Bool) (φ : X → ℂ) (a : Cr) (s : Ax → Bool) (d : ℕ) (p : X → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ label x = a ∧ word x = s) :
    (∑ x ∈ Finset.univ.filter p, φ x ^ d) = classMoment label word φ a s d := by
  classical
  unfold classMoment
  exact Finset.sum_congr (Finset.filter_congr fun x _ => hp x) fun _ _ => rfl

/-- A filtered sum over a subtype is the doubly filtered sum. -/
theorem sum_filter_subtype {Y : Type} [Fintype Y] (q : Y → Prop) [DecidablePred q]
    (p : Y → Prop) [DecidablePred p] (f : Y → ℂ) :
    (∑ c ∈ Finset.univ.filter (fun c : {y // q y} => p c.1), f c.1) =
      ∑ y ∈ Finset.univ.filter (fun y => p y ∧ q y), f y := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  rw [← Finset.sum_subtype (Finset.univ.filter q) (by simp)
    (fun y => if p y then f y else 0)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hq : q y <;> by_cases hp : p y <;> simp [hq, hp]

theorem coordinates_iff' {Cr Ax : Type} [Fintype Cr] [Fintype Ax] (lab : Cr) (w : Ax → Bool)
    (a : Fin (Fintype.card Cr)) (s : Fin (Fintype.card Ax) → Fin 2) :
    (Fintype.equivFin Cr lab = a ∧ finWord w = s) ↔
      (lab = (Fintype.equivFin Cr).symm a ∧ w = boolWord s) := by
  rw [finWord_eq_iff, Equiv.eq_symm_apply]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- **The evaluation formula on vertex-dependent colour types** (Theorem 4.1
with no pins). The value of the original edge `A` is the scalar `Λ/μ` per
edge, times the local factor `R(v, deg v)` per vertex, times the value of the
zero sheet `D₀` on the same graph, times one Ising sum with coupling `κ_ν`
and sign insertions at `S_ν = {v : b(v, deg v)_ν = 1}` per bit `ν`. -/
theorem dependent_formula (G : MultiGraph V E) {Cr Ax : Type} [Fintype Cr] [DecidableEq Cr]
    [Fintype Ax] [DecidableEq Ax] {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    (labX : ∀ v, X v → Cr) (wordX : ∀ v, X v → Ax → Bool) (φ : ∀ v, X v → ℂ)
    (labY : ∀ v, Y v → Cr) (wordY : ∀ v, Y v → Ax → Bool) (θ : ∀ v, Y v → ℂ)
    (Λ μ : ℂ) (hμ : μ ≠ 0) (H : Cr → Cr → ℂ) (κ : Ax → ℂ)
    (R : V → ℕ → ℂ) (b : V → ℕ → Ax → Bool)
    (compare : ∀ v a s d, classMoment (labX v) (wordX v) (φ v) a s d =
      R v d * classMoment (labY v) (wordY v) (θ v) a s d)
    (law : ∀ v a s d, classMoment (labY v) (wordY v) (θ v) a s d =
      classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d * wordSign (b v d) s) :
    (∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (labX _ (σ (G.src ε))) (labX _ (σ (G.dst ε))) *
        wordFactor κ (wordX _ (σ (G.src ε))) (wordX _ (σ (G.dst ε)))) =
      (Λ / μ) ^ Fintype.card E * (∏ v, R v (G.degree v)) *
        (∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H (labY _ (σ (G.src ε)).1) (labY _ (σ (G.dst ε)).1)) *
        ∏ j, siteInsertedIsingSum G (fun _ => κ j) (fun v => b v (G.degree v) j) := by
  classical
  let M0 : V → Cr → ℕ → ℂ := fun v a d =>
    classMoment (labY v) (wordY v) (θ v) a (fun _ => false) d
  have hA := gridSum_factor (K := ℂ) G (C := X) (fun v x => Fintype.equivFin Cr (labX v x))
    (fun v x => finWord (wordX v x)) φ Λ
    (fun a a' => H ((Fintype.equivFin Cr).symm a) ((Fintype.equivFin Cr).symm a'))
    (fun ν => κ ((Fintype.equivFin Ax).symm ν))
    (fun v a d => R v d * M0 v ((Fintype.equivFin Cr).symm a) d)
    (fun v d ν => b v d ((Fintype.equivFin Ax).symm ν)) (by
      intro v a d s
      rw [classMoment_eq_of_iff (labX v) (wordX v) (φ v) ((Fintype.equivFin Cr).symm a)
        (boolWord s) d _ (fun x => coordinates_iff' _ _ a s), compare, law,
        signCharacter_boolWord]
      simp only [M0, mul_assoc]
      rfl)
  have hD := coreSum_eq (K := ℂ) G (C := fun v => {y : Y v // wordY v y = fun _ => false})
    (fun v y => Fintype.equivFin Cr (labY v y.1)) (fun v y => θ v y.1) μ
    (fun a a' => H ((Fintype.equivFin Cr).symm a) ((Fintype.equivFin Cr).symm a'))
    (fun v a d => M0 v ((Fintype.equivFin Cr).symm a) d) (by
      intro v a d
      rw [sum_filter_subtype (fun y => wordY v y = fun _ => false)
        (fun y => Fintype.equivFin Cr (labY v y) = a) (fun y => θ v y ^ d)]
      exact classMoment_eq_of_iff _ _ _ _ _ d _ fun y => by rw [Equiv.eq_symm_apply])
  have lhs : (∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H (labX _ (σ (G.src ε))) (labX _ (σ (G.dst ε))) *
        wordFactor κ (wordX _ (σ (G.src ε))) (wordX _ (σ (G.dst ε)))) =
      ∑ σ : (∀ v, X v), ∏ ε, Λ * φ _ (σ (G.src ε)) * φ _ (σ (G.dst ε)) *
        H ((Fintype.equivFin Cr).symm (Fintype.equivFin Cr (labX _ (σ (G.src ε)))))
          ((Fintype.equivFin Cr).symm (Fintype.equivFin Cr (labX _ (σ (G.dst ε))))) *
        gridFactor (fun ν => κ ((Fintype.equivFin Ax).symm ν))
          (finWord (wordX _ (σ (G.src ε)))) (finWord (wordX _ (σ (G.dst ε)))) := by
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    rw [gridFactor_finWord, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  have sheet : (∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H (labY _ (σ (G.src ε)).1) (labY _ (σ (G.dst ε)).1)) =
      ∑ σ : (∀ v, {y : Y v // wordY v y = fun _ => false}), ∏ ε,
          μ * θ _ (σ (G.src ε)).1 * θ _ (σ (G.dst ε)).1 *
            H ((Fintype.equivFin Cr).symm (Fintype.equivFin Cr (labY _ (σ (G.src ε)).1)))
              ((Fintype.equivFin Cr).symm (Fintype.equivFin Cr (labY _ (σ (G.dst ε)).1))) := by
    simp only [Equiv.symm_apply_apply]
  rw [lhs, hA, sheet, hD]
  have ising : (∏ ν, siteInsertedIsingSum G (fun _ => κ ((Fintype.equivFin Ax).symm ν))
        (fun v => b v (G.degree v) ((Fintype.equivFin Ax).symm ν))) =
      ∏ j, siteInsertedIsingSum G (fun _ => κ j) (fun v => b v (G.degree v) j) :=
    Fintype.prod_equiv (Fintype.equivFin Ax).symm _ _ fun _ => rfl
  rw [ising]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have edges : (∏ ε, Λ * H ((Fintype.equivFin Cr).symm (a (G.src ε)))
        ((Fintype.equivFin Cr).symm (a (G.dst ε)))) =
      (Λ / μ) ^ Fintype.card E * ∏ ε, μ * H ((Fintype.equivFin Cr).symm (a (G.src ε)))
        ((Fintype.equivFin Cr).symm (a (G.dst ε))) := by
    have hc : (Λ / μ) ^ Fintype.card E = ∏ _ε : E, (Λ / μ) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hc, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ε _ => ?_
    field_simp
  have verts : (∏ v, R v (G.degree v) * M0 v ((Fintype.equivFin Cr).symm (a v)) (G.degree v)) =
      (∏ v, R v (G.degree v)) * ∏ v, M0 v ((Fintype.equivFin Cr).symm (a v)) (G.degree v) :=
    Finset.prod_mul_distrib
  rw [edges, verts]
  ring

end SymPlGH.Paper.Formula
