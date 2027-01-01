module

public import SymPlGH.Paper.Formula.SortedFormula
public import SymPlGH.Paper.Formula.Entry
public import SymPlGH.Paper.Formula.MomentsExplicit
public import SymPlGH.Structure.Lift.SortedReduction

@[expose] public section

attribute [local simp] Function.swap

/-!
# The evaluation formula on the unchanged graph, sorted mode

Theorem 4.1, in sorted mode. The input is
the sorted lift of Section 20 (`SortedLift.Input`): a specialized zero-free
rectangular edge `B` passing the class tests, a power `k` meeting the test
`LiftPower`, and its lift `D`, which repeats each colour `x` of level `l_x`
exactly `l_x^k` times on its shore and divides by the bases `b_{l_x}`. Fix a
presentation of `D` (Theorems 22.8 and 23.3) with scale `λ`, gauges `θ`, core `H`,
parameters `κ_ν` and the characters `b_s(d)` of its two moment laws, and a
multiplicative map `J` from the purification (`transport`) with `J(B) = A`.
Then on every bipartite plane input with specified shores

  `Z_A(G) = (J(λ)/λ)^{|E|} ∏_v R_{s_v}(deg v) · Z_{D₀}(G) · ∏_ν I(G, S_ν; J(κ_ν))`,

with `D₀` the lift on the colours of word zero of both shores,
`S_ν = {v : b_{s_v}(deg v)_ν = 1}` and `R_s` the local factors of the two
shores (`exists_momentRatio`).
-/

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Structure.SortedLift SymPlGH.Assembly
open scoped BigOperators

/-- A presentation of a table is a presentation of an equal table. -/
def presentationOfEq {l r : ℕ} {A A' : Fin l → Fin r → ℂ} (h : A = A') (G : GridPresentation A) :
    GridPresentation A' :=
  { G with entry := fun x y => by rw [← h]; exact G.entry x y }

/-- The character `b_L(d)` of the left moment law of a presentation. -/
def leftCharacter {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A) (d : ℕ) :
    G.Axis → Bool :=
  Classical.choose (G.leftMoment d)

/-- The character `b_R(d)` of the right moment law of a presentation. -/
def rightCharacter {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A) (d : ℕ) :
    G.Axis → Bool :=
  Classical.choose (G.rightMoment d)

theorem labelMoment_eq_classMoment {n : ℕ} {Cr Ax : Type} [Fintype Ax] [DecidableEq Cr]
    (core : Fin n → Cr) (word : Fin n → Ax → Bool) (θ : Fin n → ℂ) (a : Cr) (s : Ax → Bool)
    (d : ℕ) : labelMoment core word θ a s d = classMoment core word θ a s d := by
  classical
  unfold labelMoment classMoment
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem leftCharacter_law {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A) (a : G.Core)
    (s : G.Axis → Bool) (d : ℕ) :
    classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d *
        wordSign (leftCharacter G d) s := by
  rw [← labelMoment_eq_classMoment, ← labelMoment_eq_classMoment]
  exact Classical.choose_spec (G.leftMoment d) a s

theorem rightCharacter_law {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    (a : G.Core) (s : G.Axis → Bool) (d : ℕ) :
    classMoment G.rightCore G.rightWord G.rightPhase a s d =
      classMoment G.rightCore G.rightWord G.rightPhase a (fun _ => false) d *
        wordSign (rightCharacter G d) s := by
  rw [← labelMoment_eq_classMoment, ← labelMoment_eq_classMoment]
  exact Classical.choose_spec (G.rightMoment d) a s

section Shore

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}
variable {l r : ℕ} (S : Shore l r) (k : ℕ)

/-- The inverse bases of a shore are in the group of `J`. -/
theorem shore_isPurified_w (hB : ∀ x y, IsPurified π (S.A x y)) (x : Fin l) :
    IsPurified π (S.w x) := by
  have hρ : ∀ x y, IsPurified π (((S.ρ x y : ℚ) : ℂ)) := by
    intro x y
    have e : ((S.ρ x y : ℚ) : ℂ) = (S.φ x y)⁻¹ * S.A x y := by
      have hφ := (S.φ_torsion x y).isUnit.ne_zero
      rw [S.A_eq, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
    rw [e]
    exact isPurified_mul π (isPurified_of_isOfFinOrder π (by
      obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.φ_torsion x y)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, hp, inv_one]⟩)) (hB x y)
  unfold Shore.w Shore.base Shore.β
  push_cast
  exact isPurified_inv π (isPurified_div π (hρ _ _) (hρ _ _))

/-- **The local factor of one sorted shore** (Theorem 4.1):
`R_s(d) = ∑_l c_n(l) u_l^d / F_n(k)` on the shore, with `u_l = J(b_l)` the image
of the base, `c_n` the profile of an active class at degree `d` and
`F_n(k) = ∑_l c_n(l) (D l)^k` the multiplicity sum (`localFactor`). -/
def shoreFactor (π : U →* ℚˣ) (γ : U →* ℂˣ) (S : Shore l r) (k : ℕ) : ℕ → ℂ :=
  localFactor S.A (fun x => (transport π γ (S.w x))⁻¹) (S.den : ℝ) k

/-- The moments of one sorted shore (Theorem 4.1): the moments of the
transported phases `θ_{p_x} J(b_{l_x})`, read on one copy `p_x` of each colour,
are `R_s(d)` (`shoreFactor`) times the moments of the lift on every class. -/
theorem shore_momentRatio {m n : ℕ} (copies : Fin m ≃ S.Copies k) (E' : Fin n → Fin r)
    (w' : Fin r → ℂ) (onto' : Function.Surjective E')
    (G : GridPresentation (copyTable S.A (S.E k copies) E' S.w w'))
    (power : ∀ x d, RowActive S.A x d → rowProfileValue S.A x d k ≠ 0) (a : G.Core)
    (s : G.Axis → Bool) (d : ℕ) :
    classMoment (fun x => G.leftCore (Function.surjInv (S.E_surjective k copies) x))
        (fun x => G.leftWord (Function.surjInv (S.E_surjective k copies) x))
        (fun x => G.leftPhase (Function.surjInv (S.E_surjective k copies) x) *
          (transport π γ (S.w x))⁻¹) a s d =
      shoreFactor π γ S k d * classMoment G.leftCore G.leftWord G.leftPhase a s d := by
  classical
  have hn : 0 < n := by
    obtain ⟨j, -⟩ := onto' ⟨0, S.posR⟩
    exact Fin.pos j
  have live : ∀ x y, S.A x y ≠ 0 := S.zeroFree
  rw [← labelMoment_eq_classMoment G.leftCore G.leftWord G.leftPhase]
  exact explicit_momentRatio S.A (S.E k copies) E' S.w w' G S.posR hn live
    (S.E_surjective k copies) onto' (fun x => (((S.base x : ℚ) : ℝ))⁻¹)
    (fun x => inv_pos.mpr (by exact_mod_cast S.base_pos x))
    (fun x => by simp only [Shore.w]; push_cast; rfl) S.law k power (S.den : ℝ)
    (by exact_mod_cast S.den_pos)
    (fun x => by
      have h := S.card_copies k copies (fun x' => x' = x)
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb])
        (fun hx => absurd (Finset.mem_univ x) hx)] at h
      simp only [↓reduceIte] at h
      rw [show (Finset.univ.filter fun i => S.E k copies i = x).card = S.νAt k (S.levIdx x) by
        convert h, S.rowLevel_eq]
      unfold Shore.νAt
      push_cast
      rw [← S.value_levIdx x]
      have := S.natLevel_cast (S.levIdx x)
      exact_mod_cast congrArg (fun q : ℚ => ((q : ℝ) : ℂ) ^ k) this)
    (fun x => (transport π γ (S.w x))⁻¹) (fun x x' h => by
      rw [S.rowLevel_eq, S.rowLevel_eq] at h
      have hb := S.base_eq_of (z := x) (z' := x') (by exact_mod_cast h)
      simp only [Shore.w, hb]) a s d

end Shore

section Formula

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **The evaluation formula on the unchanged graph, sorted mode** (Theorem 4.1 with no pins). Let
`D` be the sorted lift at a power `k` meeting the test
of Section 20, with a presentation `G`, and let `J` be a multiplicative map
on the group of roots of unity times prime powers with `J(B) = A` on every
entry of the purified edge. Then on every bipartite plane input the value of
`A` is the scalar `J(λ)/λ` per edge, times the local factor
`R_{s_v}(deg v) = ∑_l c_n(l) J(b_l)^d / F_n(k)` of its shore per vertex
(`shoreFactor`), times the value
of the lift on the colours of word zero of both shores, times one Ising sum
with coupling `J(κ_ν)` and sign insertions at
`S_ν = {v : b_{s_v}(deg v)_ν = 1}` per bit `ν`. -/
theorem sorted_formula_of_transport {l r : ℕ} (I : SortedLift.Input l r) (k : ℕ)
    (hk : LiftPower (EdgeProblem.sorted I.F I.B).entry k) (G : GridPresentation (I.lift k).entry)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (A : Fin l → Fin r → ℂ)
    (hA : ∀ x y, IsPurified π (I.rows.A x y) ∧ transport π γ (I.rows.A x y) = A x y) :
    ∀ input : SymPlGH.TwoSorted.PlaneInput,
      sortedSum input A =
        (transport π γ G.scale / G.scale) ^ input.val.edges.length *
          (∏ v, Sum.elim (fun _ => shoreFactor π γ I.rows k) (fun _ => shoreFactor π γ I.cols k) v
            ((sortedGraph input).degree v)) *
          sortedSum input (fun (i : {i // G.leftWord i = fun _ => false})
            (j : {j // G.rightWord j = fun _ => false}) => (I.lift k).entry i j) *
          ∏ ν, siteInsertedIsingSum (sortedGraph input) (fun _ => transport π γ (G.axis ν))
            (fun v => Sum.elim (fun _ => leftCharacter G) (fun _ => rightCharacter G) v
              ((sortedGraph input).degree v) ν) := by
  have hD : (I.lift k).entry =
      copyTable I.rows.A (I.rows.E k (I.copiesL k)) (I.cols.E k (I.copiesR k)) I.rows.w I.cols.w :=
    funext fun i => funext fun j => I.lift_block k i j
  let Gc := presentationOfEq hD G
  let Gt : GridPresentation (copyTable I.cols.A (I.cols.E k (I.copiesR k))
      (I.rows.E k (I.copiesL k)) I.cols.w I.rows.w) :=
    presentationOfEq (copyTable_transpose I.rows.A _ _ _ _) Gc.transpose
  let : Fintype Gc.Core := Gc.coreFintype
  let : DecidableEq Gc.Core := Gc.coreDecEq
  let : Fintype Gc.Axis := Gc.axisFintype
  let : DecidableEq Gc.Axis := Gc.axisDecEq
  have ontoL := I.rows.E_surjective k (I.copiesL k)
  have ontoR := I.cols.E_surjective k (I.copiesR k)
  have hRL := shore_momentRatio (π := π) (γ := γ) I.rows k (I.copiesL k)
    (I.cols.E k (I.copiesR k)) I.cols.w ontoR Gc hk.2.1
  have hRR := shore_momentRatio (π := π) (γ := γ) I.cols k (I.copiesR k)
    (I.rows.E k (I.copiesL k)) I.rows.w ontoL Gt hk.2.2
  intro input
  have main := sorted_dependent_formula input
    (fun x => Gc.leftCore (Function.surjInv ontoL x))
    (fun x => Gc.leftWord (Function.surjInv ontoL x))
    (fun x => Gc.leftPhase (Function.surjInv ontoL x) * (transport π γ (I.rows.w x))⁻¹)
    (fun y => Gt.leftCore (Function.surjInv ontoR y))
    (fun y => Gt.leftWord (Function.surjInv ontoR y))
    (fun y => Gt.leftPhase (Function.surjInv ontoR y) * (transport π γ (I.cols.w y))⁻¹)
    Gc.leftCore Gc.leftWord Gc.leftPhase Gt.leftCore Gt.leftWord Gt.leftPhase
    (transport π γ Gc.scale) Gc.scale Gc.scale_ne_zero Gc.core (fun ν => transport π γ (Gc.axis ν))
    (shoreFactor π γ I.rows k) (shoreFactor π γ I.cols k) (leftCharacter Gc) (rightCharacter Gc)
    hRL hRR (leftCharacter_law Gc)
    (rightCharacter_law Gc)
  have hB : ∀ x y, IsPurified π (I.rows.A x y) := fun x y => (hA x y).1
  have lhs : A = fun x y => transport π γ Gc.scale *
      (Gc.leftPhase (Function.surjInv ontoL x) * (transport π γ (I.rows.w x))⁻¹) *
      (Gt.leftPhase (Function.surjInv ontoR y) * (transport π γ (I.cols.w y))⁻¹) *
      Gc.core (Gc.leftCore (Function.surjInv ontoL x)) (Gt.leftCore (Function.surjInv ontoR y)) *
      wordFactor (fun ν => transport π γ (Gc.axis ν)) (Gc.leftWord (Function.surjInv ontoL x))
        (Gt.leftWord (Function.surjInv ontoR y)) := by
    funext x y
    rw [← (hA x y).2, transport_entry I.rows.A _ _ I.rows.w I.cols.w Gc inj pos ontoL ontoR hB
      (shore_isPurified_w I.rows hB) (shore_isPurified_w I.cols (fun y x => hB x y)) x y]
    simp only [div_eq_mul_inv]
    rfl
  have sheet : (fun (i : {i // G.leftWord i = fun _ => false})
      (j : {j // G.rightWord j = fun _ => false}) => (I.lift k).entry i j) =
      fun (i : {i // Gc.leftWord i = fun _ => false}) (j : {j // Gt.leftWord j = fun _ => false}) =>
        Gc.scale * Gc.leftPhase i * Gt.leftPhase j * Gc.core (Gc.leftCore i) (Gt.leftCore j) := by
    funext i j
    rw [G.entry, i.2, j.2, wordFactor_self, mul_one]
    rfl
  rw [lhs, main, sheet]
  rfl

end Formula

end SymPlGH.Paper.Formula
