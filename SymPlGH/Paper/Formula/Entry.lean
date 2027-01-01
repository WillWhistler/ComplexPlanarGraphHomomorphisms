module

public import SymPlGH.Paper.Formula.Copies

/-!
# The original entries in the form of a presentation

Theorem 4.1. Let `D = copyTable B E E' w w'` be the lift of the
purified edge `B`, with positive real endpoint factors `t, t'`, and fix a
presentation of `D` with scale `λ`, gauges `θ`, core `H` and parameters
`κ_ν`. If every entry of `B` and every endpoint factor lies in the group of
roots of unity times products of prime powers, then so do `λ` and every
`κ_ν` (a zero-word pair, and a single flip compared to zero), and applying
the multiplicative map `J` to the factors of the entry formula gives

  `J(B(x, y)) = J(λ) (θ_{ι x} / J(t_x)) (θ'_{ι' y} / J(t'_y)) H(a, b)
      ∏_ν J(κ_ν)^{s_ν ⊕ u_ν}`

with the labels of one copy `ι x`, `ι' y` of each colour
(`transport_entry`). `J` is applied to factors only.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open SymPlGH.Structure
open scoped BigOperators

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

theorem isPurified_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsPurified π (f i)) :
    IsPurified π (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPurified_one π
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isPurified_mul π (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem transport_prod (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsPurified π (f i)) :
    transport π γ (∏ i ∈ s, f i) = ∏ i ∈ s, transport π γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using transport_isOfFinOrder (γ := γ) inj pos IsOfFinOrder.one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        transport_mul inj pos (h a (Finset.mem_insert_self a s))
          (isPurified_prod s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem transport_wordFactor {Ax : Type} [Fintype Ax] (inj : Function.Injective π)
    (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (κ : Ax → ℂ) (hκ : ∀ j, IsPurified π (κ j))
    (s u : Ax → Bool) :
    IsPurified π (wordFactor κ s u) ∧
      transport π γ (wordFactor κ s u) = wordFactor (fun j => transport π γ (κ j)) s u := by
  have each : ∀ j ∈ Finset.univ, IsPurified π (if s j = u j then 1 else κ j) := by
    intro j _
    split_ifs
    · exact isPurified_one π
    · exact hκ j
  refine ⟨isPurified_prod _ _ each, ?_⟩
  unfold wordFactor
  rw [transport_prod inj pos _ _ each]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact transport_isOfFinOrder inj pos IsOfFinOrder.one
  · rfl

variable {l r m n : ℕ} (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

/-- The entries of the lift are in the group of `J` when those of the
purified edge and the endpoint factors are. -/
theorem isPurified_copyTable (hB : ∀ x y, IsPurified π (B x y)) (hw : ∀ x, IsPurified π (w x))
    (hw' : ∀ y, IsPurified π (w' y)) (i : Fin m) (j : Fin n) :
    IsPurified π (copyTable B E E' w w' i j) :=
  isPurified_mul π (isPurified_mul π (hB _ _) (hw _)) (hw' _)

/-- The scale of the presentation is in the group of `J`. -/
theorem isPurified_scale (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (hl : 0 < m)
    (hD : ∀ i j, IsPurified π (copyTable B E E' w w' i j)) : IsPurified π G.scale := by
  obtain ⟨i, -, hi⟩ := G.left_onto (G.leftCore ⟨0, hl⟩) (fun _ => false)
  obtain ⟨j, -, hj⟩ := G.right_onto (G.leftCore ⟨0, hl⟩) (fun _ => false)
  have e := G.entry i j
  rw [hi, hj, wordFactor_self, mul_one] at e
  have rest : IsPurified π (G.leftPhase i * G.rightPhase j * G.core (G.leftCore i)
    (G.rightCore j)) :=
    isPurified_mul π (isPurified_mul π (isPurified_of_isOfFinOrder π (G.leftPhase_torsion i))
      (isPurified_of_isOfFinOrder π (G.rightPhase_torsion j)))
      (isPurified_of_isOfFinOrder π (G.core_torsion _ _))
  have hne : G.leftPhase i * G.rightPhase j * G.core (G.leftCore i) (G.rightCore j) ≠ 0 :=
    isPurified_ne_zero π pos rest
  have : G.scale = copyTable B E E' w w' i j /
      (G.leftPhase i * G.rightPhase j * G.core (G.leftCore i) (G.rightCore j)) := by
    rw [e, eq_div_iff hne]; ring
  rw [this]
  exact isPurified_div π (hD i j) rest

/-- Every parameter of the presentation is in the group of `J`. -/
theorem isPurified_axis (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ)) (hl : 0 < m)
    (hD : ∀ i j, IsPurified π (copyTable B E E' w w' i j)) (ν : G.Axis) :
    IsPurified π (G.axis ν) := by
  classical
  obtain ⟨i, -, hi⟩ := G.left_onto (G.leftCore ⟨0, hl⟩) (fun _ => false)
  obtain ⟨j, -, hj⟩ := G.right_onto (G.leftCore ⟨0, hl⟩)
    (Function.update (fun _ => false) ν true)
  have flip : wordFactor G.axis (fun _ => false) (Function.update (fun _ => false) ν true) =
      G.axis ν := by
    unfold wordFactor
    rw [Finset.prod_eq_single ν]
    · simp
    · intro b _ hb
      simp [Function.update_of_ne hb]
    · simp
  have e := G.entry i j
  rw [hi, hj, flip] at e
  have rest : IsPurified π (G.scale * G.leftPhase i * G.rightPhase j *
      G.core (G.leftCore i) (G.rightCore j)) :=
    isPurified_mul π (isPurified_mul π (isPurified_mul π
      (isPurified_scale B E E' w w' G pos hl hD)
      (isPurified_of_isOfFinOrder π (G.leftPhase_torsion i)))
      (isPurified_of_isOfFinOrder π (G.rightPhase_torsion j)))
      (isPurified_of_isOfFinOrder π (G.core_torsion _ _))
  have hne := isPurified_ne_zero π pos rest
  have : G.axis ν = copyTable B E E' w w' i j / (G.scale * G.leftPhase i * G.rightPhase j *
      G.core (G.leftCore i) (G.rightCore j)) := by
    rw [e, eq_div_iff hne]; ring
  rw [this]
  exact isPurified_div π (hD i j) rest

/-- **The original entries in presentation form** (Theorem 4.1): `J`
applied to an entry of the purified edge is the entry formula of the
presentation at one copy of each colour, with the scale and the parameters
replaced by their images under `J` and each gauge divided by the image of
the endpoint factor. -/
theorem transport_entry (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (onto : Function.Surjective E) (onto' : Function.Surjective E')
    (hB : ∀ x y, IsPurified π (B x y)) (hw : ∀ x, IsPurified π (w x))
    (hw' : ∀ y, IsPurified π (w' y)) (x : Fin l) (y : Fin r) :
    transport π γ (B x y) =
      transport π γ G.scale *
        (G.leftPhase (Function.surjInv onto x) / transport π γ (w x)) *
        (G.rightPhase (Function.surjInv onto' y) / transport π γ (w' y)) *
        G.core (G.leftCore (Function.surjInv onto x)) (G.rightCore (Function.surjInv onto' y)) *
        wordFactor (fun ν => transport π γ (G.axis ν)) (G.leftWord (Function.surjInv onto x))
          (G.rightWord (Function.surjInv onto' y)) := by
  set i := Function.surjInv onto x
  set j := Function.surjInv onto' y
  have hi : E i = x := Function.surjInv_eq onto x
  have hj : E' j = y := Function.surjInv_eq onto' y
  have hm : 0 < m := Fin.pos i
  have hD := isPurified_copyTable B E E' w w' hB hw hw'
  have hscale := isPurified_scale B E E' w w' G pos hm hD
  have hκ := isPurified_axis B E E' w w' G pos hm hD
  obtain ⟨hwf, twf⟩ := transport_wordFactor (γ := γ) inj pos G.axis hκ
    (G.leftWord i) (G.rightWord j)
  have hθ := G.leftPhase_torsion i
  have hθ' := G.rightPhase_torsion j
  have hH := G.core_torsion (G.leftCore i) (G.rightCore j)
  have eB : B x y = copyTable B E E' w w' i j / (w x * w' y) := by
    have hwx := isPurified_ne_zero π pos (hw x)
    have hwy := isPurified_ne_zero π pos (hw' y)
    simp only [copyTable, hi, hj]
    field_simp
  have eD := G.entry i j
  rw [eB, transport_div inj pos (hD i j) (isPurified_mul π (hw x) (hw' y)),
    transport_mul inj pos (hw x) (hw' y), eD,
    transport_mul inj pos (isPurified_mul π (isPurified_mul π (isPurified_mul π hscale
      (isPurified_of_isOfFinOrder π hθ)) (isPurified_of_isOfFinOrder π hθ'))
      (isPurified_of_isOfFinOrder π hH)) hwf, twf,
    transport_mul inj pos (isPurified_mul π (isPurified_mul π hscale
      (isPurified_of_isOfFinOrder π hθ)) (isPurified_of_isOfFinOrder π hθ'))
      (isPurified_of_isOfFinOrder π hH),
    transport_isOfFinOrder inj pos hH,
    transport_mul inj pos (isPurified_mul π hscale (isPurified_of_isOfFinOrder π hθ))
      (isPurified_of_isOfFinOrder π hθ'),
    transport_isOfFinOrder inj pos hθ',
    transport_mul inj pos hscale (isPurified_of_isOfFinOrder π hθ),
    transport_isOfFinOrder inj pos hθ]
  have h1 := transport_ne_zero (γ := γ) inj pos (hw x)
  have h2 := transport_ne_zero (γ := γ) inj pos (hw' y)
  field_simp

end SymPlGH.Paper.Formula
