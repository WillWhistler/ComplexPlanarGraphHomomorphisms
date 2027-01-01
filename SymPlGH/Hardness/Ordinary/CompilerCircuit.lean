module

public import SymPlGH.Hardness.Ordinary.CompilerIdentity
public import SymPlGH.Hardness.Ordinary.GaussCircuit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The active factor is a Gauss circuit (Section 38)

See Section 38.

A function of Boolean variables is a *form phase* when it is `i^{Q(v)}` for a
phase form `Q`; form phases are closed under products and substitution of
variables, and quadratic phases on the cube and the signs `(-1)^{xᵀ P y}` are
form phases. When the hidden constraints hold at every vertex
(`outerProd = ω`) and the marks carry their own outer label as current, the
endpoint phases regroup at every vertex into an element of `Q_e`, so
the active product is a form phase of the cube labels of all vertices
(`actProd_isFormPhase`), and the active matrix, the sum over the inner cube
labels with the marks fixed, is a Gauss sum of a phase form in the two mark
labels and the inner variables (`actMat_eq_gauss`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
  PlanarHom
open scoped BigOperators Matrix Classical

/-! ### Form phases -/

/-- `g` is `i^{Q(v)}` for a phase form `Q` on the variables `Y`. -/
def IsFormPhase {Y : Type} [Fintype Y] (g : (Y → ZMod 2) → ℂ) : Prop :=
  ∃ Q : PhaseForm Y, ∀ v, g v = ipow (Q.eval v)

section FormPhase

variable {Y Z : Type} [Fintype Y] [Fintype Z]

/-- The constant one is a form phase. -/
theorem isFormPhase_one : IsFormPhase (fun _ : Y → ZMod 2 => (1 : ℂ)) :=
  ⟨⟨0, 0, 0⟩, fun v => by simp [PhaseForm.eval, ipow]⟩

/-- The product of two form phases is a form phase. -/
theorem IsFormPhase.mul {f g : (Y → ZMod 2) → ℂ} (hf : IsFormPhase f) (hg : IsFormPhase g) :
    IsFormPhase fun v => f v * g v := by
  obtain ⟨Q, hQ⟩ := hf
  obtain ⟨Q', hQ'⟩ := hg
  exact ⟨Q.add Q', fun v => by show f v * g v = _; rw [PhaseForm.eval_add, ipow_add, hQ, hQ']⟩

/-- A finite product of form phases is a form phase. -/
theorem isFormPhase_prod {ι : Type} (s : Finset ι) (f : ι → (Y → ZMod 2) → ℂ)
    (hf : ∀ i, IsFormPhase (f i)) : IsFormPhase fun v => ∏ i ∈ s, f i v := by
  induction s using Finset.induction_on with
  | empty => simpa using (isFormPhase_one (Y := Y))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a).mul ih

/-- Precomposing a form phase with a map of coordinates gives a form phase. -/
theorem IsFormPhase.comp {g : (Z → ZMod 2) → ℂ} (hg : IsFormPhase g) (σ : Z → Y) :
    IsFormPhase fun v : Y → ZMod 2 => g (v ∘ σ) := by
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨Q.pull σ, fun v => by show g (v ∘ σ) = _; rw [PhaseForm.eval_pull, hQ]⟩

end FormPhase

/-- Every quadratic phase is a form phase. -/
theorem IsQuadPhase.is_form_phase {e : ℕ} {f : Cube e → ℂ} (hf : IsQuadPhase f) : IsFormPhase f := by
  obtain ⟨l, Q, h⟩ := (isQuadPhase_iff f).mp hf
  refine ⟨⟨l, Q, 0⟩, fun x => ?_⟩
  rw [h x, PhaseForm.eval, zero_add]
  rfl

/-- The sign `(-1)^{xᵀ P y}` of a coordinate permutation is a form phase of
`(x, y)`. -/
theorem isFormPhase_permSign {e : ℕ} (π : Equiv.Perm (Fin e)) :
    IsFormPhase fun v : Fin e ⊕ Fin e → ZMod 2 =>
      (-1 : ℂ) ^ (permPairing π (fun c => v (.inl c)) (fun c => v (.inr c))).val := by
  let B : Fin e ⊕ Fin e → Fin e ⊕ Fin e → ZMod 2
    | .inl c, .inr d => if d = π c then 1 else 0
    | _, _ => 0
  refine ⟨⟨0, B, 0⟩, fun v => ?_⟩
  show (-1 : ℂ) ^ (permPairing π (fun c => v (.inl c)) (fun c => v (.inr c))).val = _
  rw [neg_one_pow_val]
  congr 1
  simp only [PhaseForm.eval, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  simp only [permPairing, Fintype.sum_sum_type, B, ite_mul, one_mul, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### The active product -/

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)
variable {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E)
  (qn : ℕ → Fin C.h → Fin C.h → Cube C.e → ℂ)

/-- The weight phase at a vertex: the moment phase at an inner vertex, the
inverse of the weight endpoint phase at a mark. -/
def weightPhase (ω k : Fin 2 ⊕ V → Fin C.h) : Fin 2 ⊕ V → Cube C.e → ℂ
  | .inl j, y => (C.α (ω (.inl j)) (k (.inl j)) y)⁻¹
  | .inr v, y => qn (G.degree (.inr v)) (ω (.inr v)) (k (.inr v)) y

/-- The vertex phase: the weight phase times the endpoint phases at all ends
of the vertex. -/
def vertexPhase (ω k : Fin 2 ⊕ V → Fin C.h) (w : Fin 2 ⊕ V) (y : Cube C.e) : ℂ :=
  weightPhase C G qn ω k w y * ∏ t ∈ endsAt G w, C.α (ω w) (endCurrent G ω k w t) y

omit [Fintype V] in
/-- Under consistent currents and quadratic moment phases, every vertex phase is a quadratic phase. -/
theorem vertexPhase_isQuadPhase (ω k : Fin 2 ⊕ V → Fin C.h)
    (hind : ∀ w, outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w)
    (hmk : ∀ j, k (.inl j) = ω (.inl j)) (hq : ∀ n i k, IsQuadPhase (qn n i k)) (w : Fin 2 ⊕ V) :
    IsQuadPhase (vertexPhase C G qn ω k w) := by
  rcases w with j | v
  · have e : vertexPhase C G qn ω k (.inl j) = fun y => (Complex.I ^ hamming y)⁻¹ *
        ∏ t ∈ endsAt G (.inl j), C.α (ω (.inl j)) (endCurrent G ω k (.inl j) t) y := by
      funext y; rw [vertexPhase, weightPhase, hmk, C.α_diag]
    rw [e]
    exact isQuadPhase_ipowHamming.inv.mul (endpointPhases_isQuadPhase C _ _ _ (hind _))
  · exact (hq _ _ _).mul (endpointPhases_isQuadPhase C _ _ _ (hind _))

/-- The active product is the product of the vertex phases times the pairing signs of the edges. -/
theorem actProd_eq_vertexPhase (ω k : Fin 2 ⊕ V → Fin C.h) (x : Fin 2 ⊕ V → Cube C.e) :
    actProd C G qn ω k x = (∏ w, vertexPhase C G qn ω k w (x w)) *
      ∏ e, (-1 : ℂ) ^ (permPairing (C.perm (ω (G.src e)) (ω (G.dst e))) (x (G.src e)) (x (G.dst e))).val := by
  have h1 : ∏ w, actW C G qn w (ω w) (x w) (k w) =
      (∏ w, weightPhase C G qn ω k w (x w)) * ∏ w, C.α (ω w) (k w) (x w) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rcases w with j | v
    · simp only [actW, weightPhase]
      rw [inv_mul_cancel₀ (α_ne_zero C _ _ _)]
    · simp only [actW, weightPhase]
      ring
  have h2 : ∏ w, vertexPhase C G qn ω k w (x w) = (∏ w, weightPhase C G qn ω k w (x w)) *
      ∏ w, ∏ t ∈ endsAt G w, C.α (ω w) (endCurrent G ω k w t) (x w) := by
    rw [← Finset.prod_mul_distrib]
    rfl
  have h3 : ∏ e, C.α (ω (G.src e)) (ω (G.dst e)) (x (G.src e)) * C.α (ω (G.dst e)) (ω (G.src e)) (x (G.dst e)) *
      (-1 : ℂ) ^ (permPairing (C.perm (ω (G.src e)) (ω (G.dst e))) (x (G.src e)) (x (G.dst e))).val =
      (∏ e, C.α (ω (G.src e)) (ω (G.dst e)) (x (G.src e)) * C.α (ω (G.dst e)) (ω (G.src e)) (x (G.dst e))) *
      ∏ e, (-1 : ℂ) ^ (permPairing (C.perm (ω (G.src e)) (ω (G.dst e))) (x (G.src e)) (x (G.dst e))).val :=
    Finset.prod_mul_distrib
  rw [actProd, h3, h1, h2, ← prod_edges_regroup G ω k (fun w c => C.α (ω w) c (x w))]
  ring

/-- **The active product is a form phase** (for Lemma 38.3). -/
theorem actProd_isFormPhase (ω k : Fin 2 ⊕ V → Fin C.h)
    (hind : ∀ w, outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w)
    (hmk : ∀ j, k (.inl j) = ω (.inl j)) (hq : ∀ n i k, IsQuadPhase (qn n i k)) :
    IsFormPhase fun v : (Fin 2 ⊕ V) × Fin C.e → ZMod 2 =>
      actProd C G qn ω k (fun w c => v (w, c)) := by
  simp only [actProd_eq_vertexPhase]
  refine IsFormPhase.mul (isFormPhase_prod _ _ fun w => ?_) (isFormPhase_prod _ _ fun e => ?_)
  · exact (vertexPhase_isQuadPhase C G qn ω k hind hmk hq w).is_form_phase.comp (fun c => (w, c))
  · exact (isFormPhase_permSign (C.perm (ω (G.src e)) (ω (G.dst e)))).comp
      (Sum.elim (fun c => (G.src e, c)) (fun c => (G.dst e, c)))

/-! ### Fixing the marks -/

/-- Summing over labellings with the labels of the marks fixed. -/
theorem sum_fix_marks {β : Type} [Fintype β] [DecidableEq β] (b : Fin 2 → β) (f : (Fin 2 ⊕ V → β) → ℂ) :
    ∑ x : Fin 2 ⊕ V → β, (∏ j, if x (.inl j) = b j then (1 : ℂ) else 0) * f x =
      ∑ x' : V → β, f (Sum.elim b x') := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) V β).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.prod_const_one, one_mul]
    rfl
  · intro b' _ hb
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    refine Finset.sum_eq_zero fun x' _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The active matrix of outer labels `ω` and currents `k`: the active
product summed over the inner cube labels, with the cube labels of the marks
as row and column. -/
def actMat (ω k : Fin 2 ⊕ V → Fin C.h) : Matrix (Cube C.e) (Cube C.e) ℂ := fun x0 x1 =>
  ∑ x : Fin 2 ⊕ V → Cube C.e, (∏ j, if x (.inl j) = ![x0, x1] j then (1 : ℂ) else 0) * actProd C G qn ω k x

/-- **The active matrix is a Gauss sum** of a phase form in the two mark
labels and the inner variables. -/
theorem actMat_eq_gauss (ω k : Fin 2 ⊕ V → Fin C.h)
    (hind : ∀ w, outerProd C (ω w) (endsAt G w) (endCurrent G ω k w) = ω w)
    (hmk : ∀ j, k (.inl j) = ω (.inl j)) (hq : ∀ n i k, IsQuadPhase (qn n i k)) :
    ∃ Q : PhaseForm (Fin C.e ⊕ Fin C.e ⊕ V × Fin C.e), ∀ x0 x1,
      actMat C G qn ω k x0 x1 = ∑ z : V × Fin C.e → ZMod 2, ipow (Q.eval (Sum.elim x0 (Sum.elim x1 z))) := by
  obtain ⟨Q0, hQ0⟩ := actProd_isFormPhase C G qn ω k hind hmk hq
  let σ : (Fin 2 ⊕ V) × Fin C.e → Fin C.e ⊕ Fin C.e ⊕ V × Fin C.e := fun wc =>
    match wc with
    | (.inl j, c) => if j = 0 then .inl c else .inr (.inl c)
    | (.inr v, c) => .inr (.inr (v, c))
  refine ⟨Q0.pull σ, fun x0 x1 => ?_⟩
  rw [actMat, sum_fix_marks]
  refine Fintype.sum_equiv (Equiv.curry V (Fin C.e) (ZMod 2)).symm _ _ fun x' => ?_
  rw [PhaseForm.eval_pull]
  have e : (fun wc : (Fin 2 ⊕ V) × Fin C.e => Sum.elim ![x0, x1] x' wc.1 wc.2) =
      Sum.elim x0 (Sum.elim x1 ((Equiv.curry V (Fin C.e) (ZMod 2)).symm x')) ∘ σ := by
    funext ⟨w, c⟩
    rcases w with j | v
    · fin_cases j <;> rfl
    · rfl
  have := hQ0 (fun wc => Sum.elim ![x0, x1] x' wc.1 wc.2)
  rw [← e, ← this]

end SymPlGH.Hardness.Ordinary
