module

public import SymPlGH.Evaluation.Odd.Detectors.BridgeSymmProj
public import SymPlGH.Evaluation.Odd.Detectors.BridgeRealize

/-!
# The two-pair identity of a crossing and a reverse crossing of two words from bridges (Section 15)

Lemma 15.16 (`c_(Y,X) c_(X,Y) = 1` for the lifts), Section 15 (the relative
crossing between the transports at two independent slot pairs, whose square with the reverse is the identity; the
crossings of the codes on their ranges are those of the lifts).

Two projections `E` on `U` and `E'` on `V` are realized inside objects `M`, `M'` by `r`, `ι` and `r'`, `ι'`. A
crossing `x` of `U` through `V` and a crossing `x'` of `V` through `U`, cut by `E`, `E'` at the input, are bridged to
passages `l : M ⊗ V ⟶ V ⊗ M`, `l' : M' ⊗ U ⟶ U ⊗ M'`.

* `twoPair_of_bridges₂`: when `l` is natural for `E'` and `l'` for `E`, and the compressions of the passages are
  mutually inverse on the idempotents `ι ≫ r`, `ι' ≫ r'`, then `(E ⊗ E') ≫ x ≫ (E' ⊗ E) ≫ x' ≫ (E ⊗ E') = E ⊗ E'`;
* `projDouble_of_core₂`: with `U`, `V` as their own realizations, the identity of the compressions follows from the
  double crossing `(Q ⊗ Q') l (Q' ⊗ Q) l' (Q ⊗ Q') = Q ⊗ Q'` of passages carrying `E`, `E'` and natural for `E'`, `E`,
  with `E ≤ Q`, `E' ≤ Q'`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The two-pair identity of a crossing and a reverse crossing of two words bridged at two realized ranges**
(Section 15). -/
theorem twoPair_of_bridges₂ {U V M M' : C} {E : U ⟶ U} {E' : V ⟶ V} {r : U ⟶ M} {ι : M ⟶ U} {r' : V ⟶ M'}
    {ι' : M' ⟶ V} (hE : r ≫ ι = E) (hrE : E ≫ r = r) (hιE : ι ≫ E = ι) (hE' : r' ≫ ι' = E') (hrE' : E' ≫ r' = r')
    (hιE' : ι' ≫ E' = ι') {x : U ⊗ V ⟶ V ⊗ U} {x' : V ⊗ U ⟶ U ⊗ V} {l : M ⊗ V ⟶ V ⊗ M} {l' : M' ⊗ U ⟶ U ⊗ M'}
    (hx : (E ▷ V) ≫ x = (E ▷ V) ≫ (r ▷ V) ≫ l ≫ (V ◁ ι) ≫ (V ◁ E))
    (hx' : (E' ▷ U) ≫ x' = (E' ▷ U) ≫ (r' ▷ U) ≫ l' ≫ (U ◁ ι') ≫ (U ◁ E'))
    (hlE : (M ◁ E') ≫ l = l ≫ (E' ▷ M)) (hlE' : (M' ◁ E) ≫ l' = l' ≫ (E ▷ M'))
    (hl : ((ι ≫ r) ⊗ₘ (ι' ≫ r')) ≫ ((M ◁ ι') ≫ l ≫ (r' ▷ M)) ≫ ((ι' ≫ r') ⊗ₘ (ι ≫ r)) ≫
        ((M' ◁ ι) ≫ l' ≫ (r ▷ M')) ≫ ((ι ≫ r) ⊗ₘ (ι' ≫ r')) = (ι ≫ r) ⊗ₘ (ι' ≫ r')) :
    ((U ◁ E') ≫ (E ▷ V)) ≫ x ≫ ((V ◁ E) ≫ (E' ▷ U)) ≫ x' ≫ ((U ◁ E') ≫ (E ▷ V)) = (U ◁ E') ≫ (E ▷ V) := by
  have hEE : E ≫ E = E := by
    calc E ≫ E = (r ≫ ι) ≫ E := by rw [hE]
      _ = E := by rw [Category.assoc, hιE, hE]
  have hEE' : E' ≫ E' = E' := by
    calc E' ≫ E' = (r' ≫ ι') ≫ E' := by rw [hE']
      _ = E' := by rw [Category.assoc, hιE', hE']
  have mι : ∀ {A A' B : C} {E₀ : A ⟶ A} {r₀ : A ⟶ A'} {ι₀ : A' ⟶ A} {k : B ⊗ A ⟶ A ⊗ B},
      r₀ ≫ ι₀ = E₀ → ι₀ ≫ E₀ = ι₀ → (B ◁ E₀) ≫ k = k ≫ (E₀ ▷ B) →
        (B ◁ ι₀) ≫ k = ((B ◁ ι₀) ≫ k ≫ (r₀ ▷ B)) ≫ (ι₀ ▷ B) := by
    intro A A' B E₀ r₀ ι₀ k h1 h2 h3
    rw [Category.assoc, Category.assoc, ← comp_whiskerRight, h1, ← h3, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, h2]
  have b1 := cutBridge_mixed hrE hιE hE' hιE' hx hlE (mι hE' hιE' hlE)
  have b2 := cutBridge_mixed hrE' hιE' hE hιE hx' hlE' (mι hE hιE hlE')
  have s := cut_symm_of_projBridge hE' hrE' hιE' hE hrE hιE b2 b1 hl
  simp only [← tensorHom_def']
  calc (E ⊗ₘ E') ≫ x ≫ (E' ⊗ₘ E) ≫ x' ≫ (E ⊗ₘ E')
      = ((E ⊗ₘ E') ≫ x ≫ (E' ⊗ₘ E)) ≫ ((E' ⊗ₘ E) ≫ x' ≫ (E ⊗ₘ E')) := by
        simp only [Category.assoc]
        rw [← Category.assoc (E' ⊗ₘ E) (E' ⊗ₘ E), tensorHom_comp_tensorHom, hEE, hEE']
    _ = E ⊗ₘ E' := s

/-- A crossing of two words carrying `E` and natural for `E'` commutes with `E ⊗ E'`. -/
theorem tensor_comm_of_carried₂ {U V : C} {E : U ⟶ U} {E' : V ⟶ V} {l : U ⊗ V ⟶ V ⊗ U}
    (hc : (E ▷ V) ≫ l = l ≫ (V ◁ E)) (hn : (U ◁ E') ≫ l = l ≫ (E' ▷ U)) : (E ⊗ₘ E') ≫ l = l ≫ (E' ⊗ₘ E) := by
  rw [tensorHom_def, Category.assoc, hn, ← Category.assoc, hc, Category.assoc, ← tensorHom_def']

/-- **The double crossing on the code ranges from the double crossing on the ranges of the lifted words, for two
words** (Section 15): the form of `projDouble_of_core` for a crossing of `U` through `V` and a crossing of
`V` through `U`. -/
theorem projDouble_of_core₂ {U V : C} {E Q : U ⟶ U} {E' Q' : V ⟶ V} {l : U ⊗ V ⟶ V ⊗ U} {l' : V ⊗ U ⟶ U ⊗ V}
    (hE : E ≫ E = E) (hE' : E' ≫ E' = E') (hEQ : E ≫ Q = E) (hQE : Q ≫ E = E) (hEQ' : E' ≫ Q' = E')
    (hQE' : Q' ≫ E' = E') (hc : (E ▷ V) ≫ l = l ≫ (V ◁ E)) (hn : (U ◁ E') ≫ l = l ≫ (E' ▷ U))
    (hc' : (E' ▷ U) ≫ l' = l' ≫ (U ◁ E')) (hn' : (V ◁ E) ≫ l' = l' ≫ (E ▷ V))
    (core : (Q ⊗ₘ Q') ≫ l ≫ (Q' ⊗ₘ Q) ≫ l' ≫ (Q ⊗ₘ Q') = Q ⊗ₘ Q') :
    ((E ≫ E) ⊗ₘ (E' ≫ E')) ≫ ((U ◁ E') ≫ l ≫ (E' ▷ U)) ≫ ((E' ≫ E') ⊗ₘ (E ≫ E)) ≫
        ((V ◁ E) ≫ l' ≫ (E ▷ V)) ≫ ((E ≫ E) ⊗ₘ (E' ≫ E')) = (E ≫ E) ⊗ₘ (E' ≫ E') := by
  rw [hE, hE']
  have t1 := tensor_comm_of_carried₂ hc hn
  have t2 := tensor_comm_of_carried₂ hc' hn'
  have p1 : (E ⊗ₘ E') ≫ (U ◁ E') = E ⊗ₘ E' := by
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hE']
  have p2 : (E' ▷ U) ≫ (E' ⊗ₘ E) = E' ⊗ₘ E := by
    rw [tensorHom_def, ← Category.assoc, ← comp_whiskerRight, hE']
  have p3 : (E' ⊗ₘ E) ≫ (V ◁ E) = E' ⊗ₘ E := by
    rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hE]
  have p4 : (E ▷ V) ≫ (E ⊗ₘ E') = E ⊗ₘ E' := by
    rw [tensorHom_def, ← Category.assoc, ← comp_whiskerRight, hE]
  have q1 : (E ⊗ₘ E') ≫ (Q ⊗ₘ Q') = E ⊗ₘ E' := by rw [tensorHom_comp_tensorHom, hEQ, hEQ']
  have q2 : (Q ⊗ₘ Q') ≫ (E ⊗ₘ E') = E ⊗ₘ E' := by rw [tensorHom_comp_tensorHom, hQE, hQE']
  have q3 : (E' ⊗ₘ E) ≫ (Q' ⊗ₘ Q) = E' ⊗ₘ E := by rw [tensorHom_comp_tensorHom, hEQ', hEQ]
  have ee : (E ⊗ₘ E') ≫ (E ⊗ₘ E') = E ⊗ₘ E' := by rw [tensorHom_comp_tensorHom, hE, hE']
  have ee' : (E' ⊗ₘ E) ≫ (E' ⊗ₘ E) = E' ⊗ₘ E := by rw [tensorHom_comp_tensorHom, hE, hE']
  have s1 : (E ⊗ₘ E') ≫ ((U ◁ E') ≫ l ≫ (E' ▷ U)) ≫ (E' ⊗ₘ E) = (E ⊗ₘ E') ≫ l ≫ (E' ⊗ₘ E) := by
    simp only [Category.assoc]; rw [p2, reassoc_of% p1]
  have s2 : (E' ⊗ₘ E) ≫ ((V ◁ E) ≫ l' ≫ (E ▷ V)) ≫ (E ⊗ₘ E') = (E' ⊗ₘ E) ≫ l' ≫ (E ⊗ₘ E') := by
    simp only [Category.assoc]; rw [p4, reassoc_of% p3]
  have k1 : (E ⊗ₘ E') ≫ l ≫ (E' ⊗ₘ E) = (E ⊗ₘ E') ≫ l := by rw [← t1, reassoc_of% ee]
  have k2 : (E' ⊗ₘ E) ≫ l' ≫ (E ⊗ₘ E') = (E' ⊗ₘ E) ≫ l' := by rw [← t2, reassoc_of% ee']
  calc (E ⊗ₘ E') ≫ ((U ◁ E') ≫ l ≫ (E' ▷ U)) ≫ (E' ⊗ₘ E) ≫ ((V ◁ E) ≫ l' ≫ (E ▷ V)) ≫ (E ⊗ₘ E')
      = ((E ⊗ₘ E') ≫ ((U ◁ E') ≫ l ≫ (E' ▷ U)) ≫ (E' ⊗ₘ E)) ≫
          ((E' ⊗ₘ E) ≫ ((V ◁ E) ≫ l' ≫ (E ▷ V)) ≫ (E ⊗ₘ E')) := by
        simp only [Category.assoc]; rw [reassoc_of% ee']
    _ = (E ⊗ₘ E') ≫ (l ≫ (E' ⊗ₘ E)) ≫ l' := by rw [s1, s2, k1, k2]; simp only [Category.assoc]
    _ = (E ⊗ₘ E') ≫ ((Q ⊗ₘ Q') ≫ l ≫ (Q' ⊗ₘ Q) ≫ l' ≫ (Q ⊗ₘ Q')) ≫ (E ⊗ₘ E') := by
        simp only [Category.assoc]
        conv_rhs => rw [reassoc_of% q1, q2, reassoc_of% t1, reassoc_of% q3, reassoc_of% t2, ee]
        conv_lhs => rw [reassoc_of% t1, reassoc_of% ee', t2]
    _ = E ⊗ₘ E' := by rw [core, reassoc_of% q1, ee]

end SymPlGH.Evaluation.Odd.Detectors
