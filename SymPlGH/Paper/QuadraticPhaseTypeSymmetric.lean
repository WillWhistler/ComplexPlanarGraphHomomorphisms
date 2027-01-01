module

public import SymPlGH.Paper.QuadraticPhaseType
public import SymPlGH.Paper.Statement.Defs

@[expose] public section

noncomputable section

/-!
# Quadratic type gives finite type: the symmetric form

The bipartite statement `IsQuadraticType.finiteType` concerns gadgets with sides. The same
holds for a matrix on a finite abelian group `Γ` read as a symmetric problem, on graphs that
need not be bipartite and may have loops.

Let `M` be a matrix on `Γ` that, as a function on `Γ × Γ`, is a quadratic mark (zero, or a
nonzero scalar times a quadratic phase on a coset and zero off it). The main instance is
`M x y = c θ(x) θ(y) β(x, y)` with `β` a bicharacter of absolute value one and `θ` a quadratic
mark on `Γ`, for instance a quadratic phase. Give every inner vertex of a gadget a weight that is
a quadratic mark. Then the value of every gadget, on any multigraph with terminals, with any
repetition of terminals, is a quadratic mark on the group of terminal colourings: each edge
contributes `M` composed with the additive map reading the colours of its two ends (for a loop,
the diagonal map `u ↦ (u, u)`), each weight a quadratic mark of one coordinate, and quadratic
marks are closed under products, pulling back along additive maps and summing out coordinates.
Hence any two nonzero entries of a gadget value differ by a root of unity of order dividing
`2k`, `k` the exponent of `Γ`, and the gadget values at every boundary lie on finitely many
lines: `M` has finite type (`SymPlGH.Paper.FiniteType`), for plane gadgets and for all gadgets
alike (Theorem 11.1).
-/

namespace SymPlGH.Paper.QuadraticPhase

open PlanarCounting.Statement SymPlGH.Paper
open scoped Classical

section Marks

variable {A : Type*} [AddCommGroup A]

/-- A constant is a quadratic mark. -/
theorem isQuadraticMark_const (t : ℂ) : IsQuadraticMark (fun _ : A => t) := by
  by_cases ht : t = 0
  · exact Or.inl (by funext; simp [ht])
  · refine Or.inr ⟨⊤, 0, t, fun _ => 1, ht, isQuadraticPhase_const (by simp) ⊤ 0,
      fun u _ => by simp, fun a ha => absurd (AddSubgroup.mem_top _) ha⟩

/-- A quadratic phase on the whole group is a quadratic mark. -/
theorem IsQuadraticPhase.isQuadraticMark {θ : A → ℂ} (hθ : IsQuadraticPhase ⊤ 0 θ) :
    IsQuadraticMark θ :=
  Or.inr ⟨⊤, 0, 1, θ, one_ne_zero, hθ, fun u _ => by simp,
    fun a ha => absurd (AddSubgroup.mem_top _) ha⟩

/-- If the nonzero values of a quadratic mark on a group killed by `N` are compared, any two
differ by a root of unity of order dividing `2N`. -/
theorem IsQuadraticMark.div_pow_eq_one {H : Type*} [AddCommGroup H] {m : H → ℂ}
    (hm : IsQuadraticMark m) {N : ℕ} (kill : ∀ h : H, N • h = 0) {x x' : H} (hx : m x ≠ 0)
    (hx' : m x' ≠ 0) : (m x / m x') ^ (2 * N) = 1 := by
  obtain ⟨s, hs, hval⟩ := hm.exists_scale N kill
  have r1 := (hval x).resolve_left (div_ne_zero hx hs)
  have r2 := (hval x').resolve_left (div_ne_zero hx' hs)
  have : m x / m x' = (m x / s) / (m x' / s) := by field_simp
  rw [this, div_pow, r1, r2, div_one]

end Marks

section Values

variable {Γ : Type} [Fintype Γ]

/-- The value of a gadget of a matrix `M` on `Γ` whose inner vertices carry weights: at a
colouring `x` of the terminals, the sum over the colourings of the inner vertices of one
entry of `M` per edge (a loop at a vertex coloured `u` contributes `M u u`) times the weights
of the inner vertices at their colours. -/
noncomputable def weightedGadgetValue (M : Γ → Γ → ℂ) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (w : V → Γ → ℂ) (x : Fin n → Γ) : ℂ :=
  ∑ σ : V → Γ, (∏ e, M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e))) * ∏ v, w v (σ v)

/-- The values of the gadgets of `M` with `n` ordered terminals on all multigraphs (plane or
not, bipartite or not, loops allowed), every inner vertex carrying a weight from `W`. -/
def weightedGadgetValuesAll (M : Γ → Γ → ℂ) (W : Set (Γ → ℂ)) (n : ℕ) :
    Set ((Fin n → Γ) → ℂ) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E)
    (w : V → Γ → ℂ), (∀ v, w v ∈ W) ∧ f = weightedGadgetValue M G w}

/-- With every weight the constant `1`, the weighted value is the value of the gadget. -/
theorem weightedGadgetValue_one (M : Γ → Γ → ℂ) {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) :
    weightedGadgetValue M G (fun _ _ => 1) = SymPlGH.Paper.gadgetValue M G := by
  funext x
  simp [weightedGadgetValue, SymPlGH.Paper.gadgetValue]

/-- The values of the plane gadgets of `M` are among the weighted values with weight `1`. -/
theorem gadgetValues_subset_weightedGadgetValuesAll (M : Γ → Γ → ℂ) (n : ℕ) :
    SymPlGH.Paper.gadgetValues M n ⊆ weightedGadgetValuesAll M {fun _ => 1} n := by
  rintro _ ⟨V, E, _, _, G, -, rfl⟩
  exact ⟨V, E, _, _, G, fun _ _ => 1, fun _ => rfl, (weightedGadgetValue_one M G).symm⟩

end Values

section Symmetric

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ]

/-- The additive map reading the colours of the two ends of an edge; for a loop it is the
diagonal map `u ↦ (u, u)` of the colour of its vertex. -/
def edgeEndsHom {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (e : E) :
    (Fin n → Γ) × (V → Γ) →+ Γ × Γ :=
  AddMonoidHom.mk' (fun x => (Sum.elim x.1 x.2 (G.src e), Sum.elim x.1 x.2 (G.dst e)))
    (fun x y => by cases G.src e <;> cases G.dst e <;> rfl)

/-- **Gadget values are quadratic marks, symmetric form.** If `M`, as a function on
`Γ × Γ`, is a quadratic mark and every weight is a quadratic mark, then the value of every
gadget, on any multigraph with loops allowed, is a quadratic mark on the group of terminal
colourings. -/
theorem isQuadraticMark_weightedGadgetValue {M : Γ → Γ → ℂ}
    (hM : IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2)) {n : ℕ} {V E : Type} [Fintype V]
    [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (w : V → Γ → ℂ)
    (hw : ∀ v, IsQuadraticMark (w v)) : IsQuadraticMark (weightedGadgetValue M G w) := by
  unfold weightedGadgetValue
  refine IsQuadraticMark.sum_snd (m := fun x : (Fin n → Γ) × (V → Γ) =>
    (∏ e, M (Sum.elim x.1 x.2 (G.src e)) (Sum.elim x.1 x.2 (G.dst e))) *
      ∏ v, w v (x.2 v)) ?_
  refine IsQuadraticMark.mul ?_ ?_
  · exact isQuadraticMark_prod Finset.univ _ fun e _ => hM.comp (edgeEndsHom G e)
  · exact isQuadraticMark_prod Finset.univ _ fun v _ => (hw v).comp
      (AddMonoidHom.mk' (fun x : (Fin n → Γ) × (V → Γ) => x.2 v) fun _ _ => rfl)

/-- Repeating terminals keeps a quadratic mark. -/
theorem IsQuadraticMark.identifyTerminals {n m : ℕ} (occ : Fin n → Fin m)
    {T : (Fin m → Γ) → ℂ} (hT : IsQuadraticMark T) :
    IsQuadraticMark (SymPlGH.Paper.identifyTerminals occ T) := by
  unfold SymPlGH.Paper.identifyTerminals
  refine IsQuadraticMark.sum_snd (m := fun x : (Fin n → Γ) × (Fin m → Γ) =>
    T x.2 * ∏ i, if x.1 i = x.2 (occ i) then (1 : ℂ) else 0) ?_
  refine (hT.comp (AddMonoidHom.snd (Fin n → Γ) (Fin m → Γ))).mul ?_
  refine isQuadraticMark_prod Finset.univ _ fun i _ => ?_
  exact isQuadraticMark_eqIndicator
    (AddMonoidHom.mk' (fun x : (Fin n → Γ) × (Fin m → Γ) => x.1 i) fun _ _ => rfl)
    (AddMonoidHom.mk' (fun x : (Fin n → Γ) × (Fin m → Γ) => x.2 (occ i)) fun _ _ => rfl)

omit [Fintype Γ] in
/-- The exponent of `Γ` kills the colourings of the terminals. -/
theorem exponent_nsmul_colouring {n : ℕ} (x : Fin n → Γ) : AddMonoid.exponent Γ • x = 0 :=
  funext fun i => AddMonoid.exponent_nsmul_eq_zero (x i)

/-- The order of `Γ` kills the colourings of the terminals. -/
theorem card_nsmul_colouring {n : ℕ} (x : Fin n → Γ) : Fintype.card Γ • x = 0 :=
  funext fun _ => card_nsmul_eq_zero

/-- **Bounded torsion of gadget values, symmetric form.** If `M`, as a function on `Γ × Γ`,
is a quadratic mark and the weights in `W` are quadratic marks, then every gadget value with
repeated terminals is a quadratic mark, and any two of its nonzero entries differ by a root of
unity of order dividing `2k`, `k` the exponent of `Γ`. -/
theorem weightedGadgetValue_torsion {M : Γ → Γ → ℂ}
    (hM : IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2)) {W : Set (Γ → ℂ)}
    (hW : ∀ f ∈ W, IsQuadraticMark f) {n m : ℕ} (occ : Fin n → Fin m) {T : (Fin m → Γ) → ℂ}
    (hT : T ∈ weightedGadgetValuesAll M W m) :
    IsQuadraticMark (identifyTerminals occ T) ∧
      ∀ x x', identifyTerminals occ T x ≠ 0 → identifyTerminals occ T x' ≠ 0 →
        (identifyTerminals occ T x / identifyTerminals occ T x') ^
          (2 * AddMonoid.exponent Γ) = 1 := by
  obtain ⟨V, E, _, _, G, w, hw, rfl⟩ := hT
  have h := (isQuadraticMark_weightedGadgetValue hM G w fun v => hW _ (hw v)).identifyTerminals occ
  exact ⟨h, fun x x' hx hx' => h.div_pow_eq_one exponent_nsmul_colouring hx hx'⟩

/-- **Finitely many lines, symmetric form.** If `M`, as a function on `Γ × Γ`, is a quadratic
mark and the weights in `W` are quadratic marks, then at every boundary, with any repetition of
terminals, the values of the weighted gadgets on all multigraphs lie on finitely many lines. -/
theorem finite_lines_weightedGadgetValuesAll {M : Γ → Γ → ℂ}
    (hM : IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2)) {W : Set (Γ → ℂ)}
    (hW : ∀ f ∈ W, IsQuadraticMark f) (n m : ℕ) (occ : Fin n → Fin m) :
    ((fun T => Submodule.span ℂ {T}) ''
      (identifyTerminals occ '' weightedGadgetValuesAll M W m)).Finite := by
  refine finite_lines_of_marks _ ?_ (Fintype.card Γ) Fintype.card_pos card_nsmul_colouring
  rintro _ ⟨T, hT, rfl⟩
  exact (weightedGadgetValue_torsion hM hW occ hT).1

/-- **A matrix that is a quadratic mark has finite type.** If `M`, as a function on `Γ × Γ`,
is a quadratic mark, then `M` has finite type. -/
theorem finiteType_of_isQuadraticMark {M : Γ → Γ → ℂ}
    (hM : IsQuadraticMark (fun u : Γ × Γ => M u.1 u.2)) : FiniteType (M : Matrix Γ Γ ℂ) := by
  intro n m occ _
  refine (finite_lines_weightedGadgetValuesAll hM (W := {fun _ => 1}) ?_ n m occ).subset ?_
  · rintro f rfl
    exact isQuadraticMark_const 1
  · exact Set.image_mono (Set.image_mono (gadgetValues_subset_weightedGadgetValuesAll M m))

omit [Fintype Γ] in
/-- The matrix `c θ(x) θ(y) β(x, y)`, with `β` a unit bicharacter and `θ` a quadratic mark,
is a quadratic mark on `Γ × Γ`. -/
theorem isQuadraticMark_scale_phase_bichar {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β) {θ : Γ → ℂ}
    (hθ : IsQuadraticMark θ) (c : ℂ) :
    IsQuadraticMark (fun u : Γ × Γ => c * θ u.1 * θ u.2 * β u.1 u.2) :=
  (((isQuadraticMark_const c).mul (hθ.comp (AddMonoidHom.fst Γ Γ))).mul
    (hθ.comp (AddMonoidHom.snd Γ Γ))).mul hβ.isQuadraticMark

/-- **Quadratic type gives finite type, symmetric form.** Let `Γ` be a finite abelian group of
exponent `k`, `β` a bicharacter of `Γ` of absolute value one (in the paper, symmetric and with
Hadamard matrix; neither is needed), `θ` a quadratic mark on `Γ` (for instance a quadratic
phase) and `c` a scalar, and `M x y = c θ(x) θ(y) β(x, y)`. Then for every gadget with
terminals, on any multigraph (not necessarily plane or bipartite, loops allowed), with any
repetition of terminals, any two nonzero entries of its value differ by a root of unity of
order dividing `2k`; and `M` has finite type. -/
theorem finiteType_scale_phase_bichar {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β) {θ : Γ → ℂ}
    (hθ : IsQuadraticMark θ) (c : ℂ) :
    (∀ {n m : ℕ} (occ : Fin n → Fin m) {V E : Type} [Fintype V] [Fintype E]
      (G : MultiGraph (Fin m ⊕ V) E) (x x' : Fin n → Γ),
        let T := identifyTerminals occ
          (SymPlGH.Paper.gadgetValue (fun y z => c * θ y * θ z * β y z) G)
        T x ≠ 0 → T x' ≠ 0 → (T x / T x') ^ (2 * AddMonoid.exponent Γ) = 1) ∧
      FiniteType (Matrix.of fun x y => c * θ x * θ y * β x y) := by
  have hM := isQuadraticMark_scale_phase_bichar hβ hθ c
  refine ⟨fun occ V E _ _ G x x' hx hx' => ?_, finiteType_of_isQuadraticMark hM⟩
  have hT : SymPlGH.Paper.gadgetValue (fun y z => c * θ y * θ z * β y z) G ∈
      weightedGadgetValuesAll (fun y z => c * θ y * θ z * β y z) {fun _ => 1} _ :=
    ⟨V, E, _, _, G, fun _ _ => 1, fun _ => rfl, (weightedGadgetValue_one _ G).symm⟩
  exact (weightedGadgetValue_torsion hM (by rintro f rfl; exact isQuadraticMark_const 1) occ
    hT).2 x x' hx hx'

/-- **Quadratic type gives finite type, symmetric form, with a quadratic phase.** The case of
`finiteType_scale_phase_bichar` where `θ` is a quadratic phase on `Γ`. -/
theorem finiteType_scale_quadraticPhase_bichar {β : Γ → Γ → ℂ} (hβ : IsUnitBichar β)
    {θ : Γ → ℂ} (hθ : IsQuadraticPhase ⊤ 0 θ) (c : ℂ) :
    FiniteType (Matrix.of fun x y => c * θ x * θ y * β x y) :=
  (finiteType_scale_phase_bichar hβ hθ.isQuadraticMark c).2

end Symmetric

end SymPlGH.Paper.QuadraticPhase
