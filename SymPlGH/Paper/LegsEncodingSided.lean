module

public import SymPlGH.Paper.GadgetsBipartite
public import SymPlGH.Paper.LegsEncoding
public import SymPlGH.FiniteType.SortedFans

@[expose] public section

attribute [local simp] Function.swap

/-!
# Legs: an injective encoding of values on twin classes (bipartite kind)

A twinned Hadamard block `B x y = c θ x θ' y H (a x) (a' y)` is evaluated on
gadgets with a side at every vertex (`blockGadgetValue`). Its value on twin
classes (`sidedClassValue`) is the sum over the indices of the inner vertices
of the moments of their side at their degrees and of the entries of `H` on the
edges, an edge inside one side contributing zero as in `blockGadgetValue`.
The value of a gadget at colours of its terminals is `c ^ |E|` times the
phases of the terminals to their degrees times the value on twin classes
(`blockGadgetValue_eq_sidedClassValue`).

Every terminal is replaced by legs, left terminals of degree one, for a
period `ℓ`:

* a left terminal of degree `d`: `1 ≤ j ≤ ℓ` with `j ≡ d`, and `j` equality
  paths to new left terminals; on twin classes `e_a ↦ t (m t')^j e_a^{⊗ j}`;
* a right terminal of degree `d`: `1 ≤ j ≤ ℓ` with `j ≡ -d`, and `j` single
  edges to new left terminals; on twin classes `e_{a'} ↦ t' H(·, a')^{⊗ j}`,
  injective since the columns of `H` are linearly independent.

`TwinnedHadamardBlock.exists_legs_encoding` composes these maps over the
terminals. The planar constructions are those of the library (`sDeg_rowFan`,
`sDeg_colFan`), applied to the block with scalar one.
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators Classical

namespace TwinnedHadamardBlock

variable {l r : ℕ} {B : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock B)

/-! ### Moments and the value on twin classes with sides -/

/-- The index of a colour of either side. -/
def colourClass : Fin l ⊕ Fin r → Fin T.order := Sum.elim T.rowClass T.colClass

/-- The phase of a colour of either side. -/
def colourPhase : Fin l ⊕ Fin r → Qbar := Sum.elim T.rowPhase T.colPhase

/-- **The moment** of the index `a` on the side `s` at the degree `d`: the sum
of the `d`th powers of the phases of the colours of that side and index. -/
def sideMoment (s : Fin 2) (a : Fin T.order) (d : ℕ) : Qbar :=
  ∑ u ∈ Finset.univ.filter (fun u => T.colourClass u = a), (if shoreOf u = s then (1 : Qbar) else 0) *
    T.colourPhase u ^ d

/-- The entry of the Hadamard factor on an edge between ends of sides `s`,
`s'` with indices `a`, `b`, read with the left index first; zero on an edge
inside one side. -/
def sideRead (s s' : Fin 2) (a b : Fin T.order) : Qbar :=
  if s = 0 ∧ s' = 1 then T.core a b else if s = 1 ∧ s' = 0 then T.core b a else 0

/-- **The value on twin classes** of a gadget with sides `sort`: the sum over
the indices of the inner vertices of the moments of their sides at their
degrees and of the entries of the Hadamard factor on the edges. -/
def sidedClassValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) (α : Fin n → Fin T.order) : Qbar :=
  ∑ β : V → Fin T.order, (∏ v, T.sideMoment (sort (.inr v)) (β v) (vertexDegree G (.inr v))) *
    ∏ e, T.sideRead (sort (G.src e)) (sort (G.dst e)) (Sum.elim α β (G.src e))
      (Sum.elim α β (G.dst e))

theorem doubleTable_eq (u v : Fin l ⊕ Fin r) :
    doubleTable (Matrix.of B) u v = T.scale * (T.colourPhase u * T.colourPhase v) *
      T.sideRead (shoreOf u) (shoreOf v) (T.colourClass u) (T.colourClass v) := by
  rcases u with x | y <;> rcases v with x' | y'
  · simp [doubleTable, sideRead, shoreOf]
  · show B x y' = _
    simp (config := { decide := true }) only [sideRead, shoreOf, Sum.elim_inl, Sum.elim_inr,
      colourPhase, colourClass, T.entry, ↓reduceIte]
    ring
  · show B x' y = _
    simp (config := { decide := true }) only [sideRead, shoreOf, Sum.elim_inl, Sum.elim_inr,
      colourPhase, colourClass, T.entry, ↓reduceIte]
    ring
  · simp [doubleTable, sideRead, shoreOf]

omit T in
/-- Summing colourings within classes (generic form). -/
theorem sum_regroup_gen {V C I : Type} [Fintype V] [Fintype C] [Fintype I] [DecidableEq V]
    (cls : C → I) (w : V → C → Qbar) (F : (V → I) → Qbar) :
    ∑ σ : V → C, (∏ v, w v (σ v)) * F (cls ∘ σ) =
      ∑ β : V → I, (∏ v, ∑ y ∈ Finset.univ.filter (fun y => cls y = β v), w v y) * F β := by
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : V → C => cls ∘ σ)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  have hfib : (Finset.univ.filter fun σ : V → C => cls ∘ σ = β) =
      Fintype.piFinset fun v => Finset.univ.filter (fun y => cls y = β v) := by
    ext σ
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have : cls ∘ σ = β := by
    funext v
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hσ v)).2
  rw [this]

/-- **Summing the twins, with sides**: at colours of the terminals on their
sides, the typed value of a gadget is `c ^ |E|` times the phases of the
terminals to their degrees times the value on twin classes. -/
theorem typed_eq_sidedClassValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of B)) shoreOf sort x =
      T.scale ^ Fintype.card E * (∏ i, T.colourPhase (x i) ^ G.degree (.inl i)) *
        T.sidedClassValue (ofLibGraph G) sort (T.colourClass ∘ x) := by
  rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  have hterm : ∀ f : V → Fin l ⊕ Fin r,
      (∏ v, (@ite Qbar (shoreOf (f v) = sort (.inr v)) (Classical.propDecidable _) 1 0)) *
        ∏ e, doubleTable (Matrix.of B) (Sum.elim x f (G.src e)) (Sum.elim x f (G.dst e)) =
      T.scale ^ Fintype.card E * (∏ i, T.colourPhase (x i) ^ G.degree (.inl i)) *
        ((∏ v, (@ite Qbar (shoreOf (f v) = sort (.inr v)) (Classical.propDecidable _) 1 0) *
            T.colourPhase (f v) ^ G.degree (.inr v)) *
          ∏ e, T.sideRead (sort (G.src e)) (sort (G.dst e))
            (Sum.elim (T.colourClass ∘ x) (T.colourClass ∘ f) (G.src e))
            (Sum.elim (T.colourClass ∘ x) (T.colourClass ∘ f) (G.dst e))) := by
    intro f
    by_cases hf : ∀ v, shoreOf (f v) = sort (.inr v)
    · have hsh : ∀ w, shoreOf (Sum.elim x f w) = sort w := by
        rintro (i | v)
        · exact fits i
        · exact hf v
      have hcl : ∀ w, T.colourClass (Sum.elim x f w) =
          Sum.elim (T.colourClass ∘ x) (T.colourClass ∘ f) w := by
        rintro (i | v) <;> rfl
      simp only [hf, ite_true, one_mul, Finset.prod_const_one]
      simp only [T.doubleTable_eq, hsh, hcl]
      have hdeg := PlanarHom.MultiGraph.prod_pow_degree G
        (fun u => T.colourPhase (Sum.elim x f u))
      rw [Fintype.prod_sum_type] at hdeg
      simp only [Sum.elim_inl, Sum.elim_inr] at hdeg
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← hdeg]
      ring
    · obtain ⟨v, hv⟩ := not_forall.mp hf
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]),
        Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])]
      ring
  refine (Finset.sum_congr rfl fun f _ => hterm f).trans ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_regroup_gen T.colourClass
    (fun v u => (@ite Qbar (shoreOf u = sort (.inr v)) (Classical.propDecidable _) 1 0) *
      T.colourPhase u ^ G.degree (.inr v))
    (fun β => ∏ e, T.sideRead (sort (G.src e)) (sort (G.dst e))
      (Sum.elim (T.colourClass ∘ x) β (G.src e)) (Sum.elim (T.colourClass ∘ x) β (G.dst e)))]
  unfold sidedClassValue
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold sideMoment
  refine Finset.sum_congr (by ext; simp) fun u _ => ?_
  by_cases h : shoreOf u = sort (.inr v) <;> simp [h, vertexDegree_ofLibGraph]

omit T in
theorem blockGadgetValue_eq_typed' {K L R : Type} [Field K] [Fintype L] [Fintype R]
    {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (B : Matrix L R K) (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) :
    blockGadgetValue B (ofLibGraph G) sort =
      typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf sort := by
  funext x
  rw [typedBoundaryGraphValue_eq_taggedSum]
  unfold blockGadgetValue
  refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases same : f.val (.inl i) = x i <;> simp [same]

/-- **Summing the twins, with sides** (gadget values): at colours `x` of the
terminals on their declared sides, the value of a gadget with sides is
`c ^ |E|` times the phases of the terminals to their degrees times the value on
twin classes at the indices of `x`. -/
theorem blockGadgetValue_eq_sidedClassValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    blockGadgetValue (Matrix.of B) G sort x =
      T.scale ^ Fintype.card E * (∏ i, T.colourPhase (x i) ^ vertexDegree G (.inl i)) *
        T.sidedClassValue G sort (T.colourClass ∘ x) := by
  have := T.typed_eq_sidedClassValue (toLibGraph G) sort x fits
  rw [← blockGadgetValue_eq_typed'] at this
  exact this

/-! ### The block with scalar one -/

/-- The twinned Hadamard block with the same factor, classes and phases as
`T`, and scalar one. -/
def unitBlock : Fin l → Fin r → Qbar :=
  fun x y => T.rowPhase x * T.colPhase y * T.core (T.rowClass x) (T.colClass y)

/-- The presentation of `unitBlock` with scalar one. -/
def unitScale : TwinnedHadamardBlock T.unitBlock where
  order := T.order
  order_pos := T.order_pos
  core := T.core
  core_hadamard := T.core_hadamard
  rowClass := T.rowClass
  colClass := T.colClass
  rowSize := T.rowSize
  colSize := T.colSize
  rowSize_pos := T.rowSize_pos
  colSize_pos := T.colSize_pos
  rowClass_card := T.rowClass_card
  colClass_card := T.colClass_card
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase := T.rowPhase
  colPhase := T.colPhase
  rowPhase_root := T.rowPhase_root
  colPhase_root := T.colPhase_root
  entry := fun x y => by simp [unitBlock]

variable {T}

theorem IsPeriod.unitScale {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) : T.unitScale.IsPeriod ℓ where
  pos := hℓ.pos
  even := hℓ.even
  rowPhase_pow := hℓ.rowPhase_pow
  colPhase_pow := hℓ.colPhase_pow
  core_pow := hℓ.core_pow

variable (T)

/-- On the block with scalar one a typed value at fitting colours is the
phases of the terminals to their degrees times the value on twin classes. -/
theorem typed_unitBlock {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (x : Fin n → Fin l ⊕ Fin r)
    (fits : ∀ i, shoreOf (x i) = sort (.inl i)) :
    typedBoundaryGraphValue G (fun _ => doubleTable (Matrix.of T.unitBlock)) shoreOf sort x =
      (∏ i, T.colourPhase (x i) ^ G.degree (.inl i)) *
        T.sidedClassValue (ofLibGraph G) sort (T.colourClass ∘ x) := by
  rw [T.unitScale.typed_eq_sidedClassValue G sort x fits]
  simp only [unitScale, one_pow, one_mul]
  rfl

theorem rowClass_surjective : Function.Surjective T.rowClass := by
  intro a
  by_contra h
  simp only [not_exists] at h
  have hc := T.rowClass_card a
  rw [Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.1 x.2⟩] at hc
  exact T.rowSize_pos.ne hc

theorem colClass_surjective : Function.Surjective T.colClass := by
  intro a
  by_contra h
  simp only [not_exists] at h
  have hc := T.colClass_card a
  rw [Fintype.card_eq_zero_iff.mpr ⟨fun x => h x.1 x.2⟩] at hc
  exact T.colSize_pos.ne hc

theorem colourClass_inl (x : Fin l) : T.colourClass (.inl x) = T.rowClass x :=
  Sum.elim_inl _ _ x

theorem colourClass_inr (y : Fin r) : T.colourClass (.inr y) = T.colClass y :=
  Sum.elim_inr _ _ y

theorem colourPhase_inr (y : Fin r) : T.colourPhase (.inr y) = T.colPhase y :=
  Sum.elim_inr _ _ y

omit T in
theorem shoreOf_inl' (x : Fin l) : shoreOf (Sum.inl x : Fin l ⊕ Fin r) = 0 := Sum.elim_inl _ _ x

omit T in
theorem shoreOf_inr' (y : Fin r) : shoreOf (Sum.inr y : Fin l ⊕ Fin r) = 1 := Sum.elim_inr _ _ y

/-- A colour of the side `s` and the index `a`. -/
def sideRep (s : Fin 2) (a : Fin T.order) : Fin l ⊕ Fin r :=
  if s = 0 then .inl (Classical.choose (T.rowClass_surjective a))
  else .inr (Classical.choose (T.colClass_surjective a))

theorem shoreOf_sideRep (s : Fin 2) (a : Fin T.order) : shoreOf (T.sideRep s a) = s := by
  unfold sideRep
  split_ifs with h
  · simp [shoreOf, h]
  · simp only [shoreOf, Sum.elim_inr]; omega

theorem colourClass_sideRep (s : Fin 2) (a : Fin T.order) : T.colourClass (T.sideRep s a) = a := by
  unfold sideRep
  split_ifs
  · exact Classical.choose_spec (T.rowClass_surjective a)
  · exact Classical.choose_spec (T.colClass_surjective a)

theorem pow_eq_pow_mod {z : Qbar} {ℓ : ℕ} (hz : z ^ ℓ = 1) (d : ℕ) : z ^ d = z ^ (d % ℓ) := by
  conv_lhs => rw [← Nat.mod_add_div d ℓ, pow_add, pow_mul, hz, one_pow, mul_one]

theorem colourPhase_pow {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (u : Fin l ⊕ Fin r) :
    T.colourPhase u ^ ℓ = 1 := by
  rcases u with x | y
  · exact hℓ.rowPhase_pow x
  · exact hℓ.colPhase_pow y

theorem colourPhase_ne_zero (u : Fin l ⊕ Fin r) : T.colourPhase u ≠ 0 := by
  rcases u with x | y
  · exact T.rowPhase_ne_zero x
  · exact T.colPhase_ne_zero y

/-! ### Realised values with sides -/

/-- The values on twin classes of the plane gadgets with sides with `n`
terminals of sides `word` and degrees `deg`. -/
def SidedRealisedAt (n : ℕ) (word : Fin n → Fin 2) (deg : Fin n → ℕ)
    (z : (Fin n → Fin T.order) → Qbar) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ (∀ i, vertexDegree G (.inl i) = deg i) ∧
      ∃ sort : V → Fin 2, z = T.sidedClassValue G (Sum.elim word sort)

variable {T}

theorem SidedRealisedAt.congr {n : ℕ} {word word' : Fin n → Fin 2} {deg deg' : Fin n → ℕ}
    {z z' : (Fin n → Fin T.order) → Qbar} (h : T.SidedRealisedAt n word deg z)
    (hw : word = word') (hd : deg = deg') (hz : z = z') : T.SidedRealisedAt n word' deg' z' := by
  subst hw hd hz; exact h

theorem SidedRealisedAt.cast {n n' : ℕ} {word : Fin n → Fin 2} {deg : Fin n → ℕ}
    {z : (Fin n → Fin T.order) → Qbar} (h : T.SidedRealisedAt n word deg z) (e : n = n') :
    T.SidedRealisedAt n' (word ∘ Fin.cast e.symm) (deg ∘ Fin.cast e.symm)
      (fun x => z (x ∘ Fin.cast e)) := by
  subst e; exact h

/-! ### The two kinds of fans on twin classes -/

/-- The equality path through a right vertex, on the block with scalar one. -/
theorem pathS_unitBlock {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (u X : Fin l ⊕ Fin r) (hu : shoreOf u = 0)
    (hX : shoreOf X = 0) :
    pathS (Matrix.of T.unitBlock) ℓ u X =
      (if T.colourClass u = T.colourClass X then (1 : Qbar) else 0) *
        ((T.order : Qbar) * T.colSize * T.colourPhase u * (T.colourPhase X)⁻¹) := by
  rcases u with y | y <;> rcases X with x | x <;> simp [shoreOf] at hu hX
  have h := hℓ.unitScale.blockGadgetValue_equalityPath_left y x
  rw [blockGadgetValue_equalityPath, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shoreWeight_inl, one_mul,
    Fintype.sum_sum_type, shoreWeight_one_inl, shoreWeight_inr, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, mul_one, blockTable, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply] at h
  unfold pathS
  rw [Fintype.sum_sum_type]
  simp only [shoreOf, Sum.elim_inl, Sum.elim_inr, doubleTable, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, Matrix.of_apply]
  simp only [show ((0 : Fin 2) = 1) ↔ False from by decide, ite_false, Finset.sum_const_zero,
    zero_add, ite_true]
  rw [h]
  simp only [unitScale, one_pow, one_mul]
  show _ = (if T.rowClass y = T.rowClass x then (1 : Qbar) else 0) *
    ((T.order : Qbar) * T.colSize * T.rowPhase y * (T.rowPhase x)⁻¹)
  by_cases hc : T.rowClass y = T.rowClass x <;> simp [hc]

/-- The single edge from a left vertex to a right one, on the block with
scalar one. -/
theorem doubleTable_unitBlock_right (u : Fin l ⊕ Fin r) (hu : shoreOf u = 0) (y : Fin r) :
    doubleTable (Matrix.of T.unitBlock) u (.inr y) =
      T.colourPhase u * T.colPhase y * T.core (T.colourClass u) (T.colClass y) := by
  rcases u with x | x <;> simp [shoreOf] at hu
  rfl

/-- On twin classes, `j + 1` legs at a left first terminal. -/
def rowFanValue (T : TwinnedHadamardBlock B) (n j : ℕ) (z : (Fin (n + 1) → Fin T.order) → Qbar)
    (β : Fin (n + j + 1) → Fin T.order) : Qbar :=
  T.rowSize * ((T.order : Qbar) * T.colSize) ^ (j + 1) *
    ∑ a, (∏ l : Fin (j + 1), if β ⟨n + l, by omega⟩ = a then (1 : Qbar) else 0) *
      z (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩)

/-- On twin classes, `j + 1` legs at a right first terminal. -/
def colFanValue (T : TwinnedHadamardBlock B) (n j : ℕ) (z : (Fin (n + 1) → Fin T.order) → Qbar)
    (β : Fin (n + j + 1) → Fin T.order) : Qbar :=
  T.colSize * ∑ a, (∏ l : Fin (j + 1), T.core (β ⟨n + l, by omega⟩) a) *
      z (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩)

/-- The phases of a fan gadget at colours fitting its sides. -/
theorem fan_phase_split {n j : ℕ} (D : Fin (n + 1) → ℕ) (deg₂ : Fin (n + j + 1) → ℕ)
    (hdeg₂ : ∀ i, deg₂ i = if hi : (i : ℕ) < n then D ⟨i + 1, by omega⟩ else 1)
    (p : Fin (n + j + 1) → Fin l ⊕ Fin r) :
    ∏ i, T.colourPhase (p i) ^ deg₂ i = (∏ i : Fin n, T.colourPhase (p ⟨i, by omega⟩) ^ D i.succ) *
      ∏ k : Fin (j + 1), T.colourPhase (p ⟨n + k, by omega⟩) := by
  change ∏ i : Fin (n + (j + 1)), _ = _
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hdeg₂]
    simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
    rfl
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [hdeg₂]
    have : ¬ ((Fin.natAdd n k : Fin (n + (j + 1))) : ℕ) < n := by simp
    simp only [this, ↓reduceDIte, pow_one]
    rfl

/-- The fitting colours of the indices `β`. -/
theorem fit_sideRep {n : ℕ} (word : Fin n → Fin 2) (β : Fin n → Fin T.order) :
    (∀ i, shoreOf (T.sideRep (word i) (β i)) = word i) ∧
      T.colourClass ∘ (fun i => T.sideRep (word i) (β i)) = β :=
  ⟨fun _ => T.shoreOf_sideRep _ _, funext fun _ => T.colourClass_sideRep _ _⟩

/-- **A left terminal replaced by legs.** -/
theorem sidedRealisedAt_rowFan {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {w : Fin (n + 1) → Fin 2}
    {D : Fin (n + 1) → ℕ} {z : (Fin (n + 1) → Fin T.order) → Qbar}
    (hz : T.SidedRealisedAt (n + 1) w D z) (hw : w 0 = 0) (j : ℕ) (hr : (j + 1) % ℓ = D 0 % ℓ) :
    T.SidedRealisedAt (n + j + 1) (fanWord n j w)
      (fun i => if hi : (i : ℕ) < n then D ⟨i + 1, by omega⟩ else 1) (rowFanValue T n j z) := by
  obtain ⟨V, E, _, _, G, ⟨dr⟩, hdeg, sortV, rfl⟩ := hz
  have hf : typedBoundaryGraphValue (toLibGraph G) (fun _ => doubleTable (Matrix.of T.unitBlock))
      shoreOf (Sum.elim w sortV) ∈ sDeg (Matrix.of T.unitBlock) (n + 1) w D :=
    ⟨V, E, inferInstance, inferInstance, toLibGraph G, ⟨dr.toOrdered⟩, hdeg, sortV, fun _ _ => rfl⟩
  obtain ⟨V', E', _, _, G₂, ⟨dr₂⟩, hdeg₂, sort₂, hval₂⟩ := sDeg_rowFan ℓ hf j
  refine ⟨V', E', inferInstance, inferInstance, ofLibGraph G₂, ⟨TerminalDrawing.ofOrdered dr₂⟩,
    hdeg₂, sort₂, ?_⟩
  funext β
  obtain ⟨hfit, hcl⟩ := T.fit_sideRep (fanWord n j w) β
  set p : Fin (n + j + 1) → Fin l ⊕ Fin r := fun i => T.sideRep (fanWord n j w i) (β i) with hp
  have hv := hval₂ p hfit
  beta_reduce at hv
  rw [T.typed_unitBlock G₂ _ p hfit, hcl] at hv
  set P : Qbar := ∏ i, T.colourPhase (p i) ^ G₂.degree (.inl i) with hP
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (T.colourPhase_ne_zero _)
  have hPsplit := T.fan_phase_split D (fun i => G₂.degree (.inl i)) hdeg₂ p
  rw [← hP] at hPsplit
  have hfront : ∀ i : Fin n, shoreOf (p ⟨i, by omega⟩) = w i.succ := by
    intro i
    rw [hfit]
    simp only [fanWord, i.isLt, ↓reduceDIte]
    rfl
  have hback : ∀ k : Fin (j + 1), shoreOf (p ⟨n + k, by omega⟩) = 0 := by
    intro k
    rw [hfit]
    simp [fanWord]
  have hpcl : ∀ i, T.colourClass (p i) = β i := fun i => T.colourClass_sideRep _ _
  -- each term of the fan sum
  have hterm : ∀ X : Fin l ⊕ Fin r,
      (if shoreOf X = w 0 then
        typedBoundaryGraphValue (toLibGraph G) (fun _ => doubleTable (Matrix.of T.unitBlock))
            shoreOf (Sum.elim w sortV) (Fin.cons X fun i : Fin n => p ⟨i, by omega⟩) *
          ∏ k : Fin (j + 1), pathS (Matrix.of T.unitBlock) ℓ (p ⟨n + k, by omega⟩) X else 0) =
      (if shoreOf X = 0 then P * (((T.order : Qbar) * T.colSize) ^ (j + 1) *
        ((∏ k : Fin (j + 1), if β ⟨n + k, by omega⟩ = T.colourClass X then (1 : Qbar) else 0) *
          T.sidedClassValue G (Sum.elim w sortV)
            (Fin.cons (T.colourClass X) fun i : Fin n => β ⟨i, by omega⟩))) else 0) := by
    intro X
    rw [hw]
    by_cases hX : shoreOf X = 0
    · simp only [hX, ite_true]
      have hfits : ∀ i, shoreOf ((Fin.cons X fun i : Fin n => p ⟨i, by omega⟩ :
          Fin (n + 1) → Fin l ⊕ Fin r) i) = Sum.elim w sortV (.inl i) := by
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [hX, hw]
        · simp [hfront k]
      rw [T.typed_unitBlock (toLibGraph G) _ _ hfits,
        show ofLibGraph (toLibGraph G) = G from rfl]
      have hcons : T.colourClass ∘ (Fin.cons X fun i : Fin n => p ⟨i, by omega⟩) =
          Fin.cons (T.colourClass X) fun i : Fin n => β ⟨i, by omega⟩ := by
        funext i
        refine Fin.cases rfl (fun k => ?_) i
        simp [hpcl]
      rw [hcons, Fin.prod_univ_succ (n := n)]
      simp only [Fin.cons_zero, Fin.cons_succ,
        fun k : Fin (j + 1) => pathS_unitBlock hℓ (p ⟨n + k, by omega⟩) X (hback k) hX,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpcl,
        hPsplit]
      have hph : T.colourPhase X ^ D 0 * (T.colourPhase X)⁻¹ ^ (j + 1) = 1 := by
        rw [inv_pow, pow_eq_pow_mod (T.colourPhase_pow hℓ X) (D 0),
          pow_eq_pow_mod (T.colourPhase_pow hℓ X) (j + 1), hr]
        exact mul_inv_cancel₀ (pow_ne_zero _ (T.colourPhase_ne_zero X))
      have hd0 : (toLibGraph G).degree (.inl 0) = D 0 := hdeg 0
      have hds : ∀ i : Fin n, (toLibGraph G).degree (.inl i.succ) = D i.succ := fun i => hdeg _
      simp only [hd0, hds]
      linear_combination ((T.order : Qbar) ^ (j + 1) * (T.colSize : Qbar) ^ (j + 1) *
        (∏ i : Fin n, T.colourPhase (p ⟨i, by omega⟩) ^ D i.succ) *
        (∏ k : Fin (j + 1), T.colourPhase (p ⟨n + k, by omega⟩)) *
        (∏ k : Fin (j + 1), if β ⟨n + k, by omega⟩ = T.colourClass X then (1 : Qbar) else 0) *
        T.sidedClassValue G (Sum.elim w sortV)
          (Fin.cons (T.colourClass X) fun i : Fin n => β ⟨i, by omega⟩)) * hph
    · simp [hX]
  have hsum := Finset.sum_congr rfl fun X (_ : X ∈ Finset.univ) => hterm X
  rw [hv] at hsum
  rw [Fintype.sum_sum_type] at hsum
  simp only [shoreOf, Sum.elim_inl, Sum.elim_inr, ite_true,
    show ((1 : Fin 2) = 0) ↔ False from by decide, ite_false, Finset.sum_const_zero,
    add_zero] at hsum
  rw [← Finset.mul_sum] at hsum
  simp only [← Finset.mul_sum] at hsum
  have hsum' := hsum
  simp only [colourClass_inl] at hsum'
  rw [T.sum_comp_rowClass (fun a => (∏ k : Fin (j + 1), if β ⟨n + k, by omega⟩ = a then
    (1 : Qbar) else 0) * T.sidedClassValue G (Sum.elim w sortV)
      (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩))] at hsum'
  have key : P * rowFanValue T n j (T.sidedClassValue G (Sum.elim w sortV)) β =
      P * T.sidedClassValue (ofLibGraph G₂) (Sum.elim (fanWord n j w) sort₂) β := by
    rw [hsum']
    unfold rowFanValue
    ring
  exact mul_left_cancel₀ hP0 key

/-- **A right terminal replaced by legs.** -/
theorem sidedRealisedAt_colFan {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {w : Fin (n + 1) → Fin 2}
    {D : Fin (n + 1) → ℕ} {z : (Fin (n + 1) → Fin T.order) → Qbar}
    (hz : T.SidedRealisedAt (n + 1) w D z) (hw : w 0 = 1) (j : ℕ) (hr : (D 0 + (j + 1)) % ℓ = 0) :
    T.SidedRealisedAt (n + j + 1) (fanWord n j w)
      (fun i => if hi : (i : ℕ) < n then D ⟨i + 1, by omega⟩ else 1) (colFanValue T n j z) := by
  obtain ⟨V, E, _, _, G, ⟨dr⟩, hdeg, sortV, rfl⟩ := hz
  have hf : typedBoundaryGraphValue (toLibGraph G) (fun _ => doubleTable (Matrix.of T.unitBlock))
      shoreOf (Sum.elim w sortV) ∈ sDeg (Matrix.of T.unitBlock) (n + 1) w D :=
    ⟨V, E, inferInstance, inferInstance, toLibGraph G, ⟨dr.toOrdered⟩, hdeg, sortV, fun _ _ => rfl⟩
  obtain ⟨V', E', _, _, G₂, ⟨dr₂⟩, hdeg₂, sort₂, hval₂⟩ := sDeg_colFan hf j
  refine ⟨V', E', inferInstance, inferInstance, ofLibGraph G₂, ⟨TerminalDrawing.ofOrdered dr₂⟩,
    hdeg₂, sort₂, ?_⟩
  funext β
  obtain ⟨hfit, hcl⟩ := T.fit_sideRep (fanWord n j w) β
  set p : Fin (n + j + 1) → Fin l ⊕ Fin r := fun i => T.sideRep (fanWord n j w i) (β i) with hp
  have hv := hval₂ p hfit
  beta_reduce at hv
  rw [T.typed_unitBlock G₂ _ p hfit, hcl] at hv
  set P : Qbar := ∏ i, T.colourPhase (p i) ^ G₂.degree (.inl i) with hP
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (T.colourPhase_ne_zero _)
  have hPsplit := T.fan_phase_split D (fun i => G₂.degree (.inl i)) hdeg₂ p
  rw [← hP] at hPsplit
  have hfront : ∀ i : Fin n, shoreOf (p ⟨i, by omega⟩) = w i.succ := by
    intro i
    rw [hfit]
    simp only [fanWord, i.isLt, ↓reduceDIte]
    rfl
  have hback : ∀ k : Fin (j + 1), shoreOf (p ⟨n + k, by omega⟩) = 0 := by
    intro k
    rw [hfit]
    simp [fanWord]
  have hpcl : ∀ i, T.colourClass (p i) = β i := fun i => T.colourClass_sideRep _ _
  have hterm : ∀ y : Fin r,
      typedBoundaryGraphValue (toLibGraph G) (fun _ => doubleTable (Matrix.of T.unitBlock))
          shoreOf (Sum.elim w sortV) (Fin.cons (.inr y) fun i : Fin n => p ⟨i, by omega⟩) *
        ∏ k : Fin (j + 1), doubleTable (Matrix.of T.unitBlock) (p ⟨n + k, by omega⟩) (.inr y) =
      P * ((∏ k : Fin (j + 1), T.core (β ⟨n + k, by omega⟩) (T.colClass y)) *
        T.sidedClassValue G (Sum.elim w sortV)
          (Fin.cons (T.colClass y) fun i : Fin n => β ⟨i, by omega⟩)) := by
    intro y
    have hfits : ∀ i, shoreOf ((Fin.cons (.inr y) fun i : Fin n => p ⟨i, by omega⟩ :
        Fin (n + 1) → Fin l ⊕ Fin r) i) = Sum.elim w sortV (.inl i) := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [shoreOf_inr', hw]
      · simp [hfront k]
    rw [T.typed_unitBlock (toLibGraph G) _ _ hfits, show ofLibGraph (toLibGraph G) = G from rfl]
    have hcons : T.colourClass ∘ (Fin.cons (.inr y) fun i : Fin n => p ⟨i, by omega⟩) =
        Fin.cons (T.colClass y) fun i : Fin n => β ⟨i, by omega⟩ := by
      funext i
      refine Fin.cases rfl (fun k => ?_) i
      simp [hpcl]
    rw [hcons, Fin.prod_univ_succ (n := n)]
    simp only [Fin.cons_zero, Fin.cons_succ,
      fun k : Fin (j + 1) => T.doubleTable_unitBlock_right (p ⟨n + k, by omega⟩) (hback k) y,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpcl,
      hPsplit, colourPhase_inr]
    have hph : T.colPhase y ^ D 0 * T.colPhase y ^ (j + 1) = 1 := by
      rw [← pow_add, pow_eq_pow_mod (hℓ.colPhase_pow y) (D 0 + (j + 1)), hr, pow_zero]
    have hd0 : (toLibGraph G).degree (.inl 0) = D 0 := hdeg 0
    have hds : ∀ i : Fin n, (toLibGraph G).degree (.inl i.succ) = D i.succ := fun i => hdeg _
    simp only [hd0, hds]
    linear_combination ((∏ i : Fin n, T.colourPhase (p ⟨i, by omega⟩) ^ D i.succ) *
      (∏ k : Fin (j + 1), T.colourPhase (p ⟨n + k, by omega⟩)) *
      (∏ k : Fin (j + 1), T.core (β ⟨n + k, by omega⟩) (T.colClass y)) *
      T.sidedClassValue G (Sum.elim w sortV)
        (Fin.cons (T.colClass y) fun i : Fin n => β ⟨i, by omega⟩)) * hph
  rw [Fintype.sum_sum_type, hw] at hv
  simp only [shoreOf_inl', shoreOf_inr', show ((0 : Fin 2) = 1) ↔ False from by decide,
    ite_false, ite_true, Finset.sum_const_zero, zero_add, hterm] at hv
  rw [← Finset.mul_sum, T.sum_comp_colClass (fun a => (∏ k : Fin (j + 1),
    T.core (β ⟨n + k, by omega⟩) a) * T.sidedClassValue G (Sum.elim w sortV)
      (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩))] at hv
  have key : P * colFanValue T n j (T.sidedClassValue G (Sum.elim w sortV)) β =
      P * T.sidedClassValue (ofLibGraph G₂) (Sum.elim (fanWord n j w) sort₂) β := by
    rw [← hv]
    rfl
  exact mul_left_cancel₀ hP0 key

/-! ### The fan maps are linear and injective -/

variable (T)

/-- `rowFanValue` as a linear map. -/
def rowFanMap (n j : ℕ) :
    ((Fin (n + 1) → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin (n + j + 1) → Fin T.order) → Qbar) where
  toFun := rowFanValue T n j
  map_add' z z' := by
    funext β
    simp only [rowFanValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext β
    simp only [rowFanValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

/-- `colFanValue` as a linear map. -/
def colFanMap (n j : ℕ) :
    ((Fin (n + 1) → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin (n + j + 1) → Fin T.order) → Qbar) where
  toFun := colFanValue T n j
  map_add' z z' := by
    funext β
    simp only [colFanValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext β
    simp only [colFanValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

theorem rowFanMap_injective (n j : ℕ) : Function.Injective (T.rowFanMap n j) := by
  intro z z' h
  funext x
  let β : Fin (n + j + 1) → Fin T.order := fun i =>
    if hi : (i : ℕ) < n then x (Fin.succ ⟨i, hi⟩) else x 0
  have hx : (Fin.cons (x 0) fun i : Fin n => β ⟨i, by omega⟩ : Fin (n + 1) → Fin T.order) = x := by
    funext i
    refine Fin.cases rfl (fun k => ?_) i
    first | (simp [β]; done) | (simp [β]; rfl)
  have eval : ∀ y : (Fin (n + 1) → Fin T.order) → Qbar, T.rowFanMap n j y β =
      T.rowSize * ((T.order : Qbar) * T.colSize) ^ (j + 1) * y x := by
    intro y
    have hb : ∀ k : Fin (j + 1), β ⟨n + k, by omega⟩ = x 0 := fun k => by simp [β]
    change rowFanValue T n j y β = _
    rw [rowFanValue, Finset.sum_eq_single (x 0)]
    · simp only [hb, ite_true, Finset.prod_const_one, one_mul, hx]
    · intro a _ ha
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (j + 1)))
        (by rw [hb, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm ha))]), zero_mul]
    · simp
  have h1 := congrFun h β
  rw [eval, eval] at h1
  have hk : (T.rowSize : Qbar) * ((T.order : Qbar) * T.colSize) ^ (j + 1) ≠ 0 := by
    have ht : (T.rowSize : Qbar) ≠ 0 := by exact_mod_cast T.rowSize_pos.ne'
    have ht' : (T.colSize : Qbar) ≠ 0 := by exact_mod_cast T.colSize_pos.ne'
    have hm : (T.order : Qbar) ≠ 0 := by exact_mod_cast T.order_pos.ne'
    exact mul_ne_zero ht (pow_ne_zero _ (mul_ne_zero hm ht'))
  exact mul_left_cancel₀ hk h1

/-- The columns of the Hadamard factor are linearly independent: a
combination of them that vanishes has zero coefficients. -/
theorem coeff_eq_zero_of_core (Y : Fin T.order → Qbar) (h : ∀ b, ∑ a, T.core b a * Y a = 0)
    (a₀ : Fin T.order) : Y a₀ = 0 := by
  have hm : (T.order : Qbar) ≠ 0 := by exact_mod_cast T.order_pos.ne'
  have hsum : ∑ b, (T.core b a₀)⁻¹ * ∑ a, T.core b a * Y a = 0 := by simp [h]
  simp only [Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  have e : ∀ a, ∑ b, (T.core b a₀)⁻¹ * (T.core b a * Y a) =
      (if a = a₀ then (T.order : Qbar) else 0) * Y a := by
    intro a
    rw [← T.core_orthogonal_col a a₀, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hm

theorem colFanMap_injective (n j : ℕ) : Function.Injective (T.colFanMap n j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  funext x
  let c₀ : Fin T.order := ⟨0, T.order_pos⟩
  let β : Fin T.order → Fin (n + j + 1) → Fin T.order := fun b i =>
    if hi : (i : ℕ) < n then x (Fin.succ ⟨i, hi⟩) else if (i : ℕ) = n then b else c₀
  have hfront : ∀ b, (fun i : Fin n => β b ⟨i, by omega⟩) = fun i => x i.succ := by
    intro b
    funext i
    simp only [β, i.isLt, ↓reduceDIte]
  have hback : ∀ b (k : Fin (j + 1)), β b ⟨n + k, by omega⟩ = if (k : ℕ) = 0 then b else c₀ := by
    intro b k
    simp only [β]
    by_cases hk : (k : ℕ) = 0 <;> simp [hk]
  have hY : ∀ b, ∑ a, T.core b a * (T.core c₀ a ^ j * z (Fin.cons a fun i : Fin n => x i.succ)) =
      0 := by
    intro b
    have h1 := congrFun hz (β b)
    change colFanValue T n j z (β b) = 0 at h1
    rw [colFanValue, hfront] at h1
    have hcs : (T.colSize : Qbar) ≠ 0 := by exact_mod_cast T.colSize_pos.ne'
    have h2 := (mul_eq_zero.mp h1).resolve_left hcs
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [hback]
    simp
    ring
  have h0 := T.coeff_eq_zero_of_core _ hY (x 0)
  have hc : T.core c₀ (x 0) ^ j ≠ 0 := pow_ne_zero _ (T.core_ne_zero _ _)
  have h3 := (mul_eq_zero.mp h0).resolve_left hc
  have hxx : (Fin.cons (x 0) fun i : Fin n => x i.succ) = x := Fin.cons_self_tail x
  rw [hxx] at h3
  exact h3

/-! ### All terminals replaced by legs -/

variable {T}

/-- **One terminal replaced by legs, either side**: for a first terminal of
side `w0` and degree congruent to `d0`, there are `j < ℓ` and an injective
linear map that carries the value on twin classes of every such gadget to that
of a gadget with the other terminals followed by `j + 1` legs. -/
theorem exists_fan_step {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (n : ℕ) (w0 : Fin 2) (d0 : ℕ) :
    ∃ j < ℓ, ∃ S : ((Fin (n + 1) → Fin T.order) → Qbar) →ₗ[Qbar]
      ((Fin (n + j + 1) → Fin T.order) → Qbar), Function.Injective S ∧
      ∀ (w : Fin (n + 1) → Fin 2) (D : Fin (n + 1) → ℕ) (z : (Fin (n + 1) → Fin T.order) → Qbar),
        w 0 = w0 → D 0 % ℓ = d0 % ℓ → T.SidedRealisedAt (n + 1) w D z →
        T.SidedRealisedAt (n + j + 1) (fanWord n j w)
          (fun i => if hi : (i : ℕ) < n then D ⟨i + 1, by omega⟩ else 1) (S z) := by
  have hp := hℓ.pos
  by_cases h0 : w0 = 0
  · refine ⟨(d0 + ℓ - 1) % ℓ, Nat.mod_lt _ hp, T.rowFanMap n _, T.rowFanMap_injective n _,
      fun w D z hw hD hz => sidedRealisedAt_rowFan hℓ hz (hw.trans h0) _ ?_⟩
    rw [hD, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : d0 + ℓ - 1 + 1 = d0 + ℓ := by omega
    rw [this, Nat.add_mod_right]
  · have h1 : w0 = 1 := by omega
    have he := Nat.mod_lt d0 hp
    have hj : (2 * ℓ - 1 - d0 % ℓ) % ℓ = ℓ - 1 - d0 % ℓ := by
      rw [show 2 * ℓ - 1 - d0 % ℓ = (ℓ - 1 - d0 % ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨(2 * ℓ - 1 - d0 % ℓ) % ℓ, Nat.mod_lt _ hp, T.colFanMap n _, T.colFanMap_injective n _,
      fun w D z hw hD hz => sidedRealisedAt_colFan hℓ hz (hw.trans h1) _ ?_⟩
    rw [hj]
    have hdiv := Nat.div_add_mod (D 0) ℓ
    rw [hD] at hdiv
    have : D 0 + (ℓ - 1 - d0 % ℓ + 1) = ℓ * (D 0 / ℓ + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [this, Nat.mul_mod_right]

/-- The shores and degrees after a fan, reindexed. -/
theorem fan_shift {α : Type} {a b j : ℕ} (u : Fin (a + 1) → α) (c : α) :
    (fun i : Fin (a + b + j + 1) => if hi : (i : ℕ) < a + b then
        ((Fin.append u fun _ : Fin b => c) ∘ Fin.cast (by omega : a + b + 1 = a + 1 + b))
          ⟨i + 1, by omega⟩ else c) ∘ Fin.cast (by omega : a + (b + (j + 1)) = a + b + j + 1) =
      Fin.append (fun i : Fin a => u i.succ) (fun _ : Fin (b + (j + 1)) => c) := by
  funext k
  simp only [Function.comp_apply, Fin.val_cast]
  rw [append_apply_val (fun i : Fin a => u i.succ)]
  by_cases hk : (k : ℕ) < a
  · have hk' : (k : ℕ) < a + b := by omega
    simp only [hk', hk, ↓reduceDIte]
    rw [append_apply_val]
    have : (((Fin.cast (by omega : a + b + 1 = a + 1 + b) ⟨(k : ℕ) + 1, by omega⟩ :
        Fin (a + 1 + b)) : ℕ) < a + 1) := by simp; omega
    simp only [this, ↓reduceDIte]
    rfl
  · simp only [hk, ↓reduceDIte]
    by_cases hk' : (k : ℕ) < a + b
    · simp only [hk', ↓reduceDIte]
      rw [append_apply_val]
      have : ¬ (((Fin.cast (by omega : a + b + 1 = a + 1 + b) ⟨(k : ℕ) + 1, by omega⟩ :
          Fin (a + 1 + b)) : ℕ) < a + 1) := by simp; omega
      simp only [this, ↓reduceDIte]
    · simp only [hk', ↓reduceDIte]

/-- **The encoding recursion, with sides**: the first `a` terminals, of sides
`wOld` and degrees congruent to `dOld`, are replaced by legs; the last `b`
terminals are legs already. -/
theorem sided_legs_aux {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) : ∀ (a b : ℕ) (wOld : Fin a → Fin 2)
    (dOld : Fin a → ℕ), ∃ w ≤ ℓ * a, ∃ Φ : ((Fin (a + b) → Fin T.order) → Qbar) →ₗ[Qbar]
      ((Fin (b + w) → Fin T.order) → Qbar), Function.Injective Φ ∧
      ∀ dd : Fin a → ℕ, (∀ i, dd i % ℓ = dOld i % ℓ) →
        ∀ z, T.SidedRealisedAt (a + b) (Fin.append wOld fun _ => 0) (Fin.append dd fun _ => 1) z →
          T.SidedRealisedAt (b + w) (fun _ => 0) (fun _ => 1) (Φ z)
  | 0, b, _, _ => by
    refine ⟨0, by simp, TwinnedHadamard.castMap (Fin T.order) (by omega : 0 + b = b + 0),
      TwinnedHadamard.castMap_injective _ _, fun dd _ z hz => ?_⟩
    refine (hz.cast (by omega : 0 + b = b + 0)).congr ?_ ?_ rfl
    · funext i
      simp only [Function.comp_apply]
      rw [append_apply_val]
      simp
    · funext i
      simp only [Function.comp_apply]
      rw [append_apply_val]
      simp
  | a + 1, b, wOld, dOld => by
    have hp := hℓ.pos
    obtain ⟨j, hjℓ, S, hS, hstep⟩ := exists_fan_step hℓ (a + b) (wOld 0) (dOld 0)
    obtain ⟨w', hw', Φ', hΦ', hreal⟩ :=
      sided_legs_aux hℓ a (b + (j + 1)) (fun i => wOld i.succ) (fun i => dOld i.succ)
    have e1 : a + 1 + b = a + b + 1 := by omega
    have e2 : a + b + j + 1 = a + (b + (j + 1)) := by omega
    have e3 : b + (j + 1) + w' = b + (j + 1 + w') := by omega
    refine ⟨j + 1 + w', ?_, (TwinnedHadamard.castMap (Fin T.order) e3).comp (Φ'.comp
      ((TwinnedHadamard.castMap (Fin T.order) e2).comp (S.comp
        (TwinnedHadamard.castMap (Fin T.order) e1)))), ?_, ?_⟩
    · rw [Nat.mul_succ]; omega
    · exact (TwinnedHadamard.castMap_injective _ e3).comp (hΦ'.comp
        ((TwinnedHadamard.castMap_injective _ e2).comp
          (hS.comp (TwinnedHadamard.castMap_injective _ e1))))
    · intro dd hdd z hz
      have h1 := hz.cast e1
      have hcast0 : (Fin.cast e1.symm (0 : Fin (a + b + 1))) = Fin.castAdd b (0 : Fin (a + 1)) := by
        ext; simp
      have hw0 : ((Fin.append wOld fun _ : Fin b => (0 : Fin 2)) ∘ Fin.cast e1.symm) 0 = wOld 0 := by
        simp only [Function.comp_apply, hcast0, Fin.append_left]
      have hD0 : ((Fin.append dd fun _ : Fin b => 1) ∘ Fin.cast e1.symm) 0 = dd 0 := by
        simp only [Function.comp_apply, hcast0, Fin.append_left]
      have h2 := hstep _ _ _ hw0 (by rw [hD0, hdd 0]) h1
      have h3 := (h2.cast e2).congr (fan_shift wOld 0) (fan_shift dd 1) rfl
      have h4 := hreal (fun i => dd i.succ) (fun i => hdd i.succ) _ h3
      exact (h4.cast e3).congr rfl rfl rfl

variable (T)

/-- **Legs** (bipartite kind). Let `ℓ` be a period of the presentation of a
twinned Hadamard block. For every number `n` of terminals, every choice `word`
of their sides and every choice `d` of their degrees modulo `ℓ`, there are a
number `w ≤ ℓ n` and an injective linear map `Φ`, from the functions of `n`
indices to the functions of `w` indices, such that every plane gadget with
sides whose terminals have the sides `word` and degrees congruent to `d`
modulo `ℓ` has a plane gadget with sides with `w` legs (left terminals of
degree one) whose value on twin classes is `Φ` of its value on twin classes. -/
theorem exists_legs_encoding {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (n : ℕ) (word : Fin n → Fin 2)
    (d : Fin n → ℕ) :
    ∃ w ≤ ℓ * n, ∃ Φ : ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin w → Fin T.order) → Qbar),
      Function.Injective Φ ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E) (sort : V → Fin 2),
        Nonempty (TerminalDrawing G) → (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) →
        ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin w ⊕ V') E')
          (sort' : V' → Fin 2), Nonempty (TerminalDrawing G') ∧
          (∀ i, vertexDegree G' (.inl i) = 1) ∧
            T.sidedClassValue G' (Sum.elim (fun _ => 0) sort') =
              Φ (T.sidedClassValue G (Sum.elim word sort)) := by
  obtain ⟨w, hw, Φ, hΦ, hreal⟩ := sided_legs_aux hℓ n 0 word d
  have e1 : 0 + w = w := by omega
  refine ⟨w, hw, (TwinnedHadamard.castMap (Fin T.order) e1).comp Φ,
    (TwinnedHadamard.castMap_injective _ e1).comp hΦ, ?_⟩
  intro V E _ _ G sort hG hdeg
  have hz : T.SidedRealisedAt (n + 0) (Fin.append word fun _ => 0)
      (Fin.append (fun i => vertexDegree G (.inl i)) fun _ => 1)
      (T.sidedClassValue G (Sum.elim word sort)) := by
    refine ⟨V, E, inferInstance, inferInstance, G, hG, fun i => ?_, sort, ?_⟩
    · rw [append_apply_val]
      simp
    · congr 1
      funext u
      rcases u with i | v
      · simp only [Sum.elim_inl]
        rw [append_apply_val]
        simp
      · rfl
  obtain ⟨V', E', _, _, G', hG', hdeg', sort', hval⟩ := (hreal _ (fun i => hdeg i) _ hz).cast e1
  exact ⟨V', E', inferInstance, inferInstance, G', sort', hG', fun i => hdeg' i, hval.symm⟩

end TwinnedHadamardBlock

end SymPlGH.Paper
