module

public import SymPlGH.Paper.EvenWeightsNative
public import SymPlGH.Paper.FiniteTypeCompletion

/-!
# Condition F of Section 9

Section 9 works with a Hadamard matrix `H` and a period `N` of it. A *gadget
of `H`* is a gadget with sides (a plane gadget with a side declared at every
vertex) all of whose inner vertices are neutral: their degrees are divisible
by `N`. **Condition F** at a side: the values of the gadgets of `H` with two
terminals on that side lie on finitely many lines.

The library reads these gadgets as the actual plane gadgets with ordered ports
(`ResidueBoundaryGadget`) of the presentation of `H` with no fields, for the
palette whose two orders are `N` (`periodPalette`): its residue law at an
inner vertex is exactly neutrality. This file carries Condition F to the
library reading.

* `neutralGadgetValues`, `ConditionFAt`, `ConditionF`: the printed notions.
* `ResidueBoundaryGadget.tensor_mem_neutralGadgetValues`: every library gadget
  of the period palette is a gadget of `H`, with the same value.
* `finite_rays_of_conditionFAt`: Condition F at a side gives finitely many rays
  of the library gadgets with two terminals on that side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- **The gadgets of a matrix at a period `N`**, with terminals of the sides
`word`: the values of the gadgets with sides all of whose inner vertices have
degree divisible by `N`. -/
def neutralGadgetValues {K L R : Type} [Field K] [Fintype L] [Fintype R] (B : Matrix L R K)
    (N : ℕ) {n : ℕ} (word : Fin n → Fin 2) : Set ((Fin n → L ⊕ R) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (TerminalDrawing G) ∧ ∃ sort : V → Fin 2,
      (∀ v, N ∣ vertexDegree G (.inr v)) ∧ f = blockGadgetValue B G (Sum.elim word sort)}

/-- **Condition F at the side `s`**: the values of the gadgets of `B` at the
period `N` with two terminals on the side `s` lie on finitely many lines. -/
def ConditionFAt {K L R : Type} [Field K] [Fintype L] [Fintype R] (B : Matrix L R K) (N : ℕ)
    (s : Fin 2) : Prop :=
  ((fun T => Submodule.span K {T}) '' neutralGadgetValues B N (fun _ : Fin 2 => s)).Finite

/-- **Condition F**: Condition F at both sides. -/
def ConditionF {K L R : Type} [Field K] [Fintype L] [Fintype R] (B : Matrix L R K) (N : ℕ) :
    Prop :=
  ∀ s, ConditionFAt B N s

/-- The presentation of a block with no fields. -/
abbrev noFieldsPresentation {a b : ℕ} (F : ExactFieldPresentation) (B : Fin a → Fin b → F.K) :
    TwoSorted.Presentation a b where
  field := F
  block := B
  leftFields := []
  rightFields := []

/-- The palette of a presentation with no fields whose two orders are `N`: its
law at an inner vertex says that the degree is divisible by `N`. -/
def periodPalette {a b : ℕ} (F : ExactFieldPresentation) (B : Fin a → Fin b → F.K) {N : ℕ}
    (hN : 0 < N) : ResiduePalette (noFieldsPresentation F B) where
  leftOrder := N
  rightOrder := N
  leftPositive := hN
  rightPositive := hN
  left_grade _ := 0
  right_grade _ := 0
  leftGrade_lt _ := hN
  rightGrade_lt _ := hN

section Values

variable {K L R : Type} [Field K] [Fintype L] [Fintype R]

/-- A sum over the maps into `L ⊕ R` weighted by the indicator of one side
is the sum over the maps into that side. -/
private theorem sum_weight_image {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (k : Fin 2) (emb : C → L ⊕ R) (inj : Function.Injective emb)
    (hside : ∀ c, shore (emb c) = k) (onto : ∀ z : L ⊕ R, shore z = k → ∃ c, emb c = z)
    (F : (A → L ⊕ R) → K) :
    ∑ y : A → L ⊕ R, (∏ v, shoreWeight k (y v)) * F y =
      ∑ c : A → C, F (fun v => emb (c v)) := by
  have injc : Function.Injective (fun (c : A → C) (v : A) => emb (c v)) :=
    fun f g h => funext fun v => inj (congrFun h v)
  let S := Finset.univ.image (fun (c : A → C) (v : A) => emb (c v))
  calc ∑ y : A → L ⊕ R, (∏ v, shoreWeight k (y v)) * F y
      = ∑ y ∈ S, (∏ v, shoreWeight k (y v)) * F y := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro y _ hy
        have : ¬ ∀ v, shore (y v) = k := by
          intro all
          apply hy
          choose c hc using fun v => onto (y v) (all v)
          exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, funext hc⟩
        push Not at this
        obtain ⟨v, hv⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [shoreWeight, hv]), zero_mul]
    _ = ∑ y ∈ S, F y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
        rw [Finset.prod_eq_one fun v _ => by simp [shoreWeight, hside], one_mul]
    _ = _ := Finset.sum_image fun f _ g _ h => injc h

theorem sum_shoreWeight_zero {A : Type} [Fintype A] [DecidableEq A] (F : (A → L ⊕ R) → K) :
    ∑ y : A → L ⊕ R, (∏ v, shoreWeight 0 (y v)) * F y =
      ∑ left : A → L, F (fun v => .inl (left v)) :=
  sum_weight_image 0 Sum.inl Sum.inl_injective (fun _ => rfl)
    (fun z hz => by rcases z with a | b; exacts [⟨a, rfl⟩, absurd hz (by simp [shore])]) F

theorem sum_shoreWeight_one {A : Type} [Fintype A] [DecidableEq A] (F : (A → L ⊕ R) → K) :
    ∑ z : A → L ⊕ R, (∏ v, shoreWeight 1 (z v)) * F z =
      ∑ right : A → R, F (fun v => .inr (right v)) :=
  sum_weight_image 1 Sum.inr Sum.inr_injective (fun _ => rfl)
    (fun z hz => by rcases z with a | b; exacts [absurd hz (by simp [shore]), ⟨b, rfl⟩]) F

end Values


section Ports

open SymPlGH.Paper.EvenWeights

variable {K : Type} [Field K] (input : PlaneInput) {k : ℕ} (ports : Fin k ↪ ShoreVertices input.val)

/-- The side of a vertex of an official graph: `0` on the left shore. -/
def officialSide : ShoreVertices input.val → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- **The value of the port graph** as a sum over the colourings of the official
vertices with their sides, the ports fixed. -/
theorem blockGadgetValue_portGraph {a b : ℕ} (B : Fin a → Fin b → K)
    (x : Fin k → Fin a ⊕ Fin b) :
    blockGadgetValue (Matrix.of B) (portGraph input ports) (portSide input ports) x =
      ∑ left : Fin input.val.leftVertices → Fin a, ∑ right : Fin input.val.rightVertices → Fin b,
        (∏ i, if Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c)) (ports i) = x i
          then (1 : K) else 0) *
        ∏ e, B (left (rowOf input.val (Classical.choose input.property) e))
          (right (colOf input.val (Classical.choose input.property) e)) := by
  let ψ := SymPlGH.orderedPortVertexEquiv ports
  let G := portGraph input ports
  have hdef : blockGadgetValue (Matrix.of B) G (portSide input ports) x =
      ∑ f : {f : Fin k ⊕ {v : ShoreVertices input.val // v ∉ Set.range ports} → Fin a ⊕ Fin b //
          ∀ v, shore (f v) = portSide input ports v},
        (∏ i, if f.val (.inl i) = x i then (1 : K) else 0) *
          ∏ e, blockTable (Matrix.of B) (f.val (G.src e)) (f.val (G.dst e)) := by
    unfold blockGadgetValue
    congr!
  rw [hdef, sum_shore_subtype (portSide input ports)
    (fun f => (∏ i, if f (.inl i) = x i then (1 : K) else 0) *
      ∏ e, blockTable (Matrix.of B) (f (G.src e)) (f (G.dst e)))]
  let e := Equiv.arrowCongr ψ (Equiv.refl (Fin a ⊕ Fin b))
  rw [← e.symm.sum_comp]
  have he (u : ShoreVertices input.val → Fin a ⊕ Fin b) (w) : e.symm u w = u (ψ w) := rfl
  have step (u : ShoreVertices input.val → Fin a ⊕ Fin b) :
      (∏ w, shoreWeight (portSide input ports w) (e.symm u w)) *
        ((∏ i, if e.symm u (.inl i) = x i then (1 : K) else 0) *
          ∏ f, blockTable (Matrix.of B) (e.symm u (G.src f)) (e.symm u (G.dst f))) =
      (∏ s, shoreWeight (officialSide input s) (u s)) *
        ((∏ i, if u (ports i) = x i then (1 : K) else 0) *
          ∏ f, blockTable (Matrix.of B) (u (.inl (rowOf input.val (Classical.choose input.property) f)))
            (u (.inr (colOf input.val (Classical.choose input.property) f)))) := by
    have hw : (∏ w, shoreWeight (portSide input ports w) (e.symm u w) : K) =
        ∏ s, shoreWeight (officialSide input s) (u s) := by
      refine Fintype.prod_equiv ψ _ _ fun w => ?_
      rw [he]
      rfl
    rw [hw]
    simp only [he, G, portGraph_src, portGraph_dst, ψ, Equiv.apply_symm_apply,
      SymPlGH.orderedPortVertexEquiv_port]
  simp only [step]
  rw [sum_colourings_sumElim]
  have split (y : Fin input.val.leftVertices → Fin a ⊕ Fin b)
      (z : Fin input.val.rightVertices → Fin a ⊕ Fin b) :
      (∏ s, shoreWeight (officialSide input s) (Sum.elim y z s) : K) =
        (∏ v, shoreWeight 0 (y v)) * ∏ c, shoreWeight 1 (z c) := by
    rw [Fintype.prod_sum_type]; rfl
  simp only [split, mul_assoc, ← Finset.mul_sum]
  refine (sum_shoreWeight_zero _).trans ?_
  refine Finset.sum_congr rfl fun left _ => ?_
  refine (sum_shoreWeight_one _).trans ?_
  refine Finset.sum_congr rfl fun right _ => ?_
  simp [blockTable, Matrix.fromBlocks]

end Ports

section Gadgets

open SymPlGH.Paper.EvenWeights

theorem portState_port {V C : Type*} {n : ℕ} (ports : Fin n ↪ V) (colour : Fin n → C) (i : Fin n) :
    portState ports colour (ports i) = some (colour i) := by
  have h : ∃ j, ports j = ports i := ⟨i, rfl⟩
  simp only [portState, dite_eq_left h]
  rw [ports.injective (Classical.choose_spec h)]

theorem portState_of_not_mem {V C : Type*} {n : ℕ} (ports : Fin n ↪ V) (colour : Fin n → C) {v : V}
    (hv : v ∉ Set.range ports) : portState ports colour v = none := by
  have h : ¬ ∃ j, ports j = v := hv
  simp [portState, h]

private theorem list_eq_nil {α : Type*} (h : IsEmpty α) (l : List α) : l = [] := by
  cases l with
  | nil => rfl
  | cons a _ => exact h.elim a

variable {a b : ℕ} {F : ExactFieldPresentation} {B : Fin a → Fin b → F.K} {N : ℕ} {hN : 0 < N}
  {n : ℕ} {word : Fin n → Bool}

/-- The sides of a word of shore types. -/
def wordSide (word : Fin n → Bool) : Fin n → Fin 2 := fun i => if word i then 1 else 0

/-- **A library gadget of the period palette is a gadget of the block**, with the
same value read in the algebraic numbers. -/
theorem tensor_read (G : ResidueBoundaryGadget (periodPalette F B hN) word)
    (colour : Fin n → Fin a ⊕ Fin b) :
    F.intoQbar (G.tensor colour) =
      blockGadgetValue (Matrix.of fun x y => F.intoQbar (B x y))
        (portGraph G.input.graph G.ports) (portSide G.input.graph G.ports) colour := by
  rw [blockGadgetValue_portGraph]
  let U (left : Fin G.input.graph.val.leftVertices → Fin a)
      (right : Fin G.input.graph.val.rightVertices → Fin b) :
      ShoreVertices G.input.graph.val → Fin a ⊕ Fin b :=
    Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c))
  by_cases typed : ∀ i, shoreSide (colour i) = word i
  · have leftNil : ∀ v, G.input.leftMarks v = [] := fun v =>
      list_eq_nil (by change IsEmpty (Fin 0); infer_instance) _
    have rightNil : ∀ v, G.input.rightMarks v = [] := fun v =>
      list_eq_nil (by change IsEmpty (Fin 0); infer_instance) _
    unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_left typed]
    unfold FieldedInput.pinnedValue weightedEdgeTableValue
    simp only [leftNil, rightNil, pinnedMarkWeight, List.map_nil, List.prod_nil]
    change F.intoQbar (∑ x, ∑ y, ((∏ e, B _ _) * _) * _) = _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => ?_
    simp only [map_mul, map_prod, apply_ite F.intoQbar, map_one, map_zero]
    rw [mul_assoc, mul_comm]
    congr 1
    rw [Finset.prod_boole, Finset.prod_boole, Finset.prod_boole]
    have key : ((∀ v ∈ Finset.univ, ∀ a' ∈ (portState G.ports colour (Sum.inl v)).bind leftState,
          left v = a') ∧
        (∀ c ∈ Finset.univ, ∀ b' ∈ (portState G.ports colour (Sum.inr c)).bind rightState,
          right c = b')) ↔
        ∀ i ∈ Finset.univ, Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c))
          (G.ports i) = colour i := by
      constructor
      · rintro ⟨hl, hr⟩ i -
        have ty := G.typed i
        have tc := typed i
        rcases hp : G.ports i with v | c
        · rw [hp] at ty
          rcases hc : colour i with x | y
          · have := hl v (Finset.mem_univ _) x (by rw [← hp, portState_port, hc]; rfl)
            simp [this]
          · rw [hc] at tc; simp only [shoreSide, Sum.elim_inl, Sum.elim_inr] at ty tc; rw [← ty] at tc; exact absurd tc (by decide)
        · rw [hp] at ty
          rcases hc : colour i with x | y
          · rw [hc] at tc; simp only [shoreSide, Sum.elim_inl, Sum.elim_inr] at ty tc; rw [← ty] at tc; exact absurd tc (by decide)
          · have := hr c (Finset.mem_univ _) y (by rw [← hp, portState_port, hc]; rfl)
            simp [this]
      · intro h
        constructor
        · intro v _ x hx
          by_cases hv : Sum.inl v ∈ Set.range G.ports
          · obtain ⟨i, hi⟩ := hv
            rw [← hi, portState_port] at hx
            have hi' := h i (Finset.mem_univ _)
            rw [hi] at hi'
            rcases hc : colour i with x' | y'
            · rw [hc] at hx hi'
              simp only [Option.bind_some, leftState, Option.mem_def, Option.some.injEq] at hx
              simp only [Sum.elim_inl, Sum.inl.injEq] at hi'
              rw [hi', hx]
            · rw [hc] at hx; simp [leftState] at hx
          · rw [portState_of_not_mem _ _ hv] at hx; simp at hx
        · intro c _ y hy
          by_cases hc' : Sum.inr c ∈ Set.range G.ports
          · obtain ⟨i, hi⟩ := hc'
            rw [← hi, portState_port] at hy
            have hi' := h i (Finset.mem_univ _)
            rw [hi] at hi'
            rcases hc : colour i with x' | y'
            · rw [hc] at hy; simp [rightState] at hy
            · rw [hc] at hy hi'
              simp only [Option.bind_some, rightState, Option.mem_def, Option.some.injEq] at hy
              simp only [Sum.elim_inr, Sum.inr.injEq] at hi'
              rw [hi', hy]
          · rw [portState_of_not_mem _ _ hc'] at hy; simp at hy
    by_cases h : ∀ i ∈ Finset.univ, Sum.elim (fun v => Sum.inl (left v))
        (fun c => Sum.inr (right c)) (G.ports i) = colour i
    · rw [ite_eq_left (key.2 h).1, ite_eq_left (key.2 h).2, ite_eq_left h, one_mul]
    · rw [ite_eq_right h]
      by_cases h1 : ∀ v ∈ Finset.univ, ∀ a' ∈ (portState G.ports colour (Sum.inl v)).bind leftState,
          left v = a'
      · rw [ite_eq_left h1, ite_eq_right (fun h2 => h (key.1 ⟨h1, h2⟩)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  · unfold ResidueBoundaryGadget.tensor
    rw [ite_eq_right typed, map_zero]
    push Not at typed
    obtain ⟨i, hi⟩ := typed
    symm
    refine Finset.sum_eq_zero fun left _ => Finset.sum_eq_zero fun right _ => ?_
    have : Sum.elim (fun v => Sum.inl (left v)) (fun c => Sum.inr (right c)) (G.ports i) ≠
        colour i := by
      intro h
      apply hi
      rw [← h, ← G.typed i]
      rcases G.ports i <;> rfl
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right this), zero_mul]

/-- **A library gadget of the period palette is a gadget of the block at the
period**: its value read in the algebraic numbers is the value of the port
graph, whose inner vertices are neutral. -/
theorem tensor_mem_neutralGadgetValues (G : ResidueBoundaryGadget (periodPalette F B hN) word) :
    (fun c => F.intoQbar (G.tensor c)) ∈
      neutralGadgetValues (Matrix.of fun x y => F.intoQbar (B x y)) N (wordSide word) := by
  obtain ⟨D⟩ := G.input.graph.orderedDrawing_of_hasOrderedBoundary G.ports G.ordered
  refine ⟨_, _, inferInstance, inferInstance, portGraph G.input.graph G.ports,
    ⟨TerminalDrawing.ofOrdered D⟩, fun w => portSide G.input.graph G.ports (.inr w), ?_, ?_⟩
  · intro w
    rw [vertexDegree_portGraph]
    have hw : w.val ∉ Set.range G.ports := w.property
    rcases hv : w.val with v | c
    · have law := G.legal.1 v (by rw [← hv]; exact hw)
      have nil : G.input.leftMarks v = [] :=
        list_eq_nil (by change IsEmpty (Fin 0); infer_instance) _
      rw [nil] at law
      simp only [SymPlGH.orderedPortVertexEquiv_private, hv, shoreDegree, Sum.elim_inl]
      exact Nat.dvd_of_mod_eq_zero (by simpa [periodPalette] using law.symm)
    · have law := G.legal.2 c (by rw [← hv]; exact hw)
      have nil : G.input.rightMarks c = [] :=
        list_eq_nil (by change IsEmpty (Fin 0); infer_instance) _
      rw [nil] at law
      simp only [SymPlGH.orderedPortVertexEquiv_private, hv, shoreDegree, Sum.elim_inr]
      exact Nat.dvd_of_mod_eq_zero (by simpa [periodPalette] using law.symm)
  · have sides : portSide G.input.graph G.ports =
        Sum.elim (wordSide word) (fun w => portSide G.input.graph G.ports (.inr w)) := by
      funext u
      rcases u with i | w
      · have ty := G.typed i
        simp only [portSide, Sum.elim_inl, SymPlGH.orderedPortVertexEquiv_port, wordSide]
        rcases hp : G.ports i with v | c <;> rw [hp] at ty <;> simp [shoreSide] at ty <;>
          simp [← ty]
      · rfl
    funext c
    rw [tensor_read, ← sides]

end Gadgets

section Lines

/-- Two nonzero vectors over a subfield whose images span the same line span
the same line. -/
theorem projectiveRay_eq_of_span_map_eq {K K' X : Type*} [Field K] [Field K'] (ι : K →+* K')
    {a b : X → K} (hb : b ≠ 0)
    (h : Submodule.span K' {fun x => ι (a x)} = Submodule.span K' {fun x => ι (b x)}) :
    SymPlGH.projectiveRay K a = SymPlGH.projectiveRay K b := by
  have mem : (fun x => ι (a x)) ∈ Submodule.span K' {fun x => ι (b x)} := by
    rw [← h]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp mem
  obtain ⟨x₀, hx₀⟩ : ∃ x, b x ≠ 0 := by
    by_contra hall; push Not at hall; exact hb (funext hall)
  have hcx := congrFun hc x₀
  simp only [Pi.smul_apply, smul_eq_mul] at hcx
  have hcval : c = ι (a x₀ / b x₀) := by
    rw [map_div₀, ← hcx, mul_div_cancel_right₀ _ ((map_ne_zero ι).2 hx₀)]
  have hab : a = (a x₀ / b x₀) • b := funext fun y => ι.injective (by
    have := congrFun hc y
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hcval, this])
  by_cases ha : a x₀ / b x₀ = 0
  · have azero : a = 0 := by rw [hab, ha, zero_smul]
    have : (fun x => ι (b x)) ∈ Submodule.span K' {fun x => ι (a x)} := by
      rw [h]; exact Submodule.mem_span_singleton_self _
    rw [azero] at this
    simp only [Pi.zero_apply, map_zero] at this
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp this
    have := congrFun hd x₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact absurd (ι.injective (by rw [← this]; simp)) hx₀
  · rw [hab, SymPlGH.projectiveRay_smul_nonzero K _ ha]

/-- **Condition F at a side word gives finitely many rays of the library
gadgets of the period palette at that word.** -/
theorem finite_rays_of_neutral {a b : ℕ} (F : ExactFieldPresentation) (B : Fin a → Fin b → F.K)
    {N : ℕ} (hN : 0 < N) {n : ℕ} (word : Fin n → Bool)
    (hF : ((fun T => Submodule.span Qbar {T}) ''
      neutralGadgetValues (Matrix.of fun x y => F.intoQbar (B x y)) N (wordSide word)).Finite) :
    (ResidueBoundaryGadget.rays (periodPalette F B hN) word).Finite := by
  let S := {T | ∃ G : ResidueBoundaryGadget (periodPalette F B hN) word, G.tensor ≠ 0 ∧ G.tensor = T}
  let g : ((Fin n → Fin a ⊕ Fin b) → F.K) → Submodule Qbar ((Fin n → Fin a ⊕ Fin b) → Qbar) :=
    fun T => Submodule.span Qbar {fun c => F.intoQbar (T c)}
  have gS : (g '' S).Finite := hF.subset (by
    rintro _ ⟨T, ⟨G, -, rfl⟩, rfl⟩
    exact ⟨_, tensor_mem_neutralGadgetValues G, rfl⟩)
  let back : Submodule Qbar ((Fin n → Fin a ⊕ Fin b) → Qbar) →
      Submodule F.K ((Fin n → Fin a ⊕ Fin b) → F.K) :=
    fun L => if h : ∃ T ∈ S, g T = L then SymPlGH.projectiveRay F.K h.choose else ⊥
  refine (gS.image back).subset ?_
  rintro _ ⟨G, nz, rfl⟩
  have mem : G.tensor ∈ S := ⟨G, nz, rfl⟩
  refine ⟨g G.tensor, ⟨G.tensor, mem, rfl⟩, ?_⟩
  have h : ∃ T ∈ S, g T = g G.tensor := ⟨G.tensor, mem, rfl⟩
  simp only [back, dite_eq_left h]
  obtain ⟨hmem, heq⟩ := h.choose_spec
  obtain ⟨G', nz', hG'⟩ := hmem
  exact projectiveRay_eq_of_span_map_eq F.intoQbar nz heq

/-- **Condition F at the side `s` gives finitely many rays** of the library
gadgets of the period palette with two terminals on that side. -/
theorem finite_rays_of_conditionFAt {a b : ℕ} (F : ExactFieldPresentation)
    (B : Fin a → Fin b → F.K) {N : ℕ} (hN : 0 < N) (side : Bool)
    (hF : ConditionFAt (Matrix.of fun x y => F.intoQbar (B x y)) N (if side then 1 else 0)) :
    (ResidueBoundaryGadget.rays (periodPalette F B hN) (fun _ : Fin 2 => side)).Finite :=
  finite_rays_of_neutral F B hN _ hF

end Lines

end SymPlGH.Paper
