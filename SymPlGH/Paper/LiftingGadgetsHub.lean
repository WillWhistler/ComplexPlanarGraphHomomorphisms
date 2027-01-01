module

public import SymPlGH.Paper.LiftingGadgetsTheta
public import SymPlGH.Paper.SmallGadgets.BlockFacts

/-!
# The hub of one occurrence: a link, a second path and new vertices (Lemma 11.5)

* `hubGraph j b₁ a b₂`: two paths of length two between the terminal `0` (the hub `u`) and the
  terminal `1` (the root), with bundles of `j`, `b₁` and of `a`, `b₂` edges, the middle vertices on
  the other side (`hubSort`); drawn as a strip (`hubGraph_drawing`), with its degrees and its value.
* `exists_hubThetas`: the hub with `k` new vertices attached at `u`, each joined to `u` by `d`
  equality paths; its value on twin classes is the value of the hub times `((m t')^d μ_u(d))^k`.
* `twoToRooted`: a two-terminal gadget read as a rooted graph with root the terminal `1` and the
  terminal `0` an inner vertex; it keeps a drawing (`twoToRooted_drawing`), its rooted value is the
  sum over the index of the terminal `0` (`sidedRootValue_twoToRooted`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators Classical

/-! ### The hub -/

/-- Two paths of length two between the two terminals, with bundles `j, b₁` and `a, b₂`. -/
abbrev hubGad (j b₁ a b₂ : ℕ) : Gad :=
  ((Gad.edges j).series (Gad.edges b₁)).parallel ((Gad.edges a).series (Gad.edges b₂))

/-- The inner vertices of the hub: the two middle vertices. -/
abbrev HubI := (PUnit.{1} ⊕ (Empty ⊕ Empty)) ⊕ (PUnit.{1} ⊕ (Empty ⊕ Empty))

/-- The first middle vertex. -/
abbrev hubMid₁ : HubI := .inl (.inl PUnit.unit)
/-- The second middle vertex. -/
abbrev hubMid₂ : HubI := .inr (.inl PUnit.unit)

/-- **The hub graph**: the terminal `0` is the hub, the terminal `1` the root. -/
def hubGraph (j b₁ a b₂ : ℕ) : MultiGraph (Fin 2 ⊕ HubI) ((Fin j ⊕ Fin b₁) ⊕ (Fin a ⊕ Fin b₂)) :=
  ofLibGraph (hubGad j b₁ a b₂).toGraph

theorem hubGraph_drawing (j b₁ a b₂ : ℕ) : Nonempty (TerminalDrawing (hubGraph j b₁ a b₂)) :=
  ⟨TerminalDrawing.ofOrdered (Classical.choice (Gad.toGraph_drawing _))⟩

theorem hub_src_a (j b₁ a b₂ : ℕ) (k : Fin j) :
    (hubGraph j b₁ a b₂).src (.inl (.inl k)) = .inl 0 := rfl
theorem hub_dst_a (j b₁ a b₂ : ℕ) (k : Fin j) :
    (hubGraph j b₁ a b₂).dst (.inl (.inl k)) = .inr hubMid₁ := rfl
theorem hub_src_b (j b₁ a b₂ : ℕ) (k : Fin b₁) :
    (hubGraph j b₁ a b₂).src (.inl (.inr k)) = .inr hubMid₁ := rfl
theorem hub_dst_b (j b₁ a b₂ : ℕ) (k : Fin b₁) :
    (hubGraph j b₁ a b₂).dst (.inl (.inr k)) = .inl 1 := rfl
theorem hub_src_c (j b₁ a b₂ : ℕ) (k : Fin a) :
    (hubGraph j b₁ a b₂).src (.inr (.inl k)) = .inl 0 := rfl
theorem hub_dst_c (j b₁ a b₂ : ℕ) (k : Fin a) :
    (hubGraph j b₁ a b₂).dst (.inr (.inl k)) = .inr hubMid₂ := rfl
theorem hub_src_d (j b₁ a b₂ : ℕ) (k : Fin b₂) :
    (hubGraph j b₁ a b₂).src (.inr (.inr k)) = .inr hubMid₂ := rfl
theorem hub_dst_d (j b₁ a b₂ : ℕ) (k : Fin b₂) :
    (hubGraph j b₁ a b₂).dst (.inr (.inr k)) = .inl 1 := rfl

/-- The sides of the hub: both terminals on the side `s`, the middle vertices on the other. -/
def hubSort (s : Fin 2) : Fin 2 ⊕ HubI → Fin 2 := Sum.elim (fun _ => s) (fun _ => swapSide s)

theorem hub_bipartite (j b₁ a b₂ : ℕ) (s : Fin 2) (e : (Fin j ⊕ Fin b₁) ⊕ (Fin a ⊕ Fin b₂)) :
    hubSort s ((hubGraph j b₁ a b₂).src e) ≠ hubSort s ((hubGraph j b₁ a b₂).dst e) := by
  have := swapSide_ne s
  rcases e with (k | k) | (k | k) <;>
    simp only [hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c, hub_dst_c, hub_src_d,
      hub_dst_d, hubSort, Sum.elim_inl, Sum.elim_inr] <;> first | exact this.symm | exact this

/-- Sums over the indices of the inner vertices of the hub. -/
theorem sum_hubI {q : ℕ} {i : Fintype (HubI → Fin q)} (F : (HubI → Fin q) → Qbar) :
    @Finset.sum _ _ _ (@Finset.univ _ i) F = ∑ w, ∑ w', F (Sum.elim (Sum.elim (fun _ => w) (fun e => Sum.elim Empty.elim Empty.elim e))
      (Sum.elim (fun _ => w') (fun e => Sum.elim Empty.elim Empty.elim e))) := by
  let e : (HubI → Fin q) ≃ Fin q × Fin q :=
    { toFun := fun β => (β hubMid₁, β hubMid₂)
      invFun := fun p => Sum.elim (Sum.elim (fun _ => p.1) (fun e => Sum.elim Empty.elim Empty.elim e))
        (Sum.elim (fun _ => p.2) (fun e => Sum.elim Empty.elim Empty.elim e))
      left_inv := fun β => by
        funext x
        rcases x with (u | (x | x)) | (u | (x | x))
        · rfl
        · exact x.elim
        · exact x.elim
        · rfl
        · exact x.elim
        · exact x.elim
      right_inv := fun p => rfl }
  have e1 : @Finset.univ _ i = Finset.univ := congrArg (@Finset.univ _) (Subsingleton.elim _ _)
  rw [e1, ← e.symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **The value of the hub**: the product of the two path values, each a sum over its middle
vertex of its weight and of the two bundles. -/
theorem gadgetInstanceValue_hub {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) (j b₁ a b₂ : ℕ) (s : Fin 2)
    (ω : HubI → Fin q → Qbar) (αT : Fin 2 → Fin q) :
    gadgetInstanceValue M (hubGraph j b₁ a b₂) (hubSort s) ω αT =
      (∑ w, ω hubMid₁ w * readSides M s (swapSide s) (αT 0) w ^ j *
          readSides M s (swapSide s) (αT 1) w ^ b₁) *
        ∑ w, ω hubMid₂ w * readSides M s (swapSide s) (αT 0) w ^ a *
          readSides M s (swapSide s) (αT 1) w ^ b₂ := by
  unfold gadgetInstanceValue
  rw [sum_hubI, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Fintype.prod_sum_type, hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c,
    hub_dst_c, hub_src_d, hub_dst_d, hubSort, Sum.elim_inl, Sum.elim_inr, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp only [readSides_comm M (swapSide s) s, Fintype.prod_unique]
  ring

theorem hub_degree_zero (j b₁ a b₂ : ℕ) : vertexDegree (hubGraph j b₁ a b₂) (.inl 0) = j + a := by
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c, hub_dst_c, hub_src_d, hub_dst_d]

theorem hub_degree_one (j b₁ a b₂ : ℕ) : vertexDegree (hubGraph j b₁ a b₂) (.inl 1) = b₁ + b₂ := by
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c, hub_dst_c, hub_src_d, hub_dst_d]

theorem hub_degree_mid₁ (j b₁ a b₂ : ℕ) :
    vertexDegree (hubGraph j b₁ a b₂) (.inr hubMid₁) = j + b₁ := by
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c, hub_dst_c, hub_src_d, hub_dst_d]

theorem hub_degree_mid₂ (j b₁ a b₂ : ℕ) :
    vertexDegree (hubGraph j b₁ a b₂) (.inr hubMid₂) = a + b₂ := by
  rw [vertexDegree_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [hub_src_a, hub_dst_a, hub_src_b, hub_dst_b, hub_src_c, hub_dst_c, hub_src_d, hub_dst_d]

/-! ### New vertices at the hub -/

namespace TwinnedHadamardBlock

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} (T : TwinnedHadamardBlock Ψ)

/-- The value on twin classes is the weighted value with the moments of the degrees. -/
theorem sidedClassValue_eq_gadgetInstanceValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (sort : Fin n ⊕ V → Fin 2) (α : Fin n → Fin T.order) :
    T.sidedClassValue G sort α = gadgetInstanceValue T.core G sort
      (fun v i => T.sideMoment (sort (.inr v)) i (vertexDegree G (.inr v))) α := rfl

/-- **The hub with `k` new vertices at `u`**, each joined to `u` by `d ≥ 1` equality paths. -/
theorem exists_hubThetas {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (s : Fin 2) {d : ℕ} (hd : 1 ≤ d)
    (j b₁ a b₂ : ℕ) (h₁ : ℓ ∣ j + b₁) (h₂ : ℓ ∣ a + b₂) (k : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E)
      (sort : Fin 2 ⊕ V → Fin 2),
      Nonempty (TerminalDrawing G) ∧ (∀ i, sort (.inl i) = s) ∧
      (∀ e, sort (G.src e) ≠ sort (G.dst e)) ∧
      vertexDegree G (.inl 0) = j + a + k * (d * (ℓ - 1)) ∧ vertexDegree G (.inl 1) = b₁ + b₂ ∧
      (∀ v, ∃ D, vertexDegree G (.inr v) = D ∧
        (ℓ ∣ D ∧ sort (.inr v) = swapSide s ∨ D = d ∧ sort (.inr v) = s)) ∧
      ∀ αT, T.sidedClassValue G sort αT = T.sidedClassValue (hubGraph j b₁ a b₂) (hubSort s) αT *
        (((T.sideSize (swapSide s) : Qbar) * T.order) ^ d * T.sideMoment s (αT 0) d) ^ k := by
  induction k with
  | zero =>
    refine ⟨HubI, _, inferInstance, inferInstance, hubGraph j b₁ a b₂, hubSort s, hubGraph_drawing _ _ _ _,
      fun _ => rfl, hub_bipartite j b₁ a b₂ s, by rw [hub_degree_zero]; ring, hub_degree_one _ _ _ _,
      ?_, fun αT => by rw [pow_zero, mul_one]⟩
    rintro ((u | (x | x)) | (u | (x | x)))
    · exact ⟨j + b₁, hub_degree_mid₁ j b₁ a b₂, .inl ⟨h₁, rfl⟩⟩
    · exact x.elim
    · exact x.elim
    · exact ⟨a + b₂, hub_degree_mid₂ j b₁ a b₂, .inl ⟨h₂, rfl⟩⟩
    · exact x.elim
    · exact x.elim
  | succ k ih =>
    obtain ⟨V, E, iV, iE, G, sort, draw, sides, bip, deg0, deg1, inner, val⟩ := ih
    refine ⟨V ⊕ (Unit ⊕ Fin d), E ⊕ (Fin d ⊕ (Fin d × Fin (ℓ - 1))), inferInstance, inferInstance,
      attachAt G (.inl 0) (thetaGraph d ℓ), attachSort sort (thetaSort s),
      attachAt_drawing G (.inl 0) _ draw (thetaGraph_drawing d ℓ), fun i => sides i, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | f)
      · simp only [attachAt, Sum.elim_inl, attachSort_hostVertex]
        exact bip e
      · have h0 := sides 0
        have := swapSide_ne s
        rcases f with k' | ⟨k', i⟩ <;>
          simp only [attachAt, Sum.elim_inr, attachSort_rootedVertex, thetaGraph, Sum.elim_inl,
            thetaSort, h0] <;> first | exact this.symm | exact this
    · rw [vertexDegree_attachAt_terminal, deg0, ite_eq_left rfl, vertexDegree_thetaGraph_root]; ring
    · rw [vertexDegree_attachAt_terminal, deg1, ite_eq_right (by simp)]; ring
    · rintro (v | w)
      · obtain ⟨D, hD, h⟩ := inner v
        refine ⟨D, ?_, h⟩
        rw [vertexDegree_attachAt_inner, ite_eq_right (by simp), add_zero, hD]
      · rcases w with u | k'
        · exact ⟨d, by rw [vertexDegree_attachAt_rooted, vertexDegree_thetaGraph_new], .inr ⟨rfl, rfl⟩⟩
        · exact ⟨1 + (ℓ - 1), by rw [vertexDegree_attachAt_rooted, vertexDegree_thetaGraph_middle],
            .inl ⟨⟨1, by have := hℓ.pos; omega⟩, rfl⟩⟩
    · intro αT
      rw [sidedClassValue_eq_gadgetInstanceValue]
      have hw : (fun v i => T.sideMoment (attachSort sort (thetaSort s) (.inr v)) i
          (vertexDegree (attachAt G (.inl 0) (thetaGraph d ℓ)) (.inr v))) =
          Sum.elim (fun v i => T.sideMoment (sort (.inr v)) i (vertexDegree G (.inr v)))
            (T.thetaWeights s d ℓ) := by
        funext v i
        rcases v with v | (u | k')
        · show T.sideMoment (sort (.inr v)) i _ = _
          rw [vertexDegree_attachAt_inner, ite_eq_right (by simp), add_zero]; rfl
        · show T.sideMoment s i _ = _
          rw [vertexDegree_attachAt_rooted, vertexDegree_thetaGraph_new]; rfl
        · show T.sideMoment (swapSide s) i _ = _
          rw [vertexDegree_attachAt_rooted, vertexDegree_thetaGraph_middle]; rfl
      rw [hw, gadgetInstanceValue_attachAt_terminal, sides 0, T.sidedRootValue_thetaGraph hℓ s hd,
        ← sidedClassValue_eq_gadgetInstanceValue, val, pow_succ]
      ring

end TwinnedHadamardBlock

/-! ### A two-terminal gadget as a rooted graph -/

section Rooted

variable {V E : Type}

/-- The vertices of a two-terminal gadget in the rooted graph: the terminal `1` is the root, the
terminal `0` the first new vertex. -/
def twoToRootedVertex : Fin 2 ⊕ V → PUnit.{1} ⊕ (Unit ⊕ V)
  | .inl i => if i = 1 then .inl PUnit.unit else .inr (.inl ())
  | .inr v => .inr (.inr v)

/-- **A two-terminal gadget read as a rooted graph**, rooted at the terminal `1`. -/
def twoToRooted (G : MultiGraph (Fin 2 ⊕ V) E) : MultiGraph (PUnit.{1} ⊕ (Unit ⊕ V)) E :=
  ⟨fun e => twoToRootedVertex (G.src e), fun e => twoToRootedVertex (G.dst e)⟩

/-- The vertices of the two-terminal gadget numbered as those of the rooted port graph. -/
def twoToPortEquiv : Fin 2 ⊕ V ≃ Fin 1 ⊕ (Unit ⊕ V) where
  toFun
    | .inl i => if i = 1 then .inl 0 else .inr (.inl ())
    | .inr v => .inr (.inr v)
  invFun
    | .inl _ => .inl 1
    | .inr (.inl _) => .inl 0
    | .inr (.inr v) => .inr v
  left_inv := by
    rintro (i | v)
    · fin_cases i <;> rfl
    · rfl
  right_inv := by
    rintro (i | (u | v))
    · rw [Subsingleton.elim i 0]; rfl
    · rfl
    · rfl

theorem twoToPortEquiv_eq (u : Fin 2 ⊕ V) :
    ((unitFin : PUnit.{1} ≃ Fin 1).sumCongr (Equiv.refl (Unit ⊕ V))) (twoToRootedVertex u) =
      twoToPortEquiv u := by
  rcases u with i | v
  · fin_cases i
    · rfl
    · show Sum.inl ((unitFin : PUnit.{1} ≃ Fin 1) PUnit.unit) = Sum.inl 0
      rw [Subsingleton.elim ((unitFin : PUnit.{1} ≃ Fin 1) PUnit.unit) 0]
  · rfl

/-- **The rooted graph of a drawn two-terminal gadget is drawn** in the upper half-plane with its
root on the axis. -/
theorem twoToRooted_drawing [Finite V] (G : MultiGraph (Fin 2 ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) :
    Nonempty (SymPlGH.OrderedBoundaryDrawing (SymPlGH.rootedPortGraph (toLibGraph (twoToRooted G)))) := by
  obtain ⟨d⟩ := hG
  let I : PlanarHom.MultiGraph.IncidenceEquiv (toLibGraph G)
      (SymPlGH.rootedPortGraph (toLibGraph (twoToRooted G))) :=
    { vertex := twoToPortEquiv
      edge := Equiv.refl E
      src_eq := fun e => (twoToPortEquiv_eq (G.src e))
      dst_eq := fun e => (twoToPortEquiv_eq (G.dst e)) }
  let D := d.toOrdered.drawing.transport I
  refine ⟨SymPlGH.OrderedBoundaryDrawing.ofNonnegative D (fun x => ?_) (fun f t ht => ?_) (fun i => ?_)
    (fun a b hab => ?_)⟩
  · change 0 ≤ (d.drawing.point (twoToPortEquiv.symm x)).2
    rcases twoToPortEquiv.symm x with i | v
    · exact (d.terminal_axis i).ge
    · exact (d.inner_above v).le
  · exact d.curve_above f t ht
  · change (d.drawing.point (twoToPortEquiv.symm (.inl i))).2 = 0
    exact d.terminal_axis 1
  · exact absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _)

theorem elim_twoToRootedVertex {C : Type} (x y : C) (β : V → C) (u : Fin 2 ⊕ V) :
    Sum.elim (fun _ => y) (Sum.elim (fun _ => x) β) (twoToRootedVertex u) =
      Sum.elim ![x, y] β u := by
  rcases u with i | v
  · fin_cases i <;> rfl
  · rfl

/-- **The rooted value of a two-terminal gadget** at the index `b` of its root is the sum over the
index `c` of its terminal `0`, with the weight of that vertex, of the weighted value at `(c, b)`. -/
theorem sidedRootValue_twoToRooted {q : ℕ} (M : Matrix (Fin q) (Fin q) Qbar) [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) (sort : Fin 2 ⊕ V → Fin 2) (ωu : Fin q → Qbar)
    (ω : V → Fin q → Qbar) (b : Fin q) :
    sidedRootValue M (twoToRooted G) (sort (.inl 1))
        (Sum.elim (fun _ => sort (.inl 0)) (fun v => sort (.inr v))) (Sum.elim (fun _ => ωu) ω) b =
      ∑ c, ωu c * gadgetInstanceValue M G sort ω ![c, b] := by
  have hs : ∀ u : Fin 2 ⊕ V, Sum.elim (fun _ => sort (.inl 1))
      (Sum.elim (fun _ => sort (.inl 0)) (fun v => sort (.inr v))) (twoToRootedVertex u) = sort u := by
    rintro (i | v)
    · fin_cases i <;> rfl
    · rfl
  unfold sidedRootValue gadgetInstanceValue
  rw [sum_sumArrow_split (iV := inferInstance) (iW := inferInstance)]
  let F : Fin q → Qbar := fun c => ∑ β : V → Fin q, (ωu c * ∏ v, ω v (β v)) *
    ∏ e, readSides M (sort (G.src e)) (sort (G.dst e)) (Sum.elim ![c, b] β (G.src e))
      (Sum.elim ![c, b] β (G.dst e))
  refine (Fintype.sum_equiv (Equiv.funUnique Unit (Fin q)) _ F (fun x => ?_)).trans ?_
  · refine Finset.sum_congr rfl fun β _ => ?_
    rw [Fintype.prod_sum_type, Fintype.prod_unique]
    simp only [twoToRooted, Sum.elim_inl, Sum.elim_inr, hs, Equiv.funUnique_apply]
    have hx : x = fun _ => x default := funext fun u => congrArg x (Subsingleton.elim u default)
    conv_lhs => rw [hx]
    simp only [elim_twoToRootedVertex]
  · refine Finset.sum_congr rfl fun c _ => ?_
    simp only [F, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

theorem vertexDegree_twoToRooted [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (u : Fin 2 ⊕ V) :
    vertexDegree (twoToRooted G) (twoToRootedVertex u) = vertexDegree G u := by
  have inj : Function.Injective (twoToRootedVertex (V := V)) := by
    intro x y h
    have := congrArg ((unitFin : PUnit.{1} ≃ Fin 1).sumCongr (Equiv.refl (Unit ⊕ V))) h
    rw [twoToPortEquiv_eq, twoToPortEquiv_eq] at this
    exact twoToPortEquiv.injective this
  rw [vertexDegree_eq_sum, vertexDegree_eq_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [twoToRooted, inj.eq_iff]

end Rooted

end SymPlGH.Paper
