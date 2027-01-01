module

public import SymPlGH.Hardness.Sorted.AtomCompile
public import SymPlGH.Problem.Ordered.OrderedBoundaryOperations

/-!
# The conjugate mirror of a drawn signature

Theorem 28.6 (the conjugate mirror of an atom). A drawn signature
(`SignatureDrawing`) gives a drawn signature of its conjugate mirror
`x ↦ conj (σ (x ∘ rev))` (`mirrorSig`): the reflected drawing, ports in the
reverse order (`OrderedBoundaryDrawing.reflectBoundary`), every edge kind
replaced by the kind of its conjugate table with the opposite charge, when
the phase moment of the opposite charge is the conjugate moment
(`SignatureDrawing.mirror`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH PlanarHom Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The conjugate mirror of a signature**: ports in the reverse order,
values conjugated. -/
def mirrorSig {d : ℕ} (σ : SymPlGH.Statement.Signature (Fin k → ℂ) d) :
    SymPlGH.Statement.Signature (Fin k → ℂ) d :=
  ⟨σ.arity, fun x l => conj (σ.table (x ∘ Fin.rev) l)⟩

/-- The relabelling of the vertices of the reflected boundary graph. -/
abbrev revIndex (n : ℕ) (V : Type) : Fin n ⊕ V ≃ Fin n ⊕ V :=
  (Fin.revPerm (n := n)).sumCongr (Equiv.refl V)

/-- The source of an edge of the reflected graph is the reflected source. -/
theorem reflected_src {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (ε : E) :
    (reflectedBoundaryGraph G).src ε = revIndex n V (G.src ε) := rfl

/-- The target of an edge of the reflected graph is the reflected target. -/
theorem reflected_dst {n : ℕ} {V E : Type} (G : MultiGraph (Fin n ⊕ V) E) (ε : E) :
    (reflectedBoundaryGraph G).dst ε = revIndex n V (G.dst ε) := rfl

/-- The charge divergence of the reflected graph is the negated reflected divergence. -/
theorem chargeDivergence_reflected {n : ℕ} {V E : Type} [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (ch : E → ℤ) (u : Fin n ⊕ V) :
    MultiGraph.chargeDivergence (reflectedBoundaryGraph G) (fun ε => -ch ε) (revIndex n V u) =
      -MultiGraph.chargeDivergence G ch u := by
  rw [MultiGraph.chargeDivergence_eq_sub, MultiGraph.chargeDivergence_eq_sub]
  simp only [reflected_src, reflected_dst, (revIndex n V).injective.eq_iff]
  rw [neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  split_ifs <;> ring

/-- The conjugate of a table. -/
def conjTable {C : Type} (M : Matrix C C ℂ) : Matrix C C ℂ := Matrix.of fun i j => conj (M i j)

/-- **The weighted value of a port-relabelled graph** with the conjugate
tables and weights is the conjugate value at the relabelled ports. -/
theorem typedWeightedValue_reindex_conj {I V E C S : Type} [Fintype I] [Fintype V] [Fintype E]
    [Fintype C] (G : MultiGraph (I ⊕ V) E) (pe : I ≃ I) (W : E → Matrix C C ℂ) (tag : C → S)
    (sort : I ⊕ V → S) (weight : V → C → ℂ) (x : I → C) :
    typedWeightedValue (G.reindex (pe.sumCongr (Equiv.refl V)) (Equiv.refl E))
        (fun ε => conjTable (W ε)) tag (sort ∘ (pe.sumCongr (Equiv.refl V)).symm)
        (fun v c => conj (weight v c)) (x ∘ pe.symm) =
      conj (typedWeightedValue G W tag sort weight x) := by
  unfold typedWeightedValue
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (pe.sumCongr (Equiv.refl V)).symm (Equiv.refl C))
  intro f
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.symm_symm,
    MultiGraph.reindex, Equiv.refl_symm, map_mul, map_prod, conjTable, Matrix.of_apply, id]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl) rfl
  · have h1 : (∀ v, tag (f v) = sort ((pe.sumCongr (Equiv.refl V)).symm v)) ↔
        ∀ u, tag (f (pe.sumCongr (Equiv.refl V) u)) = sort u :=
      ⟨fun h u => by simpa using h (pe.sumCongr (Equiv.refl V) u),
        fun h v => by simpa using h ((pe.sumCongr (Equiv.refl V)).symm v)⟩
    simp only [h1]
    split_ifs <;> simp
  · rw [← pe.prod_comp]
    refine Fintype.prod_congr _ _ fun i => ?_
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
    split_ifs <;> simp

variable {lab : ι ≃ Lab k e × Fin a} {b d : ℕ} {S : Type} {tag : ι → S}
  {tables : Fin b → Matrix ι ι ℂ} {charge : Fin b → ℤ} {period : ℕ}
  {phaseMoment : Fin 2 → ℤ → ι → ℂ} {cube : Fin d ≃ Cube e}
  {σ : SymPlGH.Statement.Signature (Fin k → ℂ) d}

/-- **The drawn conjugate mirror** (for Theorem 29.2): the reflected drawing with
every edge kind `j` replaced by `mk j`, the kind of the conjugate table with
the opposite charge, draws the conjugate mirror of the signature when the
phase moment of the opposite charge is the conjugate moment. Only the
kinds of the drawing need conjugate partners. -/
def SignatureDrawing.mirror (Dw : SignatureDrawing lab tag tables charge period phaseMoment cube σ)
    (mk : Fin b → Fin b) (hT : ∀ ε, tables (mk (Dw.kind ε)) = conjTable (tables (Dw.kind ε)))
    (hC : ∀ ε, charge (mk (Dw.kind ε)) = -charge (Dw.kind ε))
    (hpm : ∀ s n c, phaseMoment s (-n) c = conj (phaseMoment s n c)) :
    SignatureDrawing lab tag tables charge period phaseMoment cube (mirrorSig σ) where
  V := Dw.V
  E := Dw.E
  graph := reflectedBoundaryGraph Dw.graph
  drawing := Dw.drawing.reflectBoundary
  kind ε := mk (Dw.kind ε)
  sort := Dw.sort ∘ (revIndex σ.arity Dw.V).symm
  side := Dw.side ∘ (revIndex σ.arity Dw.V).symm
  portBalanced p := by
    have := chargeDivergence_reflected Dw.graph (fun ε => charge (Dw.kind ε))
      ((revIndex σ.arity Dw.V).symm (.inl p))
    rw [Equiv.apply_symm_apply] at this
    simp only [hC]
    convert dvd_neg.mpr (Dw.portBalanced (Fin.rev p)) using 1
    exact this
  value l x := by
    show conj (σ.table (x ∘ Fin.rev) l) = _
    rw [Dw.value l (x ∘ Fin.rev), map_sum]
    apply Fintype.sum_equiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin a)))
    intro u
    simp only [hT]
    rw [← typedWeightedValue_reindex_conj Dw.graph Fin.revPerm]
    congr 1
    case e_weight =>
      funext v c
      have h1 := chargeDivergence_reflected Dw.graph (fun ε => charge (Dw.kind ε)) (.inr v)
      simp only [hC]
      convert (hpm _ _ c).symm using 2 <;> first | rfl | exact h1
    case e_x =>
      funext p
      simp [Fin.revPerm_symm, Function.comp_apply]
      exact congrArg x (Fin.rev_rev p)

end SymPlGH.Hardness.Sorted.Pump

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH PlanarHom Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lab : ι ≃ Lab k e × Fin a} {b d : ℕ} {S : Type} {tag : ι → S}
  {tables : Fin b → Matrix ι ι ℂ} {charge : Fin b → ℤ} {period : ℕ}
  {phaseMoment : Fin 2 → ℤ → ι → ℂ} {cube : Fin d ≃ Cube e}
  {σ : SymPlGH.Statement.Signature (Fin k → ℂ) d}
  (Dw : SignatureDrawing lab tag tables charge period phaseMoment cube σ) (mk : Fin b → Fin b)
  (hT : ∀ ε, tables (mk (Dw.kind ε)) = conjTable (tables (Dw.kind ε)))
  (hC : ∀ ε, charge (mk (Dw.kind ε)) = -charge (Dw.kind ε))
  (hpm : ∀ s n c, phaseMoment s (-n) c = conj (phaseMoment s n c))

/-- If every private vertex of a drawing is incident to an edge, so is every private vertex of its
    mirror. -/
theorem mirror_incident (h : ∀ v : Dw.V, ∃ ε, Dw.graph.src ε = .inr v ∨ Dw.graph.dst ε = .inr v)
    (v : (Dw.mirror mk hT hC hpm).V) :
    ∃ ε, (Dw.mirror mk hT hC hpm).graph.src ε = .inr v ∨
      (Dw.mirror mk hT hC hpm).graph.dst ε = .inr v := by
  obtain ⟨ε, hε⟩ := h v
  refine ⟨ε, ?_⟩
  rcases hε with hε | hε
  · left; show revIndex σ.arity Dw.V (Dw.graph.src ε) = _; rw [hε]; rfl
  · right; show revIndex σ.arity Dw.V (Dw.graph.dst ε) = _; rw [hε]; rfl

/-- If every private vertex of a drawing is connected to a port, so is every private vertex of its
    mirror. -/
theorem mirror_portConnected
    (h : ∀ v : Dw.V, ∃ p, Relation.EqvGen (fun u u' => ∃ ε, Dw.graph.src ε = u ∧ Dw.graph.dst ε = u')
      (.inr v) (.inl p))
    (v : (Dw.mirror mk hT hC hpm).V) :
    ∃ p, Relation.EqvGen (fun u u' => ∃ ε, (Dw.mirror mk hT hC hpm).graph.src ε = u ∧
      (Dw.mirror mk hT hC hpm).graph.dst ε = u') (.inr v) (.inl p) := by
  obtain ⟨p, hp⟩ := h v
  have key : ∀ u u', Relation.EqvGen (fun u u' => ∃ ε, Dw.graph.src ε = u ∧ Dw.graph.dst ε = u') u u' →
      Relation.EqvGen (fun u u' => ∃ ε, (Dw.mirror mk hT hC hpm).graph.src ε = u ∧
        (Dw.mirror mk hT hC hpm).graph.dst ε = u') (revIndex σ.arity Dw.V u) (revIndex σ.arity Dw.V u') := by
    intro u u' hu
    induction hu with
    | rel a b hab =>
      obtain ⟨ε, hs, hd⟩ := hab
      exact .rel _ _ ⟨ε, by show revIndex σ.arity Dw.V (Dw.graph.src ε) = _; rw [hs],
        by show revIndex σ.arity Dw.V (Dw.graph.dst ε) = _; rw [hd]⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact ⟨Fin.rev p, key _ _ hp⟩

end SymPlGH.Hardness.Sorted.Pump

/-! ### Transport of the kinds and the sort -/

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH PlanarHom Channel
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {lab : ι ≃ Lab k e × Fin a} {b₁ b d : ℕ} {S₁ S : Type} {tag₁ : ι → S₁} {tag : ι → S}
  {tables₁ : Fin b₁ → Matrix ι ι ℂ} {charge₁ : Fin b₁ → ℤ} {tables : Fin b → Matrix ι ι ℂ}
  {charge : Fin b → ℤ} {period : ℕ} {phaseMoment : Fin 2 → ℤ → ι → ℂ} {cube : Fin d ≃ Cube e}
  {σ : SymPlGH.Statement.Signature (Fin k → ℂ) d}

/-- The typed weighted value is unchanged when the sort and tag are replaced compatibly. -/
theorem typedWeightedValue_congr_sort {I V E C S₁ S : Type} [Fintype I] [Fintype V] [Fintype E]
    [Fintype C] (G : MultiGraph (I ⊕ V) E) (W : E → Matrix C C ℂ) (tag₁ : C → S₁) (sort₁ : I ⊕ V → S₁)
    (tag : C → S) (sort : I ⊕ V → S) (weight : V → C → ℂ) (x : I → C)
    (h : ∀ f : I ⊕ V → C, (∀ v, tag₁ (f v) = sort₁ v) ↔ ∀ v, tag (f v) = sort v) :
    typedWeightedValue G W tag₁ sort₁ weight x = typedWeightedValue G W tag sort weight x := by
  unfold typedWeightedValue
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [h f]

/-- **A drawn signature over a larger table family**: the kinds moved along
`κ` to kinds with the same tables and charges, all vertices of one sort
`s₀` of a tag constant `s₀`. -/
def SignatureDrawing.transport
    (Dw : SignatureDrawing lab tag₁ tables₁ charge₁ period phaseMoment cube σ) {s₁ : S₁}
    (htag₁ : ∀ c, tag₁ c = s₁) (hsort₁ : ∀ v, Dw.sort v = s₁) (κ : Fin b₁ → Fin b)
    (hT : ∀ j, tables (κ j) = tables₁ j) (hC : ∀ j, charge (κ j) = charge₁ j) (s₀ : S)
    (htag : ∀ c, tag c = s₀) :
    SignatureDrawing lab tag tables charge period phaseMoment cube σ where
  V := Dw.V
  E := Dw.E
  graph := Dw.graph
  drawing := Dw.drawing
  kind ε := κ (Dw.kind ε)
  sort _ := s₀
  side := Dw.side
  portBalanced p := by
    simp only [hC]
    exact Dw.portBalanced p
  value l x := by
    rw [Dw.value l x]
    refine Fintype.sum_congr _ _ fun u => ?_
    have eW : (fun ε => tables (κ (Dw.kind ε))) = fun ε => tables₁ (Dw.kind ε) := funext fun ε => hT _
    have eC : (fun ε => charge (κ (Dw.kind ε))) = fun ε => charge₁ (Dw.kind ε) := funext fun ε => hC _
    rw [eW, eC]
    exact typedWeightedValue_congr_sort _ _ _ _ _ _ _ _ fun f =>
      ⟨fun _ v => htag _, fun _ v => by rw [htag₁, hsort₁]⟩

end SymPlGH.Hardness.Sorted.Pump
