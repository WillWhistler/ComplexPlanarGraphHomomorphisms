module

public import SymPlGH.Problem.Masked.MaskedAnnulusNumbering

/-!
# Degrees of the numbered annulus bundles

The incidence sum can be read before numbering: the old
occurrences contribute their old degrees, and each attached
site contributes its computed annulus degree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

namespace ShoreOccurrenceGraph

variable {V E : Type} [Fintype V] [Fintype E] (G : ShoreOccurrenceGraph V E)

private theorem sourceNum_eq_iff (e : E) (v : G.Left) :
    (G.code.edges.get (G.edgeNumber e)).1 = (G.leftNumber v).val ↔ G.graph.src e = v.val := by
  rw [G.get_edgeNumber e]
  change (G.leftNumber ⟨G.graph.src e,G.sourceLeft e⟩).val = (G.leftNumber v).val ↔ _
  exact ⟨fun same => congrArg Subtype.val (G.leftNumber.injective (Fin.ext same)),
    fun same => congrArg (fun w => (G.leftNumber w).val) (Subtype.ext same)⟩

private theorem targetNum_eq_iff (e : E) (v : G.Right) :
    (G.code.edges.get (G.edgeNumber e)).2 = (G.rightNumber v).val ↔ G.graph.dst e = v.val := by
  rw [G.get_edgeNumber e]
  change (G.rightNumber ⟨G.graph.dst e,G.targetRight e⟩).val = (G.rightNumber v).val ↔ _
  exact ⟨fun same => congrArg Subtype.val (G.rightNumber.injective (Fin.ext same)),
    fun same => congrArg (fun w => (G.rightNumber w).val) (Subtype.ext same)⟩

/-- The multiplicity-weighted degree on the original occurrences. -/
def bundledDegree (multiplicity : E → ℕ) (v : V) : ℕ :=
  (∑ e, if G.graph.src e = v then multiplicity e else 0) +
    ∑ e, if G.graph.dst e = v then multiplicity e else 0

/-- The degree of a numbered vertex after bundling is its bundled degree. -/
theorem bundleDegree_numbered (multiplicity : E → ℕ) (v : V) :
    boundaryVertexDegree (G.code.replicateEdgeOccurrences (multiplicity ∘ G.edgeNumber.symm))
      (G.vertexNumber v) = G.bundledDegree multiplicity v := by
  cases which : G.side v with
  | false =>
    rw [G.vertexNumber_left ⟨v,which⟩]
    change (G.code.replicateEdgeOccurrences (multiplicity ∘ G.edgeNumber.symm)).leftDegree
      (G.leftNumber ⟨v,which⟩) = _
    rw [GraphCode.leftDegree_replicateEdgeOccurrences,Finset.sum_filter,
      ← G.edgeNumber.sum_comp (fun e => if (G.code.edges.get e).1 = (G.leftNumber ⟨v,which⟩).val then
        (multiplicity ∘ G.edgeNumber.symm) e else 0)]
    have off (e : E) : G.graph.dst e ≠ v := by
      intro eq
      exact Bool.false_ne_true (which.symm.trans ((congrArg G.side eq).symm.trans (G.targetRight e)))
    simp only [bundledDegree,off,ite_false,Finset.sum_const_zero,add_zero,
      Function.comp_apply,Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro e _
    change (if (G.code.edges.get (G.edgeNumber e)).1 = (G.leftNumber ⟨v,which⟩).val then multiplicity e else 0) = _
    simp only [sourceNum_eq_iff G e ⟨v,which⟩]
  | true =>
    rw [G.vertexNumber_right ⟨v,which⟩]
    change (G.code.replicateEdgeOccurrences (multiplicity ∘ G.edgeNumber.symm)).rightDegree
      (G.rightNumber ⟨v,which⟩) = _
    rw [GraphCode.rightDegree_replicateEdgeOccurrences,Finset.sum_filter,
      ← G.edgeNumber.sum_comp (fun e => if (G.code.edges.get e).2 = (G.rightNumber ⟨v,which⟩).val then
        (multiplicity ∘ G.edgeNumber.symm) e else 0)]
    have off (e : E) : G.graph.src e ≠ v := by
      intro eq
      have impossible := which.symm.trans ((congrArg G.side eq).symm.trans (G.sourceLeft e))
      cases impossible
    simp only [bundledDegree,off,ite_false,Finset.sum_const_zero,zero_add,
      Function.comp_apply,Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro e _
    change (if (G.code.edges.get (G.edgeNumber e)).2 = (G.rightNumber ⟨v,which⟩).val then multiplicity e else 0) = _
    simp only [targetNum_eq_iff G e ⟨v,which⟩]

end ShoreOccurrenceGraph

namespace MaskedAnnulusLayer

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (H : ResidueBoundaryGadget R (fun _ : Fin 4 => false)) (period : ℕ)

private theorem attachedSite_injective : Function.Injective (attachSite H.ports) := by
  intro v w same
  cases v <;> cases w <;> simp_all [attachSite,H.ports.injective.eq_iff]

private def layerDegreeAt (v : Site H) : ℕ :=
  ∑ w : Vertex, if attachSite H.ports w = v then addedDegree period w else 0

private theorem layerDegreeAt_attach (v : Vertex) :
    layerDegreeAt H period (attachSite H.ports v) = addedDegree period v := by
  simp [layerDegreeAt,(attachedSite_injective H).eq_iff]

private theorem layerDegreeAt_off (v : OldSite H) (off : v ∉ Set.range H.ports) :
    layerDegreeAt H period (.inl v) = 0 := by
  have absent (w : Vertex) : attachSite H.ports w ≠ .inl v := by
    cases w <;> simp [attachSite]
    exact fun eq => off ⟨_,eq⟩
  simp [layerDegreeAt,absent]

private theorem layerDegreeAt_end (v : Site H) (endpoint : Edge → Vertex) :
    (∑ w : Vertex, if attachSite H.ports w = v then
      ∑ e, if endpoint e = w then copies period e else 0 else 0) =
      ∑ e, if attachSite H.ports (endpoint e) = v then copies period e else 0 := by
  calc
    _ = ∑ w : Vertex, ∑ e, if attachSite H.ports w = v then
        if endpoint e = w then copies period e else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases same : attachSite H.ports w = v <;> simp [same]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_eq_single (endpoint e)]
      · simp
      · intro w _ different
        by_cases same : attachSite H.ports w = v <;> simp [same,Ne.symm different]
      · simp

private theorem layerDegreeAt_incidence (v : Site H) :
    layerDegreeAt H period v =
      (∑ e, if attachSite H.ports (graph.src e) = v then copies period e else 0) +
        ∑ e, if attachSite H.ports (graph.dst e) = v then copies period e else 0 := by
  unfold layerDegreeAt
  calc
    _ = (∑ w : Vertex, if attachSite H.ports w = v then
          ∑ e, if graph.src e = w then copies period e else 0 else 0) +
        ∑ w : Vertex, if attachSite H.ports w = v then
          ∑ e, if graph.dst e = w then copies period e else 0 else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases same : attachSite H.ports w = v <;> simp [addedDegree,same]
    _ = _ := congrArg₂ (· + ·) (layerDegreeAt_end H period v graph.src) (layerDegreeAt_end H period v graph.dst)

private theorem sum_augment {V E W F : Type} [Fintype E] [Fintype F]
    (old : E → V) (new : F → V ⊕ W) (count : F → ℕ) (v : V ⊕ W) :
    (∑ e : E ⊕ F, @ite ℕ (Sum.elim (Sum.inl ∘ old) new e = v)
      (Classical.propDecidable _) (Sum.elim (fun _ => 1) count e) 0) =
      v.elim (fun w => (Finset.univ.filter (fun e => old e = w)).card) (fun _ => 0) +
        ∑ f, @ite ℕ (new f = v) (Classical.propDecidable _) (count f) 0 := by
  rw [Fintype.sum_sum_type]
  cases v <;> simp [Finset.sum_boole] <;>
    apply Finset.sum_congr rfl <;> intro f _ <;> split <;> rename_i hit <;> simp [hit]

private theorem sum_augment_degrees {V E W F : Type} [Fintype E] [Fintype F]
    (old : MultiGraph V E) (src dst : F → V ⊕ W) (count : F → ℕ) (v : V ⊕ W) :
    ((∑ e : E ⊕ F, @ite ℕ (Sum.elim (Sum.inl ∘ old.src) src e = v)
        (Classical.propDecidable _) (Sum.elim (fun _ => 1) count e) 0) +
      (∑ e : E ⊕ F, @ite ℕ (Sum.elim (Sum.inl ∘ old.dst) dst e = v)
        (Classical.propDecidable _) (Sum.elim (fun _ => 1) count e) 0)) =
      v.elim old.degree (fun _ => 0) +
        ((∑ f, @ite ℕ (src f = v) (Classical.propDecidable _) (count f) 0) +
         (∑ f, @ite ℕ (dst f = v) (Classical.propDecidable _) (count f) 0)) := by
  rw [sum_augment old.src src count v,sum_augment old.dst dst count v,add_add_add_comm]
  cases v <;> rfl

private theorem bundledDegree_augment (v : Site H) :
    (occurrenceGraph H).bundledDegree (bundleCount H period) v =
      v.elim (original H).degree (fun _ => 0) + layerDegreeAt H period v := by
  have src : (occurrenceGraph H).graph.src =
      Sum.elim (Sum.inl ∘ (original H).src) (attachSite H.ports ∘ graph.src) := rfl
  have dst : (occurrenceGraph H).graph.dst =
      Sum.elim (Sum.inl ∘ (original H).dst) (attachSite H.ports ∘ graph.dst) := rfl
  have counts : bundleCount H period = Sum.elim (fun _ => 1) (copies period) := by
    funext e
    cases e <;> rfl
  rw [ShoreOccurrenceGraph.bundledDegree,src,dst,counts,layerDegreeAt_incidence]
  have split := sum_augment_degrees (original H) (attachSite H.ports ∘ graph.src)
    (attachSite H.ports ∘ graph.dst) (copies period) v
  refine Eq.trans ?_ (split.trans ?_)
  · rfl
  · have srcRead : (∑ e, @ite ℕ ((attachSite H.ports ∘ graph.src) e = v)
        (Classical.propDecidable _) (copies period e) 0) =
        ∑ e, if attachSite H.ports (graph.src e) = v then copies period e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hit : attachSite H.ports (graph.src e) = v <;> simp [hit]
    have dstRead : (∑ e, @ite ℕ ((attachSite H.ports ∘ graph.dst) e = v)
        (Classical.propDecidable _) (copies period e) 0) =
        ∑ e, if attachSite H.ports (graph.dst e) = v then copies period e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hit : attachSite H.ports (graph.dst e) = v <;> simp [hit]
    exact congrArg (v.elim (original H).degree (fun _ => 0) + ·) (congrArg₂ (· + ·) srcRead dstRead)

private theorem added_to_old (v : OldSite H) :
    (occurrenceGraph H).bundledDegree (bundleCount H period) (.inl v) =
      (original H).degree v + layerDegreeAt H period (.inl v) :=
  bundledDegree_augment H period (.inl v)

private theorem degree_of_new (v : NewSite) :
    (occurrenceGraph H).bundledDegree (bundleCount H period) (.inr v) =
      addedDegree period v.layerVertex := by
  have identified := layerDegreeAt_attach H period v.layerVertex
  have mapped : attachSite H.ports v.layerVertex = .inr v := by cases v <;> rfl
  rw [mapped] at identified
  rw [bundledDegree_augment,Sum.elim_inr,zero_add,identified]

variable (mask : Fin P.rightFields.length)

private theorem written_degree (v : Site H) :
    boundaryVertexDegree (bundledInput H period mask).graph.val ((occurrenceGraph H).vertexNumber v) =
      (occurrenceGraph H).bundledDegree (bundleCount H period) v :=
  (occurrenceGraph H).bundleDegree_numbered (bundleCount H period) v

private theorem original_degree (v : OldSite H) :
    (original H).degree v = boundaryVertexDegree H.input.graph.val v := by
  rcases v with a | b
  · exact (H.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose H.input.graph.property) a).symm
  · exact (H.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose H.input.graph.property) b).symm

/-- In the bundled annulus input, an old vertex that is not a terminal keeps its original boundary
    degree. -/
theorem writtenDegree_oldPrivate (v : OldSite H) (off : v ∉ Set.range H.ports) :
    boundaryVertexDegree (bundledInput H period mask).graph.val ((occurrenceGraph H).vertexNumber (.inl v)) =
      boundaryVertexDegree H.input.graph.val v := by
  rw [written_degree,added_to_old,original_degree,layerDegreeAt_off H period v off,add_zero]

/-- In the bundled annulus input, the degree of the `i`-th old terminal is its original degree plus
    the degree added by the annulus at the inner vertex `i`. -/
theorem writtenDegree_oldTerminal (i : Fin 4) :
    boundaryVertexDegree (bundledInput H period mask).graph.val
      ((occurrenceGraph H).vertexNumber (.inl (H.ports i))) =
      boundaryVertexDegree H.input.graph.val (H.ports i) + addedDegree period (.inner i) := by
  rw [written_degree,added_to_old,original_degree]
  exact congrArg (_ + ·) (layerDegreeAt_attach H period (.inner i))

/-- In the bundled annulus input, a new annulus vertex has the degree added by the annulus layer at
    that layer vertex. -/
theorem writtenDegree_new (v : NewSite) :
    boundaryVertexDegree (bundledInput H period mask).graph.val ((occurrenceGraph H).vertexNumber (.inr v)) =
      addedDegree period v.layerVertex :=
  (written_degree H period mask (.inr v)).trans (degree_of_new H period v)

end MaskedAnnulusLayer
end SymPlGH.TwoSorted
