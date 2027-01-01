module

public import PlanarHom.FisherRootedFamily
public import PlanarHom.RootedConditionalSemantics
public import SymPlGH.Problem.BoundaryGraphValue

/-!
# Weighted sums after rooted attachment

The host assignment fixes each attached root colour. All other
vertices of the attached copies are summed independently, with
their own vertex fields and with every edge occurrence retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E Sites C K Port : Type}
  [Fintype V] [Fintype E] [Fintype C] [Fintype Port] [CommSemiring K]

/-- A finite weighted graph sum with named pinned vertices. -/
def weightedPinnedGraphValue (G : MultiGraph V E) (kernel : C → C → K)
    (field : V → C → K) (ports : Port → V) (pins : Port → C) : K :=
  ∑ a : V → C,
    (∏ i, if a (ports i) = pins i then (1 : K) else 0) *
      (∏ v, field v (a v)) *
      ∏ e, kernel (a (G.src e)) (a (G.dst e))

/-- A rooted sum leaves out local marks at the root and fixes its
colour. Every private vertex retains its own field. -/
def rootedWeightedValue {W F : Type} [Fintype W] [Fintype F]
    (H : RootedGraph W F) (kernel : C → C → K) (field : W → C → K) (root : C) : K :=
  ∑ a : W → C, (∏ w, field w (a w)) *
    ∏ f, kernel
      (Sum.elim (fun _ => root) a (H.src f))
      (Sum.elim (fun _ => root) a (H.dst f))

omit [Fintype V] [Fintype E] [Fintype C] [Fintype Port] [CommSemiring K] in
private def attachmentAssignments {W : Sites → Type} :
    (V ⊕ Sigma W → C) ≃ ((V → C) × (∀ i, W i → C)) :=
  (Equiv.sumArrowEquivProdArrow V (Sigma W) C).trans
    ((Equiv.refl (V → C)).prodCongr (Equiv.piCurry (fun _ _ => C)))

omit [Fintype V] [Fintype C] in
private theorem attachmentAssignments_symm {W : Sites → Type}
    (old : V → C) (added : ∀ i, W i → C) :
    (attachmentAssignments.symm (old,added) : V ⊕ Sigma W → C) =
      Sum.elim old (Sigma.uncurry added) := rfl

variable {W F : Sites → Type} [Fintype Sites] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)]

/-- Integrate the private vertices of every rooted copy at its old
host colour. This identity has no planarity or nonzero hypothesis. -/
theorem weightedPinnedGraphValue_attachFamily (G : MultiGraph V E) (root : Sites → V)
    (H : ∀ i, RootedGraph (W i) (F i)) (kernel : C → C → K) (field : V → C → K)
    (privateField : ∀ i, W i → C → K)
    (ports : Port → V) (pins : Port → C) :
    weightedPinnedGraphValue (G.attachFamily root H) kernel
      (Sum.elim field (fun place => privateField place.1 place.2)) (Sum.inl ∘ ports) pins =
      ∑ a : V → C,
        ((∏ i, if a (ports i) = pins i then (1 : K) else 0) *
          (∏ v, field v (a v)) * ∏ e, kernel (a (G.src e)) (a (G.dst e))) *
            ∏ i, rootedWeightedValue (H i) kernel (privateField i) (a (root i)) := by
  let host (a : V → C) :=
    (∏ i, if a (ports i) = pins i then (1 : K) else 0) * (∏ v, field v (a v)) *
      ∏ e, kernel (a (G.src e)) (a (G.dst e))
  let attachWeight (a : V → C) (i : Sites) (b : W i → C) :=
    (∏ w, privateField i w (b w)) *
      ∏ f, kernel (Sum.elim (fun _ => a (root i)) b ((H i).src f))
        (Sum.elim (fun _ => a (root i)) b ((H i).dst f))
  unfold weightedPinnedGraphValue
  calc
    _ = ∑ p : (V → C) × (∀ i, W i → C), host p.1 * ∏ i, attachWeight p.1 i (p.2 i) := by
      refine Finset.sum_equiv (attachmentAssignments (W := W)) (fun _ => by simp only [Finset.mem_univ]) ?_
      intro a _
      obtain ⟨⟨old,added⟩,rfl⟩ := (attachmentAssignments (W := W)).symm.surjective a
      rw [Equiv.apply_symm_apply,attachmentAssignments_symm]
      have reads (i : Sites) (v : PUnit.{1} ⊕ W i) :
          Sum.elim old (Sigma.uncurry added) (attachFamilyVertex root i v) =
            Sum.elim (fun _ => old (root i)) (added i) v := by
        cases v <;> rfl
      simp only [Function.comp_apply,Fintype.prod_sum_type,Fintype.prod_sigma,
        Finset.prod_mul_distrib,Sum.elim_inl,Sum.elim_inr,Sigma.uncurry,
        attachFamily,reads,host,attachWeight]
      ac_rfl
    _ = ∑ a : V → C, ∑ b : ∀ i, W i → C, host a * ∏ i, attachWeight a i (b i) :=
      Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
      congr 1
      exact (Fintype.prod_sum (attachWeight a)).symm

omit [Fintype Sites] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)] in
/-- If each host vertex receives a number of identical copies,
their local value enters as that power of the rooted sum. -/
theorem weightedPinnedGraphValue_attachCopies
    {W' F' : V → Type} [∀ v, Fintype (W' v)] [∀ v, Fintype (F' v)]
    (G : MultiGraph V E) (copies : V → ℕ) (H : ∀ v, RootedGraph (W' v) (F' v))
    (kernel : C → C → K) (field : V → C → K) (privateField : ∀ v, W' v → C → K)
    (ports : Port → V) (pins : Port → C) :
    weightedPinnedGraphValue
        (G.attachFamily (fun i : Σ v, Fin (copies v) => i.1) (fun i => H i.1))
        kernel (Sum.elim field (fun place => privateField place.1.1 place.2))
        (Sum.inl ∘ ports) pins =
      weightedPinnedGraphValue G kernel
        (fun v c => field v c * rootedWeightedValue (H v) kernel (privateField v) c ^ copies v)
        ports pins := by
  classical
  rw [weightedPinnedGraphValue_attachFamily (W := fun (i : Σ v, Fin (copies v)) => W' i.1)
    (F := fun (i : Σ v, Fin (copies v)) => F' i.1) G
    (fun i => i.1) (fun i => H i.1) kernel field (fun i => privateField i.1) ports pins]
  unfold weightedPinnedGraphValue
  simp only [Fintype.prod_sigma,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have powers : (∏ v : V, ∏ _ : Fin (copies v), rootedWeightedValue (H v) kernel (privateField v) (a v)) =
      ∏ v : V, rootedWeightedValue (H v) kernel (privateField v) (a v) ^ copies v := by
    apply Finset.prod_congr rfl
    intro v _
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [powers]
  ac_rfl

omit [Fintype V] [Fintype E] [Fintype Port] [Fintype Sites] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)] in
/-- A single root pin leaves its own factor outside the private
rooted sum. -/
theorem weightedPinnedGraphValue_atRoot
    {W' F' : Type} [Fintype W'] [Fintype F']
    (H : RootedGraph W' F') (kernel : C → C → K)
    (atRoot : C → K) (atPrivate : W' → C → K) (rootColour : C) :
    weightedPinnedGraphValue H kernel (Sum.elim (fun _ => atRoot) atPrivate)
        (fun _ : Fin 1 => .inl PUnit.unit) (fun _ => rootColour) =
      atRoot rootColour * rootedWeightedValue H kernel atPrivate rootColour := by
  classical
  unfold weightedPinnedGraphValue
  rw [PlanarHom.RootedGraph.sum_root_assignments]
  let term (x : C) := atRoot x * rootedWeightedValue H kernel atPrivate x
  calc
    _ = ∑ x : C, if x = rootColour then term x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases same : x = rootColour
      · rw [ite_eq_left same]
        unfold term rootedWeightedValue
        simp only [RootedGraph.extend,Fintype.prod_sum_type,
          Fintype.prod_unique,Sum.elim_inl,Sum.elim_inr,same,ite_true,one_mul,
          Finset.mul_sum,mul_assoc]
      · simp [RootedGraph.extend,same]
    _ = _ := by rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ rootColour)]

omit [Fintype Sites] [∀ i, Fintype (W i)] [∀ i, Fintype (F i)] in
/-- Renumbering all vertices and edges keeps the exact weighted
pinned value. -/
theorem weightedPinnedGraphValue_reindex
    {V' E' : Type} [Fintype V'] [Fintype E']
    {G : MultiGraph V E} {G' : MultiGraph V' E'} (e : IncidenceEquiv G G')
    (kernel : C → C → K) (field : V → C → K) (ports : Port → V) (pins : Port → C) :
    weightedPinnedGraphValue G kernel field ports pins =
      weightedPinnedGraphValue G' kernel (field ∘ e.vertex.symm) (e.vertex ∘ ports) pins := by
  let renumber := e.vertex.arrowCongr (Equiv.refl C)
  unfold weightedPinnedGraphValue
  refine Finset.sum_equiv renumber (fun _ => by simp only [Finset.mem_univ]) ?_
  intro a _
  have read (v : V) : renumber a (e.vertex v) = a v := by
    change a (e.vertex.symm (e.vertex v)) = a v
    rw [Equiv.symm_apply_apply]
  simp only [Function.comp_apply,read]
  congr 1
  · congr 1
    apply Fintype.prod_equiv e.vertex
    intro v
    rw [Equiv.symm_apply_apply,read]
  · apply Fintype.prod_equiv e.edge
    intro f
    rw [e.src_eq,e.dst_eq,read,read]

end SymPlGH
