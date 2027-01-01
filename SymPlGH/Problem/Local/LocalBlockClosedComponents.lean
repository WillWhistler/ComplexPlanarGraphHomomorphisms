module

public import SymPlGH.Problem.AttachedLocalBlockFrame
public import PlanarHom.IncidenceEmbedding

/-!
# Closed components in the ordered local block calculus

A component without an exposed terminal contributes one scalar.
Removing all such components leaves the original ordered ports
and the same incidence degree at every retained vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH PlanarHom PlanarHom.MultiGraph SymPlGH
open scoped Classical BigOperators

/-- The full ordered local calculus includes components that have
no exposed terminal. -/
def localBlockTensors {C K : Type} [Fintype C] [Field K] {n : ℕ}
    (M : C → C → K) (index : ℕ) (word : Fin n → Bool) : Set ((Fin n → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
      (G : MultiGraph (Fin n ⊕ V) E)
      (_ : Nonempty (OrderedPortDrawing G Function.Embedding.inl))
      (side : Fin n ⊕ V → Bool),
    (∀ i : Fin n, side (.inl i) = word i) ∧
    (∀ e, side (G.src e) = false) ∧ (∀ e, side (G.dst e) = true) ∧
    (∀ v : V, index ∣ G.degree (.inr v)) ∧
    f = weightedPinnedGraphValue G M (fun _ _ => 1) Sum.inl}

set_option Elab.async false in
/-- Restriction keeps the old drawing, the original port numbers
and all the edge occurrences incident to a retained vertex. -/
theorem exists_anchoredLocalBlockTensor_of_local
    {C K : Type} [Fintype C] [Field K] {n : ℕ} (M : C → C → K)
    (index : ℕ) (word : Fin n → Bool) {f : (Fin n → C) → K}
    (localTensor : f ∈ localBlockTensors M index word) :
    ∃ (inner : (Fin n → C) → K) (scale : K),
      inner ∈ anchoredLocalBlockTensors M index word ∧ f = scale • inner := by
  obtain ⟨V,E,_,_,G,⟨D⟩,side,atPort,source,target,degree,rfl⟩ := localTensor
  let step := (⟨G.src,G.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ V) E).EdgeStep
  let reachable (u : Fin n ⊕ V) := ∃ i : Fin n, Relation.ReflTransGen step u (.inl i)
  have reachesOfStep {u v : Fin n ⊕ V} (s : step u v) (seen : reachable v) : reachable u := by
    obtain ⟨i,walk⟩ := seen
    exact ⟨i, (Relation.ReflTransGen.single s).trans walk⟩
  have ends (e : E) : reachable (G.src e) ↔ reachable (G.dst e) :=
    ⟨reachesOfStep ⟨e,Or.inr ⟨rfl,rfl⟩⟩, reachesOfStep ⟨e,Or.inl ⟨rfl,rfl⟩⟩⟩
  let U := {v : V // reachable (.inr v)}
  let W := {v : V // ¬ reachable (.inr v)}
  let : DecidableEq U := fun a b => Classical.propDecidable (a = b)
  let H := {e : E // reachable (G.src e)}
  let J := {e : E // ¬ reachable (G.src e)}
  let kept : ∀ v : Fin n ⊕ V, reachable v → Fin n ⊕ U
    | .inl i,_ => .inl i
    | .inr v,h => .inr ⟨v,h⟩
  let omitted : ∀ v : Fin n ⊕ V, ¬ reachable v → W
    | .inl i,h => (h ⟨i,.refl⟩).elim
    | .inr v,h => ⟨v,h⟩
  let lift : (Fin n ⊕ U) ↪ (Fin n ⊕ V) := (Equiv.refl _).toEmbedding.sumMap
    ⟨Subtype.val,Subtype.val_injective⟩
  have keepRead (v) (h : reachable v) : lift (kept v h) = v := by cases v <;> rfl
  have chosen (v : Fin n ⊕ U) : reachable (lift v) := by
    cases v with
    | inl i => exact ⟨i,.refl⟩
    | inr x => exact x.property
  let G' : MultiGraph (Fin n ⊕ U) H := {
    src e := kept (G.src e.val) e.property
    dst e := kept (G.dst e.val) ((ends e.val).mp e.property) }
  let embed : IncidenceEmbedding G' G := {
    vertex := lift
    edge := ⟨Subtype.val,Subtype.val_injective⟩
    src_eq e := (keepRead _ e.property).symm
    dst_eq e := (keepRead _ ((ends e.val).mp e.property)).symm }
  let drawing : OrderedPortDrawing G' Function.Embedding.inl := {
    drawing := D.drawing.pullback embed
    nonnegative v := D.nonnegative (lift v)
    curves e t h := D.curves e.val t h
    axis := D.axis
    order := D.order }
  have source_read (e : H) : lift (G'.src e) = G.src e.val := (embed.src_eq e).symm
  have targetRead (e : H) : lift (G'.dst e) = G.dst e.val := (embed.dst_eq e).symm
  have oldDegree (v : Fin n ⊕ U) : G'.degree v = G.degree (lift v) := by
    let : DecidableEq (Fin n ⊕ V) := fun a b => Classical.propDecidable (a = b)
    have endCount (edge : E → Fin n ⊕ V) :
        (∀ e, edge e = lift v → reachable (G.src e)) →
        (∑ e : H, if edge e.val = lift v then 1 else 0) =
          ∑ e : E, if edge e = lift v then 1 else 0 := by
      intro keeps
      have all := Fintype.sum_subtype_add_sum_subtype (fun e => reachable (G.src e))
        (fun e => if edge e = lift v then (1 : ℕ) else 0)
      have discarded : (∑ e : J, if edge e.val = lift v then (1 : ℕ) else 0) = 0 :=
        Finset.sum_eq_zero fun e _ => ite_eq_right (fun h => e.property (keeps e.val h))
      rw [discarded,add_zero] at all
      exact all
    unfold MultiGraph.degree
    simp only [Finset.card_filter,← lift.injective.eq_iff,source_read,targetRead]
    exact congrArg₂ (· + ·)
      (endCount G.src (fun e h => h ▸ chosen v))
      (endCount G.dst (fun e h => (ends e).mpr (h ▸ chosen v)))
  let step' := (⟨G'.src,G'.dst⟩ : PlanarCounting.Statement.MultiGraph (Fin n ⊕ U) H).EdgeStep
  have liftStep {u v : Fin n ⊕ V} (edge : step u v) (hu : reachable u) (hv : reachable v) :
      step' (kept u hu) (kept v hv) := by
    rcases edge with ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨⟨e,hu⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨⟨e,hv⟩,Or.inr ⟨rfl,rfl⟩⟩
  have liftWalk {u v : Fin n ⊕ V} (walk : Relation.ReflTransGen step u v) :
      ∀ (hu : reachable u) (hv : reachable v),
        Relation.ReflTransGen step' (kept u hu) (kept v hv) := by
    induction walk with
    | refl => intro hu hv; exact .refl
    | tail walk edge ih =>
        intro hu hv
        have hm := reachesOfStep edge hv
        exact (ih hu hm).tail (liftStep edge hm hv)
  let inner (pins : Fin n → C) := weightedPinnedGraphValue G' M (fun _ _ => 1) Sum.inl pins
  let dropped (a : W → C) := ∏ e : J,
    M (a (omitted (G.src e.val) e.property))
      (a (omitted (G.dst e.val) (fun h => e.property ((ends e.val).mpr h))))
  refine ⟨inner,∑ a, dropped a,?_,?_⟩
  · refine ⟨U,H,inferInstance,inferInstance,G',⟨drawing⟩,side ∘ lift,atPort,
      fun e => ?_,fun e => ?_,fun v => ?_,fun v => ?_,rfl⟩
    · rw [Function.comp_apply,← embed.src_eq]
      exact source e.val
    · rw [Function.comp_apply,← embed.dst_eq]
      exact target e.val
    · rw [oldDegree]
      exact degree v.val
    · obtain ⟨i,walk⟩ := v.property
      exact ⟨i,liftWalk walk v.property ⟨i,.refl⟩⟩
  · funext pins
    change weightedPinnedGraphValue G M (fun _ _ => 1) Sum.inl pins =
      (∑ a, dropped a) * weightedPinnedGraphValue G' M (fun _ _ => 1) Sum.inl pins
    rw [weightedPinnedGraphValue_inl,weightedPinnedGraphValue_inl]
    simp only [Finset.prod_const_one,one_mul]
    let cutoff := Equiv.sumCompl (fun v : V => reachable (.inr v))
    let assign := (cutoff.arrowCongr (Equiv.refl C)).symm.trans (Equiv.sumArrowEquivProdArrow U W C)
    let activeTerm (a : U → C) := ∏ e : H,
      M (Sum.elim pins a (G'.src e)) (Sum.elim pins a (G'.dst e))
    change _ = (∑ a, dropped a) * (∑ a, activeTerm a)
    calc
      _ = ∑ a : (U → C) × (W → C), activeTerm a.1 * dropped a.2 := by
        apply Fintype.sum_equiv assign
        intro a
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun e => reachable (G.src e))]
        have readKept (v) (h : reachable v) : Sum.elim pins a v = Sum.elim pins (assign a).1 (kept v h) := by
          cases v <;> rfl
        have readOmitted (v) (h : ¬ reachable v) : Sum.elim pins a v = (assign a).2 (omitted v h) := by
          cases v with
          | inl i => exact (h ⟨i,.refl⟩).elim
          | inr v => rfl
        apply congrArg₂ (· * ·)
        · apply Finset.prod_congr rfl
          intro e _
          exact congrArg₂ M (readKept _ e.property) (readKept _ ((ends e.val).mp e.property))
        · apply Finset.prod_congr rfl
          intro e _
          exact congrArg₂ M (readOmitted _ e.property)
            (readOmitted _ (fun h => e.property ((ends e.val).mpr h)))
      _ = _ := by
        rw [Fintype.sum_prod_type,mul_comm,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]

/-- The actual anchored strip read suffices for every local graph
at the same index and ordered boundary, including zero tensors. -/
theorem finite_localBlockRays_of_finite_anchored
    {C K : Type} [Fintype C] [Field K] {n : ℕ} (M : C → C → K) (index : ℕ)
    (word : Fin n → Bool)
    (finite : (projectiveRay K '' anchoredLocalBlockTensors M index word).Finite) :
    (projectiveRay K '' localBlockTensors M index word).Finite := by
  apply (finite.insert ⊥).subset
  rintro _ ⟨f,inLocal,rfl⟩
  obtain ⟨inner,scale,anchored,rfl⟩ := exists_anchoredLocalBlockTensor_of_local M index word inLocal
  by_cases live : scale = 0
  · rw [live,zero_smul,projectiveRay_zero]
    exact Set.mem_insert _ _
  · rw [projectiveRay_smul_nonzero K scale live]
    exact Set.mem_insert_of_mem _ ⟨inner,anchored,rfl⟩

end SymPlGH.TwoSorted
