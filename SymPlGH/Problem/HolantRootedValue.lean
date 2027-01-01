module

public import SymPlGH.Problem.HolantRootNetwork
public import SymPlGH.Problem.HolantDrawnValue
public import SymPlGH.Problem.Ising.IsingAmbientBlocks
public import PlanarHom.FixedGadgetNetworkSemantics

/-!
# The rooted value of the gate network with a free root

Pinning a base vertex of a gate network is a unary at that vertex
(`sum_pinned_compile`): the rooted sum over the compiled code is the rooted
sum over the base colours of the base weight times the gate factors. The rim
of a drawing contributes the product of its edge tables at the ports
(`boundaryGraphValue_rim`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.HolantNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork SymPlGH.OrderedGateFamily SymPlGH.Statement Fisher SymPlGH.IsingAmbient
open scoped Classical BigOperators

/-- **The rim contributes its edge tables at the ports.** -/
theorem boundaryGraphValue_rim {C K : Type} [Fintype C] [CommSemiring K] {n : ℕ} {V E : Type}
    [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (W : E → Matrix C C K)
    (B : Matrix C C K) (pins : Fin n → C) :
    SymPlGH.boundaryGraphValue (rimGraph G) (Sum.elim W fun _ => B) (fun _ => 1) pins =
      (∏ i : Fin (n - 1), B (pins (pathSource i)) (pins (pathTarget i))) *
        SymPlGH.boundaryGraphValue G W (fun _ => 1) pins := by
  unfold SymPlGH.boundaryGraphValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro colour _
  rw [Fintype.prod_sum_type]
  simp only [Finset.prod_const_one, one_mul, rimGraph, rimUpTo, Sum.elim_inl, Sum.elim_inr]
  rw [mul_comm]

/-- A compiled network keeps the unaries of its base when its templates have none. -/
theorem compile_unaries (ts : List Template) (hts : ∀ t ∈ ts, t.unaries = []) (g : MixedCode)
    (as : List Gate) (has : ∀ a ∈ as, a.1 < ts.length) :
    (compile ts ⟨g, as⟩).unaries = g.unaries := by
  induction as generalizing g with
  | nil => rfl
  | cons a as ih =>
    change (compile ts ⟨compileStep ts g a, as⟩).unaries = _
    rw [ih _ (fun b hb => has b (List.mem_cons_of_mem _ hb))]
    simp [compileStep, attachTemplate, hts _ (gateTemplate_mem (has a List.mem_cons_self))]

/-- A gate of a template without unaries does not read the unary tables. -/
theorem gateFactor_unaries {C R : Type} [Fintype C] [CommSemiring R] {bt ut : ℕ} (ts : List Template)
    (hts : ∀ t ∈ ts, t.unaries = []) (M : Fin bt → Matrix C C R) (U : Fin ut → C → R) (shared : ℕ)
    (σ : Fin shared → C) (a : Gate) :
    gateFactor ts M U shared σ a = gateFactor ts M Fin.elim0 shared σ a := by
  unfold gateFactor
  split_ifs with h
  · unfold templateSignature
    apply Finset.sum_congr rfl
    intro η _
    simp [factor, Template.code, hts _ (gateTemplate_mem h.1)]
  · rfl

/-- Compiling a code with unaries keeps the unaries and compiles the vertices and edges as without
    them. -/
theorem compile_with_unaries (ts : List Template) (hts : ∀ t ∈ ts, t.unaries = []) (base : MixedCode)
    (gates : List Gate) (has : ∀ a ∈ gates, a.1 < ts.length) (us : List (ℕ × ℕ)) :
    compile ts ⟨⟨base.vertices, base.edges, us⟩, gates⟩ =
      ⟨(compile ts ⟨base, gates⟩).vertices, (compile ts ⟨base, gates⟩).edges, us⟩ := by
  have hv : (compile ts ⟨⟨base.vertices, base.edges, us⟩, gates⟩).vertices = (compile ts ⟨base, gates⟩).vertices := by
    rw [compile_vertices, compile_vertices]
  have he : (compile ts ⟨⟨base.vertices, base.edges, us⟩, gates⟩).edges = (compile ts ⟨base, gates⟩).edges := by
    rw [SymPlGH.OrderedGateFamily.compile_edges_eq, SymPlGH.OrderedGateFamily.compile_edges_eq]
  have hu := compile_unaries ts hts ⟨base.vertices, base.edges, us⟩ gates has
  cases h : compile ts ⟨⟨base.vertices, base.edges, us⟩, gates⟩
  rw [h] at hv he hu
  simp_all

/-- **Pinning a base vertex of a compiled network.** -/
theorem sum_pinned_compile {C R : Type} [Fintype C] [CommSemiring R] {bt : ℕ} (ts : List Template)
    (htsV : ∀ t ∈ ts, t.code.Valid bt 1) (htsU : ∀ t ∈ ts, t.unaries = []) (M : Fin bt → Matrix C C R)
    (base : MixedCode) (gates : List Gate) (hbase : base.Valid bt 0)
    (hgates : ∀ a ∈ gates, a.Valid ts base.vertices) (v0 : ℕ) (hv0 : v0 < base.vertices) (c0 : C) :
    (∑ σ : Fin (compile ts ⟨base, gates⟩).vertices → C,
        if σ ⟨v0, by rw [compile_vertices]; omega⟩ = c0 then
          binaryWeight (compile ts ⟨base, gates⟩) M σ else 0) =
      ∑ σ : Fin base.vertices → C, if σ ⟨v0, hv0⟩ = c0 then
        binaryWeight base M σ * (gates.map (gateFactor ts M Fin.elim0 base.vertices σ)).prod else 0 := by
  let U : Fin 1 → C → R := fun _ x => if x = c0 then 1 else 0
  let base' : MixedCode := ⟨base.vertices, base.edges, [(v0, 0)]⟩
  have hbase' : base'.Valid bt 1 := ⟨hbase.1, by simp [base', hv0]⟩
  have key := sum_factor_compile ts htsV M U base.vertices base' gates hbase' le_rfl hgates
  rw [compile_with_unaries ts htsU base gates (fun a ha => (hgates a ha).1) _] at key
  simp only [restrictColor_refl] at key
  have lhs : ∀ σ : Fin (compile ts ⟨base, gates⟩).vertices → C,
      factor ⟨(compile ts ⟨base, gates⟩).vertices, (compile ts ⟨base, gates⟩).edges, [(v0, 0)]⟩ M U σ =
        if σ ⟨v0, by rw [compile_vertices]; omega⟩ = c0 then binaryWeight (compile ts ⟨base, gates⟩) M σ else 0 := by
    intro σ
    have hlt : v0 < (compile ts ⟨base, gates⟩).vertices := by rw [compile_vertices]; omega
    simp only [factor, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, unaryValue,
      hlt, Nat.zero_lt_one, and_self, ↓reduceDIte, U, binaryWeight]
    split_ifs <;> simp
  have rhs : ∀ σ : Fin base.vertices → C,
      factor base' M U σ * (gates.map (gateFactor ts M U base.vertices σ)).prod =
        if σ ⟨v0, hv0⟩ = c0 then
          binaryWeight base M σ * (gates.map (gateFactor ts M Fin.elim0 base.vertices σ)).prod else 0 := by
    intro σ
    have hg : gates.map (gateFactor ts M U base.vertices σ) = gates.map (gateFactor ts M Fin.elim0 base.vertices σ) :=
      List.map_congr_left fun a _ => gateFactor_unaries ts htsU M U _ σ a
    rw [hg]
    simp only [factor, base', List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, unaryValue,
      hv0, Nat.zero_lt_one, and_self, ↓reduceDIte, U, binaryWeight]
    split_ifs <;> simp
  simp only [lhs, rhs] at key
  exact key

end SymPlGH.HolantNetwork
