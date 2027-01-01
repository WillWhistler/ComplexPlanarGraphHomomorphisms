module

public import PlanarHom.RootedSinglePendant
public import PlanarHom.FixedGadgetNetworkCompiler
public import PlanarHom.RootedCodeSemantics
public import PlanarHom.FixedGadgetNetworkSemantics

/-!
# A costed planar network of pendant edges

The single fixed template is the physical rooted edge with one private leaf.
The compiler accepts a list of vertex occurrences, preserves planarity, and
multiplies the original partition-function summand by one row sum per
occurrence. The compiler and planarity statements do not inspect the weights.
-/

@[expose] public section

namespace PlanarHom.FixedGadgetNetwork
open Complexity
open PairProjectionMachines
set_option backward.isDefEq.respectTransparency false

/-- One shared boundary vertex and one private leaf. -/
def pendantTemplate : Template where
  boundary := 1
  privateCount := 1
  edges := [(0, 1, 0)]
  unaries := []

theorem attachPendantTemplate_eq_rooted
    (g : Complexity.MixedCode) (v : ℕ) :
    attachTemplate pendantTemplate g [v] =
      RootedCodeMachines.attach RootedGraph.singlePendant 0 (v, g) := by
  simp [pendantTemplate, attachTemplate,
      RootedCodeMachines.attach, RootedCodeMachines.newEdges,
      RootedCodeMachines.endpoint, remapEdge, remapVertex,
      RootedGraph.singlePendant]

def pendantNetwork (g : Complexity.MixedCode)
    (vertices : List ℕ) : Network where
  base := g
  gates := vertices.map (fun v => (0, [v]))

theorem compile_pendantNetwork_eq_fold
    (g : Complexity.MixedCode) (vertices : List ℕ) :
    compile [pendantTemplate] (pendantNetwork g vertices) =
      vertices.foldl
        (fun current v => RootedCodeMachines.attach
          RootedGraph.singlePendant 0 (v, current)) g := by
  induction vertices generalizing g with
  | nil => rfl
  | cons v vs ih =>
    change compile [pendantTemplate]
      ⟨compileStep [pendantTemplate] g (0, [v]),
        vs.map (fun u => (0, [u]))⟩ = _
    change compile [pendantTemplate]
      (pendantNetwork (compileStep [pendantTemplate] g (0, [v])) vs) = _
    rw [ih]
    simp only [List.foldl_cons]
    congr 1
    simpa [compileStep, gateTemplate] using
      attachPendantTemplate_eq_rooted g v

theorem compile_pendantNetwork_planar
    (g : Complexity.MixedCode) (vertices : List ℕ)
    (hg : g.PlanarValid 1 0)
    (hvertices : ∀ v ∈ vertices, v < g.vertices) :
    (compile [pendantTemplate] (pendantNetwork g vertices)).PlanarValid 1 0 := by
  rw [compile_pendantNetwork_eq_fold]
  induction vertices generalizing g with
  | nil => simpa using hg
  | cons v vs ih =>
    have hv : v < g.vertices := hvertices v (by simp)
    let next := RootedCodeMachines.attach
      RootedGraph.singlePendant 0 (v, g)
    have hnext : next.PlanarValid 1 0 :=
      RootedCodeMachines.attach_planarValid
        RootedGraph.singlePendant
        RootedGraph.singlePendant_planar 0 g hg
        ⟨v, hv⟩ (by decide)
    have hrest : ∀ u ∈ vs, u < next.vertices := by
      intro u hu
      have hold : u < g.vertices := hvertices u (by simp [hu])
      change u < g.vertices + 1
      omega
    change (vs.foldl
      (fun current u => RootedCodeMachines.attach
        RootedGraph.singlePendant 0 (u, current)) next).PlanarValid 1 0
    exact ih next hnext hrest

theorem fp_pendantNetwork :
    FP (BitEncoding.nat.list.prod MixedCode.encoding)
      networkEncoding
      (fun p : List ℕ × MixedCode => pendantNetwork p.2 p.1) := by
  let nat := BitEncoding.nat
  let singleton : FP nat nat.list (fun v : ℕ => [v]) :=
    ((fp_id nat).pair (fp_const nat nat.list [])).comp
      (ListMutationMachines.fp_cons nat)
  let gate : FP nat gateEncoding (fun v : ℕ => (0, [v])) :=
    (fp_const nat nat 0).pair singleton
  let gates : FP nat.list gateEncoding.list
      (fun vs : List ℕ => vs.map (fun v => (0, [v]))) :=
    ListMapMachines.fp_map nat gateEncoding _ gate
  let pair := (fp_snd nat.list MixedCode.encoding).pair
    ((fp_fst nat.list MixedCode.encoding).comp gates)
  exact pair.transportOutput (fun _ => rfl)

theorem fp_compile_pendantNetwork :
    FP (BitEncoding.nat.list.prod MixedCode.encoding)
      MixedCode.encoding
      (fun p : List ℕ × MixedCode =>
        compile [pendantTemplate] (pendantNetwork p.2 p.1)) :=
  fp_pendantNetwork.comp (fp_compile [pendantTemplate])

theorem pendantTemplate_signature {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Fin 1 → Matrix C C R) (U : Fin 0 → C → R)
    (τ : Fin 1 → C) :
    templateSignature pendantTemplate M U τ =
      ∑ colour : C, M 0 (τ 0) colour := by
  unfold templateSignature
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) C)
  intro η
  have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) =
      Sum.inl (0 : Fin 1) := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) =
      Sum.inr (0 : Fin 1) := by decide
  simp [factor, pendantTemplate, Template.code,
    MixedCode.binaryValue, mergeColor,
    Equiv.funUnique, Equiv.piUnique, h0, h1]

theorem pendantTemplate_valid : pendantTemplate.code.Valid 1 0 := by
  constructor
  · intro e he
    simp only [pendantTemplate, Template.code, List.mem_singleton] at he
    subst e
    decide
  · intro u hu
    simp [pendantTemplate, Template.code] at hu

theorem pendantGate_valid
    (g : MixedCode) (v : ℕ) (hv : v < g.vertices) :
    Gate.Valid [pendantTemplate] g.vertices (0, [v]) := by
  simp [Gate.Valid, gateTemplate, pendantTemplate, hv]

theorem pendantGate_factor {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Fin 1 → Matrix C C R) (U : Fin 0 → C → R)
    (g : MixedCode) (σ : Fin g.vertices → C)
    (v : ℕ) (hv : v < g.vertices) :
    gateFactor [pendantTemplate] M U g.vertices σ (0, [v]) =
      ∑ colour : C, M 0 (σ ⟨v, hv⟩) colour := by
  rw [gateFactor, dite_eq_left (pendantGate_valid g v hv)]
  have hp : [v].length = pendantTemplate.boundary := by simp [pendantTemplate]
  have hr : ∀ w ∈ [v], w < g.vertices := by simpa using hv
  change templateSignature pendantTemplate M U
    (portsColor pendantTemplate [v] hp hr σ) = _
  rw [pendantTemplate_signature]
  rfl

/-- The total row weight allows a list of numbered vertices to be mapped
without storing a separate proof at each occurrence. -/
def pendantRowWeight {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Fin 1 → Matrix C C R) (g : MixedCode)
    (σ : Fin g.vertices → C) (v : ℕ) : R :=
  if h : v < g.vertices then ∑ colour : C, M 0 (σ ⟨v, h⟩) colour else 1

theorem pendantGate_factor_eq_rowWeight {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Fin 1 → Matrix C C R) (U : Fin 0 → C → R)
    (g : MixedCode) (σ : Fin g.vertices → C)
    (v : ℕ) (hv : v < g.vertices) :
    gateFactor [pendantTemplate] M U g.vertices σ (0, [v]) =
      pendantRowWeight M g σ v := by
  rw [pendantGate_factor M U g σ v hv]
  simp [pendantRowWeight, hv]

/-- Attaching one pendant edge for each occurrence in `vertices` multiplies
the original factor by the corresponding row sums after the private leaves
have been summed out. Repeated vertices give repeated row factors. -/
theorem sum_factor_compile_pendant {C R : Type}
    [Fintype C] [CommSemiring R]
    (M : Fin 1 → Matrix C C R) (U : Fin 0 → C → R)
    (g : MixedCode) (vertices : List ℕ)
    (hg : g.Valid 1 0)
    (hv : ∀ v ∈ vertices, v < g.vertices) :
    (∑ σ : Fin (compile [pendantTemplate]
        (pendantNetwork g vertices)).vertices → C,
      factor (compile [pendantTemplate] (pendantNetwork g vertices)) M U σ) =
      ∑ σ : Fin g.vertices → C,
        factor g M U σ * (vertices.map (pendantRowWeight M g σ)).prod := by
  have ht : ∀ t ∈ [pendantTemplate], t.code.Valid 1 0 := by
    intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact pendantTemplate_valid
  have ha : ∀ a ∈ vertices.map (fun v => (0, [v])),
      Gate.Valid [pendantTemplate] g.vertices a := by
    intro a ha
    obtain ⟨v, hmem, rfl⟩ := List.mem_map.mp ha
    exact pendantGate_valid g v (hv v hmem)
  have h := sum_factor_compile [pendantTemplate] ht M U
    g.vertices g (vertices.map (fun v => (0, [v]))) hg le_rfl ha
  change (∑ σ : Fin (compile [pendantTemplate]
      (pendantNetwork g vertices)).vertices → C,
      factor (compile [pendantTemplate] (pendantNetwork g vertices)) M U σ) =
    ∑ σ : Fin g.vertices → C,
      factor g M U σ *
        ((vertices.map (fun v => (0, [v]))).map
          (gateFactor [pendantTemplate] M U g.vertices σ)).prod at h
  rw [h]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro v hmem
  exact pendantGate_factor_eq_rowWeight M U g σ v (hv v hmem)

end PlanarHom.FixedGadgetNetwork
