module

public import PlanarHom.FixedPendantNetwork
public import SymPlGH.Problem.Planar.PlanarHomMixedInverse
public import SymPlGH.Problem.ParallelWordProgram
public import SymPlGH.Problem.Planar.PlanarHomReverseGraphWriter
public import SymPlGH.Problem.Planar.PlanarHomUnderlyingMachine

/-!
# Public planar GH pendant networks

The mixed-code pendant network becomes an official plane graph query for any
list of valid attachment vertices. Its exact value is the original GH sum
with one row-sum factor per listed occurrence. The independent graph-word
writer runs in polynomial time on every encoded list and public input,
including lists that do not name valid attachment vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open PlanarHom.FixedGadgetNetwork

set_option backward.isDefEq.respectTransparency false

/-- The public query obtained by appending one physical leaf per listed
original vertex occurrence. -/
def attachPendantNetwork (input : PlaneGraphInput)
    (vertices : List ℕ)
    (hv : ∀ v ∈ vertices, v < input.val.vertices) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomMixedInput
    ⟨compile [pendantTemplate]
      (pendantNetwork input.val.toPlanarHomMixedCode vertices),
      compile_pendantNetwork_planar _ _
        input.to_planar_hom_mixed_planar_valid hv⟩

/-- The public partition function with all private leaves summed out. -/
theorem value_attachPendantNetwork {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput)
    (vertices : List ℕ)
    (hv : ∀ v ∈ vertices, v < input.val.vertices) :
    value P (attachPendantNetwork input vertices hv) =
      ∑ σ : Fin input.val.vertices → Fin q,
        factor input.val.toPlanarHomMixedCode
          (fun _ : Fin 1 => P.interaction.table)
          (fun u : Fin 0 => Fin.elim0 u) σ *
        (vertices.map (pendantRowWeight
          (fun _ : Fin 1 => P.interaction.table)
          input.val.toPlanarHomMixedCode σ)).prod := by
  let M : Fin 1 → Matrix (Fin q) (Fin q) P.field.K :=
    fun _ => P.interaction.table
  let U : Fin 0 → Fin q → P.field.K := Fin.elim0
  let g := input.val.toPlanarHomMixedCode
  have hg := input.to_planar_hom_mixed_planar_valid
  have hvalid : ∀ v ∈ vertices, v < g.vertices := hv
  let queried : {c : MixedCode // c.PlanarValid 1 0} :=
    ⟨compile [pendantTemplate] (pendantNetwork g vertices),
      compile_pendantNetwork_planar g vertices hg hvalid⟩
  change value P (PlaneGraphInput.ofPlanarHomMixedInput queried) = _
  rw [← planarHomMixed_value_eq_public P queried]
  change (∑ σ : Fin queried.val.vertices → Fin q,
    (∏ v, (1 : P.field.K)) *
      (queried.val.edges.map
        (MixedCode.binaryValue queried.val.vertices 1 M σ)).prod *
      (queried.val.unaries.map
        (MixedCode.unaryValue queried.val.vertices 0 U σ)).prod) = _
  simp only [Finset.prod_const_one, one_mul]
  change (∑ σ : Fin queried.val.vertices → Fin q,
    factor queried.val M U σ) = _
  exact sum_factor_compile_pendant M U g vertices hg.1 hvalid

/-- The graph code printed by the costed pendant-network compiler. -/
def pendantNetworkPublicCode (pair : List ℕ × PlaneGraphInput) : PlanarCounting.Statement.GraphCode :=
  PlanarCounting.Statement.GraphCode.ofPlanarHomCode
    ((compile [pendantTemplate]
      (pendantNetwork pair.2.val.toPlanarHomMixedCode pair.1)).underlying)

/-- The raw output of the network compiler is the public query's graph code
whenever the listed attachment sites are original vertices. -/
theorem pendantNetworkPublicCode_eq_attach
    (input : PlaneGraphInput) (vertices : List ℕ)
    (hv : ∀ v ∈ vertices, v < input.val.vertices) :
    pendantNetworkPublicCode (vertices, input) =
      (attachPendantNetwork input vertices hv).val := rfl

/-- A standard polynomial-time writer for the literal public graph word of
the pendant network; no validity decision is needed to run the machine. -/
theorem pendantNetworkPublicCode_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (BitEncoding.nat.list.prod publicInputBits).encode
      encodeGraphCode pendantNetworkPublicCode) := by
  let I := BitEncoding.nat.list.prod publicInputBits
  have hvertices : FP I BitEncoding.nat.list Prod.fst :=
    PairProjectionMachines.fp_fst _ _
  have hinput : FP I publicInputBits Prod.snd :=
    PairProjectionMachines.fp_snd _ _
  have hsource : FP I
      (BitEncoding.nat.list.prod MixedCode.encoding)
      (fun pair : List ℕ × PlaneGraphInput =>
        (pair.1, pair.2.val.toPlanarHomMixedCode)) :=
    (hvertices.pair (hinput.comp PlanarCounting.Statement.fp_publicToMixedCode)).congr
      (fun _ => rfl)
  have hcompiled : FP I MixedCode.encoding
      (fun pair : List ℕ × PlaneGraphInput =>
        compile [pendantTemplate]
          (pendantNetwork pair.2.val.toPlanarHomMixedCode pair.1)) :=
    hsource.comp fp_compile_pendantNetwork
  have hraw : FP I PlanarHom.Complexity.GraphCode.encoding
      (fun pair : List ℕ × PlaneGraphInput =>
        (compile [pendantTemplate]
          (pendantNetwork pair.2.val.toPlanarHomMixedCode pair.1)).underlying) :=
    hcompiled.comp MixedCode.fp_underlying
  have hword :=
    SymPlGH.Complexity.TM2OutputSize.comp_polytime_witnesses
      hraw PlanarCounting.Statement.planarHomGraph_to_public_polytime
  exact hword

end SymPlGH.GHStatement
