/-
Adapted from `planar-homomorphisms-lean/PlanarHom/TypedGadgetAppendReduction.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/
module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.TypedGadgetAppendReduction

/-! Certified substitution of typed planar edge templates. The query writer
pays for its graph word and preserves the exact old domain policy. -/

@[expose] public section

noncomputable section
namespace PlanarHom.TypedGadgetAppend
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.FixedGadgetNetwork
open PlanarHom.EdgeSubstitution
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
variable {C K : Type} [Fintype C] [Field K] [Algebra ℚ K]
variable {dimension bt ut dt : ℕ}

/-- Substitute a finite family of typed planar edge templates while
preserving old unary companions and intrinsic domain metadata. -/
def familyStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (ts : List Template)
    (M : Fin bt → Matrix C C K)
    (U : Fin ut → C → K)
    (D : Fin dt → Set C)
    (B : Fin bt → Fin dt → Fin dt → Prop)
    (T : Fin ut → Fin dt → Prop)
    (BT : Fin ts.length → Fin dt → Fin dt → Prop)
    (fallback : Fin dt)
    (ht : ∀ t ∈ ts, t.code.Valid bt (ut + dt))
    (hb : ∀ t (h : t ∈ ts), t.boundary = 2)
    (hp : ∀ t (h : t ∈ ts),
      TwoTerminal.PlanarEdgeGadget (t.edgeGadget (hb t h) (ht t h)))
    (hfamily : FamilyTyping (ut:=ut) ts B BT) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph BT T))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // EncodedGraph BT T g} =>
        totalEvaluation (interactions ts M (extendedUnaries U D))
          (extendedUnaries U D) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  let queries : MixedCode → List MixedCode := fun g => [substitute ts g]
  let hqueries : FP encoding encoding.list queries :=
    ((fp_substitute ts).pair (fp_const encoding encoding.list [])).comp
      (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrecover : FP (encoding.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis)
      (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (EncodedGraph BT T) (EncodedGraph B T)
    (totalEvaluation (interactions ts M (extendedUnaries U D))
      (extendedUnaries U D) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U D) (fun _ => 1))
    queries (fun _ answers => answers.sum) hqueries hrecover
  · intro g hg query hq
    obtain rfl := List.mem_singleton.mp hq
    exact substitute_encodedGraph ts B T BT fallback ht hb hp hfamily hg
  · intro g hg
    simp only [queries, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U D) (fun _ => 1)
      (substitute ts g)
      (substitute_valid ts ht hb g (hg.planarValid BT T).1)]
    rw [totalEvaluation_valid
      (interactions ts M (extendedUnaries U D))
      (extendedUnaries U D) (fun _ => 1) g (hg.planarValid BT T).1]
    exact evaluate_substitute ts ht hb g (hg.planarValid BT T).1 M
      (extendedUnaries U D)

end PlanarHom.TypedGadgetAppend
