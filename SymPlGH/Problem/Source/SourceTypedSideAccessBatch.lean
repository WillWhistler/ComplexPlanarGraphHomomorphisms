module

public import SymPlGH.Reduction.SourceCertifiedBatchFiniteQuery
public import PlanarHom.TypedSideSourceAccess

/-!
# Costed access to a selected same-side matrix family

For each original selected binary label, the source relabels a planar
ordinary graph and writes the intrinsic side tag at every vertex. The
source's physical writer preserves the typed policy and planar promise;
the exact evaluation theorem recovers the selected matrix language.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.TypedSideSourceAccess
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext
open PlanarHom.Complexity.PairProjectionMachines
open PlanarHom.FiniteLabelLookupMachines
open SymPlGH.Reduction.Exact
variable {x y n bt ut dimension : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K]

/-- The selected same-side matrix language reduces by one certified query
to the retained typed source context, with its original finite labels. -/
def structuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin bt → Matrix (Fin (x+y)) (Fin (x+y)) K)
    (U : Fin ut → Fin (x+y) → K)
    (B : Fin bt → Fin 2 → Fin 2 → Prop)
    (T : Fin ut → Fin 2 → Prop)
    (index : Fin n → Fin bt) (hXX : ∀ l, B (index l) 0 0) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding
      (numberFieldEncoding basis).toFinEncoding
      (fun g : {g : MixedCode // PlanarValid n 0 g} =>
        totalEvaluation
          (fun l i j => M (index l) (Fin.castAdd y i) (Fin.castAdd y j))
          (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U (domains x y)) (fun _ => 1) g.val) := by
  let hqueries : FP encoding encoding.list
      (fun g => [prepare index ut g]) := by
    exact (fp_prepare index ut).pair
      (fp_const encoding encoding.list []) |>.comp
        (PlanarHom.ListMutationMachines.fp_cons encoding)
  let hrecover : FP (encoding.prod (numberFieldEncoding basis).list)
      (numberFieldEncoding basis)
      (fun pair : MixedCode × List K => pair.2.sum) := by
    exact (fp_snd encoding (numberFieldEncoding basis).list).comp
      (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  apply sourceCertifiedBatchFiniteQuery
    encoding encoding (numberFieldEncoding basis) (numberFieldEncoding basis)
    (PlanarValid n 0) (EncodedGraph B T)
    (totalEvaluation
      (fun l i j => M (index l) (Fin.castAdd y i) (Fin.castAdd y j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (totalEvaluation M (extendedUnaries U (domains x y)) (fun _ => 1))
    (fun g => [prepare index ut g]) (fun _ answers => answers.sum)
  · exact hqueries
  · exact hrecover
  · intro g hg query hq
    obtain rfl := List.mem_singleton.mp hq
    exact prepare_typed index B T hXX g hg
  · intro g hg
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [totalEvaluation_valid M (extendedUnaries U (domains x y)) (fun _ => 1)
      _ ((prepare_typed index B T hXX g hg).planarValid B T).1]
    simp only [prepare_eq_withDomains]
    have hr := relabelBinary_valid (finTable index) hg.1 (lookup_finTable_lt index)
    rw [evaluate_const_domains _ hr M U]
    rw [totalEvaluation_valid
      (fun l i j => M (index l) (Fin.castAdd y i) (Fin.castAdd y j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1) g hg.1]
    exact evaluate_relabelBinary g hg.1 index
      (fun l i j => M l (Fin.castAdd y i) (Fin.castAdd y j))
      (fun l : Fin 0 => l.elim0) (fun _ => 1)
end PlanarHom.TypedSideSourceAccess
