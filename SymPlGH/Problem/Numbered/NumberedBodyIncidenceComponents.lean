module

public import SymPlGH.Problem.Numbered.NumberedBodyComponentKeys
public import SymPlGH.Problem.Numbered.NumberedComponentBlockSchedule
public import SymPlGH.Source.NamedEdgeForest
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# Compile component keys and cuts from original body incidence

The body carries its selected half-edge endpoints and the interior
tail number of each directed rim flag. The component machine only
uses these endpoints and includes isolated named vertices.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

/-- A body incidence: a count and a list of pairs. -/
abbrev BodyIncidence := ℕ × List (ℕ × ℕ)
abbrev NumberedBodyIncidenceComponents.N := BitEncoding.nat
open NumberedBodyIncidenceComponents
abbrev NumberedBodyIncidenceComponents.Endpoints := (N.prod N).list
abbrev NumberedBodyIncidenceComponents.Edit := N.prod (N.prod N.list)

/-- The bit encoding of `BodyIncidence`. -/
def bodyIncidenceCode : Complexity.BitEncoding BodyIncidence := BitEncoding.unaryNat.prod Endpoints

/-- The component computation uses unlabeled occurrences with the
same numeric endpoints as the directed source rows. -/
def numberedBodyIncidenceCode (input : BodyIncidence) : MixedCode :=
  ⟨input.1,input.2.map (fun e => (e.1,e.2,0)),[]⟩

/-- Computing the mixed code of a numbered body incidence code is in polynomial time. -/
theorem fp_numberedBodyIncidenceCode : FP bodyIncidenceCode MixedCode.encoding numberedBodyIncidenceCode := by
  let edge := (fp_fst N N).pair ((fp_snd N N).pair (fp_const (N.prod N) N 0))
  let edges := (fp_snd BitEncoding.unaryNat Endpoints).comp
    (ListMapMachines.fp_map (N.prod N) (N.prod (N.prod N)) _ edge)
  exact ((fp_fst BitEncoding.unaryNat Endpoints).pair
    (edges.pair (fp_const bodyIncidenceCode Endpoints []))).transportOutput (fun _ => rfl)

/-- Read the whole block schedule from the written endpoint and flag
rows using the ordinary component and roster machines. -/
def numberedBodyIncidenceSchedule (input : BodyIncidence × List (ℕ × ℕ)) : List BodyEdit :=
  numberedRimComponentSchedule (numberedBodyComponentKeys (numberedBodyIncidenceCode input.1,input.2))

/-- Computing the edit schedule of a numbered body incidence code is in polynomial time. -/
theorem fp_numberedBodyIncidenceSchedule :
    FP (bodyIncidenceCode.prod Endpoints) Edit.list numberedBodyIncidenceSchedule := by
  let body := (fp_fst bodyIncidenceCode Endpoints).comp fp_numberedBodyIncidenceCode
  let row := fp_snd bodyIncidenceCode Endpoints
  exact ((body.pair row).comp fp_numberedBodyComponentKeys).comp fp_numberedRimComponentSchedule

end SymPlGH

namespace PlanarHom.MultiGraph

open SymPlGH PlanarHom.Complexity SymPlGH.Source Relation

variable {V E : Type} (G : MultiGraph V E) {n : ℕ}
  (site : V ≃ Fin n) (edges : List E)

/-- Encode the literal selected occurrence ends in their original
numbering. Repeated occurrences and loops can remain in the row. -/
def selectedBodyIncidence : BodyIncidence :=
  (n,edges.map (fun e => ((site (G.src e)).val,(site (G.dst e)).val)))

/-- The selected body incidence code is valid. -/
theorem selectedBodyIncidence_valid :
    (numberedBodyIncidenceCode (G.selectedBodyIncidence site edges)).Valid 1 0 := by
  constructor
  · intro edge member
    change edge ∈ (edges.map (fun e => ((site (G.src e)).val,(site (G.dst e)).val))).map
      (fun e => (e.1,e.2,0)) at member
    rw [List.map_map] at member
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact ⟨(site (G.src e)).isLt,(site (G.dst e)).isLt,Nat.zero_lt_one⟩
  · simp [numberedBodyIncidenceCode]

private theorem mem_bodyIncidenceEdge (edge : GraphComponentCode.Edge) :
    edge ∈ (numberedBodyIncidenceCode (G.selectedBodyIncidence site edges)).edges ↔
      ∃ e ∈ edges, ((site (G.src e)).val,(site (G.dst e)).val,0) = edge := by
  simp only [numberedBodyIncidenceCode,selectedBodyIncidence,List.map_map,List.mem_map,Function.comp_def]

open GraphComponentCode in
/-- The support path of the computed graph uses exactly the
selected named original occurrences. -/
theorem selectedBodyIncidence_reach_iff (u v : V) :
    let code := numberedBodyIncidenceCode (G.selectedBodyIncidence site edges)
    Reach code.edges (site u).val (site v).val ↔
      NamedEdgeConnected G.src G.dst {e | e ∈ edges} u v := by
  let code := numberedBodyIncidenceCode (G.selectedBodyIncidence site edges)
  change Reach code.edges (site u).val (site v).val ↔
    NamedEdgeConnected G.src G.dst {e | e ∈ edges} u v
  constructor
  · intro path
    have valid := G.selectedBodyIncidence_valid site edges
    let numbered : V ≃ Fin code.vertices := site
    let support := GraphComponentCode.support code
    have reach := (support_reachable_iff code valid (numbered u) (numbered v)).2 path
    have one {a b : Fin code.vertices} (edge : support.Adj a b) :
        NamedEdgeConnected G.src G.dst {e | e ∈ edges} (numbered.symm a) (numbered.symm b) := by
      obtain ⟨_,e,atEdge,direction⟩ := edge
      obtain ⟨old,selected,rfl⟩ := (G.mem_bodyIncidenceEdge site edges e).mp atEdge
      have step {x y : Fin code.vertices}
          (start : (site (G.src old)).val = x.val) (finish : (site (G.dst old)).val = y.val) :
          NamedEdgeConnected G.src G.dst {e | e ∈ edges} (numbered.symm x) (numbered.symm y) := by
        exact .rel _ _ ⟨old,selected,
          (numbered.symm_apply_eq.mpr (Fin.ext start.symm)).symm,
          (numbered.symm_apply_eq.mpr (Fin.ext finish.symm)).symm⟩
      exact direction.elim (fun h => step h.1 h.2) (fun h => .symm _ _ (step h.1 h.2))
    have transport {a b : Fin code.vertices} (path : ReflTransGen support.Adj a b) :
        NamedEdgeConnected G.src G.dst {e | e ∈ edges} (numbered.symm a) (numbered.symm b) := by
      induction path with
      | refl => exact .refl _
      | tail _ step ih => exact .trans _ _ _ ih (one step)
    simpa only [Equiv.symm_apply_apply] using
      transport ((SimpleGraph.reachable_iff_reflTransGen (numbered u) (numbered v)).1 reach)
  · intro path
    induction path with
    | rel x y step =>
      obtain ⟨e,selected,rfl,rfl⟩ := step
      exact edge_reach code.edges _ ((G.mem_bodyIncidenceEdge site edges _).2 ⟨e,selected,rfl⟩)
    | refl x => exact .refl
    | symm x y _ ih => exact reach_symm _ ih
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The written key is equal precisely along a genuine component
path of the selected old occurrences. -/
theorem selectedBodyIncidence_keys_iff (u v : V) :
    let code := numberedBodyIncidenceCode (G.selectedBodyIncidence site edges)
    let parts := GraphComponentCode.parts code
    numberedBodyComponentKey (parts,(site u).val) = numberedBodyComponentKey (parts,(site v).val) ↔
      NamedEdgeConnected G.src G.dst {e | e ∈ edges} u v := by
  exact (numberedBodyComponentKey_eq_iff_reach _ (G.selectedBodyIncidence_valid site edges)
    (site u).isLt (site v).isLt).trans (G.selectedBodyIncidence_reach_iff site edges u v)

end PlanarHom.MultiGraph
