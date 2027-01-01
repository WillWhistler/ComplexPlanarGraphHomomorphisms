module

public import SymPlGH.Problem.Numbered.NumberedBodyIncidenceComponents

/-!
# Compute the closed old components from the numbered interior sites

The incidence partition labels every interior site, including an
isolated site. Remove the keys read on the original rim tails.
Every remaining key contributes one closed scalar factor.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev NumberedClosedBodyComponents.N := BitEncoding.nat
open NumberedClosedBodyComponents
abbrev NumberedClosedBodyComponents.L := N.list
abbrev NumberedClosedBodyComponents.Tails := (N.prod N).list

/-- Return the index of each site marked inside, in the original site order. -/
def numberedSelectedSites (sides : List Bool) : List ℕ :=
  (sides.zipIdx.filter Prod.fst).map Prod.snd

/-- Computing the selected sites from a Boolean list is in polynomial time. -/
theorem fp_numberedSelectedSites : FP BitEncoding.bool.list L numberedSelectedSites := by
  let digit := BitEncoding.bool.prod N
  let keep := ListFilterMachines.fp_filter digit Prod.fst (fp_fst BitEncoding.bool N)
  let site := ListMapMachines.fp_map digit N Prod.snd (fp_snd BitEncoding.bool N)
  exact ((ListIndexMachines.fp_zipIdx BitEncoding.bool).comp keep).comp site

/-- The selected interior vertices give all active keys. The
original inward flags identify exactly the exposed keys. -/
def numberedClosedBodyComponents (input : BodyIncidence × (List ℕ × List (ℕ × ℕ))) : List ℕ :=
  let parts := GraphComponentCode.parts (numberedBodyIncidenceCode input.1)
  let key (v : ℕ) := numberedBodyComponentKey (parts,v)
  let selected := numberedDistinctLabels (input.2.1.map key)
  let exposed := input.2.2.map (fun p => key p.2)
  selected.filter (fun a => decide (a ∉ exposed))

/-- Computing the numbered closed body components is in polynomial time. -/
theorem fp_numberedClosedBodyComponents :
    FP (bodyIncidenceCode.prod (L.prod Tails)) L numberedClosedBodyComponents := by
  let body := fp_fst bodyIncidenceCode (L.prod Tails)
  let data := fp_snd bodyIncidenceCode (L.prod Tails)
  let parts := (body.comp fp_numberedBodyIncidenceCode).comp GraphComponentMachines.fp_parts
  let interior := data.comp (fp_fst L Tails)
  let exterior := data.comp (fp_snd L Tails)
  let tails := exterior.comp (ListMapMachines.fp_map (N.prod N) N Prod.snd (fp_snd N N))
  let keys := ListContextMachines.fp_mapWithContext L.list N N _ fp_numberedBodyComponentKey
  let selected := ((parts.pair interior).comp keys).comp fp_numberedDistinctLabels
  let exposed := (parts.pair tails).comp keys
  let member := ((fp_snd L N).pair (fp_fst L N)).comp GraphComponentMachines.fp_mem
  let absent := member.comp (ArithmeticCircuitPrimitives.fp_bool_unary BitEncoding.bool not)
  apply ((exposed.pair selected).comp (ListContextFilterMachines.fp_filterWithContext L N _ absent)).congr
  intro args
  simp only [numberedClosedBodyComponents,Function.comp_apply,List.map_map,Function.comp_def]
  simp

end SymPlGH
