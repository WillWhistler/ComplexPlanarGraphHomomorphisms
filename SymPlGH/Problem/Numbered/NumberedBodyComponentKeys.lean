module

public import SymPlGH.Problem.Numbered.NumberedBodyGraft
public import PlanarHom.GraphComponentDecomposition

/-!
# Label cut flags by their actual old body components

Each printed row pairs a directed flag with the number of its
interior tail vertex. The component key is an original vertex
chosen from that vertex's computed connected part.
-/

@[expose] public section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PairProjectionMachines

abbrev NumberedBodyComponentKeys.N := BitEncoding.nat
open NumberedBodyComponentKeys
abbrev NumberedBodyComponentKeys.L := N.list
abbrev FlagSite := N.prod N

/-- Use the first named vertex of the connected part containing the
given interior vertex. -/
def numberedBodyComponentKey (input : List (List ℕ) × ℕ) : ℕ :=
  (numberedBodyOwnerRow (input.2,input.1)).headD 0

/-- Computing the numbered body component key is in polynomial time. -/
theorem fp_numberedBodyComponentKey : FP (L.list.prod N) N numberedBodyComponentKey :=
  (((fp_snd L.list N).pair (fp_fst L.list N)).comp fp_numberedBodyOwnerRow).comp
    (ListDecompositionMachines.fp_headD N 0)

/-- Keep each original flag and write its component key beside it. -/
def numberedBodyComponentKeys (input : MixedCode × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let parts := GraphComponentCode.parts input.1
  input.2.map (fun p => (p.1,numberedBodyComponentKey (parts,p.2)))

/-- Computing the numbered body component keys of a code and flag site list is in polynomial time. -/
theorem fp_numberedBodyComponentKeys :
    FP (MixedCode.encoding.prod FlagSite.list) FlagSite.list numberedBodyComponentKeys := by
  let parts := (fp_fst MixedCode.encoding FlagSite.list).comp GraphComponentMachines.fp_parts
  let row := fp_snd MixedCode.encoding FlagSite.list
  let partition := fp_fst L.list FlagSite
  let entry := fp_snd L.list FlagSite
  let flag := entry.comp (fp_fst N N)
  let site := entry.comp (fp_snd N N)
  let key := (partition.pair site).comp fp_numberedBodyComponentKey
  exact (parts.pair row).comp
    (ListContextMachines.fp_mapWithContext L.list FlagSite FlagSite _ (flag.pair key))

/-- A part containing the queried vertex supplies the actual
printed key. -/
theorem numberedBodyComponentKey_at (code : MixedCode) (v : ℕ) {part : List ℕ}
    (partRead : part ∈ GraphComponentCode.parts code) (atVertex : v ∈ part) :
    numberedBodyComponentKey (GraphComponentCode.parts code,v) = part.headD 0 := by
  open GraphComponentCode in
  let chosen := (parts code).filter (fun row => decide (v ∈ row))
  have seen : part ∈ chosen := List.mem_filter.mpr ⟨partRead,by simp [atVertex]⟩
  cases read : chosen with
  | nil => simp [read] at seen
  | cons first rest =>
    have member : first ∈ chosen := read.symm ▸ List.mem_cons_self ..
    have reads : first ∈ parts code ∧ v ∈ first := by
      have h : first ∈ (parts code).filter (fun row => decide (v ∈ row)) := member
      simpa only [List.mem_filter,decide_eq_true_eq] using h
    have same := part_eq_of_common code first part reads.1 partRead v reads.2 atVertex
    change (chosen.headD []).headD 0 = part.headD 0
    rw [read,same]
    rfl

open GraphComponentCode in
/-- Two computed keys agree precisely when the interior vertices
are connected by the written old edges. -/
theorem numberedBodyComponentKey_eq_iff_reach (code : MixedCode) {binaryTypes unaryTypes : ℕ}
    (valid : code.Valid binaryTypes unaryTypes) {u v : ℕ} (liveU : u < code.vertices) (liveV : v < code.vertices) :
    numberedBodyComponentKey (parts code,u) = numberedBodyComponentKey (parts code,v) ↔
      Reach code.edges u v := by
  obtain ⟨up,upPart,upContains⟩ := vertex_mem_part code u liveU
  obtain ⟨vp,vpPart,vpContains⟩ := vertex_mem_part code v liveV
  rw [numberedBodyComponentKey_at code u upPart upContains,numberedBodyComponentKey_at code v vpPart vpContains]
  constructor
  · intro keys
    have head (p : List ℕ) (live : p ≠ []) : p.headD 0 ∈ p := by
      cases p with
      | nil => exact (live rfl).elim
      | cons first rest => exact List.mem_cons_self ..
    have atUp := head up (parts_nonempty code up upPart)
    have atVp := head vp (parts_nonempty code vp vpPart)
    have same := part_eq_of_common code up vp upPart vpPart (up.headD 0) atUp (keys.symm ▸ atVp)
    exact together_reach code ⟨up,upPart,upContains,same.symm ▸ vpContains⟩
  · intro joined
    obtain ⟨p,pPart,atU,atV⟩ := reach_together code valid liveU joined
    have sameU := part_eq_of_common code up p upPart pPart u upContains atU
    have sameV := part_eq_of_common code vp p vpPart pPart v vpContains atV
    rw [sameU,sameV]

end SymPlGH
