module

public import SymPlGH.Even.Direct.DrawingDisk
public import SymPlGH.Even.Direct.White.WhitePetalFuseRowsPlanar

/-!
# A part whose boundary names are linked lies in one piece

See Section 14. The fusion writer takes a disk whose boundary ports lie in one
piece (`RowsJoined`). When the names of the boundary ports are linked through the nodes of a part reading every port
once, the rows of the part are its own labelling by distinct labels, and names joined through nodes join the rows of
their labels (`rowLink_of_namesLinked`), so the boundary ports lie in one piece (`rowsJoined_of_namesLinked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- **Boundary ports whose names are linked through a part lie in one piece** (Section 14). -/
theorem rowsJoined_of_namesLinked {O : List MacroVertex} {Bd : List (ℕ × Bool)} (nd : (O.flatMap Prod.snd).Nodup)
    (inO : ∀ q ∈ Bd, q ∈ O.flatMap Prod.snd) (link : ∀ q ∈ Bd, ∀ q' ∈ Bd, NamesLinked O q.1 q'.1) :
    RowsJoined (O.map Prod.snd) Bd := by
  have names : (O.map Prod.snd).map (List.map Prod.fst) = O.map fun v => v.2.map Prod.fst := by
    simp only [List.map_map]
    rfl
  have ndL : (O.map Prod.snd).flatten.Nodup := by rw [← List.flatMap_def]; exact nd
  intro q hq q' hq'
  obtain ⟨v, hv, hqv⟩ := List.mem_flatMap.mp (inO q hq)
  obtain ⟨v', hv', hqv'⟩ := List.mem_flatMap.mp (inO q' hq')
  refine ⟨v.2, List.mem_map_of_mem hv, v'.2, List.mem_map_of_mem hv', hqv, hqv', ?_⟩
  have joined := rowLink_of_namesLinked names ndL (link q hq q' hq') v.2 (List.mem_map_of_mem hv) q.2 hqv v'.2
    (List.mem_map_of_mem hv') q'.2 hqv'
  have conv : ∀ {a c}, Relation.ReflTransGen (Source.MapCode.RowLink flipEnd' (O.map Prod.snd)) a c →
      Relation.ReflTransGen (fun a c => a ∈ O.map Prod.snd ∧ c ∈ O.map Prod.snd ∧ RowLinked a c) a c := by
    intro a c h
    induction h with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨ha, hc, x, hx, hm⟩ := step
      exact ih.tail ⟨ha, hc, x, hx, hm⟩
  exact conv joined

end SymPlGH.Record.Direct
