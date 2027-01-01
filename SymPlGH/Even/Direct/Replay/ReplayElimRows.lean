module

public import SymPlGH.Even.Direct.Compile.CompileReplay
public import SymPlGH.Even.Direct.Compile.CompileEliminate
public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandNodes

@[expose] public section

attribute [local simp] Function.swap

/-!
# The elimination of a terminal drawing removes every ribbon

Lemmas 14.23 and 14.34: the rows of the nodes of a plane drawing are
eliminated by the greedy steps exactly as in `netState_eliminate`, without the values of the nodes. As many
steps as there are ribbons leave empty rows (`rows_eliminate_terminal`), and every ribbon is removed by one
of them (`ribbons_elimRibbons_terminal`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Record.Direct

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The ports of the nodes after a fusion along `p`: both ends of `p.1` are gone. -/
theorem fuse_ports {nodes : List (List (ℕ × Bool) × CExpr R.signature)} {Rs : List ℕ}
    (ports : (nodes.flatMap Prod.fst).Perm (bothEnds Rs))
    {p : ℕ × Bool} {x y : List (ℕ × Bool) × CExpr R.signature} {rest : List (List (ℕ × Bool) × CExpr R.signature)}
    (hs : fuseSplit nodes = some (p,x,y,rest)) (e0 : ℕ) (addr : ℕ → ℕ) :
    p.1 ∈ Rs ∧ ((fuseNodes e0 addr p.1 p.2 x y :: rest).flatMap Prod.fst).Perm (bothEnds (Rs.erase p.1)) := by
  obtain ⟨perm,hp,hq⟩ := fuseSplit_spec hs
  set Lx := x.1.drop (x.1.idxOf p + 1) ++ x.1.take (x.1.idxOf p)
  set Rr := y.1.drop (y.1.idxOf (mate p) + 1) ++ y.1.take (y.1.idxOf (mate p))
  have xL : x.1.Perm (p :: Lx) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hp])
  have yR : y.1.Perm (mate p :: Rr) := (List.rotate_perm _ _).symm.trans (by rw [rotate_idxOf hq])
  have fst : (fuseNodes e0 addr p.1 p.2 x y).1 = Rr ++ Lx := fuseNodes_fst hp hq
  clear_value Lx Rr
  have eRs : p.1 ∈ Rs := ends_of_ports ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: mate p :: ((Rr ++ Lx) ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    refine h1.trans ?_
    have h2 := (xL.append (yR.append (List.Perm.refl (rest.flatMap Prod.fst))))
    refine h2.trans ?_
    rw [List.cons_append, List.cons_append]
    refine List.Perm.cons _ ((List.perm_middle).trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine ⟨eRs,?_⟩
  rw [List.flatMap_cons, fst]
  exact ((allPorts.symm.trans ports).trans (perm_ends eRs)).cons_inv.cons_inv

/-- The ports of the nodes after a cap of `p` at one node: both ends of `p.1` are gone. -/
theorem cap_ports {nodes : List (List (ℕ × Bool) × CExpr R.signature)} {Rs : List ℕ}
    (ports : (nodes.flatMap Prod.fst).Perm (bothEnds Rs))
    {p : ℕ × Bool} {x : List (ℕ × Bool) × CExpr R.signature} {rest : List (List (ℕ × Bool) × CExpr R.signature)}
    (hs : capSplit nodes = some (p,x,rest)) {Rw : List (ℕ × Bool)}
    (hR : x.1.rotate (x.1.idxOf p) = p :: mate p :: Rw) (e0 : ℕ) (addr : ℕ → ℕ) :
    p.1 ∈ Rs ∧ ((capLoop e0 addr p.1 p.2 x :: rest).flatMap Prod.fst).Perm (bothEnds (Rs.erase p.1)) := by
  obtain ⟨perm,hp,_⟩ := capSplit_spec hs
  have xR : x.1.Perm (p :: mate p :: Rw) := (List.rotate_perm _ _).symm.trans (by rw [hR])
  have eRs : p.1 ∈ Rs := ends_of_ports ports (List.mem_flatMap.mpr ⟨x,perm.symm.subset List.mem_cons_self,hp⟩)
  have allPorts : (nodes.flatMap Prod.fst).Perm (p :: mate p :: (Rw ++ rest.flatMap Prod.fst)) := by
    have h1 := List.Perm.flatMap_right Prod.fst perm
    simp only [List.flatMap_cons] at h1
    exact h1.trans (xR.append_right _)
  refine ⟨eRs,?_⟩
  rw [List.flatMap_cons, capLoop_fst (e := p.1) (b := p.2) hR]
  exact ((allPorts.symm.trans ports).trans (perm_ends eRs)).cons_inv.cons_inv

/-- **The rows of a plane network are eliminated** (Section 14): after as many steps as there are ribbons every
row is empty, and every ribbon was removed by one of the steps. -/
theorem rows_eliminate (e0 : ℕ) (addr : ℕ → ℕ) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × CExpr R.signature)) (Rs : List ℕ), Rs.length = k → Rs.Nodup →
      (nodes.flatMap Prod.fst).Perm (bothEnds Rs) → PlanarRows (nodes.map Prod.fst) →
      (∀ x ∈ eliminate e0 addr k nodes, x.1 = []) ∧ ∀ e ∈ Rs, e ∈ elimRibbons (R := R) e0 addr k nodes
  | 0, nodes, Rs, hk, _, ports, _ => by
    rw [List.length_eq_zero_iff] at hk
    subst hk
    have none : nodes.flatMap Prod.fst = [] := List.Perm.eq_nil (by simpa [bothEnds] using ports)
    refine ⟨fun x hx => ?_,fun e he => absurd he List.not_mem_nil⟩
    rw [List.flatMap_eq_nil_iff] at none
    exact none x hx
  | k + 1, nodes, Rs, hk, nd, ports, plane => by
    rw [eliminate, elimRibbons]
    have ndp : (nodes.flatMap Prod.fst).Nodup := ports.nodup_iff.mpr (nodup_bothEnds nd)
    unfold elimStep stepRibbon
    cases hf : fuseSplit nodes with
    | some q =>
      obtain ⟨p,x,y,rest⟩ := q
      obtain ⟨_,hp,hq⟩ := fuseSplit_spec hf
      obtain ⟨eRs,ports'⟩ := fuse_ports ports hf e0 addr
      have plane' : PlanarRows ((fuseNodes e0 addr p.1 p.2 x y :: rest).map Prod.fst) := by
        have fst := fuseNodes_fst (e0 := e0) (addr := addr) (S := R.signature) (x := x) (y := y) (e := p.1)
          (b := p.2) hp hq
        simp only [List.map_cons, fst]
        exact plane.fuse hf
      obtain ⟨rows,rib⟩ := rows_eliminate e0 addr k _ (Rs.erase p.1)
        (by rw [List.length_erase_of_mem eRs, hk]; rfl) (nd.erase _) ports' plane'
      refine ⟨rows,fun e he => ?_⟩
      by_cases h : e = p.1
      · exact List.mem_append_left _ (by simp [h])
      · exact List.mem_append_right _ (rib e ((List.mem_erase_of_ne h).mpr he))
    | none =>
      cases hc : capSplit nodes with
      | some q =>
        obtain ⟨p,x,rest⟩ := q
        obtain ⟨_,hp,adj⟩ := capSplit_spec hc
        obtain ⟨Rw,hR⟩ := rotate_of_adjacentIn hp adj
        obtain ⟨eRs,ports'⟩ := cap_ports ports hc hR e0 addr
        have plane' : PlanarRows ((capLoop e0 addr p.1 p.2 x :: rest).map Prod.fst) := by
          simp only [List.map_cons, capLoop_fst (e0 := e0) (addr := addr) (e := p.1) (b := p.2) hR]
          exact plane.cap hc hR
        obtain ⟨rows,rib⟩ := rows_eliminate e0 addr k _ (Rs.erase p.1)
          (by rw [List.length_erase_of_mem eRs, hk]; rfl) (nd.erase _) ports' plane'
        refine ⟨rows,fun e he => ?_⟩
        by_cases h : e = p.1
        · exact List.mem_append_left _ (by simp [h])
        · exact List.mem_append_right _ (rib e ((List.mem_erase_of_ne h).mpr he))
      | none =>
        exfalso
        have empty' := plane.progress ndp hf hc
        rw [empty'] at ports
        have bnil : bothEnds Rs = [] := (List.Perm.nil_eq ports).symm
        cases Rs with
        | nil => simp at hk
        | cons e Rs => simp [bothEnds] at bnil

/-- The elimination of the nodes of a well-formed plane drawing with opposite ends: empty rows and every ribbon
removed. -/
theorem rows_eliminate_drawing (e0 : ℕ) (addr : ℕ → ℕ) {m : Macro} (well : m.WellFormed) (opposite : m.OppositeEnds)
    (plane : m.toMap.IsPlanar) (expr : MacroVertex → CExpr R.signature) :
    (∀ x ∈ eliminate e0 addr m.ribbonNames.length (drawingNodes m expr), x.1 = []) ∧
      ∀ e ∈ m.ribbonNames, e ∈ elimRibbons (R := R) e0 addr m.ribbonNames.length (drawingNodes m expr) := by
  refine rows_eliminate e0 addr _ _ _ rfl well.names ?_ ?_
  · have := ports_perm_bothEnds well opposite
    simpa [drawingNodes, List.flatMap_map] using this
  · have := planarRows_drawing well opposite plane
    simpa [drawingNodes, List.map_map, Function.comp_def] using this

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The elimination of a terminal state leaves empty rows** (Lemmas 14.23 and 14.34), whatever the expressions
of its nodes. -/
theorem rows_eliminate_terminal (p : MacroState) (terminal : TerminalState T p) (e0 : ℕ) (addr : ℕ → ℕ)
    (expr : MacroVertex → CExpr R.signature) :
    ∀ x ∈ eliminate e0 addr p.1.ribbonNames.length (drawingNodes p.1 expr), x.1 = [] :=
  (rows_eliminate_drawing (R := R) _ _ terminal.wellFormed terminal.opposite terminal.plane.planar _).1

/-- **Every ribbon is removed by the elimination of a terminal state** (Lemmas 14.23 and 14.34), whatever the
expressions of its nodes. -/
theorem ribbons_elimRibbons_terminal (p : MacroState) (terminal : TerminalState T p) (e0 : ℕ) (addr : ℕ → ℕ)
    (expr : MacroVertex → CExpr R.signature) :
    ∀ e ∈ p.1.ribbonNames, e ∈ elimRibbons (R := R) e0 addr p.1.ribbonNames.length (drawingNodes p.1 expr) :=
  (rows_eliminate_drawing (R := R) _ _ terminal.wellFormed terminal.opposite terminal.plane.planar _).2

end SymPlGH.Evaluation.Odd.Record
