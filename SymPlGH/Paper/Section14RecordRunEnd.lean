module

public import SymPlGH.Paper.Section14RecordRunSelect

/-!
# The end of the moves (Lemma 14.23): the value of a closed record

A closed record has no dart, no tree and one unshaded face with an empty reading. The open state it describes has no
dart, so no piece, and its outer map at no legs is the content of the plane. The value of the open state is therefore
the value `Z(D)` of the closed record, and `Z_W(G,w) = n^q Z(D)`.

`recordRun_lemma14_17`: the run with the selection of Lemma 14.5 (`selectMove`), from an entrance and moves that meet
their specifications and close the diagram at the end, has the properties of Lemma 14.23 other than its computation in
polynomial time.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section End

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The value of a closed record of the run**: `Z_W(G,w) = n^q Z(D)`. -/
theorem closedValue_spec : ClosedValueSpec D K Kt letters decs PM := by
  intro x r root h hcl
  obtain ⟨hcount, -, -, hfaces⟩ := hcl
  obtain ⟨nm, Dt, _, _, st, dn, u, -, -, -, hv⟩ := h.2.2.2.2.2.2.2.2.2
  rw [hv]
  congr 1
  obtain ⟨e, -, -, -, -, -, -, -, outer, inner, hfo, hO, -⟩ := dn.darts
  haveI hempty : IsEmpty Dt := ⟨fun d => (hcount ▸ e d).elim0⟩
  rw [hfaces] at hfo
  simp only [List.cons.injEq] at hfo
  obtain ⟨rfl, rfl⟩ := hfo
  rcases hO with ⟨ds₀, hpieces, -⟩ | ⟨-, -, -, -, -, hm⟩
  · -- the state has no face piece without darts
    exfalso
    have hc := (u.records.outerCycle ds₀ (by rw [hpieces]; exact List.mem_singleton_self ds₀)).1.1
    cases ds₀ with
    | nil => exact hc rfl
    | cons d _ => exact hempty.false d
  · -- the outer map at no legs is the content of the plane
    unfold uvalue
    rw [u.value_end 0 0, hm]
    rfl

/-- **The run of Lemma 14.23** with the selection of Lemma 14.5: at most `|E|/2` moves and one record more; every
record in normal form with fewer than `8|G|` tree nodes, at most `42|G|²` program nodes and at most `160|G|²`
expression nodes; the end `none` has the value `0`; a closed end comes after exactly `|E|/2` moves, with
`0 ≤ q ≤ |E|/2`, `Z_W(G,w) = n^q Z(D)`, the runs of `D⁺` are arcs and ribbons with their leaf wires, and the closed
record is a record of the run with the invariants of the run and of the expansion. -/
theorem recordRun_lemma14_17 {Pd : PlusData} {Cat : PlusCatalogue Pd} {entrance : Input D → Record}
    {ops : MoveKind → Record → ℕ → Option Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (hc : MovesClose D K Kt letters decs PM ops) :
    (∀ x, (recordRun D entrance selectMove ops x).moves ≤ edges D x / 2 ∧
      (recordRun D entrance selectMove ops x).records.length = (recordRun D entrance selectMove ops x).moves + 1 ∧
      ∀ r ∈ (recordRun D entrance selectMove ops x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
    (∀ x, (recordRun D entrance selectMove ops x).outcome = none → value D x = 0) ∧
    (∀ x r root, (recordRun D entrance selectMove ops x).outcome = some (r, root) →
      (recordRun D entrance selectMove ops x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
        value D x = (n : ℂ) ^ r.q * r.closedValue K root ∧
        Record.RunsArcs Cat K r ∧ Record.Ribbons Cat K r ∧ Record.LeafWires Cat K r ∧
        r ∈ (recordRun D entrance selectMove ops x).records ∧ RunInv K r ∧ PlusInv Cat K r ∧ root = r.root) :=
  recordRun_spec hent (selectMove_spec D K Kt letters decs PM) hm hmp hd hentT hc (closedValue_spec D K Kt letters decs PM)

end End

end SymPlGH.Paper.Section14Record
