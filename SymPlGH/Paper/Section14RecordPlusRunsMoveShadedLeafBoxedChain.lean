module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStep

/-!
# The runs of the shaded doubled leaf: the box keeps the runs (Lemma 14.40)

The record after the box (`Record.slBoxRec`) keeps the runs of the diagram of the record before the box
(`Record.slPreBox`) along the row: the closed tree of the leaf made one tree and put into the box
(`Record.slTreeBoxed_links`), the cups of `W` absorbed (to `Record.slUncupped`), the box regrouped along its output
list (`Record.slRegrouped`), the fresh crossings re-noded (`Record.slRenoded`), and the expressions of the cups
dropped (`Record.slBoxRec_plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The box keeps the runs of the diagram** (see the head of the file), from the links of the row. -/
theorem slBoxRec_plusRunInvW
    (hT : List.IsChain (Record.RunLink Cat K)
      [r.slPreBox ops R d, r.slTreeRec ops R d, r.slTreeBoxed ops scale R d N])
    (hU : ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.slTreeBoxed ops scale R d N :: rs) ∧
      rs.getLastD (r.slTreeBoxed ops scale R d N) = r.slUncupped ops scale R d N)
    (hG : Record.RunLink Cat K (r.slUncupped ops scale R d N) (r.slRegrouped ops scale R d N))
    (hC : Record.RunLink Cat K (r.slRegrouped ops scale R d N) (r.slRenoded ops scale R d N))
    (hD : Record.RunLink Cat K (r.slRenoded ops scale R d N) (r.slBoxRec ops scale R d N))
    (hr : PlusRunInvW Cat K (r.slPreBox ops R d)) : PlusRunInvW Cat K (r.slBoxRec ops scale R d N) := by
  have h1 := plusRunInvW_of_links (rs := [r.slTreeRec ops R d, r.slTreeBoxed ops scale R d N]) hr hT
  simp only [List.getLastD_cons, List.getLastD_nil] at h1
  obtain ⟨rs, hrs, hlast⟩ := hU
  have h2 := plusRunInvW_of_links h1 hrs
  rw [hlast] at h2
  exact hD.plusRunInvW (hC.plusRunInvW (hG.plusRunInvW h2))

end Record

end SymPlGH.Paper.Section14Record
