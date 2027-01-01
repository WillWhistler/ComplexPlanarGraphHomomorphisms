module
public import SymPlGH.Paper.Section14PlusDiscGeomSeamWord
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFirst
/-! # Both word and occurrence of the first key in a closed run -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

section ClosedNodes

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
  (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
  (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
  (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
  (hwt : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)

include hf ha hb htr hcov hc hinv hflat hwt hlin hs in
theorem Record.wrapKeys'_first_complete {i o : ℕ} (hn : WrapNodeAt Cat K r i o) {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r i = some Δ) (leaf : Disc Letter (Piece P) → Bool)
    {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ) {S : Word} (hS : e.1.str = some S)
    (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys' Cat K r leg cands i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) ∧
      k.1 < (Record.ribbonDiagram Cat K r).nNodes ∧ k.2 ∈ (Record.ribbonDiagram Cat K r).path k.1 ∧
      S = portWordAt (Record.tws Cat K r) (k.1, Record.keySide Cat K r k) := by
  obtain ⟨k, hk, hm⟩ := Record.wrapKeys'_find_entry (o := o) Cat K r leg cands hΔ leaf he hS hne
  obtain ⟨h1,h2⟩ := Record.wrapKeys'_sound Cat K r leg cands wl hf ha hb htr hcov hc hinv hflat hwt hlin hs
    hn hΔ _ (List.mem_of_find?_eq_some hk)
  refine ⟨k, hk, h1, h2, ?_⟩
  exact (Record.wrapEs'_soundW Cat K r leg cands wl hf ha hb htr hcov hc hinv hflat hwt hlin hs
    i o hn).1 Δ hΔ (e.2,S,k) hm hne

end ClosedNodes
end SymPlGH.Paper.Section14Composite
