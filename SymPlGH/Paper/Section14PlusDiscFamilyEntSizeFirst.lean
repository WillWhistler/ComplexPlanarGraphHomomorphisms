module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeFind
public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeNodes

/-! # The first matching key belongs to the entry with the specified word -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

theorem Record.wrapEs'_nodup {i o : ℕ} {Δ : Disc Letter (Piece P)}
    (hΔ : Record.discAt' Cat leg cands K r i = some Δ) :
    ((Record.wrapEs' Cat K r leg cands i o).1.map Prod.fst).Nodup :=
  famSized_nodup ((Record.wrapEs'_cover Cat K r leg cands i o).1 Δ hΔ)
    ((Record.wrapEs'_size Cat K r leg cands i o).1 Δ hΔ)

theorem Record.wrapKeys'_mem_entry {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt' Cat leg cands K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) {k : OccKey} (hk : (e.2,k) ∈ Record.wrapKeys' Cat K r leg cands i o) :
    (e.2, S, k) ∈ (Record.wrapEs' Cat K r leg cands i o).1 := by
  obtain ⟨k₀, hm⟩ := Record.wrapEs'_pruned_cover (o := o) Cat K r leg cands hΔ leaf he hS
  obtain ⟨⟨p,w,k'⟩, hx, -, hh⟩ := (Record.mem_wrapKeys' Cat K r leg cands).mp hk
  simp only [Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl⟩ := hh
  have heq := List.inj_on_of_nodup_map (Record.wrapEs'_nodup Cat K r leg cands hΔ) hx hm rfl
  cases heq
  exact hx

theorem Record.wrapKeys'_find_entry {i o : ℕ} {Δ : Disc Letter (Piece P)} (hΔ : Record.discAt' Cat leg cands K r i = some Δ)
    (leaf : Disc Letter (Piece P) → Bool) {e : Disc Letter (Piece P) × List Step} (he : e ∈ discPrunedFamily leaf Δ)
    {S : Word} (hS : e.1.str = some S) (hne : S ≠ []) :
    ∃ k, (Record.wrapKeys' Cat K r leg cands i o).find? (fun x => decide (x.1 = e.2)) = some (e.2, k) ∧
      (e.2, S, k) ∈ (Record.wrapEs' Cat K r leg cands i o).1 := by
  obtain ⟨k, hk⟩ := Record.wrapKeys'_find (o := o) Cat K r leg cands hΔ leaf he hS hne
  exact ⟨k, hk, Record.wrapKeys'_mem_entry Cat K r leg cands hΔ leaf he hS (List.mem_of_find?_eq_some hk)⟩

end SymPlGH.Paper.Section14Composite
