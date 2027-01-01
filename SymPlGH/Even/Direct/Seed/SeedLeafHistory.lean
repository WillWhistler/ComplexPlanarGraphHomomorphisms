module

public import SymPlGH.Even.Direct.Seed.SeedOwnerAnchor
public import SymPlGH.Even.Direct.Leaf.LeafWriters

/-!
# The history of the leaves at the seed

Lemmas 14.23 and 14.34. Putting every owner on its own
block of copies extends the word program and keeps the ribbons, the record and the starts, so it keeps the history of
the leaves (`MacroState.LeafHistory.ownerize`); so the seed with its owners on their blocks has the history of the
leaves (`seed_owner_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Rows SymPlGH.Source.MapCode SymPlGH.TwoSorted
  SymPlGH.Record SymPlGH.Record.Direct.SeedMap SymPlGH.UnitEquation

/-- **Putting every owner on its own block of copies keeps the history of the leaves** (Lemmas 14.23 and 14.34): the
program is extended, and the ribbons, the record and the starts are kept. -/
theorem MacroState.LeafHistory.ownerize {oldLetters : List ℕ} {m : MacroState} (Z F : ℕ)
    (h : m.LeafHistory oldLetters) (hN : NamesOK m.1) : (ownerize Z F m).LeafHistory oldLetters := by
  obtain ⟨L₀, starts, fw, hist⟩ := h
  refine ⟨L₀, starts, fw.of_prefix ⟨_, rfl⟩, hist.of_sub fun e he _ => ⟨he, ?_⟩⟩
  show (ownerProgram Z F m).leafWord ((m.1.2.1.lookup e).getD 0) = m.1.1.leafWord ((m.1.2.1.lookup e).getD 0)
  exact WordProgram.leafWord_append _ _ (hN.address_lt he)

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (x : Input D) (well : (board D x).WellFormed)
  (state : PublicExteriorSite (seedGraph x) → ℕ)

/-- **The seed has the history of the leaves** (for Lemma 14.13): every ribbon of the seed state reads its
spelled word, whose letters are letter nodes read forward, and its owners are put on their blocks. -/
theorem seed_owner_leafHistory (states : ∀ u, state u < E.fieldCount (shoreSide u)) :
    ((seedPlanOf x well seedName state).ownerState T E seedName).LeafHistory T.oldLetters := by
  set S := seedPlanOf x well seedName state with hS
  have live := seed_live x
  have darts := seedPlanOf_darts_nodup x well seedName state live
  have cyc := seedPlanOf_cycles x well seedName state live
  have pairing := seedPlanOf_pairing x well seedName state live
  have statesV : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore := by
    intro v hv
    obtain ⟨u, rfl⟩ := mem_seedPlanOf_verts seedName x well state hv
    exact states u
  exact (S.seed_leafHistory T E seedName_inj darts statesV).ownerize _ _
    (NamesOK.of_wellFormed (S.macro_wellFormed T E seedName seedName_inj darts _ cyc pairing statesV))

end SymPlGH.Record.Direct
