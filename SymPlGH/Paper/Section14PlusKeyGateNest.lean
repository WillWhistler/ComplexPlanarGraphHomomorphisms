module

public import SymPlGH.Paper.Section14PlusKeyGateInter

/-! # Separation of the first letter of a crossing gate -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


theorem expand_right (a b c : GateValue C) (h : b.tgt = c.src) :
    a ⊠ₗ (b ≫ₗ c) = (a ⊠ₗ b) ≫ₗ (ids C a.tgt ⊠ₗ c) := by
  rw [tensor_comp _ _ _ _ rfl h, comp_ids]

theorem expand_left (a b c : GateValue C) (h : a.tgt = b.src) :
    (a ≫ₗ b) ⊠ₗ c = (a ⊠ₗ c) ≫ₗ (b ⊠ₗ ids C c.tgt) := by
  rw [tensor_comp _ _ _ _ h rfl, comp_ids]

theorem through_cup (f c : GateValue C) (h : c.src = []) :
    (ids C f.src ⊠ₗ c) ≫ₗ (f ⊠ₗ ids C c.tgt) = f ≫ₗ (ids C f.tgt ⊠ₗ c) := by
  rw [tensor_comp _ _ _ _ rfl rfl, ids_comp, comp_ids]
  conv => rhs; lhs; rw [← tensor_ids_nil f, ← h]
  rw [tensor_comp _ _ _ _ rfl rfl, ids_comp, comp_ids]

theorem ids_comps (u : List (Fin n)) : ids C u ≫ₗ ids C u = ids C u := ids_comp (ids C u)

/-- The neutral part of a wrap. Port map, cup, crossing on the left half of the cup. -/
def wrapGate (p rc χ : GateValue C) (D : List (Fin n)) :=
  (p ⊠ₗ rc) ≫ₗ (χ ⊠ₗ ids C D)

variable {U V W Y Z D E : List (Fin n)}

/-- The port map is only used once. All projections in the two cups are retained. -/
theorem wrapGate_nest (p b c f g : GateValue C)
    (hp : p.tgt = U) (hb : b.tgt = Y ++ D) (hc : c.tgt = Z ++ E) (hs : c.src = [])
    (hf : f.src = U ++ Y) (hf' : f.tgt = Y ++ V)
    (hg : g.src = V ++ Z) :
    wrapGate p (b ≫ₗ ids C Y ⊠ₗ c ⊠ₗ ids C D)
        ((f ⊠ₗ ids C Z) ≫ₗ (ids C Y ⊠ₗ g)) (E ++ D) =
      wrapGate p b f D ≫ₗ (ids C Y ⊠ₗ wrapGate (ids C V) c g E ⊠ₗ ids C D) := by
  have hb' : b.tgt = (ids C Y ⊠ₗ c ⊠ₗ ids C D).src := by simp [hb,hs]
  have hf₂ : (f ⊠ₗ ids C Z).tgt = (ids C Y ⊠ₗ g).src := by simp [hf',hg]
  have hc' : (ids C V ⊠ₗ c).tgt = (g ⊠ₗ ids C E).src := by simp [hc,hg]
  unfold wrapGate
  rw [expand_right _ _ _ hb', expand_left _ _ _ hf₂, expand_left _ _ _ hc',
      expand_right (ids C Y) _ _ (by simp [hc,hg])]
  have hl := congrArg (fun a => a ⊠ₗ ids C D) (through_cup f c hs)
  rw [expand_left _ _ _ (by simp), expand_left _ _ _ (by simp [hs])] at hl
  simp only [← tensor_assoc, ids_tensor_ids, hp,hf,hf',hc,ids_tgt] at hl ⊢
  simp only [tensor_assoc, ids_tensor_ids, List.append_assoc] at hl ⊢
  rw [comp_assoc (p ⊠ₗ b) _ _ (by simp [hp,hb,hs]) (by simp [hc,hf,hf',hg]),
      comp_assoc (p ⊠ₗ b) _ _ (by simp [hp,hb,hf]) (by simp [hf',hs,hc,hg]),
      ← comp_assoc (ids C (U ++ Y) ⊠ₗ c ⊠ₗ ids C D) _ _ (by simp [hc,hf]) (by simp [hf',hg]), hl,
      comp_assoc (f ⊠ₗ ids C D) _ _ (by simp [hf',hs]) (by simp [hc,hg])]


end GateValue
end SymPlGH.Paper.StepsDiscs
