module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarSites
public import SymPlGH.Paper.Section14PlusDiscFamilyVarCounts

/-! The variable indices of all discs in the flattened text (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

local notation "K₀" => plusKinds Cat ws
local notation "F₀" => flatten Cat ws

private theorem varCount_tensor (f g : Term Letter (Section14Composite.Piece P)) :
    (CExpr.varKinds (F₀ (.tensor f g))).length =
      (CExpr.varKinds (F₀ f)).length + (CExpr.varKinds (F₀ g)).length := by
  rw [flatten, CExpr.varKinds, List.length_append]

/-- The three arms before the subdisc in a wrap have no variables. -/
private theorem varSites_wrap {p X : Word} {chi : Term Letter (Section14Composite.Piece P)}
    (hc : Crossings K₀ chi) (hs : Section14Composite.AtomShapes Cat ws chi)
    (d : Disc Letter (Section14Composite.Piece P)) :
    VarsAt (F₀ (d.term K₀)) (F₀ (Disc.term K₀ (.wrap p X chi d)))
      [.compR, .compR, .tens_r, .tens_l] 0 := by
  let a := Term.tensor (.ident p) (.atom ((K₀).cup X))
  let b := Term.tensor chi (.ident (dualStr K₀ X))
  have ha : (CExpr.varKinds (F₀ a)).length = 0 := by
    dsimp only [a]
    rw [varCount_tensor, varCount_ident, varCount_cup]
  have hb : (CExpr.varKinds (F₀ b)).length = 0 := by
    dsimp only [b]
    rw [varCount_tensor, varCount_crossings Cat ws chi hc hs, varCount_ident]
  let y := F₀ (.ident X)
  have hy : (CExpr.varKinds y).length = 0 := varCount_ident _ _ _
  have e : 0 = (CExpr.varKinds (F₀ a)).length +
      ((CExpr.varKinds (F₀ b)).length + ((CExpr.varKinds y).length + 0)) := by rw [ha, hb, hy]
  rw [e]
  exact .compR (.compR (.tensorR (.tensorL .here)))

mutual
theorem varSites_disc : ∀ (d : Disc Letter (Section14Composite.Piece P)), d.Valid K₀ →
    Section14Composite.AtomShapes Cat ws (d.term K₀) → VarSitesAt Cat ws (F₀ (d.term K₀)) 0 (discPrunedFamily (fun _ => false) d)
  | .local p none b, hv, hs => by
    rw [discPrunedFamily]
    apply VarSitesAt.root
    exact varSites_body b hv.1 hs
  | .local p (some l) b, hv, hs => by
    rw [Disc.term, atomShapes_comp_iff] at hs
    rw [discPrunedFamily]
    apply VarSitesAt.root
    refine (varSites_body b hv.1 hs.2).above (q := [.compR]) ?_
    change VarsAt _ (.comp (F₀ l) _) _ ((termLocals l).flatMap CExpr.varKinds).length
    rw [← varCount_term Cat ws l hs.1, ← Nat.add_zero (CExpr.varKinds (F₀ l)).length]
    exact .compR .here
  | .wrap p X chi d, hv, hs => by
    simp only [Disc.term, atomShapes_comp_iff, atomShapes_tensor_iff] at hs
    rw [discPrunedFamily]
    apply VarSitesAt.root
    exact (varSites_disc d hv.1 hs.2.2.2.1).above (varSites_wrap Cat ws hv.2.1 hs.2.1.1 d)
  | .bend X, _, _ => by
    rw [discPrunedFamily]
    exact .root _ .nil
  | .pairing d L Y R pp, hv, hs => by
    rw [Disc.term, atomShapes_comp_iff] at hs
    simp only [discPrunedFamily, Bool.false_eq_true, ↓reduceIte]
    apply VarSitesAt.root
    exact (varSites_disc d hv.1 hs.1).above (q := [.compL]) (.compL .here)
  | .bendFront p d X, hv, hs => by
    simp only [Disc.term, atomShapes_comp_iff, atomShapes_tensor_iff] at hs
    rw [discPrunedFamily]
    apply VarSitesAt.root
    refine (varSites_disc d hv.1 hs.2.1).above (q := [.compR, .tens_l]) ?_
    let f := Term.tensor (.ident p) (.atom ((K₀).cup X))
    have hf : (CExpr.varKinds (F₀ f)).length = 0 := by
      dsimp only [f]
      rw [varCount_tensor, varCount_ident, varCount_cup]
    change VarsAt _ _ _ 0
    rw [← hf, ← Nat.add_zero (CExpr.varKinds (F₀ f)).length]
    exact .compR (.tensorL .here)

theorem varSites_body : ∀ (b : Body Letter (Section14Composite.Piece P)), b.Valid K₀ →
    Section14Composite.AtomShapes Cat ws (b.term K₀) → VarSitesAt Cat ws (F₀ (b.term K₀)) 0 (bodyPrunedFamily (fun _ => false) b)
  | .nil, _, _ => by rw [bodyPrunedFamily]; exact .nil
  | .disc d r, hv, hs => by
    rw [Body.term, atomShapes_tensor_iff] at hs
    rw [bodyPrunedFamily]
    apply VarSitesAt.append
    · exact (varSites_disc d hv.1 hs.1).above (q := [.tens_l]) (.tensorL .here)
    · refine (varSites_body r hv.2 hs.2).above (q := [.tens_r]) ?_
      have hw : (CExpr.varKinds (F₀ (d.term K₀))).length =
          (((discPrunedFamily (fun _ => false) d).map (fun e => (e.1, Step.tens_l :: e.2))).map siteVarWeight).sum := by
        rw [List.map_map]
        exact varCount_disc Cat ws d hv.1 hs.1
      rw [← hw, ← Nat.add_zero (CExpr.varKinds (F₀ (d.term K₀))).length]
      exact .tensorR .here
  | .leg w r, hv, hs => by
    rw [Body.term, atomShapes_tensor_iff] at hs
    rw [bodyPrunedFamily]
    refine (varSites_body r hv hs.2).above (q := [.tens_r]) ?_
    rw [← varCount_ident Cat ws w, ← Nat.add_zero (CExpr.varKinds (F₀ (.ident w))).length]
    exact .tensorR .here
end


end SymPlGH.Paper.Section14Record
