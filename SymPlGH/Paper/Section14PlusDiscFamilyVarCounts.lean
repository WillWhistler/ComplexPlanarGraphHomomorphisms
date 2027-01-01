module

public import SymPlGH.Paper.Section14PlusDiscFamilyProgram
public import SymPlGH.Paper.Section14DiscLinkedShapes

/-!
# The variables of a disc in the order of the local tensors (Lemma 14.36)

All the variables occur in the local parts. The order of the leaves of the flattened term
therefore agrees with the order in the unpruned family, then the order within each local part.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem varKinds_noBlocks {c : CExpr P.R.signature}
    (h : BlocksOf (P := P) (fun _ => False) c) : CExpr.varKinds c = [] := by
  induction h with
  | identity | cup | cap | table => rfl
  | block h => exact h.elim
  | comp _ _ hf hg | tensor _ _ hf hg => rw [CExpr.varKinds, hf, hg]; rfl

theorem varKinds_ident (w : Word) :
    CExpr.varKinds (flatten Cat ws (.ident w)) = [] :=
  varKinds_noBlocks (blocksOf_idPorts Cat ws (Section14Composite.leafPorts Cat ws w))

theorem varCount_ident (w : Word) :
    (CExpr.varKinds (flatten Cat ws (.ident w))).length = 0 :=
  congrArg List.length (varKinds_ident Cat ws w)

theorem varKinds_cup (w : Word) :
    CExpr.varKinds (flatten Cat ws (.atom ((plusKinds Cat ws).cup w))) = [] :=
  varKinds_noBlocks (blocksOf_cupPorts Cat ws (Section14Composite.leafPorts Cat ws w))

theorem varCount_cup (w : Word) :
    (CExpr.varKinds (flatten Cat ws (.atom ((plusKinds Cat ws).cup w)))).length = 0 :=
  congrArg List.length (varKinds_cup Cat ws w)

theorem varKinds_nonlocal (a : Section14Composite.Piece P) (hn : a.kind ≠ .local) (hs : AtomShapes Cat ws (.atom a)) :
    CExpr.varKinds a.expr = [] := by
  have hp := ((atomShapes_iff Cat ws _).mp hs).1 a (by simp [Term.parts])
  exact varKinds_noBlocks (hp.2.1 hn)

/-- Reading the local parts of a composite loses no variables and preserves their order. -/
theorem varKinds_term (l : Term Letter (Section14Composite.Piece P)) (hs : AtomShapes Cat ws l) :
    CExpr.varKinds (flatten Cat ws l) = (termLocals l).flatMap CExpr.varKinds := by
  induction l with
  | ident w => exact varKinds_ident Cat ws w
  | atom a =>
    by_cases ha : a.kind = .local
    · simp [termLocals, flatten, ha]
    · simpa only [termLocals, ite_eq_right ha, flatten, List.flatMap_nil] using varKinds_nonlocal Cat ws a ha hs
  | comp f g hf hg =>
    obtain ⟨h1,h2⟩ := (atomShapes_comp_iff Cat ws).mp hs
    rw [flatten, CExpr.varKinds, termLocals, List.flatMap_append, hf h1, hg h2]
  | tensor f g hf hg =>
    obtain ⟨h1,h2⟩ := (atomShapes_tensor_iff Cat ws).mp hs
    rw [flatten, CExpr.varKinds, termLocals, List.flatMap_append, hf h1, hg h2]

theorem varCount_term (l : Term Letter (Section14Composite.Piece P)) (hs : AtomShapes Cat ws l) :
    (CExpr.varKinds (flatten Cat ws l)).length = ((termLocals l).flatMap CExpr.varKinds).length :=
  congrArg List.length (varKinds_term Cat ws l hs)

theorem termLocals_crossings (chi : Term Letter (Section14Composite.Piece P)) (hc : Crossings (plusKinds Cat ws) chi) :
    termLocals chi = [] := by
  induction hc with
  | ident _ => rfl
  | atom a ha => change a.kind = .crossing at ha; simp [termLocals, ha]
  | tensor _ _ hf hg | comp _ _ hf hg => rw [termLocals, hf, hg]; rfl

theorem varKinds_crossings (chi : Term Letter (Section14Composite.Piece P)) (hc : Crossings (plusKinds Cat ws) chi)
    (hs : AtomShapes Cat ws chi) : CExpr.varKinds (flatten Cat ws chi) = [] := by
  rw [varKinds_term Cat ws chi hs, termLocals_crossings Cat ws chi hc]; rfl

theorem varCount_crossings (chi : Term Letter (Section14Composite.Piece P)) (hc : Crossings (plusKinds Cat ws) chi)
    (hs : AtomShapes Cat ws chi) : (CExpr.varKinds (flatten Cat ws chi)).length = 0 :=
  congrArg List.length (varKinds_crossings Cat ws chi hc hs)

private theorem varCount_kind_cup (w : Word) :
    ((plusKinds Cat ws).cup w).kind = .bend := rfl

mutual
/-- The order of the local expressions in a disc is the order in its family. -/
theorem termLocals_disc : ∀ d : Disc Letter (Section14Composite.Piece P), d.Valid (plusKinds Cat ws) →
    termLocals (d.term (plusKinds Cat ws)) =
      (discPrunedFamily (fun _ => false) d).flatMap (fun e => discLocals e.1)
  | .local _ none b, hv => by
    simpa [Disc.term, discPrunedFamily, discLocals] using termLocals_body b hv.1
  | .local _ (some l) b, hv => by
    simp [Disc.term, termLocals, discPrunedFamily, discLocals, List.flatMap_map,
      termLocals_body b hv.1]
  | .wrap _ _ chi d, hv => by
    have hchi := termLocals_crossings Cat ws chi hv.2.1
    have hd := termLocals_disc d hv.1
    simp [Disc.term, termLocals, discPrunedFamily, discLocals, List.flatMap_map,
      hd, hchi, varCount_kind_cup Cat ws]
  | .bend _, _ => by simp [Disc.term, termLocals, discPrunedFamily, discLocals, varCount_kind_cup Cat ws]
  | .pairing d _ _ _ a, hv => by
    have ha : a.kind = .pairing := hv.2.2.1
    simp [Disc.term, termLocals, discPrunedFamily, discLocals, List.flatMap_map,
      termLocals_disc d hv.1, ha]
  | .bendFront _ d _, hv => by
    have hd := termLocals_disc d hv.1
    simp [Disc.term, termLocals, discPrunedFamily, discLocals, List.flatMap_map,
      hd, varCount_kind_cup Cat ws]

/-- The analogous order for the children of construction (C1). -/
theorem termLocals_body : ∀ b : Body Letter (Section14Composite.Piece P), b.Valid (plusKinds Cat ws) →
    termLocals (b.term (plusKinds Cat ws)) =
      (bodyPrunedFamily (fun _ => false) b).flatMap (fun e => discLocals e.1)
  | .nil, _ => rfl
  | .disc d b, hv => by
    simp [Body.term, termLocals, bodyPrunedFamily, List.flatMap_map, List.flatMap_append,
      termLocals_disc d hv.1, termLocals_body b hv.2]
  | .leg _ b, hv => by
    simp [Body.term, termLocals, bodyPrunedFamily, List.flatMap_map, termLocals_body b hv]
end

theorem varKinds_disc (d : Disc Letter (Section14Composite.Piece P)) (hv : d.Valid (plusKinds Cat ws))
    (hs : AtomShapes Cat ws (d.term (plusKinds Cat ws))) :
    CExpr.varKinds (flatten Cat ws (d.term (plusKinds Cat ws))) =
      (discPrunedFamily (fun _ => false) d).flatMap (fun e => (discLocals e.1).flatMap CExpr.varKinds) := by
  rw [varKinds_term Cat ws _ hs, termLocals_disc Cat ws d hv, List.flatMap_assoc]

theorem varCount_disc (d : Disc Letter (Section14Composite.Piece P)) (hv : d.Valid (plusKinds Cat ws))
    (hs : AtomShapes Cat ws (d.term (plusKinds Cat ws))) :
    (CExpr.varKinds (flatten Cat ws (d.term (plusKinds Cat ws)))).length =
      ((discPrunedFamily (fun _ => false) d).map
        (fun e => ((discLocals e.1).flatMap CExpr.varKinds).length)).sum := by
  rw [varKinds_disc Cat ws d hv hs, List.length_flatMap]

theorem varKinds_body (b : Body Letter (Section14Composite.Piece P)) (hv : b.Valid (plusKinds Cat ws))
    (hs : AtomShapes Cat ws (b.term (plusKinds Cat ws))) :
    CExpr.varKinds (flatten Cat ws (b.term (plusKinds Cat ws))) =
      (bodyPrunedFamily (fun _ => false) b).flatMap (fun e => (discLocals e.1).flatMap CExpr.varKinds) := by
  rw [varKinds_term Cat ws _ hs, termLocals_body Cat ws b hv, List.flatMap_assoc]

theorem varCount_body (b : Body Letter (Section14Composite.Piece P)) (hv : b.Valid (plusKinds Cat ws))
    (hs : AtomShapes Cat ws (b.term (plusKinds Cat ws))) :
    (CExpr.varKinds (flatten Cat ws (b.term (plusKinds Cat ws)))).length =
      ((bodyPrunedFamily (fun _ => false) b).map
        (fun e => ((discLocals e.1).flatMap CExpr.varKinds).length)).sum := by
  rw [varKinds_body Cat ws b hv hs, List.length_flatMap]


end SymPlGH.Paper.Section14Record
