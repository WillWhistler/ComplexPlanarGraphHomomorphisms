module

public import SymPlGH.Paper.Section14DiscBitsComp

/-!
# Marked wires through the juxtapositions, the tensor products and the fixed scalars (Section 14.10, Lemma 14.55)

A juxtaposition of two contents and a tensor product of two maps put the discs of both into one construction (C1)
without local tensor, `m = 2`; the discs and legs of both, and for a tensor product the local tensors in the ports of
both, lie side by side, so the marked wires of their parts are those of the tensor product of the two expansions
(`nodeBitsIncl_juxt`, `nodeBitsIncl_mtensor`). A fixed scalar times a node has the parts and the expansion of the node
(`nodeBitsIncl_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- **The discs and legs of one construction (C1) followed by those of another** mark wires as the two side by side. -/
theorem termBits_body_append : ∀ (ba bb : Body Letter (Piece P)) {bs bt : List Bool} {a : Bool},
    termBits Cat ws (Body.term (plusKinds Cat ws) (ba.append bb)) bs bt a →
      termBits Cat ws (.tensor (Body.term (plusKinds Cat ws) ba) (Body.term (plusKinds Cat ws) bb)) bs bt a
  | .nil, bb, bs, bt, a, h => ⟨[], bs, [], bt, false, a, rfl, rfl, ⟨rfl, rfl, rfl⟩, h, by simp⟩
  | .disc d r, bb, bs, bt, a, h => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := h
      obtain ⟨b₃, b₄, c₃, c₄, a₃, a₄, rfl, rfl, h3, h4, rfl⟩ := termBits_body_append r bb h2
      exact ⟨b₁ ++ b₃, b₄, c₁ ++ c₃, c₄, a₁ || a₃, a₄, by simp, by simp,
        ⟨b₁, b₃, c₁, c₃, a₁, a₃, rfl, rfl, h1, h3, rfl⟩, h4, by simp [Bool.or_assoc]⟩
  | .leg w r, bb, bs, bt, a, h => by
      obtain ⟨b₁, b₂, c₁, c₂, a₁, a₂, rfl, rfl, h1, h2, rfl⟩ := h
      obtain ⟨b₃, b₄, c₃, c₄, a₃, a₄, rfl, rfl, h3, h4, rfl⟩ := termBits_body_append r bb h2
      exact ⟨b₁ ++ b₃, b₄, c₁ ++ c₃, c₄, a₁ || a₃, a₄, by simp, by simp,
        ⟨b₁, b₃, c₁, c₃, a₁, a₃, rfl, rfl, h1, h3, rfl⟩, h4, by simp [Bool.or_assoc]⟩

theorem bitsIncl_body_append {ba bb : Body Letter (Piece P)} {x y : CExpr P.R.signature}
    (ha : BitsIncl Cat ws (Body.term (plusKinds Cat ws) ba) x) (hb : BitsIncl Cat ws (Body.term (plusKinds Cat ws) bb) y) :
    BitsIncl Cat ws (Body.term (plusKinds Cat ws) (ba.append bb)) (.tensor x y) := fun bs bt act h =>
  bitsIncl_tensor Cat ws ha hb bs bt act (termBits_body_append Cat ws ba bb h)

/-- **Two nodes side by side**: the disc of the construction (C1) of their two discs, the discs and legs of both, and
the local tensors in the ports of both when given, mark wires as the tensor product of their expansions. -/
theorem nodeBitsIncl_pair {na nb : NodeParts P} {x y : CExpr P.R.signature} {op : Option (Term Letter (Piece P))}
    (ha : NodeBitsIncl Cat ws na (some x)) (hb : NodeBitsIncl Cat ws nb (some y))
    (hp : ∀ t, op = some t → BitsIncl Cat ws t (.tensor x y)) :
    NodeBitsIncl Cat ws ⟨na.disc.bind fun da => nb.disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        na.body.bind fun ba => nb.body.map fun bb => ba.append bb, op⟩ (some (.tensor x y)) := by
  refine ⟨fun Δ e => ?_, fun b e => ?_, fun t e => ⟨_, rfl, hp t e⟩⟩
  · obtain ⟨da, hda, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨db, hdb, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x', hx, ix⟩ := ha.1 da hda
    obtain ⟨y', hy, iy⟩ := hb.1 db hdb
    cases hx; cases hy
    exact ⟨_, rfl, bitsIncl_tensor Cat ws ix (bitsIncl_tensor_nil Cat ws iy)⟩
  · obtain ⟨ba, hba, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨x', hx, ix⟩ := ha.2.1 ba hba
    obtain ⟨y', hy, iy⟩ := hb.2.1 bb hbb
    cases hx; cases hy
    exact ⟨_, rfl, bitsIncl_body_append Cat ws ix iy⟩

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (oleg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P)
  (oenv : ℕ → Option (CExpr P.R.signature)) (i : ℕ)

/-! ## The nodes -/

/-- **A juxtaposition of two contents.** -/
theorem nodeBitsIncl_juxt (a b : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a))
    (hb : NodeBitsIncl Cat ws (env b) (oenv b)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.juxt a b))
      (Cat.nodePlus ws oleg K legs oenv i (.juxt a b)) := by
  show NodeBitsIncl Cat ws ⟨(env a).disc.bind fun da => (env b).disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        (env a).body.bind fun ba => (env b).body.map fun bb => ba.append bb, none⟩
    ((oenv a).bind fun x => (oenv b).map fun y => .tensor x y)
  rcases hxa : oenv a with _ | x
  · rw [hxa] at ha
    refine ⟨fun Δ e => ?_, fun bd e => ?_, fun t e => by cases e⟩
    · obtain ⟨da, hda, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := ha.1 da hda; cases h
    · obtain ⟨ba, hba, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := ha.2.1 ba hba; cases h
  rcases hyb : oenv b with _ | y
  · rw [hyb] at hb
    refine ⟨fun Δ e => ?_, fun bd e => ?_, fun t e => by cases e⟩
    · obtain ⟨da, -, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨db, hdb, -⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := hb.1 db hdb; cases h
    · obtain ⟨ba, -, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨bb, hbb, -⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := hb.2.1 bb hbb; cases h
  rw [hxa] at ha; rw [hyb] at hb
  exact nodeBitsIncl_pair Cat ws ha hb fun t e => by cases e

/-- **A tensor product of two maps**: also the local tensors in the ports of both side by side. -/
theorem nodeBitsIncl_mtensor (a b : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a))
    (hb : NodeBitsIncl Cat ws (env b) (oenv b)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.mtensor a b))
      (Cat.nodePlus ws oleg K legs oenv i (.mtensor a b)) := by
  show NodeBitsIncl Cat ws ⟨(env a).disc.bind fun da => (env b).disc.map fun db =>
          .local (da.port ++ (db.port ++ [])) none (.disc da (.disc db .nil)),
        (env a).body.bind fun ba => (env b).body.map fun bb => ba.append bb,
        (env a).port.bind fun pa => (env b).port.map fun pb => .tensor pa pb⟩
    ((oenv a).bind fun x => (oenv b).map fun y => .tensor x y)
  rcases hxa : oenv a with _ | x
  · rw [hxa] at ha
    refine ⟨fun Δ e => ?_, fun bd e => ?_, fun t e => ?_⟩
    · obtain ⟨da, hda, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := ha.1 da hda; cases h
    · obtain ⟨ba, hba, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := ha.2.1 ba hba; cases h
    · obtain ⟨pa, hpa, -⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := ha.2.2 pa hpa; cases h
  rcases hyb : oenv b with _ | y
  · rw [hyb] at hb
    refine ⟨fun Δ e => ?_, fun bd e => ?_, fun t e => ?_⟩
    · obtain ⟨da, -, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨db, hdb, -⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := hb.1 db hdb; cases h
    · obtain ⟨ba, -, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨bb, hbb, -⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := hb.2.1 bb hbb; cases h
    · obtain ⟨pa, -, e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨pb, hpb, -⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨_, h, -⟩ := hb.2.2 pb hpb; cases h
  rw [hxa] at ha; rw [hyb] at hb
  refine nodeBitsIncl_pair Cat ws ha hb fun t e => ?_
  obtain ⟨pa, hpa, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨x', hx, ix⟩ := ha.2.2 pa hpa
  obtain ⟨y', hy, iy⟩ := hb.2.2 pb hpb
  cases hx; cases hy
  exact bitsIncl_tensor Cat ws ix iy

/-- **A fixed scalar times a node**: the parts and the expansion of the node. -/
theorem nodeBitsIncl_scalar (c a : ℕ) (ha : NodeBitsIncl Cat ws (env a) (oenv a)) :
    NodeBitsIncl Cat ws (nodeParts Cat ws leg K legs G env i (.scalar c a))
      (Cat.nodePlus ws oleg K legs oenv i (.scalar c a)) :=
  ha

end SymPlGH.Paper.Section14Composite
