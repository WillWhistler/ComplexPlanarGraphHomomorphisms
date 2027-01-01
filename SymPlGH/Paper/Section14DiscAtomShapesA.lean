module

public import SymPlGH.Paper.Section14DiscLinkedRot

/-!
# The shapes of the parts of the discs: cups, identities, juxtapositions, tensor products and scalars
(Section 14.10, Lemma 14.55)

The parts of the nodes of the expressions that are cups, identities, juxtapositions of two contents, tensor
products of two maps and fixed scalars times a node have their blocks and their shapes (`NodeFacts`), when the parts
of the earlier nodes have theirs: the cup of a node is a bend, an identity is a leg on listed letters, a
juxtaposition and a tensor product put the discs and legs of both nodes side by side, and a scalar keeps its node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## Cups -/
theorem atomShapes_cupAtom {X : Word} (hX : Cat.Listed X) : AtomShapes Cat ws (.atom ((plusKinds Cat ws).cup X)) :=
  atomShapes_atom Cat ws (pieceShape_cup Cat ws hX)

/-! ## The discs and legs of two constructions (C1) side by side -/

theorem termBlocks_bodyAppend : ∀ (ba bb : Body Letter (Piece P)),
    TermBlocks Cat ws (Body.term (plusKinds Cat ws) ba) → TermBlocks Cat ws (Body.term (plusKinds Cat ws) bb) →
      TermBlocks Cat ws (Body.term (plusKinds Cat ws) (ba.append bb))
  | .nil, _, _, hb => hb
  | .disc d rest, bb, ha, hb => by
      unfold TermBlocks at ha hb ⊢
      simp only [Body.append, Body.term, flatten] at ha ⊢
      cases ha with
      | tensor h1 h2 => exact .tensor h1 (termBlocks_bodyAppend rest bb h2 hb)
  | .leg w rest, bb, ha, hb => by
      unfold TermBlocks at ha hb ⊢
      simp only [Body.append, Body.term, flatten] at ha ⊢
      cases ha with
      | tensor h1 h2 => exact .tensor h1 (termBlocks_bodyAppend rest bb h2 hb)

theorem atomShapes_bodyAppend : ∀ (ba bb : Body Letter (Piece P)),
    AtomShapes Cat ws (Body.term (plusKinds Cat ws) ba) → AtomShapes Cat ws (Body.term (plusKinds Cat ws) bb) →
      AtomShapes Cat ws (Body.term (plusKinds Cat ws) (ba.append bb))
  | .nil, _, _, hb => hb
  | .disc d rest, bb, ha, hb => by
      simp only [Body.append, Body.term] at ha ⊢
      rw [atomShapes_tensor_iff] at ha ⊢
      exact ⟨ha.1, atomShapes_bodyAppend rest bb ha.2 hb⟩
  | .leg w rest, bb, ha, hb => by
      simp only [Body.append, Body.term] at ha ⊢
      rw [atomShapes_tensor_iff] at ha ⊢
      exact ⟨ha.1, atomShapes_bodyAppend rest bb ha.2 hb⟩

theorem atomShapes_identNil : AtomShapes Cat ws (.ident ([] : Word)) :=
  atomShapes_ident Cat ws (fun _ h => by simp at h)

/-- **The disc of a juxtaposition of two contents** has its blocks and shapes when the discs of both have theirs. -/
theorem termBlocks_juxtDisc (p : Word) {da db : Disc Letter (Piece P)}
    (ha : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) da)) (hb : TermBlocks Cat ws (Disc.term (plusKinds Cat ws) db)) :
    TermBlocks Cat ws (Disc.term (plusKinds Cat ws) (.local p none (.disc da (.disc db .nil)))) := by
  simp only [Disc.term, Body.term]
  exact StartBlocks.tensor ha (StartBlocks.tensor hb (termBlocks_ident Cat ws _))

theorem atomShapes_juxtDisc (p : Word) {da db : Disc Letter (Piece P)}
    (ha : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) da)) (hb : AtomShapes Cat ws (Disc.term (plusKinds Cat ws) db)) :
    AtomShapes Cat ws (Disc.term (plusKinds Cat ws) (.local p none (.disc da (.disc db .nil)))) := by
  simp only [Disc.term, Body.term]
  exact atomShapes_tensor Cat ws ha (atomShapes_tensor Cat ws hb (atomShapes_identNil Cat ws))

/-! ## The nodes -/

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (K : RecordKit)
  (legs : ℕ → Option (List Item × List Item)) (G : List ℕ) (env : ℕ → NodeParts P) (i : ℕ)

/-- **The parts of the cup of a node have their blocks and their shapes**: the disc of the bend. -/
theorem nodeFacts_cup (_hL : Cat.WordsListed ws) (_henv : ∀ j, NodeFacts Cat ws (env j)) (p : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.cup p)) := by
  simp only [nodeParts]
  refine ⟨⟨fun Δ h => ?_, fun b h => ?_, fun t h => ?_⟩, ⟨fun Δ h => ?_, fun b h => ?_, fun t h => ?_⟩⟩ <;>
    simp only [Option.some.injEq] at h <;> subst h <;> try simp only [Disc.term, Body.term]
  · exact termBlocks_cup Cat ws _
  · exact StartBlocks.tensor (termBlocks_cup Cat ws _) (termBlocks_ident Cat ws _)
  · exact termBlocks_cup Cat ws _
  · exact atomShapes_cupAtom Cat ws (flatW_in_letters Cat _)
  · exact atomShapes_tensor Cat ws (atomShapes_cupAtom Cat ws (flatW_in_letters Cat _)) (atomShapes_identNil Cat ws)
  · exact atomShapes_cupAtom Cat ws (flatW_in_letters Cat _)

/-- **The parts of an identity have their blocks and their shapes**: a leg on listed letters. -/
theorem nodeFacts_ident (_hL : Cat.WordsListed ws) (_henv : ∀ j, NodeFacts Cat ws (env j)) (p : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.ident p)) := by
  simp only [nodeParts]
  refine ⟨⟨fun Δ h => ?_, fun b h => ?_, fun t h => ?_⟩, ⟨fun Δ h => ?_, fun b h => ?_, fun t h => ?_⟩⟩
  · cases h
  · simp only [Option.some.injEq] at h; subst h; simp only [Body.term]
    exact StartBlocks.tensor (termBlocks_ident Cat ws _) (termBlocks_ident Cat ws _)
  · simp only [Option.some.injEq] at h; subst h; exact termBlocks_ident Cat ws _
  · cases h
  · simp only [Option.some.injEq] at h; subst h; simp only [Body.term]
    exact atomShapes_tensor Cat ws (atomShapes_ident Cat ws (flatW_in_letters Cat _)) (atomShapes_identNil Cat ws)
  · simp only [Option.some.injEq] at h; subst h; exact atomShapes_ident Cat ws (flatW_in_letters Cat _)

/-- **The parts of a juxtaposition of two contents have their blocks and their shapes**, when those of both
contents have theirs. -/
theorem nodeFacts_juxt (_hL : Cat.WordsListed ws) (henv : ∀ j, NodeFacts Cat ws (env j)) (a b : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.juxt a b)) := by
  obtain ⟨⟨ad, ab, -⟩, ⟨sd, sb, -⟩⟩ := henv a
  obtain ⟨⟨ad', ab', -⟩, ⟨sd', sb', -⟩⟩ := henv b
  simp only [nodeParts]
  refine ⟨⟨fun Δ h => ?_, fun bd h => ?_, fun t h => ?_⟩, ⟨fun Δ h => ?_, fun bd h => ?_, fun t h => ?_⟩⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨da, hda, db, hdb, rfl⟩ := h
    exact termBlocks_juxtDisc Cat ws _ (ad da hda) (ad' db hdb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
    exact termBlocks_bodyAppend Cat ws ba bb (ab ba hba) (ab' bb hbb)
  · cases h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨da, hda, db, hdb, rfl⟩ := h
    exact atomShapes_juxtDisc Cat ws _ (sd da hda) (sd' db hdb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
    exact atomShapes_bodyAppend Cat ws ba bb (sb ba hba) (sb' bb hbb)
  · cases h

/-- **The parts of a tensor product of two maps have their blocks and their shapes**, when those of both maps have
theirs. -/
theorem nodeFacts_mtensor (_hL : Cat.WordsListed ws) (henv : ∀ j, NodeFacts Cat ws (env j)) (a b : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.mtensor a b)) := by
  obtain ⟨⟨ad, ab, ap⟩, ⟨sd, sb, sp⟩⟩ := henv a
  obtain ⟨⟨ad', ab', ap'⟩, ⟨sd', sb', sp'⟩⟩ := henv b
  simp only [nodeParts]
  refine ⟨⟨fun Δ h => ?_, fun bd h => ?_, fun t h => ?_⟩, ⟨fun Δ h => ?_, fun bd h => ?_, fun t h => ?_⟩⟩
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨da, hda, db, hdb, rfl⟩ := h
    exact termBlocks_juxtDisc Cat ws _ (ad da hda) (ad' db hdb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
    exact termBlocks_bodyAppend Cat ws ba bb (ab ba hba) (ab' bb hbb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, rfl⟩ := h
    exact StartBlocks.tensor (ap pa hpa) (ap' pb hpb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨da, hda, db, hdb, rfl⟩ := h
    exact atomShapes_juxtDisc Cat ws _ (sd da hda) (sd' db hdb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ba, hba, bb, hbb, rfl⟩ := h
    exact atomShapes_bodyAppend Cat ws ba bb (sb ba hba) (sb' bb hbb)
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, rfl⟩ := h
    exact atomShapes_tensor Cat ws (sp pa hpa) (sp' pb hpb)

/-- **The parts of a fixed scalar times a node** are those of the node. -/
theorem nodeFacts_scalar (_hL : Cat.WordsListed ws) (henv : ∀ j, NodeFacts Cat ws (env j)) (c : ℕ) (a : ℕ) :
    NodeFacts Cat ws (nodeParts Cat ws leg K legs G env i (.scalar c a)) := by
  simp only [nodeParts]; exact henv a

end SymPlGH.Paper.Section14Composite
