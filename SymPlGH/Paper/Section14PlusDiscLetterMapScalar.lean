module

public import SymPlGH.Paper.Section14PlusDiscLetterMap
public import SymPlGH.Paper.Section14RecordPlusValueNodes
public import SymPlGH.Paper.Section14PlusDiscGeomSeamParts

/-!
# A scalar times a node at the letter map (Section 14.10, Lemma 14.47)

A scalar times a node `a` has the expansion of `a`, the parts of `a` in the family with seams, and the letter entries
of `a` standing at the same leaf of `D⁺`; so the matching of the node is that of `a`. Also the written-out disc of a
juxtaposition or of a tensor product of two nodes, and the written-out local tensor in the port of a tensor product of
maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The expansion of a scalar times a node** is that of the node. -/
theorem Record.xAt_scalar {i a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i) :
    Record.xAt Cat K r i = Record.xAt Cat K r a := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  unfold Record.xAt
  rw [plusAt_eq _ _ _ _ _ hi, he']
  simp [PlusCatalogue.nodePlus, ha]

/-- The leaf of the child of a node at the empty path is the leaf of the node. -/
theorem Record.childOff_nil (i o : ℕ) : Record.childOff Cat K r i [] o = o := by
  unfold Record.childOff
  cases Record.xAt Cat K r i <;> rfl

/-- **The letter entries of a scalar times a node** standing at the leaf `o` are those of the node. -/
theorem Record.letterEs'_scalar (ext : ExtLetterEs) {i a s : ℕ} (he : r.exprs[i]? = some (.scalar s a))
    (ha : a < i) (o : ℕ) :
    Record.letterEs' Cat K r leg cands ext i o = Record.letterEs' Cat K r leg cands ext a o := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [Record.letterEs', dite_eq_left_of_eq_true (eq_true hi)]
  simp only [he', ha, dite_true, Record.childOff_nil]

/-- **The parts of a scalar times a node** in the family with seams are those of the node. -/
theorem Record.partsAt'_scalar {i a s : ℕ} (he : r.exprs[i]? = some (.scalar s a)) (ha : a < i) :
    Record.partsAt' Cat leg cands K r i = Record.partsAt' Cat leg cands K r a := by
  obtain ⟨hi, he'⟩ := List.getElem?_eq_some_iff.mp he
  rw [partsAt'_eq Cat leg cands K r i hi, he']
  simp [nodePartsWith, nodeParts, ha]

variable (ws : WordProgram)

/-- **The written-out disc of a juxtaposition or of a tensor product of two nodes**: `T_{Δ_a} ⊗ (T_{Δ_b} ⊗ 1)`, the
last factor the identity of the empty string. -/
theorem flatten_juxtDisc (U : Word) (da db : Disc Letter (Piece P)) :
    flatten Cat ws (Disc.term (plusKinds Cat ws) (.local U none (.disc da (.disc db .nil)))) =
      .tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) da))
        (.tensor (flatten Cat ws (Disc.term (plusKinds Cat ws) db)) (Cat.idPorts ws [])) := rfl

/-- **The written-out local tensor in the port of a tensor product of maps.** -/
theorem flatten_tensor (pa pb : Term Letter (Piece P)) :
    flatten Cat ws (.tensor pa pb) = .tensor (flatten Cat ws pa) (flatten Cat ws pb) := rfl

end SymPlGH.Paper.Section14Composite
