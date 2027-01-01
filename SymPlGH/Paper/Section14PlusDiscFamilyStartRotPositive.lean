module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamRelR
public import SymPlGH.Paper.Section14PlusDiscFamilyStartSign
public import SymPlGH.Paper.Section14DiscLinkedShapes

/-!
# Orientation and shapes of the local tensors inserted at rotations

The only read of the new layers is at the source of an inclusion. Its
letter is the dual current, independently of the choice of the wire.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- Every seam part is a single block with positive reader orientations and its full local shape. -/
theorem rotSeamPiece_block {a : Piece P} (ha : SeamPieceR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) a) :
    DiscPositiveBlock Cat r.program a.expr ∧ PieceShape Cat r.program a ∧ a.kind = .local := by
  obtain ⟨i, kk, s, M, ⟨tR, tL, j, k, he⟩, hM, h⟩ := ha
  have hcol : Cat.Listed (colourPair Cat s) := colourPair_listed Cat s
  have hc : Cat.Listed [(M, true)] := by simp [PlusCatalogue.Listed, hM]
  rcases h with ⟨ji, hji, rfl, -, -⟩ | ⟨ja, hja, rfl, -, -⟩
  · have hs : LegStarts Cat (Record.discLeg Cat K r i ji) [(M, true)] (colourPair Cat s) :=
      legStarts_rotMap_incl Cat K he (by omega) s
    have hb := legsOK_discLeg Cat K r hs hc hcol
    refine ⟨⟨_, kk, _, _, hb, ?_, rfl⟩, pieceShape_block Cat r.program hb, rfl⟩
    constructor
    · intro p b hget _ _
      rcases p with _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst b
        rfl
      · simp at hget
    · intro p b _ _ hne
      exact (hne (discLeg_rotMap_other Cat K he (by simp) b)).elim
  · have hs : LegStarts Cat (Record.discLeg Cat K r i ja) (colourPair Cat s) [(M, true)] :=
      legStarts_rotMap_adj Cat K he s
    have hb := legsOK_discLeg Cat K r hs hcol hc
    refine ⟨⟨_, kk, _, _, hb, ?_, rfl⟩, pieceShape_block Cat r.program hb, rfl⟩
    constructor <;> intro p b _ _ hne <;>
      exact (hne (discLeg_rotMap_other Cat K he (by omega) b)).elim

/-- The hypothesis for the comparison of disc terms at each inserted seam. -/
theorem rotSeamTerm_positive (l : Term Letter (Piece P)) (hl : SeamTermR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) l) :
    TermGood (fun a => DiscPositive Cat r.program a.expr) (fun _ => True) l := by
  obtain ⟨w,a,h,-,ha⟩ := hl
  have hb : DiscPositive Cat r.program a.expr := .block (rotSeamPiece_block Cat K r ha).1
  rcases h with rfl | rfl
  · exact termGood_tensor.mpr ⟨termGood_ident.mpr trivial, termGood_atom.mpr hb⟩
  · exact termGood_tensor.mpr ⟨termGood_atom.mpr hb, termGood_ident.mpr trivial⟩

theorem rotSeamRel_positive {Δ' Δ : Disc Letter (Piece P)}
    (h : SeamRelPR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) Δ' Δ) :
    TermGood (fun a => DiscPositive Cat r.program a.expr) (fun _ => True) (Disc.term (plusKinds Cat r.program) Δ) →
      TermGood (fun a => DiscPositive Cat r.program a.expr) (fun _ => True) (Disc.term (plusKinds Cat r.program) Δ') :=
  SeamRel.termGood h.toR (rotSeamTerm_positive Cat K r) trivial

theorem discPositive_idPorts (ws : WordProgram) : ∀ ps : List (ℕ × Bool), DiscPositive Cat ws (Cat.idPorts ws ps)
  | [] => .identity _
  | [_] => .identity _
  | _ :: _ :: ps => .tensor (.identity _) (discPositive_idPorts ws (_ :: ps))

theorem discPositive_flatten (ws : WordProgram) (t : Term Letter (Piece P))
    (h : TermGood (fun a => DiscPositive Cat ws a.expr) (fun _ => True) t) :
    DiscPositive Cat ws (flatten Cat ws t) := by
  induction t with
  | atom a => exact h.1 a (by simp [Term.parts])
  | ident _ => exact discPositive_idPorts Cat ws _
  | comp _ _ hf hg => exact .comp (hf (termGood_comp.mp h).1) (hg (termGood_comp.mp h).2)
  | tensor _ _ hf hg => exact .tensor (hf (termGood_tensor.mp h).1) (hg (termGood_tensor.mp h).2)

theorem discAt'_rot_exists (cands : Bool → List Letter) (hS : SeamWiresExist Cat r.program cands)
    {i : ℕ} {Δ' : Disc Letter (Piece P)}
    (hd : Record.discAt' Cat (Record.discLeg Cat K r) cands K r i = some Δ') :
    ∃ Δ, Record.discAt Cat (Record.discLeg Cat K r) K r i = some Δ ∧
      SeamRelPR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) Δ' Δ := by
  have h := discAt'_relR Cat (Record.discLeg Cat K r) cands K r hS i
  rw [hd] at h
  rcases orel_elim h with ⟨h1, -⟩ | ⟨a', a, h1, h2, h3⟩
  · cases h1
  · cases h1; exact ⟨a, h2, h3⟩

theorem discAt'_positive (cands : Bool → List Letter) (hS : SeamWiresExist Cat r.program cands)
    {i : ℕ} {Δ' : Disc Letter (Piece P)}
    (hd : Record.discAt' Cat (Record.discLeg Cat K r) cands K r i = some Δ') :
    ∃ Δ, Record.discAt Cat (Record.discLeg Cat K r) K r i = some Δ ∧
      (TermGood (fun a => DiscPositive Cat r.program a.expr) (fun _ => True)
        (Disc.term (plusKinds Cat r.program) Δ) →
      DiscPositive Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ'))) := by
  obtain ⟨Δ,hΔ,hrel⟩ := discAt'_rot_exists Cat K r cands hS hd
  exact ⟨Δ,hΔ,fun h => discPositive_flatten Cat _ _ (rotSeamRel_positive Cat K r hrel h)⟩


end SymPlGH.Paper.Section14Composite
