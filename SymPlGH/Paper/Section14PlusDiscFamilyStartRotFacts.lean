module

public import SymPlGH.Paper.Section14PlusDiscFamilyStartRotPositive
public import SymPlGH.Paper.Section14DiscAtomShapesB

/-!
# The starts and shapes after inserting the seams

A cut between two terms cannot split the three factors of a block.
The second term would start with a bare coupon. This gives a description
of the term facts on individual parts and identities, to which the
comparison of disc terms applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

section Decompose

private def noFirstCoupon (c : CExpr P.R.signature) : Prop :=
  ∀ k, c ≠ .occ k ∧ ∀ g, c ≠ .comp (.occ k) g

private theorem noFirstCoupon_comp {f g : CExpr P.R.signature} (h : noFirstCoupon (P := P) f) :
    noFirstCoupon (P := P) (.comp f g) := by
  intro k
  simp [(h k).1]

private theorem noFirstCoupon_wrap (lg : ℕ → Letter → CExpr P.R.signature)
    (k : Fin P.R.signature.coupons) (u v : Word) :
    noFirstCoupon (P := P) (Cat.wrapOcc ws lg k u v) := by
  intro j
  cases u <;> simp [PlusCatalogue.wrapOcc, PlusCatalogue.readsAt]

private theorem noFirstCoupon_blocks {c : CExpr P.R.signature} {B : CExpr P.R.signature → Prop}
    (h : BlocksOf (P := P) B c) (hb : ∀ c, B c → noFirstCoupon (P := P) c) :
    noFirstCoupon (P := P) c := by
  induction h with
  | identity _ | cup _ | cap _ | table _ _ _ | tensor _ _ _ _ => intro j; simp
  | comp _ _ hf _ => exact noFirstCoupon_comp hf
  | block h => exact hb _ h

private theorem noFirstCoupon_piece {a : Piece P} (h : PieceShape Cat ws a) :
    noFirstCoupon (P := P) a.expr := by
  by_cases hk : a.kind = .local
  · refine noFirstCoupon_blocks (startBlocks_blocksOf Cat ws (h.1 hk).1) ?_
    rintro _ ⟨lg,k,u,v,-,rfl⟩
    exact noFirstCoupon_wrap Cat ws lg k u v
  · exact noFirstCoupon_blocks (h.2.1 hk) (fun _ h => h.elim)

private theorem noFirstCoupon_term {t : Term Letter (Piece P)} (h : AtomShapes Cat ws t) :
    noFirstCoupon (P := P) (flatten Cat ws t) := by
  induction t with
  | atom a => exact noFirstCoupon_piece Cat ws (((atomShapes_iff Cat ws _).mp h).1 a (by simp [Term.parts]))
  | ident w => exact noFirstCoupon_blocks (blocksOf_idPorts Cat ws (leafPorts Cat ws w)) (fun _ h => h.elim)
  | tensor _ _ _ _ => intro j; simp [flatten]
  | comp _ _ hf _ => exact noFirstCoupon_comp (hf ((atomShapes_comp_iff Cat ws).mp h).1)

/-- The term facts are equivalent to the starts and shapes of the parts and the listed identities. -/
theorem termFacts_iff_termGood (t : Term Letter (Piece P)) :
    TermFacts Cat ws t ↔
      TermGood (fun a => StartBlocks Cat ws a.expr ∧ PieceShape Cat ws a) Cat.Listed t := by
  induction t with
  | atom a =>
      rw [termGood_atom]
      exact ⟨fun h => ⟨h.1, h.atom_shape⟩, fun h => termFacts_atom h.1 h.2⟩
  | ident w =>
      rw [termGood_ident]
      exact ⟨fun h => h.ident_listed, termFacts_ident⟩
  | tensor f g hf hg =>
      rw [termGood_tensor, ← hf, ← hg]
      exact ⟨termFacts_tensor_inv, fun h => termFacts_tensor h.1 h.2⟩
  | comp f g hf hg =>
      rw [termGood_comp, ← hf, ← hg]
      refine ⟨fun h => termFacts_comp_inv h ?_, fun h => termFacts_comp h.1 h.2⟩
      exact fun k => (noFirstCoupon_term Cat ws (((atomShapes_comp_iff Cat ws).mp h.2).2) k).2

end Decompose

variable (K : RecordKit) (r : Record)

theorem rotSeamTerm_termFacts (l : Term Letter (Piece P))
    (hl : SeamTermR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) l) :
    TermFacts Cat r.program l := by
  obtain ⟨w,a,h,hw,ha⟩ := hl
  obtain ⟨-,hshape,hlocal⟩ := rotSeamPiece_block Cat K r ha
  have hb := termFacts_atom (hshape.1 hlocal).1 hshape
  rcases h with rfl | rfl
  · exact termFacts_tensor (termFacts_ident hw) hb
  · exact termFacts_tensor hb (termFacts_ident hw)

/-- An insertion preserves both the starts of the expression and the shapes of the parts. -/
theorem rotSeamRel_termFacts {Δ' Δ : Disc Letter (Piece P)}
    (h : SeamRelPR Cat r.program (Record.discLeg Cat K r) (Record.RotAt r) Δ' Δ) :
    TermFacts Cat r.program (Disc.term (plusKinds Cat r.program) Δ) →
      TermFacts Cat r.program (Disc.term (plusKinds Cat r.program) Δ') := by
  rw [termFacts_iff_termGood, termFacts_iff_termGood]
  exact SeamRel.termGood h.toR (fun l hl =>
    (termFacts_iff_termGood Cat r.program l).mp (rotSeamTerm_termFacts Cat K r l hl)) (by simp)

/-- The two inputs for the marking argument at a node of the record, with seams. -/
theorem discAt'_starts_shapes (cands : Bool → List Letter) (hS : SeamWiresExist Cat r.program cands)
    {i : ℕ} {Δ' : Disc Letter (Piece P)}
    (hd : Record.discAt' Cat (Record.discLeg Cat K r) cands K r i = some Δ') :
    ∃ Δ, Record.discAt Cat (Record.discLeg Cat K r) K r i = some Δ ∧
      ((StartBlocks Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) ∧
        AtomShapes Cat r.program (Disc.term (plusKinds Cat r.program) Δ)) →
      StartBlocks Cat r.program (flatten Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) ∧
        AtomShapes Cat r.program (Disc.term (plusKinds Cat r.program) Δ')) := by
  obtain ⟨Δ,hΔ,hrel⟩ := discAt'_rot_exists Cat K r cands hS hd
  exact ⟨Δ,hΔ,rotSeamRel_termFacts Cat K r hrel⟩


end SymPlGH.Paper.Section14Composite
