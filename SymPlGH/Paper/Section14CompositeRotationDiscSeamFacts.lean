module

public import SymPlGH.Paper.Section14CompositeRotationDiscSeamNodes
public import SymPlGH.Paper.Section14PlusDiscRootPairings

@[expose] public section

/-!
# The disc of a node with the seams: its conditions, parts, pairings and front (Section 14.10, Lemma 14.43)

Under the hypotheses of the value of the discs, where the wires of the seams exist, the disc `Δ'` of a node with the
seams at the maps of rotated forms has the seams inserted into the disc `Δ` of the node (`discAt'_rel`), so that:

* `Δ'` is valid (C1)–(C3) and has the port and the front of `Δ` (`discAt'_valid`, `discAt'_port`, `discAt'_front`);
* its parts denote their values on listed letters (`discAt'_partsDen`): the parts of `Δ` do, and so do the inclusions
  and adjoints of the seams (`seamTerm_partsDen`);
* every pairing of its family has listed outer strings and is a closing or a rotation (`discAt'_plusPairings`);
* at the root of a closed record its front is empty (`discAt'_front_nil`).
-/

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct (Letter Word dualLetter CExpr WordProgram)
open SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {dimE : ℕ → ℕ} {K : RecordKit} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {r : Record} {cands : Bool → List Letter}

/-- **The local tensors in their ports of the seams denote their values on listed letters.** -/
theorem seamTerm_partsDen {ws : WordProgram} (h : PieceHyps Cat ws dimE) (hl : LegsRead Cat ws leg)
    {l : Term Letter (Section14Composite.Piece P)} (hs : SeamTerm Cat ws leg l) : PartsDen Cat ws l := by
  obtain ⟨w, a, hla, hw, i, j, kk, u, v, rfl, hu, hv, lu, lv⟩ := hs
  have hd := pieceVal_cden (pw := Cat.plusProgram ws) (a := ⟨.local, Cat.wrapOcc ws (leg i j) kk u v, u, v⟩)
    (cden_wrapOcc h (fun o a ha => hl i j o a ha) kk u v hu hv lu lv) rfl rfl
  have ha : PartsDen Cat ws (.atom ⟨.local, Cat.wrapOcc ws (leg i j) kk u v, u, v⟩) := partsDen_atom Cat ws hd lu lv
  rcases hla with rfl | rfl
  · exact partsDen_tensor Cat ws (partsDen_ident Cat ws hw) ha
  · exact partsDen_tensor Cat ws ha (partsDen_ident Cat ws hw)

/-- **The disc of a node with the seams has the seams inserted into the disc of the node.** -/
theorem discAt'_exists (hS : SeamWiresExist Cat r.program cands) {i : ℕ} {Δ' : Disc Letter (Section14Composite.Piece P)}
    (hΔ' : Record.discAt' Cat leg cands K r i = some Δ') :
    ∃ Δ, Record.discAt Cat leg K r i = some Δ ∧ SeamRelP Cat r.program leg Δ' Δ := by
  have h := discAt'_rel (Cat := Cat) (leg := leg) cands K r hS i
  rw [hΔ'] at h
  rcases orel_elim h with ⟨h1, -⟩ | ⟨a', a, h1, h2, h3⟩
  · cases h1
  · cases h1; exact ⟨a, h2, h3⟩

/-- **The disc of a node with the seams is defined where the disc of the node is.** -/
theorem discAt'_isSome (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    {Δ : Disc Letter (Section14Composite.Piece P)} (hΔ : Record.discAt Cat leg K r i = some Δ) :
    ∃ Δ', Record.discAt' Cat leg cands K r i = some Δ' ∧ SeamRelP Cat r.program leg Δ' Δ := by
  have h := discAt'_rel (Cat := Cat) (leg := leg) cands K r hS i
  rw [hΔ] at h
  rcases orel_elim h with ⟨-, h2⟩ | ⟨a', a, h1, h2, h3⟩
  · cases h2
  · cases h2; exact ⟨a', h1, h3⟩

/-- **The disc of a node with the seams is valid** (C1)–(C3). -/
theorem discAt'_valid (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hS : SeamWiresExist Cat r.program cands) {i : ℕ} (hi : i < r.exprs.length)
    {Δ' : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ') :
    Δ'.Valid (plusKinds Cat r.program) := by
  obtain ⟨Δ, hΔ, hr⟩ := discAt'_exists hS hΔ'
  exact SeamRel.valid hr (discAt_valid H hnc hi hΔ)

/-- **The disc of a node with the seams has the port of the disc of the node.** -/
theorem discAt'_port (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    {Δ' Δ : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ')
    (hΔ : Record.discAt Cat leg K r i = some Δ) : Δ'.port = Δ.port := by
  obtain ⟨Δ₀, hΔ₀, hr⟩ := discAt'_exists hS hΔ'
  rw [hΔ] at hΔ₀; cases hΔ₀
  exact SeamRel.port hr

/-- **The disc of a node with the seams has the front of the disc of the node.** -/
theorem discAt'_front (hS : SeamWiresExist Cat r.program cands) {i : ℕ}
    {Δ' Δ : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ')
    (hΔ : Record.discAt Cat leg K r i = some Δ) :
    Δ'.front (plusKinds Cat r.program) = Δ.front (plusKinds Cat r.program) := by
  obtain ⟨Δ₀, hΔ₀, hr⟩ := discAt'_exists hS hΔ'
  rw [hΔ] at hΔ₀; cases hΔ₀
  exact SeamRel.front hr

/-- **The disc with the seams of the root of a closed record has the empty front.** -/
theorem discAt'_front_nil (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {root : ℕ}
    (hroot : root < r.exprs.length) (htgt : (nodeValue K r root).tgt = [])
    {Δ' : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r root = some Δ') :
    Δ'.front (plusKinds Cat r.program) = [] := by
  obtain ⟨Δ, hΔ, hr⟩ := discAt'_exists hS hΔ'
  rw [SeamRel.front hr]
  exact discAt_front_nil H hnc hrot hroot htgt hΔ

/-- **The parts of the disc of a node with the seams denote their values on listed letters.** -/
theorem discAt'_partsDen (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ} (hi : i < r.exprs.length)
    {Δ' : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ') :
    PartsDen Cat r.program (Δ'.term (plusKinds Cat r.program)) := by
  obtain ⟨Δ, hΔ, hr⟩ := discAt'_exists hS hΔ'
  have hd := ((nodes_val H hnc hrot i hi).1 Δ (by rw [← Record.discAt_eq]; exact hΔ)).1
  exact SeamRel.termGood hr (fun l hl => seamTerm_partsDen H.pieces H.legs hl) (by simp) hd

/-- **The pairings of the disc of a node with the seams** (Lemma 14.43): every pairing of its family has listed outer
strings and is the cap of a port (a closing) or the cap of the leaves of the listed string `Y^∨` (a rotation). -/
theorem discAt'_plusPairings (H : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands) {i : ℕ} (hi : i < r.exprs.length)
    {Δ' : Disc Letter (Section14Composite.Piece P)} (hΔ' : Record.discAt' Cat leg cands K r i = some Δ') :
    PlusPairings Cat r.program Δ' := by
  obtain ⟨Δ, hΔ, hr⟩ := discAt'_exists hS hΔ'
  have hp := discAt_plusPairings H hnc hrot hi hΔ
  intro e' he' d' Lw Y Rw a hx
  obtain ⟨e, he, d, h1, -⟩ := SeamRel.pairing_mem hr e' he' d' Lw Y Rw a hx
  exact hp e he d Lw Y Rw a h1

end SymPlGH.Paper.Section14Record
