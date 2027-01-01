module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNodePlus

/-!
# Expansions over one program (Lemma 14.8)

Over an unchanged program the renaming of the addresses of the expansion is the identity (`plusRen_self`,
`renameP_self`), so an old node of a record whose expressions grow over the same program keeps its expansion with
markers (`nodeTagged_grow_same`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

theorem plusRen_self (ws : WordProgram) (a : ℕ) : Cat.plusRen ws ws a = a := by
  have hl : ∀ b, Cat.lowRen ws ws b = b := fun b => by unfold PlusCatalogue.lowRen; split <;> omega
  unfold PlusCatalogue.plusRen
  simp only [hl]
  split
  · rfl
  · split
    · omega
    · split
      · have := Nat.div_add_mod (a - 2 * Cat.n1 ws) 16; omega
      · split
        · have := Nat.div_add_mod (a - 18 * Cat.n1 ws) (4 * Cat.letters.length); omega
        · omega

theorem renameP_self {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, renameP (fun a => a) c = c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => by simp only [renameP, renameP_self f, renameP_self g]
  | .tensor f g => by simp only [renameP, renameP_self f, renameP_self g]

variable (K : RecordKit)

/-- **An old node keeps its expansion with markers** when the expressions grow over the same program. -/
theorem nodeTagged_grow_same {r r' : Record} (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hB : Backward r.program) (hT : r.WellTyped K) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hEB : r.ExprsBackward) (hcov : Record.Covered Cat K r) (hp : r'.program = r.program)
    (he : ∃ new, r'.exprs = r.exprs ++ new) {c : ℕ} (hc : c < r.exprs.length) :
    Record.nodeTagged Cat K r' c = Record.nodeTagged Cat K r c := by
  have h : r.Extends r' := ⟨⟨[], by rw [hp, List.append_nil]⟩, he⟩
  rw [nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hB hT hbelow hEB hcov h hc]
  have e : extRen Cat r r' = fun a => a := by funext a; show Cat.plusRen r.program r'.program a = a; rw [hp, plusRen_self]
  rw [e, renameP_self]

/-- **The expansion with markers of a rotated node**: the rotation of the expansion of the node it rotates by the
ports of the items of its first letters. -/
theorem nodeTagged_rotate (r : Record) {i a n : ℕ} (hi : i < r.exprs.length) (he : r.exprs[i] = .rotate a n)
    (ha : a < i) {T₁ T₂ : List Item} (hl : r.exprLegs K a = some ([], T₁ ++ T₂))
    (hs : splitItems r.program n (T₁ ++ T₂) = some (T₁, T₂)) {X : CExpr P.R.signature}
    (hX : (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD a none = some X) :
    Record.nodeTagged Cat K r i = Cat.rotE r.program X (Cat.ports r.program T₁) (Cat.ports r.program T₂) ∧
      Record.nodeTagged Cat K r a = X := by
  refine ⟨?_, by unfold Record.nodeTagged; rw [hX]; rfl⟩
  unfold Record.nodeTagged
  rw [PlusCatalogue.plusFrom_rotate Cat r.program _ K _ _ hi he ha, hX]
  simp only [Option.bind_some, hl, hs, Option.map_some, Option.getD_some]

end SymPlGH.Paper.Section14Record
