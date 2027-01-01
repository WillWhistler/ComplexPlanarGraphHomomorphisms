module

public import SymPlGH.Even.Direct.TwistZstarPositions

/-!
# The images of the starts under free words of the lists commute with the operation

Lemmas 14.34, 14.36 and 14.37 (the position of a letter is the slot image of its start
variable under the product of the decorations on its path), Lemma 14.36 (slot images of group words
commute with the operation), read at the lifts (Lemma 13.28: a position computed from a
start by successive lists or inverse lists is a homomorphism on `Z`).

A word of the free group on the occurrences is evaluated at the lists of the occurrences (`FreeGroup.lift`). On a layout
closed under a slot operation, the lists of three points of `Z` and of their combination form commuting quadruples
(`TwistLayout.reads_combine`), and these form a subgroup, so the four values of every word commute
(`TwistLayout.freeValue_commutes`). So:

* `TwistLayout.freeLabel`: the label at a point of `Z` of the image of a start, a start of the layout at its decoded
  position or a fixed slot, under the value of a free word at the decoded lists;
* `TwistLayout.freeLabel_combine`: **this label carries the combination of three points of `Z` to the combination of
  their labels**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

namespace TwistLayout

variable {d : ℕ} {σ : SlotFrame d} {n : ℕ} {L : TwistLayout σ n} {operation : Fin d → Fin d → Fin d → Fin d}
  (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

include hinj in
/-- **The values of a free word at the lists of three points of `Z` and of their combination commute with the
operation** (Lemma 13.28): every quadruple of lists of an occurrence commutes, and the commuting quadruples form a
subgroup. -/
theorem freeValue_commutes {l₁ l₂ l₃ l : Fin L.occurrences → Equiv.Perm σ.Slot}
    (h : ∀ f, L.quad l₁ l₂ l₃ l f ∈ hop.commuting hinj) (W : FreeGroup ℕ) :
    hop.Commutes (FreeGroup.lift (L.leafOf l₁) W, FreeGroup.lift (L.leafOf l₂) W, FreeGroup.lift (L.leafOf l₃) W,
      FreeGroup.lift (L.leafOf l) W) := by
  have mem : FreeGroup.lift (L.quad l₁ l₂ l₃ l) W ∈ hop.commuting hinj :=
    FreeGroup.range_lift_le (by rintro _ ⟨f, rfl⟩; exact h f) (MonoidHom.mem_range.mpr ⟨W, rfl⟩)
  have p₁ : (FreeGroup.lift (L.quad l₁ l₂ l₃ l) W).1 = FreeGroup.lift (L.leafOf l₁) W :=
    FreeGroup.lift_unique ((MonoidHom.fst _ _).comp (FreeGroup.lift (L.quad l₁ l₂ l₃ l)))
      (fun x => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl)
  have p₂ : (FreeGroup.lift (L.quad l₁ l₂ l₃ l) W).2.1 = FreeGroup.lift (L.leafOf l₂) W :=
    FreeGroup.lift_unique (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp (FreeGroup.lift (L.quad l₁ l₂ l₃ l)))
      (fun x => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl)
  have p₃ : (FreeGroup.lift (L.quad l₁ l₂ l₃ l) W).2.2.1 = FreeGroup.lift (L.leafOf l₃) W :=
    FreeGroup.lift_unique
      (((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))).comp
        (FreeGroup.lift (L.quad l₁ l₂ l₃ l)))
      (fun x => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl)
  have p₄ : (FreeGroup.lift (L.quad l₁ l₂ l₃ l) W).2.2.2 = FreeGroup.lift (L.leafOf l) W :=
    FreeGroup.lift_unique
      (((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))).comp
        (FreeGroup.lift (L.quad l₁ l₂ l₃ l)))
      (fun x => by rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl)
  have e : FreeGroup.lift (L.quad l₁ l₂ l₃ l) W = (FreeGroup.lift (L.leafOf l₁) W, FreeGroup.lift (L.leafOf l₂) W,
      FreeGroup.lift (L.leafOf l₃) W, FreeGroup.lift (L.leafOf l) W) :=
    Prod.ext p₁ (Prod.ext p₂ (Prod.ext p₃ p₄))
  rw [e] at mem
  exact mem

variable (L) in
/-- **The label at a point of `Z` of the image of a start under a free word of the lists**: a start of the layout at its
decoded position, or a fixed slot, carried by the value of the word at the decoded lists. -/
def freeLabel (W : FreeGroup ℕ) (s : Fin L.starts ⊕ σ.Slot) (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s)))
    (z : Fin n → Fin d) : Fin d :=
  σ.label (FreeGroup.lift (L.leafOf (L.decodedLists z)) W (s.elim (fun r => ⟨L.code r, L.decodedPos z dflt r⟩) id))

include hinj in
/-- **The label of the image of a start under a free word of the lists carries the combination of three points of `Z`
to the combination of their labels** (Lemma 13.28): the lists of the combination commute with those of the three
points; a start of the layout is read at the combination of its positions, and a fixed slot is its own combination. -/
theorem freeLabel_combine (closed : hop.Closed L) (W : FreeGroup ℕ) (s : Fin L.starts ⊕ σ.Slot)
    (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s))) {z₁ z₂ z₃ : Fin n → Fin d}
    (h₁ : ∃ lists pos, L.Reads z₁ lists pos) (h₂ : ∃ lists pos, L.Reads z₂ lists pos)
    (h₃ : ∃ lists pos, L.Reads z₃ lists pos) :
    L.freeLabel W s dflt (combineAt operation z₁ z₂ z₃) =
      operation (L.freeLabel W s dflt z₁) (L.freeLabel W s dflt z₂) (L.freeLabel W s dflt z₃) := by
  obtain ⟨l, r, hq⟩ := reads_combine hop hinj closed (reads_decoded dflt h₁) (reads_decoded dflt h₂)
    (reads_decoded dflt h₃)
  obtain ⟨el, ep⟩ := decoded_eq_of_reads hinj dflt r
  obtain ⟨_, _, _, _, _, hl⟩ := freeValue_commutes hop hinj hq W
  unfold freeLabel
  rw [el, ep]
  cases s with
  | inl r' =>
      exact hl ⟨L.code r', L.decodedPos z₁ dflt r'⟩ ⟨L.code r', L.decodedPos z₂ dflt r'⟩
        ⟨L.code r', L.decodedPos z₃ dflt r'⟩
        ⟨L.code r', hop.onCode _ (L.decodedPos z₁ dflt r') (L.decodedPos z₂ dflt r') (L.decodedPos z₃ dflt r')⟩
        rfl rfl rfl (hop.embed_onCode _ _ _ _)
  | inr x => exact hl x x x x rfl rfl rfl (hop.malTsev.1 _ _).symm

end TwistLayout

end SymPlGH.Record.Direct
