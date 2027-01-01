module

public import SymPlGH.Paper.Section14PlusDiscFamilyROffFrame

/-! The frame of a symbolic disc agrees with the frame after spelling its strings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Paper.Section14Composite

variable {H W W' A A' : Type} [Group H] (sp : List W → List W') (RA RL : A → A' → Prop)
  (pm dm : List W' → H) (sl : Disc W A → Bool) (l : Disc W' A' → Bool)

mutual
/-- Spelling strings preserves the permutation of the front and the offsets
of all retained positions when the two tests agree on related discs. -/
theorem rOffDisc_rel (hl : ∀ d d', DiscRel sp RA RL d d' → sl d = l d') :
    ∀ (d : Disc W A) (d' : Disc W' A'), DiscRel sp RA RL d d' →
      rOffDisc (fun w => pm (sp w)) (fun w => dm (sp w)) sl d = rOffDisc pm dm l d'
  | .local _ none b, d', h => by
    cases d' with
    | «local» _ opt b' =>
      cases opt with
      | none => rw [rOffDisc, rOffDisc, rOffBody_rel hl b b' h.2]
      | some => cases h
    | _ => cases h
  | .local _ (some _) b, d', h => by
    cases d' with
    | «local» _ opt b' =>
      cases opt with
      | some => rw [rOffDisc, rOffDisc, rOffBody_rel hl b b' h.2.2]
      | none => cases h
    | _ => cases h
  | .wrap _ _ _ d, d', h => by
    cases d' with
    | wrap _ _ _ e => rw [rOffDisc, rOffDisc, rOffDisc_rel hl d e h.2.2.2, h.2.1]
    | _ => cases h
  | .bend X, d', h => by
    cases d' with
    | bend Y =>
      change sp X = Y at h
      rw [rOffDisc, rOffDisc, h]
    | _ => cases h
  | .pairing d _ _ _ _, d', h => by
    cases d' with
    | pairing e _ _ _ _ =>
      rw [rOffDisc, rOffDisc, hl _ _ h, rOffDisc_rel hl d e h.1, h.2.1, h.2.2.2.1]
    | _ => cases h
  | .bendFront _ d _, d', h => by
    cases d' with
    | bendFront _ e _ => rw [rOffDisc, rOffDisc, rOffDisc_rel hl d e h.2.1, h.2.2]
    | _ => cases h

/-- Spelling strings commutes with the juxtaposition of a disc and its remaining body. -/
theorem rOffBody_rel (hl : ∀ d d', DiscRel sp RA RL d d' → sl d = l d') :
    ∀ (b : Body W A) (b' : Body W' A'), BodyRel sp RA RL b b' →
      rOffBody (fun w => pm (sp w)) (fun w => dm (sp w)) sl b = rOffBody pm dm l b'
  | .nil, b', h => by
    cases b' with
    | nil => rw [rOffBody, rOffBody]
    | _ => cases h
  | .disc d r, b', h => by
    cases b' with
    | disc e r' => rw [rOffBody, rOffBody, rOffDisc_rel hl d e h.1, rOffBody_rel hl r r' h.2]
    | _ => cases h
  | .leg _ r, b', h => by
    cases b' with
    | leg _ r' => rw [rOffBody, rOffBody, rOffBody_rel hl r r' h.2, h.1]
    | _ => cases h
end


end SymPlGH.Paper.Section14Record
