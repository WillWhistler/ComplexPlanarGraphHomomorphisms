module

public import SymPlGH.Paper.Section14PlusDiscC1Holes

/-!
# The reduced items of an arrangement of a code, and items with other left blocks (proof of Lemma 14.36, Rule 1)

* `c1RItems`, `c1RTailOf`, `c1Rel_canon`: **the reduced items of an arrangement of a code at its local labels**;
* `OmEq`, `omEq_rTree`: items that differ only in the maps of the left blocks of their holes, where these agree at the
  stations of the holes, have the same tree, list at the top and left block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-- **The reduced items of an arrangement of a code at its local labels** at the right lift `ρ`. -/
def c1RItems (ρ : H) : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → List 𝐈
  | [], _, _ => []
  | .hole u v _ _ :: l, t, lab =>
      .hole u (wordPerm T.σ v) lab.2.1.1
        (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
          ((wordPerm T.σ v)⁻¹ * ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)))) :: c1RItems ρ l t lab.2.2
  | .leg ws _ :: l, t, lab => .leg ws lab.2.1.1 lab.2.1.2 :: c1RItems ρ l t lab.2.2

/-- The last leg of an arrangement of a code at its local labels. -/
def c1RTailOf : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → 𝐓𝐥
  | [], t, lab => ⟨t, lab.1, lab.2⟩
  | .hole _ _ _ _ :: l, t, lab => c1RTailOf l t lab.2.2
  | .leg _ _ :: l, t, lab => c1RTailOf l t lab.2.2

theorem c1Rel_canon (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms),
    C1Rel (M := M) T hreaders ρ l t lab (c1RItems (M := M) T hreaders ρ l t lab) (c1RTailOf l t lab)
  | [], _, _ => ⟨rfl, rfl⟩
  | .hole _ _ _ _ :: l, t, lab => ⟨_, rfl, c1Rel_canon ρ l t lab.2.2⟩
  | .leg _ _ :: l, t, lab => ⟨_, rfl, c1Rel_canon ρ l t lab.2.2⟩

/-- **Items that differ only in the maps of the left blocks of their holes**, which agree at the stations of the holes
(the left block of the items to the right, when there is one). -/
def OmEq (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : List 𝐈 → List 𝐈 → Prop
  | [], [] => True
  | .hole u pf g om :: l, .hole u' pf' g' om' :: l' => u = u' ∧ pf = pf' ∧ g = g' ∧
      (∀ b, rO T hreaders tl ρ c l = some b → om b = om' b) ∧ OmEq tl ρ c l l'
  | .leg ws lab tw :: l, x' :: l' => x' = .leg ws lab tw ∧ OmEq tl ρ c l l'
  | _, _ => False

theorem omEq_port_perm (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : ∀ (rl rl' : List 𝐈), OmEq T hreaders tl ρ c rl rl' →
    rPort tl rl = rPort tl rl' ∧ rPerm T tl rl = rPerm T tl rl'
  | [], [], _ => ⟨rfl, rfl⟩
  | .hole u pf g om :: l, .hole u' pf' g' om' :: l', h => by
      obtain ⟨rfl, rfl, rfl, -, h'⟩ := h
      obtain ⟨e1, e2⟩ := omEq_port_perm tl ρ c l l' h'
      exact ⟨congrArg (u ++ ·) e1, congrArg (· * pf) e2⟩
  | .leg ws lab tw :: l, x' :: l', h => by
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨e1, e2⟩ := omEq_port_perm tl ρ c l l' h'
      exact ⟨congrArg (idW ws ++ ·) e1, congrArg (· * wordPerm T.σ (idW ws)) e2⟩
  | [], _ :: _, h => h.elim
  | .hole _ _ _ _ :: _, [], h => h.elim
  | .hole _ _ _ _ :: _, .leg _ _ _ :: _, h => h.elim
  | .leg _ _ _ :: _, [], h => h.elim

/-- **Items that differ only in the maps of the left blocks of their holes have the same tree**, list at the top and
left block. -/
theorem omEq_rTree (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) (h : R.Perms) (s : H) : ∀ (rl rl' : List 𝐈),
    OmEq T hreaders tl ρ c rl rl' →
      rO T hreaders tl ρ c rl = rO T hreaders tl ρ c rl' ∧ rTop T act tl ρ rl = rTop T act tl ρ rl' ∧
        rTree T hreaders act tl ρ h s c rl = rTree T hreaders act tl ρ h s c rl'
  | [], [], _ => ⟨rfl, rfl, rfl⟩
  | .hole u pf g om :: l, .hole u' pf' g' om' :: l', hh => by
      obtain ⟨rfl, rfl, rfl, hom, h'⟩ := hh
      obtain ⟨e1, e2, e3⟩ := omEq_rTree tl ρ c h s l l' h'
      obtain ⟨p1, p2⟩ := omEq_port_perm T hreaders tl ρ c l l' h'
      refine ⟨?_, ?_, ?_⟩
      · change (rO T hreaders tl ρ c l).bind om = (rO T hreaders tl ρ c l').bind om'
        rw [← e1]
        cases hb : rO T hreaders tl ρ c l with
        | none => rfl
        | some b => exact hom b hb
      · change g * act _ (rTop T act tl ρ l) = g * act _ (rTop T act tl ρ l')
        rw [e2, p2]
        rfl
      · change C1Red.tensor u (rPort tl l) ρ s _ _ _ = C1Red.tensor u (rPort tl l') ρ s _ _ _
        rw [e1, e2, e3, p1, p2]
        rfl
  | .leg ws lab tw :: l, x' :: l', hh => by
      obtain ⟨rfl, h'⟩ := hh
      obtain ⟨e1, e2, e3⟩ := omEq_rTree tl ρ c h s l l' h'
      obtain ⟨p1, p2⟩ := omEq_port_perm T hreaders tl ρ c l l' h'
      refine ⟨?_, ?_, ?_⟩
      · change (rO T hreaders tl ρ c l).bind _ = (rO T hreaders tl ρ c l').bind _
        rw [e1, p2]
      · change _ * act _ (rTop T act tl ρ l) = _ * act _ (rTop T act tl ρ l')
        rw [e2, p2]
      · change C1Red.tensor (idW ws) (rPort tl l) ρ s _ _ _ = C1Red.tensor (idW ws) (rPort tl l') ρ s _ _ _
        rw [e1, e2, e3, p1, p2]
  | [], _ :: _, hh => hh.elim
  | .hole _ _ _ _ :: _, [], hh => hh.elim
  | .hole _ _ _ _ :: _, .leg _ _ _ :: _, hh => hh.elim
  | .leg _ _ _ :: _, [], hh => hh.elim

end Lifted

end SymPlGH.Paper.Section14Record
