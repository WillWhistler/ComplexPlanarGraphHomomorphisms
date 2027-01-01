module

public import SymPlGH.Paper.Section14PlusDiscC1Reduce

/-!
# The map of an arrangement from its bounded data and the data of its discs (Lemma 14.50, proof of Lemma 14.36)

The tree of the data of an arrangement of a code (`c1Red` at `decodeArr`) is computed from a list of reduced items
(`C1RItem`): at every hole its port, the permutation of its front, its list and the map of the left blocks of its
numbered front; at every leg its words, labels and numbers; at the end the last leg. The list at the top and the left
block of the whole numbered front are computed from the same items.

* `rTree`, `rTop`, `rO`, `rPort`, `rPerm`: the tree, the list at the top, the left block, the port and the permutation
  of the front from the reduced items;
* `C1Rel`: the reduced items of an arrangement of a code at its local labels;
* `c1Red_eq_rTree`: **the tree of the arrangement is the tree of its reduced items** where the lists agree;
  `topList_eq_rTop`, `leftOf_eq_rO`: the list at the top and the left block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Reduced items -/

section Items

/-- **A reduced item**: a hole with its port, the permutation of its front, its list and the map of the left blocks
of its numbered front; or a leg with the words of its identities, its labels and the numbers of its front. -/
inductive C1RItem {n : ℕ} (S : CouponSignature n) (G : Type) (readers : Fin n → ℕ) (H : Type) (nbl : ℕ) : Type where
  | hole (u : List (Fin n)) (pf : H) (g : G) (om : Fin nbl → Option (Fin nbl))
  | leg (ws : List (List (Fin n))) (lab : Expr.Labels G readers (idE S ws))
      (tw : {tw : TSel readers // tw.letters = idW ws})

/-- The last leg: the words of its identities, its labels and the numbers of its front. -/
abbrev C1RTail {n : ℕ} (S : CouponSignature n) (G : Type) (readers : Fin n → ℕ) : Type :=
  Σ t : List (List (Fin n)), Expr.Labels G readers (idE S t) × {tw : TSel readers // tw.letters = idW t}

end Items

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

set_option hygiene false in
local notation "𝐈" => C1RItem S R.Perms readers H M.blocks
set_option hygiene false in
local notation "𝐓𝐥" => C1RTail S R.Perms readers

/-- The twist of a node from the permutations of its input and output words at the lift `l`. -/
def twistP (pu pv l : H) : H := (pv⁻¹ * l)⁻¹ * (pu⁻¹ * l)

theorem nodeTwist_eq_twistP (u v : List (Fin n)) (l : H) :
    nodeTwist T.σ u v l = twistP (wordPerm T.σ u) (wordPerm T.σ v) l := rfl

/-- The port of a reduced item. -/
def C1RItem.port : 𝐈 → List (Fin n)
  | .hole u _ _ _ => u
  | .leg ws _ _ => idW ws

/-- The permutation of the front of a reduced item. -/
def C1RItem.perm : 𝐈 → H
  | .hole _ pf _ _ => pf
  | .leg ws _ _ => wordPerm T.σ (idW ws)

/-- The list at the top of a reduced item. -/
def C1RItem.top : 𝐈 → R.Perms
  | .hole _ _ g _ => g
  | .leg ws lab _ => Expr.top (idE S ws) lab

/-- The left block of the numbered front of a reduced item at its lift `l` and the station `c`. -/
def C1RItem.left (l : H) : 𝐈 → Fin M.blocks → Option (Fin M.blocks)
  | .hole _ _ _ om => om
  | .leg ws _ tw => M.leftOf (T.selWord readers hreaders tw.1 ((wordPerm T.σ (idW ws))⁻¹ * l))

/-- The port of reduced items. -/
def rPort (tl : 𝐓𝐥) : List 𝐈 → List (Fin n)
  | [] => idW tl.1
  | x :: l => x.port ++ rPort tl l

/-- The permutation of the front of reduced items. -/
def rPerm (tl : 𝐓𝐥) : List 𝐈 → H
  | [] => wordPerm T.σ (idW tl.1)
  | x :: l => rPerm tl l * C1RItem.perm T x

/-- **The list at the top of reduced items** at the right lift `ρ`, where the lists agree. -/
def rTop (tl : 𝐓𝐥) (ρ : H) : List 𝐈 → R.Perms
  | [] => Expr.top (idE S tl.1) tl.2.1
  | x :: l => x.top * act (twistP (wordPerm T.σ x.port) (C1RItem.perm T x) ((rPerm T tl l)⁻¹ * ρ)) (rTop tl ρ l)

/-- **The left block of the numbered front of reduced items** at the right lift `ρ` and the station `c`. -/
def rO (tl : 𝐓𝐥) (ρ : H) (c : Fin M.blocks) : List 𝐈 → Option (Fin M.blocks)
  | [] => M.leftOf (T.selWord readers hreaders tl.2.2.1 ((wordPerm T.σ (idW tl.1))⁻¹ * ρ)) c
  | x :: l => (rO tl ρ c l).bind (C1RItem.left T hreaders ((rPerm T tl l)⁻¹ * ρ) x)

/-- The tree of one reduced item at its lift, list, twist and station. -/
def C1RItem.tree (l : H) (h : R.Perms) (s : H) (c : Fin M.blocks) : 𝐈 → C1Red S R.Perms readers H M.blocks
  | .hole u _ _ _ => .disc u l h s
  | .leg ws lab tw => .leg ⟨idW ws, idW ws, idE S ws, lab, tw, l, h, s, c⟩

/-- **The tree of the data of reduced items** at the right lift `ρ`, the list `h`, the twist `s` and the station `c`. -/
def rTree (tl : 𝐓𝐥) (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) : List 𝐈 → C1Red S R.Perms readers H M.blocks
  | [] => .leg ⟨idW tl.1, idW tl.1, idE S tl.1, tl.2.1, tl.2.2, ρ, h, s, c⟩
  | x :: l =>
      .tensor x.port (rPort tl l) ρ s (rO T hreaders tl ρ c l)
        (x.tree ((rPerm T tl l)⁻¹ * ρ)
          (rTop T act tl ρ l * act (twistP (wordPerm T.σ (rPort tl l)) (rPerm T tl l) ρ) h)
          (twistP (wordPerm T.σ (rPort tl l)) (rPerm T tl l) ρ * s) ((rO T hreaders tl ρ c l).getD c))
        (rTree tl ρ h s c l)

/-! ## The reduced items of an arrangement of a code -/

/-- **The reduced items of an arrangement of a code at its local labels** at the right lift `ρ`: at every hole its
port, the permutation of its front, the list of the local labels and the left blocks of its numbered front at its
lift; at every leg its labels and numbers; the last leg. -/
def C1Rel (ρ : H) : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → List 𝐈 → 𝐓𝐥 → Prop
  | [], t, lab, rl, tl => rl = [] ∧ tl = ⟨t, lab.1, lab.2⟩
  | .hole u v _ _ :: l, t, lab, rl, tl => ∃ rl',
      rl = .hole u (wordPerm T.σ v) lab.2.1.1
        (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
          ((wordPerm T.σ v)⁻¹ * ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)))) :: rl' ∧
      C1Rel ρ l t lab.2.2 rl' tl
  | .leg ws _ :: l, t, lab, rl, tl => ∃ rl', rl = .leg ws lab.2.1.1 lab.2.1.2 :: rl' ∧
      C1Rel ρ l t lab.2.2 rl' tl

theorem rPort_rPerm_of_rel (ρ : H) : ∀ (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (rl : List 𝐈) (tl : 𝐓𝐥),
    C1Rel T hreaders ρ l t lab rl tl →
      rPort tl rl = (decodeArr S l t).1 ∧ rPerm T tl rl = wordPerm T.σ (decodeArr S l t).2.1
  | [], t, lab, rl, tl, h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | .hole u v _ _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel ρ l t lab.2.2 rl' tl h'
      refine ⟨?_, ?_⟩
      · change u ++ rPort tl rl' = u ++ (decodeArr S l t).1
        rw [e1]
      · change rPerm T tl rl' * wordPerm T.σ v = wordPerm T.σ (v ++ (decodeArr S l t).2.1)
        rw [e2, wordPerm_append]
  | .leg ws _ :: l, t, lab, rl, tl, h => by
      obtain ⟨rl', rfl, h'⟩ := h
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel ρ l t lab.2.2 rl' tl h'
      refine ⟨?_, ?_⟩
      · change idW ws ++ rPort tl rl' = idW ws ++ (decodeArr S l t).1
        rw [e1]
      · change rPerm T tl rl' * wordPerm T.σ (idW ws) = wordPerm T.σ (idW ws ++ (decodeArr S l t).2.1)
        rw [e2, wordPerm_append]

theorem inv_wordPerm_append_mul (v w : List (Fin n)) (ρ : H) :
    (wordPerm T.σ (v ++ w))⁻¹ * ρ = (wordPerm T.σ v)⁻¹ * ((wordPerm T.σ w)⁻¹ * ρ) := by
  rw [wordPerm_append, _root_.mul_inv_rev, mul_assoc]

theorem wordPerm_mul_inv_append (v w : List (Fin n)) (ρ : H) :
    (wordPerm T.σ w)⁻¹ * ρ = wordPerm T.σ v * ((wordPerm T.σ (v ++ w))⁻¹ * ρ) := by
  rw [inv_wordPerm_append_mul, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **The list at the top and the left block of an arrangement of a code are those of its reduced items**, where the
lists agree. -/
theorem topList_leftOf_of_rel : ∀ (ρ : H) (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (rl : List 𝐈) (tl : 𝐓𝐥),
    C1Rel T hreaders ρ l t lab rl tl → C1Front.ListsAgree laws T mat A readers act ρ (decodeArr S l t).2.2 lab →
      (decodeArr S l t).2.2.topList lab = rTop T act tl ρ rl ∧
      ∀ c, M.leftOf (T.selWord readers hreaders ((decodeArr S l t).2.2.tsel lab)
          ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)) c = rO T hreaders tl ρ c rl
  | ρ, [], t, lab, rl, tl, h, _ => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun c => rfl⟩
  | ρ, .hole u v _ _ :: l, t, lab, rl, tl, h, hA => by
      obtain ⟨rl', rfl, h'⟩ := h
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lab.2.2 rl' tl h'
      obtain ⟨-, hA2, hA3⟩ := hA
      obtain ⟨ih1, ih2⟩ := topList_leftOf_of_rel ρ l t lab.2.2 rl' tl h' hA2
      refine ⟨?_, fun c => ?_⟩
      · change lab.1 = lab.2.1.1 * act (twistP (wordPerm T.σ u) (wordPerm T.σ v) ((rPerm T tl rl')⁻¹ * ρ))
          (rTop T act tl ρ rl')
        rw [hA3, ← ih1, e2]
        rfl
      · change M.leftOf (T.selWord readers hreaders (lab.2.1.2.1 ++ (decodeArr S l t).2.2.tsel lab.2.2)
          ((wordPerm T.σ (v ++ (decodeArr S l t).2.1))⁻¹ * ρ)) c =
          (rO T hreaders tl ρ c rl').bind (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
            ((wordPerm T.σ v)⁻¹ * ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ))))
        rw [T.selWord_append readers hreaders _ _ _ ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)
          (by rw [lab.2.1.2.2]; exact wordPerm_mul_inv_append T v _ ρ),
          MoritaLines.leftOf_append, ih2 c, inv_wordPerm_append_mul]
  | ρ, .leg ws _ :: l, t, lab, rl, tl, h, hA => by
      obtain ⟨rl', rfl, h'⟩ := h
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lab.2.2 rl' tl h'
      obtain ⟨-, hA2, hA3⟩ := hA
      obtain ⟨ih1, ih2⟩ := topList_leftOf_of_rel ρ l t lab.2.2 rl' tl h' hA2
      refine ⟨?_, fun c => ?_⟩
      · change lab.1 = Expr.top (idE S ws) lab.2.1.1 * act (twistP (wordPerm T.σ (idW ws))
          (wordPerm T.σ (idW ws)) ((rPerm T tl rl')⁻¹ * ρ)) (rTop T act tl ρ rl')
        rw [hA3, ← ih1, e2]
        rfl
      · change M.leftOf (T.selWord readers hreaders (lab.2.1.2.1 ++ (decodeArr S l t).2.2.tsel lab.2.2)
          ((wordPerm T.σ (idW ws ++ (decodeArr S l t).2.1))⁻¹ * ρ)) c =
          (rO T hreaders tl ρ c rl').bind (M.leftOf (T.selWord readers hreaders lab.2.1.2.1
            ((wordPerm T.σ (idW ws))⁻¹ * ((rPerm T tl rl')⁻¹ * ρ))))
        rw [T.selWord_append readers hreaders _ _ _ ((wordPerm T.σ (decodeArr S l t).2.1)⁻¹ * ρ)
          (by rw [lab.2.1.2.2]; exact wordPerm_mul_inv_append T (idW ws) _ ρ),
          MoritaLines.leftOf_append, ih2 c, inv_wordPerm_append_mul, e2]

/-- **The tree of the data of an arrangement of a code is the tree of its reduced items**, where the lists agree. -/
theorem c1Red_eq_rTree : ∀ (ρ : H) (h : R.Perms) (s : H) (c : Fin M.blocks) (l : List (ArrItem n))
    (t : List (List (Fin n))) (lab : (decodeArr S l t).2.2.Local readers R.Perms) (rl : List 𝐈) (tl : 𝐓𝐥),
    C1Rel T hreaders ρ l t lab rl tl → C1Front.ListsAgree laws T mat A readers act ρ (decodeArr S l t).2.2 lab →
      c1Red T readers hreaders act ρ h s c (decodeArr S l t).2.2 lab = rTree T hreaders act tl ρ h s c rl
  | ρ, h, s, c, [], t, lab, rl, tl, hr, _ => by
      obtain ⟨rfl, rfl⟩ := hr
      rfl
  | ρ, h, s, c, .hole u v _ _ :: l, t, lab, rl, tl, hr, hA => by
      change R.Perms × (R.Perms × {tw : TSel readers // tw.letters = v}) × (decodeArr S l t).2.2.Local readers R.Perms
        at lab
      obtain ⟨lt, ⟨g, tw⟩, lr⟩ := lab
      obtain ⟨rl', rfl, h'⟩ := hr
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lr rl' tl h'
      have hA2 := hA.2.1
      obtain ⟨t1, t2⟩ := topList_leftOf_of_rel T mat A hreaders act ρ l t lr rl' tl h' hA2
      have ih := c1Red_eq_rTree ρ h s c l t lr rl' tl h' hA2
      change C1Red.tensor u (decodeArr S l t).1 ρ s _ _ (c1Red T readers hreaders act ρ h s c _ lr) =
        C1Red.tensor u (rPort tl rl') ρ s _ _ (rTree T hreaders act tl ρ h s c rl')
      rw [ih, e1]
      congr 1
      · exact t2 c
      · dsimp only
        simp only [leftLift, nodeTwist_eq_twistP, t2 c, e2, t1]
        rfl
  | ρ, h, s, c, .leg ws _ :: l, t, lab, rl, tl, hr, hA => by
      change R.Perms × (Expr.Labels R.Perms readers (idE S ws) × {tw : TSel readers // tw.letters = idW ws}) ×
        (decodeArr S l t).2.2.Local readers R.Perms at lab
      obtain ⟨lt, ⟨g, tw⟩, lr⟩ := lab
      obtain ⟨rl', rfl, h'⟩ := hr
      obtain ⟨e1, e2⟩ := rPort_rPerm_of_rel T hreaders ρ l t lr rl' tl h'
      have hA2 := hA.2.1
      obtain ⟨t1, t2⟩ := topList_leftOf_of_rel T mat A hreaders act ρ l t lr rl' tl h' hA2
      have ih := c1Red_eq_rTree ρ h s c l t lr rl' tl h' hA2
      change C1Red.tensor (idW ws) (decodeArr S l t).1 ρ s _ _ (c1Red T readers hreaders act ρ h s c _ lr) =
        C1Red.tensor (idW ws) (rPort tl rl') ρ s _ _ (rTree T hreaders act tl ρ h s c rl')
      rw [ih, e1]
      congr 1
      · exact t2 c
      · dsimp only
        simp only [leftLift, nodeTwist_eq_twistP, t2 c, e2, t1]
        rfl

end Lifted

end SymPlGH.Paper.Section14Record
