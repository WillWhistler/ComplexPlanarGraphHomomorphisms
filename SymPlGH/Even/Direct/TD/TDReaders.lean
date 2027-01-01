module

public import SymPlGH.Even.Direct.TD.TDMemberReadingTD
public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleRot
public import SymPlGH.Even.Direct.Typed.TypedWordProgram

/-!
# The readers of the word nodes at the typed datum

Lemmas 14.24, 14.34 and 14.37 at the typed datum. Through a
reading of the members a word is read from the lift of its first letter, every letter at its own left lift. The lifts
of the ports of a program come from the lifts `Λ` of the forward words: a forward port is read from the lift of its
word, the genuine dual from the lift after the word (`MemberReading.liftOfPort`). The reader of a word node
(`MemberReading.nodeReader`) reads its value from the lift of its port: a read cup from the lift of its word, a read cap
from the lift of its dual word, a table from the lift of its target, at a leaf through the walk of the leaf
(`MemberReading.leafTagRead`: every letter of the target, its dual twice and the letter again, at the lift of the
letter and the lift after it). At the typed datum this is `tdReader`.

* The readers read the empty word as the empty word (`tdReader_lit`), an explicit word with its length and its slots
  (`length_tdReader_lit`, `slots_tdReader_lit`); the read cups and caps are read from the lifts of their words
  (`tdReader_cup`, `tdReader_cap`, `keyLiftsR_tdReader`, `wordLiftsR_tdReader`).
* At the typed datum the lift after a word is the lift moved by the permutation of the word (`tdAfter_eq_wordPerm`),
  the letters read along a word are its typed letters (`letters_readTagged_tdMemberReading`), and a selected letter
  depends on its lift only through the letter read (`sel_tdMemberReading`), so a reading of decorated letters is
  determined by its letters (`readTagged_tdMemberReading`, `sideDen_tdMemberReading`).
* When the words of the word program are the typed words of the decorated words at their lifts, the ports read their
  words (`tdWordLifts`), and at every composite whose two sides have the same typed letters (`TypedJunctions`) the
  target of the first arm is read as the source of the second (`tdJunctions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The readers of the word nodes through a reading -/

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

namespace MemberReading

variable (rd : MemberReading R₀ RT) (P : DecoProgram) (PW : ℕ → DecoWord) (Λ : ℕ → rd.Lift)

variable (isLeaf : ℕ → Bool)
/-- **The lift of a port** (Lemma 14.24): a forward port is read from the lift `Λ` of its word, the genuine dual
from the lift after the word. -/
def liftOfPort (q : ℕ × Bool) : rd.Lift :=
  if q.2 then rd.after (Λ q.1) (((PW q.1).map Prod.fst).map rd.lo) else Λ q.1


variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

end MemberReading

end Generic

/-! ## The words of a recipe -/

section Ports

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (PW : ℕ → DecoWord) (X : CompressedExpansion RT.signature)
  (carries : Fin RT.signature.coupons → Bool)
/-- **The typed junctions of a recipe**: at every composite the letters of the expansion of the words of the target of
the first arm are those of the words of the source of the second. -/
def TypedJunctions (ra : ℕ → ℕ) (ws : WordProgram) (X : CompressedExpansion RT.signature) : Recipe → Prop
  | .comp f g => TypedJunctions ra ws X f ∧ TypedJunctions ra ws X g ∧
      ((tgtPorts ra f).flatMap (portWordAt ws)).map X.letterOf =
        ((srcPorts ra g).flatMap (portWordAt ws)).map X.letterOf
  | .tensor f g => TypedJunctions ra ws X f ∧ TypedJunctions ra ws X g
  | _ => True


/-- The decorated letters of two lists of segments with their members, side by side. -/
theorem segTags_append {G : Type} (S₁ S₂ : List (ℕ × Bool)) (m₁ m₂ : List G) (h : S₁.length = m₁.length) :
    segTags P (S₁ ++ S₂) (m₁ ++ m₂) = segTags P S₁ m₁ ++ segTags P S₂ m₂ := by
  simp only [segTags, List.zipWith_append h, List.flatten_append]

end Ports

/-! ## The reading of the members at the typed datum -/

section Reading

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H)
/-- **The lift after a word at the typed datum** is the lift moved by the permutation of the word. -/
theorem tdAfter_eq_wordPerm : ∀ (l : H) (w : List (Fin R₀.letters)),
    (tdMemberReading T lo tl hreaders DT hact hmul pv).after l w = wordPerm T.σ w * l
  | l, [] => by
      show l = wordPerm T.σ [] * l
      rw [wordPerm_nil, one_mul]
  | l, a :: w => by
      show (tdMemberReading T lo tl hreaders DT hact hmul pv).after (T.σ a * l) w = wordPerm T.σ (a :: w) * l
      rw [tdAfter_eq_wordPerm _ w, wordPerm_cons, mul_assoc]


/-- **The letters of a word of decorated letters read at the typed datum** are the typed letters of its letters. -/
theorem letters_readTagged_tdMemberReading : ∀ (l : H) (w : List (DecoLetter × (RT.Perms ⋊[actHom hact hmul] H))),
    SelWord.letters ((tdMemberReading T lo tl hreaders DT hact hmul pv).readTagged l w) =
      (typedWordAt T lo tl (w.map fun u => u.1.1) l).map DT.lo
  | _, [] => rfl
  | l, u :: w => by
      have ih := letters_readTagged_tdMemberReading (T.σ (lo u.1.1) * l) w
      show DT.lo (tl u.1.1 l) ::
          SelWord.letters ((tdMemberReading T lo tl hreaders DT hact hmul pv).readTagged (T.σ (lo u.1.1) * l) w) =
        (typedWordAt T lo tl (u.1.1 :: w.map fun u => u.1.1) l).map DT.lo
      rw [ih, typedWordAt_cons, List.map_cons]

/-- **The letters of a segment list read at the typed datum** are the typed letters of its decorated word. -/
theorem letters_den_segSel_tdMemberReading (P : DecoProgram) (l0 : H) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → RT.Perms ⋊[actHom hact hmul] H) (hl : l.length = ms.length) :
    SelWord.letters ((tdMemberReading T lo tl hreaders DT hact hmul pv).den P l0 ((segSel (R := R₀) l ms).map ev)) =
      (typedWordAt T lo tl ((segDecoWord P l).map Prod.fst) l0).map DT.lo := by
  have h1 := (congrArg ((tdMemberReading T lo tl hreaders DT hact hmul pv).den P l0) (segSel_map ev l ms)).trans
    (MemberReading.den_segSel_tags (tdMemberReading T lo tl hreaders DT hact hmul pv) P l0 l (ms.map ev))
  have e := map_fst_segTags P l (ms.map ev) (by rw [List.length_map]; exact hl)
  have e' : (segTags P (segPairs l) (ms.map ev)).map (fun u => u.1.1) = (segDecoWord P l).map Prod.fst := by
    rw [← e, List.map_map]
    rfl
  exact (congrArg SelWord.letters h1).trans ((letters_readTagged_tdMemberReading T lo tl hreaders DT hact hmul pv l0
    _).trans (congrArg (fun w => (typedWordAt T lo tl w l0).map DT.lo) e'))

end Reading

/-! ## The readers at the typed datum -/

section Readers

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H) (P : DecoProgram) (PW : ℕ → DecoWord) (Λ : ℕ → H)
  (isLeaf : ℕ → Bool)

variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

end Readers

/-! ## The lifts of the words and the junctions at the typed datum -/

section WordLiftsTD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H) (P : DecoProgram) (ws : WordProgram) (PW : ℕ → DecoWord)
  (X : CompressedExpansion RT.signature) (Λ : ℕ → H)

variable (NT : NodeTables RT.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (carries : Fin RT.signature.coupons → Bool)

end WordLiftsTD

end SymPlGH.Record.Direct
