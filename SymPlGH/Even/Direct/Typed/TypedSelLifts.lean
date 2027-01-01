module

public import SymPlGH.Even.Direct.Route.RouteTypedOracle
public import SymPlGH.Evaluation.Odd.Record.TwistMembership

/-!
# The oracle typed at the lifts of its turn coordinates

Lemma 14.37, at the typed datum (Lemmas 13.25 and 14.37). The labels of an expression at the lifts
have lifts (`LiftedLetters.liftLifts`): the right lift at every node, the left lift of its letter at a reader, whose
kind at the lifts is the reader of the typed letter at that lift (`LiftedLetters.liftKinds_liftLifts`). The turn
coordinates of the word nodes of an expression read at a right lift have the lifts of their labels in the expansions of
the word nodes (`slotLiftsC`).

The typed oracle reads every value at the lifts of the turn coordinates of its word node (`tdOracleL`): a reference at
the lift of the turn coordinate of its first letter (at `1` when it has no letter, `refLiftL`), every letter of an
explicit word at its own lift, and the second part of a concatenation at the lifts after the letters of the first
(`typedSelL`). So every one-letter segment is typed at the lift of its own turn coordinate. A typed decorated word has
the length of its word at every lift (`length_typedDecoWord_eq`, `length_typedDecoPortWord_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The lifts of the labels at the lifts of the reference tree** (as `liftKinds`): the right lift at every node, the
left lift of its letter at a reader. -/
def liftLifts : H → ∀ {u v : List (Fin n)}, Expr S u v → List H
  | ρ, _, _, .coupon _ => [ρ]
  | ρ, _, _, .id _ => [ρ]
  | ρ, _, _, .read a => [ρ, leftLift T.σ [a] ρ]
  | ρ, _, _, .comp f g => ρ :: (liftLifts ρ f ++ liftLifts ρ g)
  | ρ, _, _, .tensor (v' := v') f g => ρ :: (liftLifts (leftLift T.σ v' ρ) f ++ liftLifts ρ g)

/-- There is one lift per arity of the expression. -/
theorem length_liftLifts : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v), (T.liftLifts ρ e).length = Expr.arity e
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp f g => by
    simp only [liftLifts, Expr.arity, List.length_cons, List.length_append, length_liftLifts ρ f,
      length_liftLifts ρ g]
    omega
  | ρ, _, _, .tensor f g => by
    simp only [liftLifts, Expr.arity, List.length_cons, List.length_append, length_liftLifts _ f,
      length_liftLifts ρ g]
    omega

/-- **The kinds at the lifts are the kinds of the labels typed at their lifts**: the slot permutation at a slot
permutation, the reader of the typed letter of the letter at the lift of the coordinate at a reader. -/
theorem liftKinds_eq_zipWith : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    T.liftKinds ρ e = List.zipWith (fun k l => Fin.cases (motive := fun _ => LabShape R.letters) .perm
      (fun a => .reader (T.lo l a)) k) (Expr.kindIdx e) (T.liftLifts ρ e)
  | _, _, _, .coupon _ => rfl
  | _, _, _, .id _ => rfl
  | _, _, _, .read _ => rfl
  | ρ, _, _, .comp f g => by
      simp only [liftKinds, liftLifts, Expr.kindIdx, List.zipWith_cons_cons, Fin.cases_zero]
      rw [List.zipWith_append ((Expr.length_kindIdx f).trans (T.length_liftLifts ρ f).symm),
        liftKinds_eq_zipWith ρ f, liftKinds_eq_zipWith ρ g]
  | ρ, _, _, .tensor f g => by
      simp only [liftKinds, liftLifts, Expr.kindIdx, List.zipWith_cons_cons, Fin.cases_zero]
      rw [List.zipWith_append ((Expr.length_kindIdx f).trans (T.length_liftLifts _ f).symm),
        liftKinds_eq_zipWith _ f, liftKinds_eq_zipWith ρ g]

variable (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- **The selected word of the datum of a selected word at the lifts of its letters**: every letter at its own lift
from the list, `1` past the list. -/
def selWordL (tw : TSel readers) (ls : List H) : SelWord R :=
  tw.mapIdx fun k x => ⟨T.lo (ls.getD k 1) x.1, finCongr (hreaders (ls.getD k 1) x.1).symm x.2⟩

/-- The typed selection word has the length of the turn word. -/
theorem length_selWordL (tw : TSel readers) (ls : List H) : (T.selWordL readers hreaders tw ls).length = tw.length := by
  simp [selWordL]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The lengths of the typed decorated words -/

section Lengths

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)

/-- **The typed decorated word of a node has the length of the word of the node**, at every lift. -/
theorem length_typedDecoWord_eq (P : DecoProgram) : ∀ (i : ℕ) (l : H),
    (typedDecoWord T lo tl P i l).length = (P.word i).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    rw [typedDecoWord, DecoProgram.word_eq_node]
    cases P.node i with
    | empty => rfl
    | letter p => rfl
    | cat j k =>
        simp only [DecoNode.read, List.length_append]
        congr 1
        · by_cases hj : j < i
          · simp only [hj, ↓reduceDIte, ↓reduceIte, ih j hj]
          · simp only [hj, ↓reduceDIte, ↓reduceIte]
        · by_cases hk : k < i
          · simp only [hk, ↓reduceDIte, ↓reduceIte, ih k hk]
          · simp only [hk, ↓reduceDIte, ↓reduceIte]
    | dual j =>
        simp only [DecoNode.read, List.length_map, List.length_reverse]
        by_cases hj : j < i
        · simp only [hj, ↓reduceDIte, ↓reduceIte, ih j hj]
        · simp only [hj, ↓reduceDIte, ↓reduceIte]
    | deco h j =>
        simp only [DecoNode.read, List.length_map]
        by_cases hj : j < i
        · simp only [hj, ↓reduceDIte, ↓reduceIte, ih j hj]
        · simp only [hj, ↓reduceDIte, ↓reduceIte]

/-- **The typed decorated word of a port has the length of its decorated word**, at every lift. -/
theorem length_typedDecoPortWord_eq (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) :
    (typedDecoPortWord T lo tl P i b l).length = (decoWordAt P i b).length := by
  cases b
  · simp [typedDecoPortWord, decoWordAt, length_typedDecoWord_eq]
  · simp [typedDecoPortWord, decoWordAt, length_typedDecoWord_eq]

end Lengths

/-! ## The typed terms at the lifts of their letters -/

section Terms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Fintype H] in
/-- **The lift of a reference read at the lifts of its letters**: the lift of its first letter, `1` at a reference
without letters. -/
def refLiftL (P : DecoProgram) (j : ℕ) (b : Bool) (ls : List H) : H :=
  if (decoWordAt P j b).length = 0 then 1 else ls.headD 1

/-- **The typed term of a term read at the lifts of its letters** (Lemma 13.25 on the decorated program): an explicit
word by its letters typed at their lifts, a reference by the reference to the typed port of its node at the lift of its
first letter (at `1` when it has no letter), with its member, and a concatenation by its parts, the second at the lifts
after the letters of the first. -/
def typedSelL : DecoSel R₀ RT.Perms → List H → DecoSel RT RT.Perms
  | .lit s, ls => .lit (T.selWordL R₀.readerCount hreaders s ls)
  | .ref j g b, ls =>
      .ref (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).1 g (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).2
  | .cat x y, ls => .cat (typedSelL x ls) (typedSelL y (ls.drop (decoSelLetters lo P x).length))
  | .dupRef _ _ _ _, _ => .lit []

/-- **A typed term at the lifts of its letters has no repeated reference.** -/
theorem noDupRef_typedSelL : ∀ (σ : DecoSel R₀ RT.Perms) (ls : List H), NoDupRef (typedSelL T lo hreaders P σ ls)
  | .lit _, _ => trivial
  | .ref _ _ _, _ => trivial
  | .cat x y, ls => ⟨noDupRef_typedSelL x ls, noDupRef_typedSelL y _⟩
  | .dupRef _ _ _ _, _ => trivial

/-- **The typed oracle at the lifts of the turn coordinates** (Lemma 14.37 at the typed datum): the value of an untyped
oracle at every key, typed at the lifts `lifts.getD off []` of the turn coordinates of its word node. -/
def tdOracleL (Ob : ℕ → DecoSel R₀ RT.Perms) (lifts : List (List H)) (off : ℕ) : DecoSel RT RT.Perms :=
  typedSelL T lo hreaders P (Ob off) (lifts.getD off [])

end Terms

/-! ## The lifts of the turn coordinates -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (outP : CExpr R₀.signature → H)

/-- **The lifts of the turn coordinates of a word node** read at a right lift: the lifts of the labels of its expansion
at its turn coordinates. -/
def nodeSlotLifts (ρ : H) (J : CExpr R₀.signature) : List H :=
  match CExpr.expandVars X ws J with
  | some (E, _) => (wp J).map fun p => (T.liftLifts ρ E.2.2).getD p 1
  | none => []

/-- **The lifts of the turn coordinates of the word nodes of an expression** read at a right lift, word node by word
node in the order of the word nodes: a composite passes its right lift to both arms, a tensor product passes to its
first arm the right lift after the output of the second (as `wordLiftsC`). -/
def slotLiftsC : H → CExpr R₀.signature → List (List H)
  | ρ, .comp f g => slotLiftsC ρ f ++ slotLiftsC ρ g
  | ρ, .tensor f g => slotLiftsC ((outP g)⁻¹ * ρ) f ++ slotLiftsC ρ g
  | ρ, .table l s t => [nodeSlotLifts T X ws wp ρ (.table l s t)]
  | ρ, .identity q => [nodeSlotLifts T X ws wp ρ (.identity q)]
  | ρ, .cup q => [nodeSlotLifts T X ws wp ρ (.cup q)]
  | ρ, .cap q => [nodeSlotLifts T X ws wp ρ (.cap q)]
  | _, .occ _ => []
  | _, .read _ => []
  | _, .select _ => []

/-- There is one slot lift per word of the expression. -/
theorem length_slotLiftsC : ∀ (ρ : H) (c : CExpr R₀.signature), (slotLiftsC T X ws wp outP ρ c).length = nWord c
  | ρ, .comp f g => by
      simp only [slotLiftsC, List.length_append, length_slotLiftsC ρ f, length_slotLiftsC ρ g, nWord]
  | ρ, .tensor f g => by
      simp only [slotLiftsC, List.length_append, length_slotLiftsC _ f, length_slotLiftsC ρ g, nWord]
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select _ => rfl

end Slots

end SymPlGH.Record.Direct
