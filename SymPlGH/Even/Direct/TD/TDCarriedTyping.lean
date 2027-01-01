module

public import SymPlGH.Even.Direct.RecipeRunFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleCap
public import SymPlGH.Even.Direct.Replay.ReplayOracleInst
public import SymPlGH.Even.Direct.TD.TDMemberReadingTD

/-!
# The carried positions and the typing of the keys at the typed datum

Lemmas 14.34 and 14.36, read at the typed datum (Lemmas 14.24, 14.34 and 14.37: a member is a pair of a slot
permutation and a lift, acting on the global slots as its list).

The members at the typed datum are read by `tdMemberReading` over the reading `tdReading` of the typed program
(`rdTD`); the facts of the typed datum used with it are collected in `TDInputs`. A carried letter is read at the lift
`tdCl`: from the twist `κ` of its port (`portTwist`) moved back by the twist of its member, after the letters before
it. The variables are read at the slot permutations of the leaves (`TDReads`), a carried position in global slots
(`TDCarried`), and the admissible values read the leaves at twist `1` and the frames at the twists the route gives
them (`TDAdm`, `TDFrames`). The typing of the keys is stated for a carried entry (`EntryTyped`), for the segments
of a word read from a lift (`SegsTyped`), for the ports of a node (`StmtRowSegsTyped`), for the sides of the atoms of a
recipe (`SidesTypedR`, `StmtSidesTyped`) and for the runs of the two ports of a cap (`RunsTyped`, `StmtCapRunsTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- The reading of the members at the typed datum, over the typed reading of the program. -/
abbrev rdTD : MemberReading R₀ RT :=
  tdMemberReading T lo tl hreaders (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) hτ.act hτ.mul pv

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **The facts of the typed datum** read with `rdTD`: positive reader counts, the datum letters of the typed
letters, the mate and dual laws of the lifts, the sorts of dual letters, the untyped letters of the datum letters, the
twists `κ` typing every node that some twist types, and the starts of dual letters. -/
structure TDInputs : Prop where
  pos : ∀ a, 0 < R₀.readerCount a
  lo_tl : ∀ x l, loT (tl x l) = T.lo l (lo x)
  mate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹
  dual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)
  sortDual : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)
  untyped_lo : ∀ l a, untyped (T.lo l a) = a
  typed : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i)
  startDual : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val

/-- The twist of a port at `κ`: `κ` of its node forward, moved by the word of the node for the dual. -/
def portTwist (p : ℕ × Bool) : H :=
  if p.2 then κ p.1 else wordPerm T.σ (((P.word p.1).map Prod.fst).map lo) * κ p.1

/-- The lift `cl` at the typed datum: from the twist of the port moved back by the twist of the member, after the
letters before the letter. -/
def tdCl (t : ℕ × ℕ × Bool) (g : 𝕄) : H :=
  (𝓡).after (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)

/-- A position carried at the typed datum, in global slots: the port of the letter `t'` at `t` is typed by some twist,
and the variable `i` reads a letter `a` whose global slot is the image of the global slot of the start of the label of
`t'` under the list of the member times the decorations of `t'`. -/
def TDCarried {d : ℕ} (c : CExpr RT.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (g : 𝕄) : Prop :=
  (∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u) ∧
  ∃ (t' : DecoLetter) (a : Fin RT.letters) (iv : Fin (RT.readerCount a))
    (is : Fin (RT.slots (RT.letterSort (T.lo (st t'.2.1).1 (st t'.2.1).2)))),
    (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' ∧ (CExpr.varKinds c)[i]? = some (some a) ∧ slotVal y i = iv.val ∧
      is.val = (D₀.start t'.2.1 (lo t'.1)).val ∧
      (⟨RT.letterSort a, RT.readerSlot a iv⟩ : Σ s, Fin (RT.slots s)) =
        listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv t') ⟨_, is⟩

/-- A carried entry is typed: its lift is the running lift from a lift that types its port with the twist of its
member. -/
def EntryTyped (ev : AccTerm → 𝕄) (p : (AccTerm × (ℕ × ℕ × Bool) × ℕ) × H) : Prop :=
  ∃ l0 : H, p.2 = (𝓡).after l0 ((((decoWordAt P p.1.2.1.1 p.1.2.1.2.2).take p.1.2.1.2.1).map Prod.fst).map lo) ∧
    TypesPort T lo st (fun h => (pv h).right) P (p.1.2.1.1, p.1.2.1.2.2) (l0 * (ev p.1.1).right)

/-- The segments of a list read from `l0` are typed: each at its running lift with the twist of its member. -/
def SegsTyped (ev : AccTerm → 𝕄) : H → List (ℕ × Bool × Bool × ℕ) → List AccTerm → Prop
  | _, [], _ => True
  | _, _ :: _, [] => True
  | l0, s :: l, m :: ms => TypesPort T lo st (fun h => (pv h).right) P (s.1, s.2.1) (l0 * (ev m).right) ∧
      SegsTyped ev ((𝓡).after l0 (((decoWordAt P s.1 s.2.1).map Prod.fst).map lo)) l ms

/-- **The frames as the route sets them**: every frame at the twist `ν` the route gives it (the `Fr` of `TDAdm`). -/
def TDFrames (ν : ℕ → H) (fr : ℕ → 𝕄) : Prop :=
  ∀ f, (fr f).right = ν f

variable (NT : NodeTables RT.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)

end TD

end SymPlGH.Record.Direct
