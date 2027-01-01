module

public import SymPlGH.Even.Direct.Lifted.LiftedElimMove
public import SymPlGH.Even.Direct.TD.TDMemberReadingTD
public import SymPlGH.Even.Direct.Route.RouteTypedOracle

/-!
# The twist of the members at the typed datum

Lemma 14.34 (the slot twist `τ`: a lift moved by `t` reads the letters of the sorts moved by
`τ_t`, at the same slot), Lemma 14.23. At the typed datum a member twisted by `h ∈ H` (the member `(1, h)` of
`RT.Perms ⋊ H`) reads every letter at the slot of the untwisted member read at the lift moved on the right by `h`
(`selOf_act_td`, `twistReads_td`): the twist conjugates the slot permutations (`SlotTwist.act`) and moves the sorts
of the typed letters with the lift (`SlotTwist.letter`), keeping the slot. With the ports read from the left lifts of
their words, the flipped end at the cap is read at the lift of the cup moved back by the twist of the state
(`pl_cap_twist`). So the move law of the rotation holds at the typed datum once the root of a state is its top label
followed by its twist (`rotMoveL_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section TwistTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (DT : DecoReading RT)

include hτ in
/-- **A twist read at the typed letters** (Lemma 14.34): the slot permutation `g` twisted by `h` reads a typed letter at
the lift `l` at the slot at which `g` reads it at the lift `l h`, when the starts of the typed letters do not depend on
the lift. -/
theorem selOf_act_td [RT.PrincipalReaders] (hst : ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (l l' : H),
      ((DT.start lab (T.lo l a) : ℕ) = DT.start lab (T.lo l' a)))
    (h l : H) (g : RT.Perms) (a : Fin R₀.letters) (lab : ℕ × ℕ) :
    ((RT.readerAct (act h g) (T.lo l a) (DT.start lab (T.lo l a)) : ℕ)) =
      (RT.readerAct g (T.lo (l * h) a) (DT.start lab (T.lo (l * h) a)) : ℕ) := by
  rw [RecordDatum.readerAct_val, RecordDatum.readerAct_val, val_act_letterSort hτ h g l a]
  refine val_perm_congr g (by rw [inv_inv]) _ _ ?_
  simp only [Fin.val_cast, RecordDatum.readerSlot_val]
  exact hst lab a l (l * h)

variable (T lo tl hreaders) in
/-- **A twisted member reads at the moved lift at the typed datum** (`TwistReads` for `tdMemberReading`, the twists
the members `(1, h)` and the lifts moved on the right). -/
theorem twistReads_td [RT.PrincipalReaders] (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hlo : ∀ (a : Letter) (l : H), DT.lo (tl a l) = T.lo l (lo a))
    (hst : ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (l l' : H),
      ((DT.start lab (T.lo l a) : ℕ) = DT.start lab (T.lo l' a))) :
    TwistReads (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) SemidirectProduct.inr
      (fun (l : H) (h : H) => l * h) := by
  refine ⟨fun (l : H) h (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) t => ?_, fun (l : H) h a => ?_⟩
  · show ((DT.selOf (SemidirectProduct.inr h * x * decoPairU hτ.act hτ.mul pv t).left
        (tl t.1 l, (t.2.1, []))).2 : ℕ) =
      (DT.selOf (x * decoPairU hτ.act hτ.mul pv t).left (tl t.1 (l * h), (t.2.1, []))).2
    rw [mul_assoc, SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul]
    simp only [DecoReading.selOf, List.map_nil, List.prod_nil, mul_one]
    have e := selOf_act_td hτ DT hst h l (x * decoPairU hτ.act hτ.mul pv t).left (lo t.1) t.2.1
    rw [hlo, hlo]
    exact e
  · show T.σ a * (l * h) = T.σ a * l * h
    rw [mul_assoc]

end TwistTD

section CapLiftTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {outP : CExpr R₀.signature → H} {addr : ℕ → ℕ}

/-- **The flipped end at the cap is read at the lift of the cup moved back by the twist** of a state with no input
whose output is the word of its row, when the ports are read from the left lifts of their words. -/
theorem pl_cap_twist (inProgram : CExpr R₀.signature → H) (ρ : H) (p : ℕ × Bool) (row : List (ℕ × Bool))
    (c : CExpr R₀.signature) (hc : outP c = rowPermL outP addr (p :: row)) (hin1 : inProgram c = 1) :
    permLift (portPermL outP addr (p.1, !p.2)) (permLift (portPermL outP addr p)
        (permLift (rowPermL outP addr row) (permLift (portPermL outP addr p) ρ))) =
      permLift (portPermL outP addr (p.1, !p.2)) (permLift (portPermL outP addr p) ρ) *
        (permTwist (inProgram c) (outP c) (permLift (portPermL outP addr p) ρ))⁻¹ := by
  simp only [permTwist, permLift, hc, hin1, rowPermL]
  group

end CapLiftTD

section RotMoveTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {DT : DecoReading RT} {d : ℕ} (code : RT.Perms ↪ Fin d) {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)}
  {addr : ℕ → ℕ}

/-- The input permutation of an expression without inputs is trivial. -/
theorem inProgram_eq_one (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) {c : CExpr R₀.signature}
    (hc0 : inLen ws c = 0) : inProgram c = 1 := by
  have e := length_inLettersC X ws c
  rw [hc0] at e
  rw [hin, List.eq_nil_of_length_eq_zero e]
  rfl

/-- **The move law of the rotation at the typed datum** (Lemmas 14.23 and 14.34): with the members read by
`tdMemberReading`, the ports read from the left lifts of their words, and the root of every state with no input whose
permutations of words compose its top label followed by its twist at its lift at every admissible value, the first half
of the cap is the first half of the cup moved by the top label (`RotMoveL`). -/
theorem rotMoveL_td [RT.PrincipalReaders] (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    {Rd : H → (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) → CExpr R₀.signature → List (Fin d) → Prop}
    {Adm : H → CExpr R₀.signature → (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) →
      (ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop}
    (hlo : ∀ (a : Letter) (l : H), DT.lo (tl a l) = T.lo l (lo a))
    (hst : ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (l l' : H),
      ((DT.start lab (T.lo l a) : ℕ) = DT.start lab (T.lo l' a)))
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c))
    (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (HL : RunLettersL T X ws P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr)
    (hroot : ∀ (ρ : H) (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (c : CExpr R₀.signature)
      (y : List (Fin d)), Rd ρ leaf c y → inLen ws c = 0 → PermsL inProgram outP c → Adm ρ c leaf fr →
      (rootTerm c 0).eval leaf fr = SemidirectProduct.inl (topCL code act inProgram outP c y ρ) *
        SemidirectProduct.inr (permTwist (inProgram c) (outP c) ρ)) :
    RotMoveL T code act inProgram outP X ws P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) Adm
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr Rd :=
  rotMoveL_of_twist code act (twistReads_td (T := T) (lo := lo) (tl := tl) (hreaders := hreaders) hτ DT pv hlo hst)
    hin hout HL hroot
    fun ρ p row c hc hc0 => pl_cap_twist inProgram ρ p row c hc (inProgram_eq_one hin hc0)

end RotMoveTD

section RunLettersTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  {DT : DecoReading RT} (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The letters read at the typed datum are the typed letters at the running lifts.** -/
theorem letters_readTagged_td (hlo : ∀ (a : Letter) (l : H), DT.lo (tl a l) = T.lo l (lo a)) :
    ∀ (l : H) (w : List (DecoLetter × (RT.Perms ⋊[actHom hτ.act hτ.mul] H))),
      SelWord.letters ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).readTagged l w) =
        T.word ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).tagLetters w) l
  | _, [] => rfl
  | l, a :: w => by
      have ih := letters_readTagged_td hlo (T.σ (lo a.1.1) * l) w
      show DT.lo (tl a.1.1 l) :: SelWord.letters ((tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv).readTagged
        (T.σ (lo a.1.1) * l) w) = T.lo l (lo a.1.1) :: T.word _ (T.σ (lo a.1.1) * l)
      rw [hlo, ih]
      rfl

/-- The letters read under the decorated reading are the letters of the decorated letters. -/
theorem letters_readTagged_deco {R : RecordDatum L} (D : DecoReading R) :
    ∀ (l : Unit) (w : List (DecoLetter × R.Perms)),
      SelWord.letters ((decoMemberReading D).readTagged l w) = (decoMemberReading D).tagLetters w
  | _, [] => rfl
  | l, a :: w => by
      show D.lo a.1.1 :: SelWord.letters ((decoMemberReading D).readTagged () w) = D.lo a.1.1 :: _
      rw [letters_readTagged_deco D () w]
      rfl

variable {outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **The letters of the runs at the typed datum** (`RunLettersL`): the ports read from the left lifts of their words,
when the typed letters lie over the letters of the decorated reading `D₀` and the runs have the letters of the ports
under `D₀` (`RunLetters`). -/
theorem runLettersL_td (hlo : ∀ (a : Letter) (l : H), DT.lo (tl a l) = T.lo l (lo a)) {D₀ : DecoReading R₀}
    (hD₀ : D₀.lo = lo) (HL₀ : RunLetters X ws P D₀ segs addr) :
    RunLettersL T X ws P (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs addr := by
  intro lam q ms hl
  have e1 := MemberReading.den_runSel_reading (tdMemberReading T lo tl hreaders DT hτ.act hτ.mul pv) P segs
    (permLift (portPermL outP addr q) lam : H) q ms
  have e2 := letters_readTagged_td hτ pv hlo (permLift (portPermL outP addr q) lam) (runTags P segs q ms)
  refine (congrArg SelWord.letters e1).trans (e2.trans ?_)
  congr 1
  have e := HL₀ q (ms.map fun _ => (1 : R₀.Perms)) (by simpa using hl)
  rw [← den_decoMemberReading, MemberReading.den_runSel_reading, letters_readTagged_deco, runTags_map] at e
  rw [← e]
  simp only [MemberReading.tagLetters, List.map_map, Function.comp_def, hD₀]
  rfl

end RunLettersTD

section StartsTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] {T : LiftedLetters RT R₀.letters H}

/-- **The starts of the typed reading do not depend on the lift** of a typed letter, when the untyped letter of every
typed letter at a lift is its letter. -/
theorem start_tdReading (D₀ : DecoReading R₀) (loT : Letter → Fin RT.letters)
    (untyped : Fin RT.letters → Fin R₀.letters)
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (Pd : DecoProgram)
    (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) (hunlo : ∀ l a, untyped (T.lo l a) = a) :
    ∀ (lab : ℕ × ℕ) (a : Fin R₀.letters) (l l' : H),
      (((tdReading D₀ loT untyped hcount vals Pd act κ).start lab (T.lo l a) : ℕ) =
        (tdReading D₀ loT untyped hcount vals Pd act κ).start lab (T.lo l' a)) := by
  intro lab a l l'
  change ((D₀.start lab (untyped (T.lo l a)) : ℕ)) = (D₀.start lab (untyped (T.lo l' a)) : ℕ)
  rw [hunlo, hunlo]

end StartsTD

end SymPlGH.Record.Direct
