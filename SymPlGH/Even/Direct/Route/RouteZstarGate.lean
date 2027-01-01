module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.ZstarGateP
public import SymPlGH.Even.Direct.TD.TDKappaP
public import SymPlGH.Even.Direct.Route.RouteRightLifts
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD
public import SymPlGH.Even.Direct.CompactPhi
public import SymPlGH.Even.Direct.Route.RouteTDKappa
public import SymPlGH.Even.Direct.Route.RouteTextLayout
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts
public import SymPlGH.Even.Direct.TypingMarksProgram
public import SymPlGH.Even.Direct.KindCover
public import SymPlGH.Even.Direct.TypesPortLetter

/-!
# The gate of the carried positions read at the left lifts as a program

Lemmas 14.34 and 14.36 (the domain `Z_*` is a conjunction of polynomially many conditions `g(i) = i` on slot images
of group words, and has a witness set), read at the typed datum (Section 14: a reader is read at the left lift of its
letter; a key is kept when its sort action sends the start sorts to the prescribed global reader sorts; a member is a
pair of a slot permutation and a lift).

A position carried at the typed datum (`VarCarriedL` of `SlotAtTD`) asks: the variable is a reader variable of letter
`a₀`, its label is a slot of a typed letter `T.lo l₀ a₀`, the port of the letter at the position is typed, and the
list of the member carries the slot of the start of the label of the letter to the label of the variable
(`varCarriedL_slotAtTD_iff`). The finite test reads the variable at its offset `π`, the lift at which the record reads
it (`crTestF`, `crTestF_eq_true_iff`). When the variable reads the letter or its dual (`LetterKindIs`), the letter is
undecorated, its port is one letter, and a letter and its dual have one start value and are typed alike, a passing test
carries the position (`varCarriedL_of_crTestF`), and a carried position whose member sends the sort of its start to the
sort of `T.lo π a₀` passes the test (`crTestF_of_varCarriedL`). Over the positions with sharing, the start marks and
the labels of the nodes (`nodeLabelT`), every carried position is tested by one program on the expression, the tuple,
the shared data and the table of the labels (`routeZstarTestP`, `routeZstarTestP_run`, `routeZstarTestP_carried`,
`routeZstarTestP_of_carried`; on an input, `routeZstarGateP_carried`, `routeZstarGateP_of_carried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB ifProgram ifProgram_run decoLetterAtProgram decoLetterAtProgram_run lensProgram
  lensProgram_run LabB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run subP subP_run optCaseE optCaseE_run gwBits)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run)

variable {L : ExactFieldPresentation}

/-! ## A carried position at the typed datum read at the left lifts -/

section Carried

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) (d : ℕ)

omit [Fintype H] in
/-- **A position carried at the lifts, unfolded** (Lemma 14.36): the variable `i` is a reader
variable of a letter `a₀`, its label is below `d`, the port of the letter at the position is typed, and for some lift
`l₀` the letter `t'` at the position has a slot `is` of its start and the variable a slot `iv` of the typed letter
`T.lo l₀ a₀`, the list of the member times the decorations of `t'` carrying the first to the second. -/
theorem varCarriedL_slotAtTD_iff (outP : CExpr R₀.signature → H) (ρ : H) (c : CExpr R₀.signature)
    (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) :
    VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) ρ c y t i g ↔
      ∃ (a₀ : Fin R₀.letters) (l : H), (CExpr.varKinds c)[i]? = some (some a₀) ∧ (varLiftsL outP ρ c)[i]? = some l ∧
        slotVal y i < d ∧ (∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u) ∧
        ∃ (l₀ : H) (t' : DecoLetter) (iv : Fin (RT.readerCount (T.lo l₀ a₀)))
          (is : Fin (RT.slots (RT.letterSort (T.lo (st t'.2.1).1 (st t'.2.1).2)))),
          (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' ∧ iv.val = slotVal y i ∧
            is.val = (D₀.start t'.2.1 (lo t'.1)).val ∧
            (⟨RT.letterSort (T.lo l₀ a₀), RT.readerSlot (T.lo l₀ a₀) iv⟩ : Σ s, Fin (RT.slots s)) =
              listHom hτ.act hτ.mul (g * decoPairU hτ.act hτ.mul pv t') ⟨_, is⟩ := by
  constructor
  · rintro ⟨k, l, hk, hl, a₀, v', l₀, rfl, hv, hTP, t', a, iv, is, ht', ha, hiv, his, heq⟩
    have ha' : a = T.lo l₀ a₀ := by simpa [CExpr.varKinds] using ha.symm
    subst ha'
    refine ⟨a₀, l, hk, hl, by rw [hv]; exact v'.isLt, hTP, l₀, t', iv, is, ht', ?_, his, heq⟩
    rw [hv, ← hiv]
    simp [slotVal]
  · rintro ⟨a₀, l, hk, hl, hd, hTP, l₀, t', iv, is, ht', hiv, his, heq⟩
    refine ⟨some a₀, l, hk, hl, a₀, ⟨slotVal y i, hd⟩, l₀, rfl, rfl, hTP, t', T.lo l₀ a₀, iv, is, ht', by
      simp [CExpr.varKinds], by simp [slotVal, hiv], his, heq⟩

/-- The data of the finite test of a carried position: the offset of the variable, its right lift, its label, the
start reader of the label of the node of the position, the label at the start of that label, and the member as a
pair. -/
abbrev CrData (R₀ RT : RecordDatum L) (H : Type) (d : ℕ) : Type :=
  Option (Option (Fin R₀.letters) × H) × (Option H × (Option (Fin d) × ((H × Fin R₀.letters) ×
    (Option (Fin d) × (RT.Perms × H)))))

variable {T hτ d} in
open Classical in
/-- **The finite test of a carried position** (Lemma 14.36 at the typed datum, read at the left lifts as the record
reads its readers): a reader variable of a letter `a₀` with offset `π`, its label below `d` and a slot of the typed
letter `T.lo π a₀`, the start of the label of the node a slot of the sort of its start reader, some twist carrying
the sort of the start reader to the sort of `a₀` at the lift `1`, the list of the member carrying the slot of the
start to the label of the variable. -/
def crTestF (z : CrData R₀ RT H d) : Bool :=
  match z.1 with
  | some (some a₀, π) =>
      if (z.2.2.1.map Fin.val).getD 0 < d then
        if hiv : (z.2.2.1.map Fin.val).getD 0 < RT.readerCount (T.lo π a₀) then
          if his : (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀ <
              RT.readerCount (T.lo z.2.2.2.1.1 z.2.2.2.1.2) then
            decide (∃ u : H, RT.letterSort (T.lo (z.2.2.2.1.1 * u⁻¹) z.2.2.2.1.2) = RT.letterSort (T.lo 1 a₀)) &&
              decide ((⟨RT.letterSort (T.lo π a₀), RT.readerSlot _ ⟨_, hiv⟩⟩ : Σ s, Fin (RT.slots s)) =
                (RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2) ⟨_, RT.readerSlot _ ⟨_, his⟩⟩)
          else false
        else false
      else false
  | _ => false

omit [Fintype H] in
/-- A global slot is a slot of a sort exactly when its sort is that sort and its number is that number. -/
theorem sigma_mk_fin_eq_iff {R : RecordDatum L} {s : R.sorts} {v : ℕ} (hv : v < R.slots s)
    (p : Σ s, Fin (R.slots s)) : (⟨s, ⟨v, hv⟩⟩ : Σ s, Fin (R.slots s)) = p ↔ p.1 = s ∧ p.2.val = v := by
  obtain ⟨s', ⟨v', hv'⟩⟩ := p
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [Fintype H] in
/-- At a datum reading its principal slots, the principal slot of a reader numbered `v` is the global slot of sort
the sort of the letter and number `v`. -/
theorem sigma_readerSlot_eq_iff [RT.PrincipalReaders] {a : Fin RT.letters} {v : ℕ} (hv : v < RT.readerCount a)
    (p : Σ s, Fin (RT.slots s)) :
    (⟨RT.letterSort a, RT.readerSlot a ⟨v, hv⟩⟩ : Σ s, Fin (RT.slots s)) = p ↔ p.1 = RT.letterSort a ∧ p.2.val = v := by
  rw [show RT.readerSlot a ⟨v, hv⟩ = ⟨v, lt_of_lt_of_eq hv (RT.readerCount_eq_slots a)⟩ from
    Fin.ext (RT.readerSlot_val a _)]
  exact sigma_mk_fin_eq_iff _ p

/-- **The finite test, unfolded**: the variable has an offset `(some a₀, π)`, its label is below `d` and a slot of
`T.lo π a₀`, the start is a slot of the sort of its start reader, that reader is typed, and the list of the member
carries the start to the label read at `T.lo π a₀`. -/
theorem crTestF_eq_true_iff (z : CrData R₀ RT H d) :
    crTestF (T := T) (τ := τ) z = true ↔ ∃ (a₀ : Fin R₀.letters) (π : H), z.1 = some (some a₀, π) ∧
      (z.2.2.1.map Fin.val).getD 0 < d ∧
      ∃ (hiv : (z.2.2.1.map Fin.val).getD 0 < RT.readerCount (T.lo π a₀))
        (his : (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀ <
          RT.readerCount (T.lo z.2.2.2.1.1 z.2.2.2.1.2)),
        (∃ u : H, RT.letterSort (T.lo (z.2.2.2.1.1 * u⁻¹) z.2.2.2.1.2) = RT.letterSort (T.lo 1 a₀)) ∧
        (⟨RT.letterSort (T.lo π a₀), RT.readerSlot _ ⟨_, hiv⟩⟩ : Σ s, Fin (RT.slots s)) =
          (RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2) ⟨_, RT.readerSlot _ ⟨_, his⟩⟩ := by
  obtain ⟨o1, rest⟩ := z
  rcases o1 with _ | ⟨_ | a₀, π⟩
  · simp [crTestF]
  · simp [crTestF]
  · constructor
    · intro h
      simp only [crTestF] at h
      split_ifs at h with h1 h2 h3
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨a₀, π, rfl, h1, h2, h3, h⟩
    · rintro ⟨a₀', π', hz, h1, h2, h3, hty, h⟩
      change some (some a₀, π) = some (some a₀', π') at hz
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp only [crTestF, h1, h2, h3, ↓reduceIte, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hty, h⟩

/-- **The finite test gives the position carried at the lifts** (Lemma 14.36): when the data
are the offset and the label of the variable, the start reader and the start of the label of the letter at the
position and the member, the variable reading that letter or its dual, the letter undecorated and its port typed
exactly when the letter is, a letter and its dual having one start value and typed alike, a passing test carries the
position at the typed letter of the variable at its offset. -/
theorem varCarriedL_of_crTestF [RT.PrincipalReaders]
    (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (y : List (Fin d))
    (t : ℕ × ℕ × Bool) (i : ℕ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (z : CrData R₀ RT H d)
    (hk : (CExpr.varKinds c)[i]? = z.1.map Prod.fst) (hy : y[i]? = z.2.2.1)
    (hlet : ∃ t', (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' ∧ LetterKindIs lo ((CExpr.varKinds c)[i]?) t')
    (hlab : ∀ t', (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' → st t'.2.1 = z.2.2.2.1 ∧
      (∀ a, (D₀.start t'.2.1 a).val = (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a) ∧
      decoPairU hτ.act hτ.mul pv t' = 1 ∧
      ((∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u) ↔
        DecoLetterTyped T lo st t'))
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (hg : listHom hτ.act hτ.mul g = RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2)
    (htest : crTestF (T := T) (τ := τ) z = true) :
    VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) 1 c y t i g := by
  obtain ⟨a₀, π, hz1, hd, hiv, his, hty, heq⟩ := (crTestF_eq_true_iff T d z).mp htest
  rw [hz1] at hk
  change (CExpr.varKinds c)[i]? = some (some a₀) at hk
  obtain ⟨t', ht', hkd⟩ := hlet
  obtain ⟨hst, hD, hdpu, hTP⟩ := hlab t' ht'
  have hD₀ : (D₀.start t'.2.1 a₀).val = (D₀.start t'.2.1 (lo t'.1)).val ∧
      ((∃ u : H, RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 a₀)) ↔
        DecoLetterTyped T lo st t') := by
    rw [hk] at hkd
    rcases hkd with h | h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨rfl, Iff.rfl⟩
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨hstd _ _, hinv _ _ _⟩
  have hsv : slotVal y i = (z.2.2.1.map Fin.val).getD 0 := by
    unfold slotVal
    rw [hy]
  have hli : i < (varLiftsL outP 1 c).length := by
    rw [length_varLiftsL]
    exact (List.getElem?_eq_some_iff.mp hk).1
  rw [varCarriedL_slotAtTD_iff]
  refine ⟨a₀, _, hk, List.getElem?_eq_getElem hli, by rw [hsv]; exact hd, ?_, π, t', ⟨_, hiv⟩, ?_, ht',
    hsv.symm, ?_, ?_⟩
  · rw [hTP, ← hD₀.2, hst]
    exact hty
  · exact ⟨_, lt_of_lt_of_eq his ((RT.readerCount_eq_slots _).trans (by rw [hst]))⟩
  · show (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀ = _
    rw [← hD₀.1, hD a₀]
  · rw [hdpu, mul_one, hg]
    have e : (⟨RT.letterSort (T.lo (st t'.2.1).1 (st t'.2.1).2),
        ⟨(z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀,
          lt_of_lt_of_eq his ((RT.readerCount_eq_slots _).trans (by rw [hst]))⟩⟩ :
          Σ s, Fin (RT.slots s)) =
        ⟨RT.letterSort (T.lo z.2.2.2.1.1 z.2.2.2.1.2), RT.readerSlot _ ⟨_, his⟩⟩ := by
      rw [eq_comm, sigma_readerSlot_eq_iff]
      exact ⟨congrArg (fun p : H × Fin R₀.letters => RT.letterSort (T.lo p.1 p.2)) hst, rfl⟩
    rw [e]
    exact heq

/-- **A position carried at the lifts passes the finite test when its slot lies in the sort of the typed letter of
the variable at its offset** (Lemma 14.36; `hsortL`: the list of the member carries the sort of
the start reader of the letter to that sort), under the data hypotheses of `varCarriedL_of_crTestF`. -/
theorem crTestF_of_varCarriedL [RT.PrincipalReaders]
    (outP : CExpr R₀.signature → H) (c : CExpr R₀.signature) (y : List (Fin d))
    (t : ℕ × ℕ × Bool) (i : ℕ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (z : CrData R₀ RT H d)
    (hk : (CExpr.varKinds c)[i]? = z.1.map Prod.fst) (hy : y[i]? = z.2.2.1)
    (hlet : ∃ t', (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' ∧ LetterKindIs lo ((CExpr.varKinds c)[i]?) t')
    (hlab : ∀ t', (decoWordAt P t.1 t.2.2)[t.2.1]? = some t' → st t'.2.1 = z.2.2.2.1 ∧
      (∀ a, (D₀.start t'.2.1 a).val = (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a) ∧
      decoPairU hτ.act hτ.mul pv t' = 1 ∧
      ((∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u) ↔
        DecoLetterTyped T lo st t'))
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (hg : listHom hτ.act hτ.mul g = RT.slotSigma z.2.2.2.2.2.1 * τ z.2.2.2.2.2.2)
    (hsortL : ∀ a₀ π, z.1 = some (some a₀, π) → ∀ x : Σ s, Fin (RT.slots s),
      x.1 = RT.letterSort (T.lo z.2.2.2.1.1 z.2.2.2.1.2) →
        (listHom hτ.act hτ.mul g x).1 = RT.letterSort (T.lo π a₀))
    (hC : VarCarriedL outP (SlotAtTD T lo hτ pv D₀ P st d) 1 c y t i g) :
    crTestF (T := T) (τ := τ) z = true := by
  obtain ⟨a₀, l, hk', -, hd, hTP, l₀, t'', iv, is, ht'', hiv, his, heq⟩ :=
    (varCarriedL_slotAtTD_iff T lo hτ pv D₀ P st d outP 1 c y t i g).mp hC
  obtain ⟨t', ht', hkd⟩ := hlet
  rw [ht''] at ht'
  obtain rfl := Option.some.inj ht'
  obtain ⟨hst, hD, hdpu, hTPl⟩ := hlab t'' ht''
  rw [hk'] at hk
  obtain ⟨⟨k1, π⟩, hz1, hk1⟩ := Option.map_eq_some_iff.mp hk.symm
  change k1 = some a₀ at hk1
  subst hk1
  have hD₀ : (D₀.start t''.2.1 a₀).val = (D₀.start t''.2.1 (lo t''.1)).val ∧
      ((∃ u : H, RT.letterSort (T.lo ((st t''.2.1).1 * u⁻¹) (st t''.2.1).2) = RT.letterSort (T.lo 1 a₀)) ↔
        DecoLetterTyped T lo st t'') := by
    rw [hk'] at hkd
    rcases hkd with h | h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨rfl, Iff.rfl⟩
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨hstd _ _, hinv _ _ _⟩
  have hsv : slotVal y i = (z.2.2.1.map Fin.val).getD 0 := by
    unfold slotVal
    rw [hy]
  rw [hdpu, mul_one] at heq
  have hsP := hsortL a₀ π hz1 ⟨_, is⟩ (congrArg (fun p : H × Fin R₀.letters => RT.letterSort (T.lo p.1 p.2)) hst)
  have hpos : (listHom hτ.act hτ.mul g ⟨_, is⟩).2.val = iv.val := by
    rw [← heq]
    exact RT.readerSlot_val _ _
  have his' : (z.2.2.2.2.1.map Fin.val).getD 0 % R₀.readerCount a₀ <
      RT.readerCount (T.lo z.2.2.2.1.1 z.2.2.2.1.2) := by
    rw [← hD a₀, hD₀.1, ← his, ← hst, RT.readerCount_eq_slots]
    exact is.isLt
  have hiv' : (z.2.2.1.map Fin.val).getD 0 < RT.readerCount (T.lo π a₀) := by
    rw [← hsv, ← hiv, hreaders π a₀, ← hreaders l₀ a₀]
    exact iv.isLt
  refine (crTestF_eq_true_iff T d z).mpr ⟨a₀, π, hz1, by rw [← hsv]; exact hd, hiv', his', ?_, ?_⟩
  · rw [← hst, hD₀.2, ← hTPl]
    exact hTP
  · rw [sigma_readerSlot_eq_iff, ← hg]
    have e : (⟨RT.letterSort (T.lo z.2.2.2.1.1 z.2.2.2.1.2), RT.readerSlot _ ⟨_, his'⟩⟩ :
        Σ s, Fin (RT.slots s)) = ⟨RT.letterSort (T.lo (st t''.2.1).1 (st t''.2.1).2), is⟩ := by
      rw [sigma_readerSlot_eq_iff]
      refine ⟨(congrArg (fun p : H × Fin R₀.letters => RT.letterSort (T.lo p.1 p.2)) hst), ?_⟩
      show is.val = _
      rw [his, ← hD₀.1, hD a₀]
    rw [e]
    exact ⟨hsP, by rw [hpos, hiv, hsv]⟩

end Carried


/-! ## The test of the carried positions at the left lifts as a program -/

section Test

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms)

/-- **The data of the test of a carried position** `(member, coordinates, variable)` off the offsets and the right
lifts of the variables, the tuple, the start marks, the labels of the nodes, the values of the members as pairs and the
default letters of the labels. -/
def crDataOf (offs : List (Option (Fin R₀.letters) × H)) (rls : List H) (y : List (Fin d))
    (mk : List ((ℕ × ℕ) × ℕ)) (lab : ℕ → ℕ × ℕ) (val : ℕ → RT.Perms × H) (dflt : ℕ × ℕ → Fin R₀.letters)
    (c : ℕ × (ℕ × ℕ × Bool) × ℕ) : CrData R₀ RT H d :=
  ((offs[c.2.2]?), ((rls[c.2.2]?), ((y[c.2.2]?),
    (((startReaders dflt offs mk)[(mk.map Prod.fst).idxOf (lab c.2.1.1)]?).getD (1, dflt (lab c.2.1.1)),
    (((mk.find? fun s => s.1 == lab c.2.1.1).bind fun s => y[s.2]?), val c.1)))))

/-- The encoding of the data of the test of a carried position. -/
abbrev crDataBits : BitEncoding (CrData R₀ RT H d) :=
  prodBitEncoding (optionBitEncoding (offsetBits R₀.letters H)) (prodBitEncoding (optionBitEncoding (liftBits H))
    (prodBitEncoding (optionBitEncoding (finBitEncoding d)) (prodBitEncoding (startBits R₀ H) (prodBitEncoding
      (optionBitEncoding (finBitEncoding d)) (tdPairBits RT H)))))

/-- The encoding of the input of the gate: the expression data, the shared data and the table of the labels of the
nodes. -/
abbrev routeZstarBits (R₀ : RecordDatum L) (d : ℕ) :
    BitEncoding ((((List CToken × WordProgram) × List (Fin d)) ×
      (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ)))) × (DecoProgram × (ℕ × ℕ))) :=
  prodBitEncoding (prodBitEncoding (exprTupleBits d) (sharedDataBits R₀))
    (prodBitEncoding decoProgramBits (prodBitEncoding NB NB))

/-- **The test of the carried positions at the left lifts as a program** (Lemma 14.36), input `((((tokens, words),
tuple), (positions with sharing, (compact program, marks))), (replayed program of the starts, (ribbon length, fresh
ribbon)))`: every carried position passes the finite test at its data, the label of its node read off the replayed
program of the starts (`nodeLabelProgram`), the offsets, the right lifts, the leaves and the start readers computed once,
every shared group word evaluated once at the pairs of the leaves. -/
def routeZstarTestP : Program ((((List CToken × WordProgram) × List (Fin d)) ×
    (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ)))) × (DecoProgram × (ℕ × ℕ))) Bool
    (routeZstarBits R₀ d) BB :=
  let I := routeZstarBits R₀ d
  let ctY : Program _ ((List CToken × WordProgram) × List (Fin d)) I (exprTupleBits d) :=
    (projectFirst _ _).comp (projectFirst _ _)
  let ct : Program _ (List CToken × WordProgram) I _ := (projectFirst _ _).comp ctY
  let y : Program _ (List (Fin d)) I (listBitEncoding (finBitEncoding d)) := (projectSecond _ _).comp ctY
  let sd : Program _ (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) I (sharedDataBits R₀) :=
    (projectSecond _ _).comp (projectFirst _ _)
  let S : Program _ (SharedPositions R₀) I (sharedPositionsBits R₀) := (projectFirst _ _).comp sd
  let pc : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp ((projectSecond _ _).comp sd)
  let mk : Program _ (List ((ℕ × ℕ) × ℕ)) I (listBitEncoding startMarkBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp sd)
  let tb : Program _ (DecoProgram × (ℕ × ℕ)) I (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)) :=
    projectSecond _ _
  let tbl : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp tb
  let rl : Program _ ℕ I NB := (projectFirst NB NB).comp ((projectSecond _ _).comp tb)
  let fr : Program _ ℕ I NB := (projectSecond NB NB).comp ((projectSecond _ _).comp tb)
  let offs : Program _ (List (Option (Fin R₀.letters) × H)) I (offsetListBits R₀.letters H) :=
    (liftOffsetsProgram T X letterP letter_run).comp ct
  let offsO : Program _ (List (Option (Option (Fin R₀.letters) × H))) I
      (listBitEncoding (optionBitEncoding (offsetBits R₀.letters H))) :=
    (mapFramedList (optionSome (offsetBits R₀.letters H))).comp offs
  let rlsO : Program _ (List (Option H)) I (listBitEncoding (optionBitEncoding (liftBits H))) :=
    (mapFramedList (optionSome (liftBits H))).comp ((rightLiftsProgram T X letterP letter_run).comp ct)
  let yo : Program _ (List (Option (Fin d))) I (listBitEncoding (optionBitEncoding (finBitEncoding d))) :=
    (mapFramedList (optionSome (finBitEncoding d))).comp y
  let leaves : Program _ (List (RT.Perms × H)) I (listBitEncoding (tdPairBits RT H)) :=
    (leafListProgram T code X letterP letter_run).comp ctY
  let words : Program _ (List GroupWordNode) I (listBitEncoding gwBits) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp S)
  let pairs : Program _ (List (RT.Perms × H)) I (listBitEncoding (tdPairBits RT H)) :=
    (pairValsProgram act).comp (leaves.fanout words)
  let srs : Program _ (List (H × Fin R₀.letters)) I (listBitEncoding (startBits R₀ H)) :=
    (startReadersProgram X letterP).comp (offs.fanout (mk.fanout pc))
  let keys : Program _ (List (ℕ × ℕ)) I (listBitEncoding (prodBitEncoding NB NB)) :=
    (mapFramedList (projectFirst (prodBitEncoding NB NB) NB)).comp mk
  let vals : Program _ (List ℕ) I (listBitEncoding NB) :=
    (mapFramedList (projectSecond (prodBitEncoding NB NB) NB)).comp mk
  let carried : Program _ (List (ℕ × (ℕ × ℕ × Bool) × ℕ)) I (listBitEncoding carriedPosBits) :=
    (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp S)))
  let EI := prodBitEncoding carriedPosBits I
  let cc : Program _ (ℕ × (ℕ × ℕ × Bool) × ℕ) EI carriedPosBits := entProgram carriedPosBits
  let w : Program _ ℕ EI NB := (projectFirst _ _).comp cc
  let tc : Program _ (ℕ × ℕ × Bool) EI (prodBitEncoding NB (prodBitEncoding NB BB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp cc)
  let i : Program _ ℕ EI NB := (projectSecond _ _).comp ((projectSecond _ _).comp cc)
  let a : Program _ ℕ EI NB := (projectFirst _ _).comp tc
  let lab : Program _ (ℕ × ℕ) EI (prodBitEncoding NB NB) := CutGraph.nodeLabelProgram (inProgram tbl) (inProgram rl) (inProgram fr) a
  let z5 : Program _ (H × Fin R₀.letters) EI (startBits R₀ H) :=
    optCaseE ((firstOptionalValueForKey (prodBitEncoding NB NB) (startBits R₀ H)).comp
      (lab.fanout ((inProgram keys).fanout (inProgram srs)))) (entProgram (eI := EI) (startBits R₀ H))
      ((constant _ (liftBits H) 1).fanout ((labelDefaultProgram X letterP).comp ((inProgram pc).fanout lab)))
  let z6 : Program _ (Option (Fin d)) EI (optionBitEncoding (finBitEncoding d)) :=
    optCaseE ((firstOptionalValueForKey (prodBitEncoding NB NB) NB).comp (lab.fanout ((inProgram keys).fanout (inProgram vals))))
      (getDP (entProgram (eI := EI) NB) (inProgram (inProgram yo)) none) (constant _ _ none)
  let data : Program _ (CrData R₀ RT H d) EI crDataBits :=
    (getDP i (inProgram offsO) none).fanout ((getDP i (inProgram rlsO) none).fanout ((getDP i (inProgram yo) none).fanout
      (z5.fanout (z6.fanout (getDP w (inProgram pairs) (1, 1))))))
  allBoolFramedListProgram.comp (mapWithProgram carried ((ofFiniteDomain crDataBits BB (crTestF (T := T) (τ := τ))).comp
    data))

/-- **The program tests the carried positions at the left lifts** (Lemma 14.36): its value is `true` exactly when every
carried position passes the finite test at its data, at the offsets and the right lifts of the variables of `c`, the
labels of the nodes read off the replayed program of the starts, the values of the members at the pairs of the leaves
at the lifts and the letters of the labels of the program. -/
theorem routeZstarTestP_run (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t)
    (hmul : ∀ t u, τ (t * u) = τ t * τ u) (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d))
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : List ((ℕ × ℕ) × ℕ)) (tbl : DecoProgram) (rl fr : ℕ) :
    (routeZstarTestP T τ X letterP letter_run code act).run ((((c.tokens, ws), y), (S, (Pc, mk))), (tbl, (rl, fr))) =
        true ↔
      ∀ e ∈ S.carried, crTestF (T := T) (τ := τ) (crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c)
        y mk (CutGraph.nodeLabelT tbl rl fr)
        (fun w => ((pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
          (pairValue hact hmul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) (labelDefault X Pc)
          e) = true := by
  have hleaf : (fun j => (leafList T code (CExpr.occLifts (EvenProg.outPC T X ws) 1 c) y).getD j (1, 1)) =
      liftLeaf T code (EvenProg.outPC T X ws) c y :=
    funext (leafList_getD T code (EvenProg.outPC T X ws) c y)
  have h1 : (projectFirst (prodBitEncoding NB NB) NB).run = Prod.fst := funext fun _ => rfl
  have h2 : (projectSecond (prodBitEncoding NB NB) NB).run = Prod.snd := funext fun _ => rfl
  simp only [routeZstarTestP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    allBoolFramedListProgram_eq_true_iff, mapWithProgram_run, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ofFiniteDomain_run]
  refine forall₂_congr fun e _ => ?_
  refine Iff.of_eq (congrArg (fun z => crTestF (T := T) (τ := τ) z = true) ?_)
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, getDP_run, inProgram_run,
    entProgram_run, mapFramedList_run, liftOffsetsProgram_run, rightLiftsProgram_run, leafListProgram_run,
    pairValsProgram_run, startReadersProgram_run X letterP letter_run, hleaf, pairValuesFrom_getD hact hmul,
    CutGraph.nodeLabelProgram_run, optCaseE_run, firstOptionalValueForKey_run, constant_run, h1, h2,
    labelDefaultProgram_run X letterP letter_run]
  unfold crDataOf
  have hsome : ∀ {α : Type} (en : BitEncoding α), (optionSome en).run = some := fun _ => rfl
  simp only [hsome, getD_map_some]
  rw [← CoreProg.lookup_eq_getElem?_idxOf mk, ← find?_fst_map_snd]
  cases mk.find? (fun s => s.1 == CutGraph.nodeLabelT tbl rl fr e.2.1.1) <;> rfl

end Test


/-! ## The test is the condition of the carried positions at the left lifts -/

section Route

/-- A pairing of two lists pairs every entry with an entry of the second list. -/
theorem forall₂_and_mem_right {α β : Type} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → List.Forall₂ (fun a b => r a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h, List.mem_cons_self⟩
      ((forall₂_and_mem_right t).imp fun _ _ hh => ⟨hh.1, List.mem_cons_of_mem _ hh.2⟩)

/-- **The slot of a start label read with an empty turn tuple** is the label at its first variable mark, `0` without
one. -/
theorem startsReading_start_val {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]) {d : ℕ}
    (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature) (y : List (Fin d))
    (decoVal : ℕ → R.Perms) (lab : ℕ × ℕ) (a : Fin R.letters) :
    ((startsReading X ws letterCup hpos mk c y [] decoVal).start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R.readerCount a := by
  show marksSlot X ws letterCup mk c y [] lab % R.readerCount a = _
  unfold marksSlot
  cases h : mk.1.find? (fun s => s.1 == lab) with
  | none =>
    simp only [Option.bind_none, Option.map_none, Option.getD_none]
    split <;> simp [slotVal]
  | some s => simp [slotVal]

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)

/-- **A position at a word of at most one letter reading a letter reads the word of that letter.** -/
theorem decoWordAt_eq_singleton {P : DecoProgram} {t : ℕ × ℕ × Bool} {t' : DecoLetter}
    (hone : (P.word t.1).length ≤ 1) (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t') :
    decoWordAt P t.1 t.2.2 = [t'] := by
  have hw1 : (decoWordAt P t.1 t.2.2).length ≤ 1 := by
    rw [length_decoWordAt]
    exact hone
  have hlt := (List.getElem?_eq_some_iff.mp ht').1
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (le_antisymm hw1 (by omega))
  rw [hx] at ht' ⊢
  rcases hj : t.2.1 with _ | j
  · rw [hj] at ht'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht'
    rw [ht']
  · rw [hj] at ht'
    simp at ht'

/-- Two lists paired entry by entry: a condition holding at every entry of the first holds at every entry of the
second when it passes along the pairs. -/
theorem forall_mem_of_forall₂ {α β : Type} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hPQ : ∀ a b, r a b → P a → Q b) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ →
      (∀ a ∈ l₁, P a) → ∀ b ∈ l₂, Q b
  | _, _, .nil => by simp
  | _, _, .cons hab t => by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact fun h => ⟨hPQ _ _ hab h.1, forall_mem_of_forall₂ hPQ t h.2⟩

/-- Two lists paired entry by entry: a condition holding at every entry of the second holds at every entry of the
first when it passes back along the pairs. -/
theorem forall_mem_of_forall₂_rev {α β : Type} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (hQP : ∀ a b, r a b → Q b → P a) : ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ →
      (∀ b ∈ l₂, Q b) → ∀ a ∈ l₁, P a
  | _, _, .nil => by simp
  | _, _, .cons hab t => by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact fun h => ⟨hQP _ _ hab h.1, forall_mem_of_forall₂_rev hQP t h.2⟩

omit [Fintype H] in
/-- The data of the test at a carried position read by the program, as the data of the start reader and the start
of the label of its letter (the data hypotheses of `varCarriedL_of_crTestF`). -/
theorem crDataOf_route (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (Pc : DecoProgram)
    (mk : StartMarks) (tbl : DecoProgram) (rl fb : ℕ) (val : ℕ → RT.Perms × H) (c' : CExpr R₀.signature)
    (hk : CExpr.varKinds c' = CExpr.varKinds c) (hst : st = routeStart T X ws c mk (labelDefault X Pc))
    (hD : ∀ lab a, (D₀.start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a)
    (w : ℕ) (t : ℕ × ℕ × Bool) (i : ℕ) (t' : DecoLetter)
    (hlb : t'.2.1 = CutGraph.nodeLabelT tbl rl fb t.1) :
    (CExpr.varKinds c')[i]? = (crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk.1
        (CutGraph.nodeLabelT tbl rl fb) val (labelDefault X Pc) (w, t, i) : CrData R₀ RT H d).1.map Prod.fst ∧
      st t'.2.1 = (crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk.1
        (CutGraph.nodeLabelT tbl rl fb) val (labelDefault X Pc) (w, t, i) : CrData R₀ RT H d).2.2.2.1 ∧
      ∀ a, (D₀.start t'.2.1 a).val = ((crDataOf (CExpr.liftOffsets T X ws c) (CExpr.rightLifts T X ws c) y mk.1
        (CutGraph.nodeLabelT tbl rl fb) val (labelDefault X Pc) (w, t, i) : CrData R₀ RT H d).2.2.2.2.1.map
          Fin.val).getD 0 % R₀.readerCount a := by
  refine ⟨?_, ?_, fun a => ?_⟩
  · show (CExpr.varKinds c')[i]? = ((CExpr.liftOffsets T X ws c)[i]?).map Prod.fst
    rw [hk, ← map_fst_liftOffsets T X ws c, List.getElem?_map]
  · show st t'.2.1 = ((startReaders (labelDefault X Pc) (CExpr.liftOffsets T X ws c) mk.1)[(mk.1.map Prod.fst).idxOf
      (CutGraph.nodeLabelT tbl rl fb t.1)]?).getD (1, labelDefault X Pc (CutGraph.nodeLabelT tbl rl fb t.1))
    rw [startReaders_lookup, hst, hlb]
    unfold routeStart
    rcases mk.1.find? (fun s => s.1 == CutGraph.nodeLabelT tbl rl fb t.1) with _ | s
    · rfl
    · rcases (CExpr.liftOffsets T X ws c)[s.2]? with _ | ⟨_ | a, π⟩ <;> rfl
  · show (D₀.start t'.2.1 a).val = (((mk.1.find? fun s => s.1 == CutGraph.nodeLabelT tbl rl fb t.1).bind
      fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a
    rw [hD, hlb]

/-- **A passing test carries the entries at the left lifts** (Lemmas 14.34 and 14.36): on the tokens of an
expression `c` with its word program, a tuple, positions with sharing paired with the entries `es` (their
coordinates, and the values of their members at the pairs of the leaves those of the terms of the entries), the
start marks and the table of the labels of the nodes, when the test is `true` every entry is carried at the typed
letter of its variable at its offset, for an expression `c'` with the kinds of `c`, at the start readers of `c` and
the reading `D₀` of the starts at the variable marks, when every entry reads, at a word of at most one letter, an
undecorated letter labelled by its node at a variable of that letter or its dual, in a plain program, a letter and
its dual having one start value and typed alike. -/
theorem routeZstarTestP_carried [RT.PrincipalReaders] (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d))
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : StartMarks) (tbl : DecoProgram) (rl fb : ℕ)
    (outP' : CExpr R₀.signature → H) (c' : CExpr R₀.signature) (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hcoord : S.carried.map Prod.snd = es.map Prod.snd)
    (hval : S.carried.map (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1) =
      es.map fun e => e.1.eval leaf fr)
    (hk : CExpr.varKinds c' = CExpr.varKinds c)
    (hst : st = routeStart T X ws c mk (labelDefault X Pc))
    (hD : ∀ lab a, (D₀.start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a)
    (hkind : ∀ e ∈ es, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      LetterKindIs lo ((CExpr.varKinds c')[e.2.2]?) t')
    (hlab : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      t'.2.1 = CutGraph.nodeLabelT tbl rl fb e.2.1.1)
    (hone : ∀ e ∈ es, (P.word e.2.1.1).length ≤ 1) (hplain : P.Plain)
    (hdpu : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoPairU hτ.act hτ.mul pv t' = 1)
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (htest : (routeZstarTestP T τ X letterP letter_run code act).run
      ((((c.tokens, ws), y), (S, (Pc, mk.1))), (tbl, (rl, fb))) = true) :
    ∀ e ∈ es, VarCarriedL outP' (SlotAtTD T lo hτ pv D₀ P st d) 1 c' y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  rw [routeZstarTestP_run T τ X letterP letter_run code act hτ.act hτ.mul] at htest
  have hF := forall₂_of_map_eq_map Prod.snd Prod.snd
    (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1)
    (fun e => e.1.eval leaf fr) hcoord hval
  refine forall_mem_of_forall₂ (fun cE e hh h => ?_) (forall₂_and_mem_right hF) htest
  obtain ⟨⟨h1, h2⟩, he⟩ := hh
  obtain ⟨w, t, i⟩ := cE
  obtain ⟨te, tt, ie⟩ := e
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨t₀, ht₀, -⟩ := hkind _ he
  obtain ⟨hk', -, -⟩ := crDataOf_route T D₀ st X c ws y Pc mk tbl rl fb _ c' hk hst hD w t i t₀ (hlab _ he t₀ ht₀)
  refine varCarriedL_of_crTestF T lo hτ pv D₀ P st d outP' c' y t i (te.eval leaf fr) _ hk' rfl (hkind _ he)
    (fun t' ht' => ?_) hstd hinv ?_ h
  · obtain ⟨-, hs, hd⟩ := crDataOf_route T D₀ st X c ws y Pc mk tbl rl fb
      (fun w => ((pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
        (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) c' hk hst hD w t
      i t' (hlab _ he t' ht')
    exact ⟨hs, hd, hdpu _ he t' ht', exists_typesPort_iff_letter T lo st (fun h => (pv h).right) hplain hinv t.1
      t.2.2 t' (decoWordAt_eq_singleton (hone _ he) ht')⟩
  · show listHom hτ.act hτ.mul (te.eval leaf fr) = RT.slotSigma
      (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left *
        τ (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right
    rw [← h2]
    exact listHom_apply hτ.act hτ.mul _

/-- **The sorts of the carried entries at the left lifts** (Section 14: a key is kept when its sort action sends the
start sorts to the prescribed global reader sorts): the list of the member of every entry whose variable has the
offset `(some a₀, π)` carries the sort of the start reader of the label of its letter to the sort of the typed
letter `T.lo π a₀`. -/
def CarriedSortsL (c : CExpr R₀.signature) (ws : WordProgram) (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Prop :=
  ∀ e ∈ es, ∀ a₀ π, (CExpr.liftOffsets T X ws c)[e.2.2]? = some (some a₀, π) →
    ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' → ∀ x : Σ s, Fin (RT.slots s),
      x.1 = RT.letterSort (T.lo (st t'.2.1).1 (st t'.2.1).2) →
        (listHom hτ.act hτ.mul (ev e.1) x).1 = RT.letterSort (T.lo π a₀)

/-- **Entries carried at their sorts pass the test** (Lemmas 14.34 and 14.36): under the data hypotheses of
`routeZstarTestP_carried`, when every entry is carried and its member carries the sort of its start to the sort of
the variable at its offset (`CarriedSortsL`), the test is `true`. -/
theorem routeZstarTestP_of_carried [RT.PrincipalReaders] (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d))
    (S : SharedPositions R₀) (Pc : DecoProgram) (mk : StartMarks) (tbl : DecoProgram) (rl fb : ℕ)
    (outP' : CExpr R₀.signature → H) (c' : CExpr R₀.signature) (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hcoord : S.carried.map Prod.snd = es.map Prod.snd)
    (hval : S.carried.map (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1) =
      es.map fun e => e.1.eval leaf fr)
    (hk : CExpr.varKinds c' = CExpr.varKinds c)
    (hst : st = routeStart T X ws c mk (labelDefault X Pc))
    (hD : ∀ lab a, (D₀.start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a)
    (hkind : ∀ e ∈ es, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      LetterKindIs lo ((CExpr.varKinds c')[e.2.2]?) t')
    (hlab : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      t'.2.1 = CutGraph.nodeLabelT tbl rl fb e.2.1.1)
    (hone : ∀ e ∈ es, (P.word e.2.1.1).length ≤ 1) (hplain : P.Plain)
    (hdpu : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoPairU hτ.act hτ.mul pv t' = 1)
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (hsortL : CarriedSortsL T hτ P st X c ws es fun m => m.eval leaf fr)
    (hC : ∀ e ∈ es, VarCarriedL outP' (SlotAtTD T lo hτ pv D₀ P st d) 1 c' y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    (routeZstarTestP T τ X letterP letter_run code act).run
      ((((c.tokens, ws), y), (S, (Pc, mk.1))), (tbl, (rl, fb))) = true := by
  rw [routeZstarTestP_run T τ X letterP letter_run code act hτ.act hτ.mul]
  have hF := forall₂_of_map_eq_map Prod.snd Prod.snd
    (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1)
    (fun e => e.1.eval leaf fr) hcoord hval
  refine forall_mem_of_forall₂_rev (fun cE e hh h => ?_) (forall₂_and_mem_right hF) hC
  obtain ⟨⟨h1, h2⟩, he⟩ := hh
  obtain ⟨w, t, i⟩ := cE
  obtain ⟨te, tt, ie⟩ := e
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨t₀, ht₀, -⟩ := hkind _ he
  obtain ⟨hk', hs₀, -⟩ := crDataOf_route T D₀ st X c ws y Pc mk tbl rl fb
    (fun w => ((pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
      (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) c' hk hst hD w t
    i t₀ (hlab _ he t₀ ht₀)
  refine crTestF_of_varCarriedL T lo hτ pv D₀ P st d outP' c' y t i (te.eval leaf fr) _ hk' rfl (hkind _ he)
    (fun t' ht' => ?_) hstd hinv ?_ (fun a₀ π hz x hx => ?_) h
  · obtain ⟨-, hs, hd⟩ := crDataOf_route T D₀ st X c ws y Pc mk tbl rl fb
      (fun w => ((pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left,
        (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right)) c' hk hst hD w t
      i t' (hlab _ he t' ht')
    exact ⟨hs, hd, hdpu _ he t' ht', exists_typesPort_iff_letter T lo st (fun h => (pv h).right) hplain hinv t.1
      t.2.2 t' (decoWordAt_eq_singleton (hone _ he) ht')⟩
  · show listHom hτ.act hτ.mul (te.eval leaf fr) = RT.slotSigma
      (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).left *
        τ (pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) w).right
    rw [← h2]
    exact listHom_apply hτ.act hτ.mul _
  · exact hsortL _ he a₀ π hz t₀ ht₀ x (by rw [hx, ← hs₀])

end Route


/-! ## The gate on an input and a tuple -/

section Gate

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d)
  (act : H → RT.Perms → RT.Perms) {Xi : Type} {enc : BitEncoding Xi}

/-- **The gate of the carried positions at the left lifts on an input and a tuple** (Lemma 14.36): the tokens of the
expression and its word program (`ctProgram`), the positions with sharing, the compact program and the variable marks
(`sdP`) and the table of the labels of the nodes (`labP`: the replayed program of the starts, the length of the ribbon
program and the fresh ribbon), computed from the input; the test run on them and the tuple. -/
def routeZstarGateP
    (ctProgram : Program Xi (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program Xi (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc (sharedDataBits R₀))
    (labP : Program Xi (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB))) :
    Program (Xi × List (Fin d)) Bool (prodBitEncoding enc (listBitEncoding (finBitEncoding d))) BB :=
  (routeZstarTestP T τ X letterP letter_run code act).comp
    ((((ctProgram.comp (projectFirst _ _)).fanout (projectSecond _ _)).fanout (sdP.comp (projectFirst _ _))).fanout
      (labP.comp (projectFirst _ _)))

/-- Running the gate program of `Z_*` runs its test. -/
theorem routeZstarGateProgram_run
    (ctProgram : Program Xi (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program Xi (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc (sharedDataBits R₀))
    (labP : Program Xi (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (x : Xi) (y : List (Fin d)) :
    (routeZstarGateP T τ X letterP letter_run code act ctProgram sdP labP).run (x, y) =
      (routeZstarTestP T τ X letterP letter_run code act).run (((ctProgram.run x, y), sdP.run x), labP.run x) := by
  simp only [routeZstarGateP, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

end Gate

section GateRoute

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ}
  (X : CompressedExpansion R₀.signature) (letterP : Program (ℕ × Bool) ℕ PB NB)
  (letter_run : ∀ x, letterP.run x = (X.letterOf x).val) (code : RT.Perms ↪ Fin d) {Xi : Type} {enc : BitEncoding Xi}

/-- **A tuple passing the gate on an input has its entries carried at the left lifts** (Section 12):
when the data programs compute, at the input `x`, the tokens of `c` and its word program, positions with sharing paired
with the entries `es`, the compact program, the variable marks of the start marks `mk` and the table of the labels of
the nodes (`routeZstarTestP_carried`). -/
theorem routeZstarGateP_carried [RT.PrincipalReaders]
    (ctProgram : Program Xi (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program Xi (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc (sharedDataBits R₀))
    (labP : Program Xi (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (x : Xi) (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (S : SharedPositions R₀)
    (Pc : DecoProgram) (mk : StartMarks) (tbl : DecoProgram) (rl fb : ℕ) (hct : ctProgram.run x = (c.tokens, ws))
    (hsd : sdP.run x = (S, (Pc, mk.1))) (hlb : labP.run x = (tbl, (rl, fb)))
    (outP' : CExpr R₀.signature → H) (c' : CExpr R₀.signature) (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hcoord : S.carried.map Prod.snd = es.map Prod.snd)
    (hval : S.carried.map (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1) =
      es.map fun e => e.1.eval leaf fr)
    (hk : CExpr.varKinds c' = CExpr.varKinds c)
    (hst : st = routeStart T X ws c mk (labelDefault X Pc))
    (hD : ∀ lab a, (D₀.start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a)
    (hkind : ∀ e ∈ es, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      LetterKindIs lo ((CExpr.varKinds c')[e.2.2]?) t')
    (hlab : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      t'.2.1 = CutGraph.nodeLabelT tbl rl fb e.2.1.1)
    (hone : ∀ e ∈ es, (P.word e.2.1.1).length ≤ 1) (hplain : P.Plain)
    (hdpu : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoPairU hτ.act hτ.mul pv t' = 1)
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (hg : (routeZstarGateP T τ X letterP letter_run code act ctProgram sdP labP).run (x, y) = true) :
      ∀ e ∈ es, VarCarriedL outP' (SlotAtTD T lo hτ pv D₀ P st d) 1 c' y e.2.1 e.2.2 (e.1.eval leaf fr) := by
  rw [routeZstarGateProgram_run, hct, hsd, hlb] at hg
  exact routeZstarTestP_carried T lo hτ pv D₀ P st X letterP letter_run code c ws y S Pc mk tbl rl fb outP' c' es leaf
    fr hcoord hval hk hst hD hkind hlab hone hplain hdpu hstd hinv hg

/-- **A tuple whose entries are carried at their sorts passes the gate** (Lemmas 14.34 and 14.36;
`routeZstarTestP_of_carried`). -/
theorem routeZstarGateP_of_carried [RT.PrincipalReaders]
    (ctProgram : Program Xi (List CToken × WordProgram) enc
      (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding wordNodeBits)))
    (sdP : Program Xi (SharedPositions R₀ × (DecoProgram × List ((ℕ × ℕ) × ℕ))) enc (sharedDataBits R₀))
    (labP : Program Xi (DecoProgram × (ℕ × ℕ)) enc (prodBitEncoding decoProgramBits (prodBitEncoding NB NB)))
    (x : Xi) (c : CExpr R₀.signature) (ws : WordProgram) (y : List (Fin d)) (S : SharedPositions R₀)
    (Pc : DecoProgram) (mk : StartMarks) (tbl : DecoProgram) (rl fb : ℕ) (hct : ctProgram.run x = (c.tokens, ws))
    (hsd : sdP.run x = (S, (Pc, mk.1))) (hlb : labP.run x = (tbl, (rl, fb)))
    (outP' : CExpr R₀.signature → H) (c' : CExpr R₀.signature) (es : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
    (leaf fr : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hcoord : S.carried.map Prod.snd = es.map Prod.snd)
    (hval : S.carried.map (fun e => pairValue hτ.act hτ.mul S.words (liftLeaf T code (EvenProg.outPC T X ws) c y) e.1) =
      es.map fun e => e.1.eval leaf fr)
    (hk : CExpr.varKinds c' = CExpr.varKinds c)
    (hst : st = routeStart T X ws c mk (labelDefault X Pc))
    (hD : ∀ lab a, (D₀.start lab a).val =
      (((mk.1.find? fun s => s.1 == lab).bind fun s => y[s.2]?).map Fin.val).getD 0 % R₀.readerCount a)
    (hkind : ∀ e ∈ es, ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧
      LetterKindIs lo ((CExpr.varKinds c')[e.2.2]?) t')
    (hlab : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      t'.2.1 = CutGraph.nodeLabelT tbl rl fb e.2.1.1)
    (hone : ∀ e ∈ es, (P.word e.2.1.1).length ≤ 1) (hplain : P.Plain)
    (hdpu : ∀ e ∈ es, ∀ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' →
      decoPairU hτ.act hτ.mul pv t' = 1)
    (hstd : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hinv : SortsDualShift T lo)
    (hsortL : CarriedSortsL T hτ P st X c ws es fun m => m.eval leaf fr)
    (hC : ∀ e ∈ es, VarCarriedL outP' (SlotAtTD T lo hτ pv D₀ P st d) 1 c' y e.2.1 e.2.2 (e.1.eval leaf fr)) :
    (routeZstarGateP T τ X letterP letter_run code act ctProgram sdP labP).run (x, y) = true := by
  rw [routeZstarGateProgram_run, hct, hsd, hlb]
  exact routeZstarTestP_of_carried T lo hτ pv D₀ P st X letterP letter_run code c ws y S Pc mk tbl rl fb outP' c' es
    leaf fr hcoord hval hk hst hD hkind hlab hone hplain hdpu hstd hinv hsortL hC

end GateRoute

end SymPlGH.Record.Direct
