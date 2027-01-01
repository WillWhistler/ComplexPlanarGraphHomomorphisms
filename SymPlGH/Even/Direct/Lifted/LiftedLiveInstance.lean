module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveReadings
public import SymPlGH.Even.Direct.Lifted.LiftedElimRot
public import SymPlGH.Even.Direct.ReadStartLinks
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD
public import SymPlGH.Even.Direct.TD.TDReKeyMove

/-!
# Facts of the live nodes at the lifts from the reading of the runs

Lemma 14.34, read at the lifts. When the runs of a port
read from its lift carry the typed letters of its word (`RunLettersL`), the decorated word of a row read at a right lift
has, letter by letter, the reader counts of the letters of the word of the row (`readerCounts_rowDenL`), the reader
count of a typed letter being that of its untyped letter. A label multiplied into a member of a semidirect product
keeps its twist, so moving one frame by a label keeps the twists of all frames (`right_update_inl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Counts

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (T : LiftedLetters RT R₀.letters H)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram) (mr : MemberReading R₀ RT)
  (outP : CExpr R₀.signature → H) (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)

include hreaders in
/-- **The typed letters of a word read from a lift have the reader counts of its letters.** -/
theorem readerCounts_word : ∀ (w : List (Fin R₀.letters)) (l : H),
    (T.word w l).map RT.readerCount = w.map R₀.readerCount
  | [], _ => rfl
  | a :: w, l => by
      simp only [LiftedLetters.word, List.map_cons, hreaders, readerCounts_word w]

include hreaders in
/-- **The decorated word of a row read at a right lift has the reader counts of the letters of the word of the row**,
when the runs of every port read from its lift carry the typed letters of its word. -/
theorem readerCounts_rowDenL (hL : RunLettersL T X ws P mr outP pl segs addr) (ρ : H) (ev : AccTerm → mr.M) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
      (rowDenL mr P outP addr pl segs ρ row mss ev).map (fun s => RT.readerCount s.1) =
        ((rowWord ws addr row).map X.letterOf).map R₀.readerCount
  | [], [], .nil => rfl
  | q :: row, ms :: mss, .cons h t => by
      have hq := hL (permLift (rowPermL outP addr row) ρ) q (ms.map ev) (by rw [List.length_map, h])
      have e : (mr.den P (pl (permLift (rowPermL outP addr row) ρ) q) ((runSel segs q ms).map ev)).map
          (fun s => RT.readerCount s.1) = ((portWordAt ws (portAt addr q)).map X.letterOf).map R₀.readerCount := by
        rw [runSel_map_any]
        have e2 : ∀ w : SelWord RT, w.map (fun s => RT.readerCount s.1) = (SelWord.letters w).map RT.readerCount :=
          fun w => by simp [SelWord.letters]
        rw [e2, hq, readerCounts_word T hreaders]
      simp only [rowDenL, List.map_append, e, readerCounts_rowDenL hL ρ ev row mss t, rowWord, List.flatMap_cons]

end Counts

section Frames

variable {G H : Type} [Group G] [Group H] (φ : H →* MulAut G)

/-- **Moving one frame by a label keeps the twists of all frames.** -/
theorem right_update_inl (fr : ℕ → G ⋊[φ] H) (J : ℕ) (g : G) (j : ℕ) :
    (Function.update fr J (SemidirectProduct.inl g * fr J) j).right = (fr j).right := by
  by_cases hj : j = J
  · subst hj
    simp
  · simp [Function.update_of_ne hj]

end Frames

section Starts

variable {R₀ : RecordDatum L} {d : ℕ} (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (D₀ : DecoReading R₀)

/-- **A start variable is read alike by a reading reading the starts and by an oracle reading** (Lemma 14.34): when the
oracle reading keeps every variable off the carried ones, and at a carried start variable reads the start of the label
of its mark at the letter of its kind, the reading reading the starts reads that start there too. -/
theorem startVals_agree (c : CExpr R₀.signature) (mk : StartMarks) (vars : List ℕ) (y t y₀ : List (Fin d))
    (hS : StartPrem X ws letterCup D₀ mk c y t) (hR : ReadsRange c y)
    (hkeep : ∀ i, i ∉ vars → y₀[i]? = y[i]?)
    (hcar : ∀ s ∈ mk.1, s.2 ∈ vars → ∃ a, (CExpr.varKinds c)[s.2]? = some (some a) ∧
      slotVal y₀ s.2 = (D₀.start s.1 a : ℕ)) :
    ∀ v ∈ mk.1.map Prod.snd, slotVal y v = slotVal y₀ v := by
  intro v hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  by_cases hvc : s.2 ∈ vars
  · obtain ⟨a, hk, hval⟩ := hcar s hs hvc
    have hlt := hR.2 s.2 a hk
    have hSP := hS.1 s hs a
    rw [hval, hSP]
    exact (Nat.mod_eq_of_lt hlt).symm
  · simp only [slotVal, hkeep s.2 hvc]

end Starts

section ReadLifts

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (outP : CExpr S → H)

end ReadLifts

section StartTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀) (P : DecoProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (d : ℕ)

/-- **A position carried at the typed datum under a trivial list reads the start of the label of its letter**
(Lemma 14.34): when the member times the decorations of the carried letter is the unit, the carried slot is
the start of the label of the letter. -/
theorem slotAtTD_start [RT.PrincipalReaders] {l : H} {k : Option (Fin R₀.letters)} {v : ℕ} {t : ℕ × ℕ × Bool}
    {g : RT.Perms ⋊[actHom hτ.act hτ.mul] H} (h : SlotAtTD T lo hτ pv D₀ P st d l k v t g) (t' : DecoLetter)
    (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t') (hone : g * decoPairU hτ.act hτ.mul pv t' = 1) :
    v = (D₀.start t'.2.1 (lo t'.1) : ℕ) := by
  obtain ⟨a₀, v', _l₀, -, hv, -, t'', a, iv, is, ht'', -, hy, his, hglob⟩ := h
  rw [ht'] at ht''
  obtain rfl := Option.some.inj ht''
  rw [hone, map_one, Equiv.Perm.one_apply] at hglob
  have e := val_eq_of_sigma_eq (f := RT.slots) hglob
  rw [RT.readerSlot_val] at e
  rw [hv, ← his, ← e]
  simpa [slotVal] using hy

end StartTD

section TypedTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

include hr in
/-- **A position carried at a typed port has a slot at the typed datum** (Lemmas 14.34 and 14.37): at a
carried letter whose port is typed, read at a lift with the sort of its carried lift `tdCl`, the slot of the letter
read at `tdCl` under its member is carried there (`SlotAtTD`), a slot of the untyped letter. -/
theorem slotAtTD_of_typed [RT.PrincipalReaders] (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) {l : H}
    {t : ℕ × ℕ × Bool}
    {g : RT.Perms ⋊[actHom hτ.act hτ.mul] H} {t' : DecoLetter} (ht' : (decoWordAt P t.1 t.2.2)[t.2.1]? = some t')
    (hty : ∃ u, TypesPort T lo st (fun h => (pv h).right) P (t.1, t.2.2) u)
    (hsort : RT.letterSort (T.lo l (lo t'.1)) =
      RT.letterSort (T.lo (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g) (lo t'.1))) :
    ∃ v : Fin d, (v : ℕ) = (((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).sel
        (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H) g t').2 : ℕ) ∧ v.val < R₀.readerCount (lo t'.1) ∧
      SlotAtTD T lo hτ pv D₀ P st d l (some (lo t'.1)) v.val t g := by
  obtain ⟨u, hu⟩ := hty
  obtain ⟨is, his, hglob⟩ := globalSlot_tdKey T lo tl loT hτ pv D₀ untyped hcount P κ st I t.1 t.2.2
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) g t.2.1 t' ht'
    (by rw [inv_mul_cancel_right]; exact typesPort_portTwist T lo tl loT hτ pv D₀ untyped P κ st I hu)
  set z := (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).sel ((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).after
    (portTwist T lo P κ (t.1, t.2.2) * g.right⁻¹) ((((decoWordAt P t.1 t.2.2).take t.2.1).map Prod.fst).map lo)) g t'
  have hz1 : z.1 = T.lo (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g) (lo t'.1) := by
    exact I.lo_tl t'.1 _
  have hs : RT.letterSort z.1 = RT.letterSort (T.lo l (lo t'.1)) := by rw [hz1, hsort]
  let iv : Fin (RT.readerCount (T.lo l (lo t'.1))) := ⟨z.2.val, by
    have := z.2.isLt
    change z.2.val < RT.readerCount z.1 at this
    change z.2.val < RT.readerCount (T.lo l (lo t'.1))
    exact lt_of_lt_of_eq this ((RT.readerCount_eq_slots _).trans
      ((congrArg RT.slots hs).trans (RT.readerCount_eq_slots _).symm))⟩
  refine ⟨⟨iv.val, lt_of_lt_of_le iv.isLt (hr _)⟩, rfl, ?_, lo t'.1, ⟨iv.val, lt_of_lt_of_le iv.isLt (hr _)⟩, l, rfl,
    rfl, ⟨u, hu⟩, t', T.lo l (lo t'.1), iv, is, ht', rfl, ?_, his, ?_⟩
  · exact lt_of_lt_of_eq iv.isLt (hreaders _ _)
  · simp [slotVal]
  · exact (sigma_fin_ext (r := RT.slots) (x := ⟨_, RT.readerSlot _ iv⟩) (y := ⟨_, RT.readerSlot _ z.2⟩) hs.symm
      (by simp only [RecordDatum.readerSlot_val]; rfl)).trans hglob

end TypedTD

end SymPlGH.Record.Direct
