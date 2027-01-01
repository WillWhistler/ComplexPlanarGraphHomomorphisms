module

public import SymPlGH.Even.Direct.TermSegment
public import SymPlGH.Even.Direct.TermPar4

/-!
# The atoms of a term of the walk

Lemmas 14.36 and 14.37, at the typed datum, read at the lifts (Lemma 13.25).

The atoms and the labels read off the annotated tokens of a term (`toksPre`, `toksLab`) are those of the term itself
read from its left lift (`atomsFrom`, `labelsFrom`): an explicit word gives its letters at their running lifts, a
reference to a nonempty node one atom at its typed port, a concatenation the atoms of its first part and then those of
its second part from the lift after the first (`toksPre_encTyped`, `toksLab_encTyped`). The atoms do not see the
references to empty nodes (`atomsFrom_pruneSel`). Four terms keyed jointly (`Par4`) have the same atoms
(`Par4.atomsFrom_eq`): the atoms record the letters of the explicit words, the addresses and orientations of the
references and the lifts, not the slots and the members.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok refTok litTok catTok tokens_ref tokens_lit tokens_cat)

/-! ## The atoms of a term -/

section Terms

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLab : ((ℕ × Bool) × H) × (RT.Perms × H) → Fin r) (tab : List (H × H)) (lens : List ℕ)

/-- The permutation of the untyped letters of a term, read off its annotated tokens. -/
abbrev termTokPerm (σ : DecoSel RT RT.Perms) : H := listPerm ((encTyped T un tab σ).map fun x => x.2.1)

/-- **The atoms of a term read from its left lift**: the letters of an explicit word at their running lifts, a
reference to a nonempty node at its typed port, the atoms of the two parts of a concatenation. -/
def atomsFrom : H → DecoSel RT RT.Perms → List (PreAtom RT H)
  | l, .lit s => litPre T un s l
  | l, .ref a m b =>
      if lens.getD a 0 ≠ 0 then [((none, portAddrOf tab a b l, b), tokPermA T un tab (refTok a m b) * l, l)] else []
  | l, .cat x y => atomsFrom l x ++ atomsFrom (termTokPerm T un tab x * l) y
  | _, .dupRef _ _ _ _ => []

/-- **The labels of the atoms of a term read from its left lift**, as `atomsFrom`. -/
def labelsFrom : H → DecoSel RT RT.Perms → List (Fin r)
  | l, .lit s => (s.zip (runLifts l (s.map fun y => T.σ (un y.1)))).map fun p =>
      slotVal (retypeSlot T readers hreaders un hun p)
  | l, .ref a m b =>
      if lens.getD a 0 ≠ 0 then
        [memLab (((portAddrOf tab a b l, b), tokPermA T un tab (refTok a m b) * l), (m, addrLift H a))]
      else []
  | l, .cat x y => labelsFrom l x ++ labelsFrom (termTokPerm T un tab x * l) y
  | _, .dupRef _ _ _ _ => []

/-- There is one label per atom. -/
theorem length_labelsFrom : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    (labelsFrom T readers hreaders un hun slotVal memLab tab lens l σ).length =
      (atomsFrom T un tab lens l σ).length
  | l, .lit s => by simp [labelsFrom, atomsFrom, litPre]
  | l, .ref a m b => by
      unfold labelsFrom atomsFrom
      split_ifs <;> rfl
  | l, .cat x y => by
      simp only [labelsFrom, atomsFrom, List.length_append, length_labelsFrom l x, length_labelsFrom _ y]
  | _, .dupRef _ _ _ _ => rfl

omit [Fintype H] in
/-- The zip of appended lists of the same lengths. -/
theorem zip_runLifts_append {α : Type} (xs ys : List α) (f : α → H) (l : H) :
    (xs ++ ys).zip (runLifts l ((xs ++ ys).map f)) =
      xs.zip (runLifts l (xs.map f)) ++ ys.zip (runLifts (listPerm (xs.map f) * l) (ys.map f)) := by
  rw [List.map_append, runLifts_append, List.zip_append (by rw [length_runLifts, List.length_map])]

/-- **The atoms of the annotated tokens of a term read from a lift are the atoms of the term.** -/
theorem flatMap_tokPre_encTyped : ∀ (σ : DecoSel RT RT.Perms) (l : H),
    ((encTyped T un tab σ).zip (runLifts l ((encTyped T un tab σ).map fun x => x.2.1))).flatMap
      (tokPre T un tab lens) = atomsFrom T un tab lens l σ
  | .lit s, l => by
      simp [encTyped, annTok, runLifts, tokPre, atomsFrom, litTok]
  | .ref a m b, l => by
      simp only [encTyped, tokens_ref, annTok, List.map_cons, List.map_nil, runLifts, List.zip_cons_cons,
        List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil, tokPre, atomsFrom, refTok]
      simp
  | .cat x y, l => by
      have hx := flatMap_tokPre_encTyped x l
      have hy := flatMap_tokPre_encTyped y (termTokPerm T un tab x * l)
      simp only [encTyped, termTokPerm] at hx hy ⊢
      rw [tokens_cat, List.map_append, List.map_append, zip_runLifts_append, zip_runLifts_append,
        List.flatMap_append, List.flatMap_append, hx, hy]
      simp [annTok, runLifts, tokPre, atomsFrom, catTok, termTokPerm, encTyped]
  | .dupRef s a m b, l => by
      simp [encTyped, annTok, runLifts, tokPre, atomsFrom, DecoSel.tokens]

/-- **The labels of the annotated tokens of a term read from a lift are the labels of the term.** -/
theorem flatMap_tokLab_encTyped : ∀ (σ : DecoSel RT RT.Perms) (l : H),
    ((encTyped T un tab σ).zip (runLifts l ((encTyped T un tab σ).map fun x => x.2.1))).flatMap
      (tokLab T readers hreaders un hun slotVal memLab tab lens) =
        labelsFrom T readers hreaders un hun slotVal memLab tab lens l σ
  | .lit s, l => by
      simp [encTyped, annTok, runLifts, tokLab, labelsFrom, litTok]
  | .ref a m b, l => by
      simp only [encTyped, tokens_ref, annTok, List.map_cons, List.map_nil, runLifts, List.zip_cons_cons,
        List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.append_nil, tokLab, labelsFrom, refTok]
      simp
  | .cat x y, l => by
      have hx := flatMap_tokLab_encTyped x l
      have hy := flatMap_tokLab_encTyped y (termTokPerm T un tab x * l)
      simp only [encTyped, termTokPerm] at hx hy ⊢
      rw [tokens_cat, List.map_append, List.map_append, zip_runLifts_append, zip_runLifts_append,
        List.flatMap_append, List.flatMap_append, hx, hy]
      simp [annTok, runLifts, tokLab, labelsFrom, catTok, termTokPerm, encTyped]
  | .dupRef s a m b, l => by
      simp [encTyped, annTok, runLifts, tokLab, labelsFrom, DecoSel.tokens]

/-- **The atoms of the annotated tokens of a term at its right lift**: the atoms of the term from its left lift. -/
theorem toksPre_encTyped (ρ : H) (σ : DecoSel RT RT.Perms) :
    toksPre T un tab lens ρ (encTyped T un tab σ) = atomsFrom T un tab lens ((termTokPerm T un tab σ)⁻¹ * ρ) σ :=
  flatMap_tokPre_encTyped T un tab lens σ _

/-- **The labels of the annotated tokens of a term at its right lift**: the labels of the term from its left lift. -/
theorem toksLab_encTyped (ρ : H) (σ : DecoSel RT RT.Perms) :
    toksLab T readers hreaders un hun slotVal memLab tab lens ρ (encTyped T un tab σ) =
      labelsFrom T readers hreaders un hun slotVal memLab tab lens ((termTokPerm T un tab σ)⁻¹ * ρ) σ :=
  flatMap_tokLab_encTyped T readers hreaders un hun slotVal memLab tab lens σ _

omit [Fintype H] in
/-- **The atoms of an explicit word see only its letters.** -/
theorem litPre_congr : ∀ (s s' : SelWord RT), s.letters = s'.letters → ∀ l : H, litPre T un s l = litPre T un s' l
  | [], [], _, _ => rfl
  | y :: s, y' :: s', h, l => by
      simp only [SelWord.letters, List.map_cons, List.cons.injEq] at h
      have ih := litPre_congr s s' h.2 (T.σ (un y.1) * l)
      unfold litPre at ih ⊢
      simp only [List.map_cons, runLifts, List.zip_cons_cons]
      rw [h.1] at ih ⊢
      rw [ih]
      simp only [letterPre, h.1]
  | [], _ :: _, h, _ => by simp [SelWord.letters] at h
  | _ :: _, [], h, _ => by simp [SelWord.letters] at h

/-- **The words of the atoms of a term at a reading** from its left lift: the letters of an explicit word typed at their
running lifts, and for a reference to a nonempty node its untyped word typed from the lift before it. -/
def wordsAt (PT : DecoProgram) (DT : DecoReading RT) : H → DecoSel RT RT.Perms → List (SelWord RT)
  | l, .lit s => (s.zip (runLifts l (s.map fun y => T.σ (un y.1)))).map fun p =>
      [retypeSlot T readers hreaders un hun p]
  | l, .ref a m b =>
      if lens.getD a 0 ≠ 0 then
        [T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den PT DT (.ref a m b))) l]
      else []
  | l, .cat x y => wordsAt PT DT l x ++ wordsAt PT DT (termTokPerm T un tab x * l) y
  | _, .dupRef _ _ _ _ => []

omit [Fintype H] in
/-- An explicit word typed letter by letter at its running lifts is its untyped word typed from the first lift. -/
theorem flatten_retype : ∀ (s : SelWord RT) (l : H),
    ((s.zip (runLifts l (s.map fun y => T.σ (un y.1)))).map fun p => [retypeSlot T readers hreaders un hun p]).flatten =
      T.selWord readers hreaders (untypeSel readers un hun s) l
  | [], _ => rfl
  | y :: s, l => by
      simp only [List.map_cons, runLifts, List.zip_cons_cons, List.flatten_cons, List.singleton_append]
      rw [flatten_retype s]
      rfl

/-- **The words of the atoms of a term are its untyped selected word typed from its left lift**, when `lens` reads the
lengths of the nodes and the table the permutations of the references. -/
theorem flatten_wordsAt (PT : DecoProgram) (DT : DecoReading RT) (hlens : ∀ a, lens.getD a 0 = PT.len a)
    (htab : TabReads T un PT DT tab) :
    ∀ (σ : DecoSel RT RT.Perms), NoDupRef σ → ∀ l : H,
      (wordsAt T readers hreaders un hun tab lens PT DT l σ).flatten =
        T.selWord readers hreaders (untypeSel readers un hun (DecoSel.den PT DT σ)) l
  | .lit s, _, l => flatten_retype T readers hreaders un hun s l
  | .ref a m b, _, l => by
      unfold wordsAt
      by_cases ha : lens.getD a 0 = 0
      · have h0 : PT.len a = 0 := (hlens a).symm.trans ha
        have hd : DecoSel.den PT DT (.ref a m b) = [] := by
          rw [← den_pruneSel, pruneSel_ref, ite_eq_left h0]
          rfl
        simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, List.flatten_nil, hd]
        rfl
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil]
  | .cat x y, hn, l => by
      simp only [wordsAt, List.flatten_append, flatten_wordsAt PT DT hlens htab x hn.1,
        flatten_wordsAt PT DT hlens htab y hn.2, DecoSel.den_cat, untypeSel_append]
      rw [LiftedLetters.selWord_append T readers hreaders _ _ l (termTokPerm T un tab x * l) (by
        simp only [termTokPerm, listPerm_encTyped T un PT DT htab x hn.1, selPerm_eq_letters T readers un hun])]
  | .dupRef _ _ _ _, hn, _ => hn.elim

/-- There is one word per atom. -/
theorem length_wordsAt (PT : DecoProgram) (DT : DecoReading RT) : ∀ (l : H) (σ : DecoSel RT RT.Perms),
    (wordsAt T readers hreaders un hun tab lens PT DT l σ).length = (atomsFrom T un tab lens l σ).length
  | l, .lit s => by simp [wordsAt, atomsFrom, litPre]
  | l, .ref a m b => by
      unfold wordsAt atomsFrom
      split_ifs <;> rfl
  | l, .cat x y => by
      simp only [wordsAt, atomsFrom, List.length_append, length_wordsAt PT DT l x, length_wordsAt PT DT _ y]
  | _, .dupRef _ _ _ _ => rfl

end Terms

/-! ## Terms keyed jointly -/

section Keyed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op)
  (pv : Fin 4 → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : Fin 4 → DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (κ : ℕ → H) (tab : List (H × H)) (lens : List ℕ) (hun : ∀ x, RT.readerCount x = readers (untyped x)) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (memLab : ((ℕ × Bool) × H) × (RT.Perms × H) → Fin r)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" j => tdReading (D₀ j) loT untyped hcount (fun h => (pv j h).left) P act κ

/-- **Four terms keyed jointly have no slot of a duplication.** -/
theorem Par4.noDupRef {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ) (w : Fin 4) : NoDupRef (σ w) := by
  induction h with
  | lit _ => exact trivial
  | ref _ => exact trivial
  | cat _ _ ihx ihy => exact ⟨ihx, ihy⟩

/-- **Four terms keyed jointly have the same atoms** (`atomsFrom`), when the table of the permutations of the words
reads the permutations of the references at the four readings. -/
theorem Par4.atomsFrom_eq {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ)
    (htab : ∀ w, TabReads T untyped PT (DT w) tab) (w : Fin 4) :
    atomsFrom T untyped tab lens l (σ w) = atomsFrom T untyped tab lens l (σ 0) := by
  induction h with
  | lit hs => exact litPre_congr T untyped _ _ (hs w) _
  | @ref l a b k _ =>
      simp only [atomsFrom, tokPermA_ref_member T untyped tab a (k 0) (k w) b]
  | @cat l x y hx _ ihx ihy =>
      have e : ∀ v, termTokPerm T untyped tab (x v) = selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) := fun v => by
        rw [termTokPerm, listPerm_encTyped T untyped PT (DT v) (htab v) _ (Par4.noDupRef lo tl loT hτ st tw P Γ hq hop
          pv D₀ untyped hcount κ hx v), Par4.selPerm_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx v]
      simp only [atomsFrom, e w, e 0, ihx, ihy]

/-- **The atoms of a term do not see the references to empty nodes**, when `lens` reads the lengths of the nodes and the
table the permutations of the references. -/
theorem atomsFrom_pruneSel (hlens : ∀ a, lens.getD a 0 = (PT).len a) {DT' : DecoReading RT}
    (htab : TabReads T untyped PT DT' tab) :
    ∀ (σ : DecoSel RT RT.Perms), NoDupRef σ → ∀ l : H,
      atomsFrom T untyped tab lens l (pruneSel PT σ) = atomsFrom T untyped tab lens l σ
  | .lit _, _, _ => rfl
  | .ref a m b, _, l => by
      rw [pruneSel_ref]
      by_cases ha : (PT).len a = 0
      · rw [ite_eq_left ha]
        simp only [atomsFrom, hlens a, ha, ne_eq, not_true_eq_false, ↓reduceIte]
        rfl
      · rw [ite_eq_right ha]
  | .cat x y, hn, l => by
      have e : termTokPerm T untyped tab (pruneSel PT x) = termTokPerm T untyped tab x := by
        rw [termTokPerm, termTokPerm, listPerm_encTyped T untyped PT DT' htab _ (noDupRef_pruneSel PT x hn.1),
          listPerm_encTyped T untyped PT DT' htab _ hn.1, den_pruneSel]
      simp only [pruneSel, atomsFrom, e, atomsFrom_pruneSel hlens htab x hn.1, atomsFrom_pruneSel hlens htab y hn.2]
  | .dupRef _ _ _ _, hn, _ => hn.elim

/-- **The labels of the atoms of a term do not see the references to empty nodes**, as `atomsFrom_pruneSel`. -/
theorem labelsFrom_pruneSel (hlens : ∀ a, lens.getD a 0 = (PT).len a) {DT' : DecoReading RT}
    (htab : TabReads T untyped PT DT' tab) :
    ∀ (σ : DecoSel RT RT.Perms), NoDupRef σ → ∀ l : H,
      labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (pruneSel PT σ) =
        labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l σ
  | .lit _, _, _ => rfl
  | .ref a m b, _, l => by
      rw [pruneSel_ref]
      by_cases ha : (PT).len a = 0
      · rw [ite_eq_left ha]
        simp only [labelsFrom, hlens a, ha, ne_eq, not_true_eq_false, ↓reduceIte]
        rfl
      · rw [ite_eq_right ha]
  | .cat x y, hn, l => by
      have e : termTokPerm T untyped tab (pruneSel PT x) = termTokPerm T untyped tab x := by
        rw [termTokPerm, termTokPerm, listPerm_encTyped T untyped PT DT' htab _ (noDupRef_pruneSel PT x hn.1),
          listPerm_encTyped T untyped PT DT' htab _ hn.1, den_pruneSel]
      simp only [pruneSel, labelsFrom, e, labelsFrom_pruneSel hlens htab x hn.1, labelsFrom_pruneSel hlens htab y hn.2]
  | .dupRef _ _ _ _, hn, _ => hn.elim

omit [Fintype H] in
/-- **The atoms of a term follow one another**: from the left lift, every atom ends at the left lift of the next, the
last at the right lift. -/
inductive LiftChain : H → List (PreAtom RT H) → H → Prop
  | nil (l : H) : LiftChain l [] l
  | cons {l r : H} {e : PreAtom RT H} {as : List (PreAtom RT H)} (he : e.2.2 = l) (h : LiftChain e.2.1 as r) :
      LiftChain l (e :: as) r

omit [Group H] [Fintype H] in
/-- Lift chains compose. -/
theorem LiftChain.append {l m r : H} {xs ys : List (PreAtom RT H)} (hx : LiftChain l xs m) (hy : LiftChain m ys r) :
    LiftChain l (xs ++ ys) r := by
  induction hx with
  | nil => exact hy
  | cons he _ ih => exact LiftChain.cons he (ih hy)

omit [Group H] [Fintype H] in
/-- The lifts of a chain at its indices. -/
theorem LiftChain.getD {l r : H} {as : List (PreAtom RT H)} (h : LiftChain l as r) (d : PreAtom RT H) :
    (as = [] → r = l) ∧ (as ≠ [] → (as.getD 0 d).2.2 = l ∧ (as.getD (as.length - 1) d).2.1 = r) ∧
      ∀ j, j + 1 < as.length → (as.getD j d).2.1 = (as.getD (j + 1) d).2.2 := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun h => absurd rfl h, fun j hj => absurd hj (by simp)⟩
  | @cons l r e as he h ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      refine ⟨fun h => absurd h (by simp), fun _ => ⟨he, ?_⟩, fun j hj => ?_⟩
      · by_cases has : as = []
        · subst has
          cases h
          rfl
        · have h2 := (i₂ has).2
          obtain ⟨k, hk⟩ : ∃ k, as.length = k + 1 := ⟨as.length - 1, by
            have := List.length_pos_of_ne_nil has; omega⟩
          rw [hk, Nat.add_sub_cancel] at h2
          simp only [List.length_cons, hk, Nat.add_sub_cancel, List.getD_cons_succ]
          exact h2
      · rcases j with _ | j
        · simp only [List.getD_cons_zero, zero_add, List.getD_cons_succ]
          by_cases has : as = []
          · subst has; simp at hj
          · exact ((i₂ has).1).symm
        · simp only [List.getD_cons_succ]
          exact i₃ j (by simp at hj; omega)

omit [Fintype H] in
/-- The literal pre-atoms form a lift chain to the permuted lift. -/
theorem litPre_chain : ∀ (s : SelWord RT) (l : H),
    LiftChain l (litPre T untyped s l) (wordPerm T.σ (s.letters.map untyped) * l)
  | [], l => by simpa [litPre] using LiftChain.nil l
  | y :: s, l => by
      have ih := litPre_chain s (T.σ (untyped y.1) * l)
      unfold litPre at ih ⊢
      simp only [List.map_cons, runLifts, List.zip_cons_cons]
      refine LiftChain.cons rfl ?_
      simpa [SelWord.letters, letterPre, mul_assoc] using ih

/-- **The atoms of a term follow one another from its left lift to the lift after its untyped letters**, when `lens`
reads the lengths of the nodes and the table the permutations of the references. -/
theorem atomsFrom_chain (hlens : ∀ a, lens.getD a 0 = (PT).len a) {DT' : DecoReading RT}
    (htab : TabReads T untyped PT DT' tab) :
    ∀ (σ : DecoSel RT RT.Perms), NoDupRef σ → ∀ l : H,
      LiftChain l (atomsFrom T untyped tab lens l σ) (termTokPerm T untyped tab σ * l)
  | .lit s, hn, l => by
      have e : termTokPerm T untyped tab (.lit s) = wordPerm T.σ (s.letters.map untyped) := by
        rw [termTokPerm, listPerm_encTyped T untyped PT DT' htab _ hn]
        rfl
      rw [e]
      exact litPre_chain untyped s l
  | .ref a m b, hn, l => by
      have e : termTokPerm T untyped tab (.ref a m b) = tokPermA T untyped tab (refTok a m b) := by
        rw [termTokPerm, listPerm_encTyped T untyped PT DT' htab _ hn, htab]
      unfold atomsFrom
      by_cases ha : lens.getD a 0 = 0
      · have h0 : (PT).len a = 0 := (hlens a).symm.trans ha
        have hd : DecoSel.den PT DT' (.ref a m b) = [] := by
          rw [← den_pruneSel, pruneSel_ref, ite_eq_left h0]
          rfl
        simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, e]
        rw [htab, hd]
        simpa [selPerm, SelWord.letters] using LiftChain.nil (RT := RT) l
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, e]
        exact LiftChain.cons rfl (LiftChain.nil _)
  | .cat x y, hn, l => by
      have e : termTokPerm T untyped tab (.cat x y) = termTokPerm T untyped tab y * termTokPerm T untyped tab x := by
        rw [termTokPerm, termTokPerm, termTokPerm, listPerm_encTyped T untyped PT DT' htab _ hn,
          listPerm_encTyped T untyped PT DT' htab _ hn.1, listPerm_encTyped T untyped PT DT' htab _ hn.2,
          DecoSel.den_cat, selPerm_append]
      rw [e, mul_assoc]
      exact (atomsFrom_chain hlens htab x hn.1 l).append (atomsFrom_chain hlens htab y hn.2 _)
  | .dupRef _ _ _ _, hn, _ => hn.elim

/-- **The facts of an atom of four terms keyed jointly at the reading `w`**, from its label and its word there: a
letter typed at the left lift of the atom with a slot, the right lift after its untyped letter, its word the letter at
that slot; or a reference to the typed copy of a nonempty node `i` at a
lift `ν`, read at its typed port, with a member agreeing at the sorts of the port with the left part of a pair of `Γ`
whose twist types the port, its label the label of the member and its word the untyped word of the reference typed
from its left lift. -/
def AtomAt (w : Fin 4) (e : PreAtom RT H) (lw : Fin r × SelWord RT) : Prop :=
  (∃ (u : Fin R₀.letters) (s : Fin (RT.readerCount (T.lo e.2.2 u))), e.1.1 = some (T.lo e.2.2 u) ∧
      e.2.1 = T.σ u * e.2.2 ∧ lw.1 = slotVal ⟨T.lo e.2.2 u, s⟩ ∧ lw.2 = [⟨T.lo e.2.2 u, s⟩]) ∨
    (e.1.1 = none ∧ ∃ (i : ℕ) (ν : H) (k : RT.Perms) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H),
      e.1.2.1 = portAddrOf tab (typedAddr i ν) e.1.2.2 e.2.2 ∧ lens.getD (typedAddr i ν) 0 ≠ 0 ∧
      e.2.1 = tokPermA T untyped tab (refTok (typedAddr i ν) k e.1.2.2) * e.2.2 ∧ x ∈ Γ ∧
      TypesPort T lo st tw P (i, e.1.2.2) (e.2.2 * x.right) ∧
      SortsAgree loT (act (ν⁻¹ * portLiftAt T lo P i e.1.2.2 e.2.2)⁻¹ k) x.left
        (typedDecoWord T lo tl P i (portLiftAt T lo P i e.1.2.2 e.2.2)) ∧
      lw.1 = memLab (((e.1.2.1, e.1.2.2), e.2.1), (k, ν)) ∧
      lw.2 = T.selWord readers hreaders (untypeSel readers untyped hun
        (DecoSel.den PT (DT w) (.ref (typedAddr i ν) k e.1.2.2))) e.2.2)

/-- **Every atom of four terms keyed jointly has the facts `AtomAt` at every reading**, against the labels and the words
of the term at the reading, when `lens` reads the lengths of the nodes and the table the permutations of the
references. -/
theorem Par4.forall₂_atomAt {l : H} {σ : Fin 4 → DecoSel RT RT.Perms}
    (h : Par4 lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ l σ)
    (htab : ∀ w, TabReads T untyped PT (DT w) tab) (hlens : ∀ a, lens.getD a 0 = (PT).len a) (w : Fin 4) :
    List.Forall₂ (AtomAt lo tl loT hτ st tw P Γ pv D₀ untyped hcount κ tab lens hun slotVal memLab w)
      (atomsFrom T untyped tab lens l (σ 0))
      ((labelsFrom T readers hreaders untyped hun slotVal memLab tab lens l (σ w)).zip
        (wordsAt T readers hreaders untyped hun tab lens PT (DT w) l (σ w))) := by
  induction h with
  | @lit l s hs =>
      have key : ∀ (s₀ s₁ : SelWord RT), s₁.letters = s₀.letters → ∀ l : H,
          List.Forall₂ (AtomAt lo tl loT hτ st tw P Γ pv D₀ untyped hcount κ tab lens hun slotVal memLab w)
            (litPre T untyped s₀ l)
            (((s₁.zip (runLifts l (s₁.map fun y => T.σ (untyped y.1)))).map fun p =>
                slotVal (retypeSlot T readers hreaders untyped hun p)).zip
              ((s₁.zip (runLifts l (s₁.map fun y => T.σ (untyped y.1)))).map fun p =>
                [retypeSlot T readers hreaders untyped hun p])) := by
        intro s₀
        induction s₀ with
        | nil =>
            intro s₁ h₁ l
            cases s₁ with
            | nil => exact List.Forall₂.nil
            | cons _ _ => simp [SelWord.letters] at h₁
        | cons y₀ s₀ ih =>
            intro s₁ h₁ l
            cases s₁ with
            | nil => simp [SelWord.letters] at h₁
            | cons y₁ s₁ =>
                obtain ⟨a₀, i₀⟩ := y₀
                obtain ⟨a₁, i₁⟩ := y₁
                simp only [SelWord.letters, List.map_cons, List.cons.injEq] at h₁
                obtain ⟨rfl, h₂⟩ := h₁
                simp only [litPre, List.map_cons, runLifts, List.zip_cons_cons]
                refine List.Forall₂.cons ?_ ?_
                · left
                  exact ⟨untyped a₁, _, rfl, rfl, rfl, rfl⟩
                · have ih' := ih s₁ h₂ (T.σ (untyped a₁) * l)
                  unfold litPre at ih'
                  exact ih'
      exact key (s 0) (s w) (hs w) l
  | @ref l a b k hk =>
      unfold atomsFrom labelsFrom wordsAt
      by_cases ha : lens.getD a 0 = 0
      · simp only [ha, ne_eq, not_true_eq_false, ↓reduceIte, List.zip_nil_left]
        exact List.Forall₂.nil
      · simp only [ha, ne_eq, not_false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left]
        refine List.Forall₂.cons ?_ List.Forall₂.nil
        right
        rcases hk with hz | ⟨i, ν, x, rfl, hx, hr, hT, hA, -⟩
        · exact absurd ((hlens a).trans hz) ha
        refine ⟨rfl, i, ν, k w, x w, rfl, ha, by rw [tokPermA_ref_member], hx w, by rw [hr w]; exact hT, hA w,
          by rw [tokPermA_ref_member, addrLift_typedAddr], rfl⟩
  | @cat l x y hx _ ihx ihy =>
      have e : ∀ v, termTokPerm T untyped tab (x v) = selPerm T untyped (DecoSel.den PT (DT 0) (x 0)) := fun v => by
        rw [termTokPerm, listPerm_encTyped T untyped PT (DT v) (htab v) _ (Par4.noDupRef lo tl loT hτ st tw P Γ hq hop
          pv D₀ untyped hcount κ hx v), Par4.selPerm_eq lo tl loT hτ st tw P Γ hq hop pv D₀ untyped hcount κ hx v]
      simp only [atomsFrom, labelsFrom, wordsAt, e w, e 0]
      rw [List.zip_append (by rw [length_labelsFrom, length_wordsAt])]
      exact List.rel_append ihx ihy

end Keyed

end SymPlGH.Record.Direct
