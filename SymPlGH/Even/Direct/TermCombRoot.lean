module

public import SymPlGH.Even.Direct.TermRouteAtoms
public import SymPlGH.Even.Direct.Route.RouteColumnRows
public import SymPlGH.Evaluation.Odd.Record.Row.RowSlotCodes
public import SymPlGH.Evaluation.Odd.Record.TermSegments

/-!
# The data of the comb of a term of the walk at its root

Lemmas 14.36 and 14.37, at the typed datum, read at the lifts (Lemma 13.25).

For a term of the walk satisfying `TermAt`, the comb of its atoms has its data at its root (`CombAtRoot`,
`combAtRoot_of_termAt`) as soon as the untyped selected word of the term, typed from its left lift, is on the domain
the selection of a fixed word at positions whose codes combine under the operation: every atom denotes the typed
selected word of an untyped word from its left lift to its right lift (`atomLine_term`), whose length is that of the
atom at every tuple of the domain (a letter, or a reference to a node of the typed program, of the length of the node;
`length_wordsAt_atom`), the atoms follow one another to the right lift of the term (`atomLaws_term`), and the root
denotes the typed selected word of the term (`termRoot_term`), whose letters at the reference tuple are those of the
typed word of the comb. The positions are those of the reader layer of the untyped selected word at its typed word
(`ReadsCombine`, the form of `routeVisit_posCodeIn`; `combPositions_of_posOfReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok refTok)

/-! ## Words of letters -/

section Words

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- A letter of a typed word is the typed letter of a letter of the untyped word at some lift. -/
theorem exists_lo_of_mem_word : ∀ (u : List (Fin n)) (l : H) {y : Fin R.letters}, y ∈ T.word u l →
    ∃ a ∈ u, ∃ l' : H, y = T.lo l' a
  | [], _, _, hy => absurd hy List.not_mem_nil
  | a :: u, l, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, l, rfl⟩
      · obtain ⟨b, hb, l', rfl⟩ := exists_lo_of_mem_word u (T.σ a * l) hy
        exact ⟨b, List.mem_cons_of_mem a hb, l', rfl⟩

/-- The typed selected word of a selected word has its length. -/
theorem length_selWord_typed {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) :
    ∀ (tw : TSel readers) (l : H), (T.selWord readers hreaders tw l).length = tw.length
  | [], _ => rfl
  | ⟨a, _⟩ :: rest, l => by
      change (T.selWord readers hreaders rest (T.σ a * l)).length + 1 = rest.length + 1
      rw [length_selWord_typed hreaders rest (T.σ a * l)]

/-- The letters of a selection of a word are the word. -/
theorem letters_selectedAt (w : List (Fin R.letters)) (pos : (i : Fin w.length) → Fin (R.readerCount (w.get i))) :
    SelWord.letters (selectedAt w pos) = w := by
  simp [selectedAt, SelWord.letters, List.map_ofFn, Function.comp_def, List.ofFn_getElem]

/-- **The codes of the reader layers of selected words of the letters `E` combine** under the operation on the domain
(the form of `routeVisit_posCodeIn`): at the typed word of `E` from the lift `l`. -/
def ReadsCombine (S : CouponSignature n) {readers : Fin n → ℕ}
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a) {N q : ℕ}
    (hq : R.slotWidth ≤ q) (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop)
    (tu : (Fin N → Fin q) → TSel readers) (E : List (Fin n)) (l : H) : Prop :=
  ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
    posCode hq (T.word E l) (T.posOfReads hreaders E l (Expr.selReadsLabelsOn (S := S) E
      (TSel.orFirst hpos E (tu fun x => op (z₁ x) (z₂ x) (z₃ x))) (TSel.letters_orFirst hpos E _))) j =
    op (posCode hq (T.word E l) (T.posOfReads hreaders E l (Expr.selReadsLabelsOn (S := S) E
          (TSel.orFirst hpos E (tu z₁)) (TSel.letters_orFirst hpos E _))) j)
      (posCode hq (T.word E l) (T.posOfReads hreaders E l (Expr.selReadsLabelsOn (S := S) E
          (TSel.orFirst hpos E (tu z₂)) (TSel.letters_orFirst hpos E _))) j)
      (posCode hq (T.word E l) (T.posOfReads hreaders E l (Expr.selReadsLabelsOn (S := S) E
          (TSel.orFirst hpos E (tu z₃)) (TSel.letters_orFirst hpos E _))) j)

/-- **The positions of the reader layer of selected words of fixed letters**, when their codes combine: the typed
selected words are the selections of the typed word of the letters at those positions. -/
theorem combPositions_of_posOfReads (S : CouponSignature n) {readers : Fin n → ℕ}
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hpos : ∀ a, 0 < readers a) {N q : ℕ}
    (hq : R.slotWidth ≤ q) (op : Fin q → Fin q → Fin q → Fin q) (D : (Fin N → Fin q) → Prop)
    (tu : (Fin N → Fin q) → TSel readers) (E : List (Fin n)) (l : H) (hlet : ∀ z, D z → TSel.letters (tu z) = E)
    (hcomb : ReadsCombine T S hreaders hpos hq op D tu E l) :
    ∃ posF : (Fin N → Fin q) → (j : Fin (T.word E l).length) → Fin (R.readerCount ((T.word E l).get j)),
      (∀ z, D z → T.selWord readers hreaders (tu z) l = selectedAt (T.word E l) (posF z)) ∧
      ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ → ∀ j,
        posCode hq (T.word E l) (posF fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
          op (posCode hq (T.word E l) (posF z₁) j) (posCode hq (T.word E l) (posF z₂) j)
            (posCode hq (T.word E l) (posF z₃) j) := by
  refine ⟨fun z => T.posOfReads hreaders E l (Expr.selReadsLabelsOn (S := S) E (TSel.orFirst hpos E (tu z))
    (TSel.letters_orFirst hpos E _)), fun z hz => ?_, hcomb⟩
  rw [T.selectedAt_posOfReads hreaders E l _ (TSel.letters_orFirst hpos E _), TSel.orFirst_of_letters hpos (hlet z hz)]

end Words

/-! ## The comb of a term at its root -/

section Atoms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws} {H : Type}
  [Group H] [Fintype H] {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op) {N : ℕ}
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (κ : ℕ → H) (𝔻 : (Fin N → Fin q) → Prop) (tab : List (H × H)) (lens : List ℕ) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (hrc : ∀ a, 0 < RT.readerCount a)
  (lab : ℕ → (Fin N → Fin q) → Fin r) (rds : List (ℕ × List (Fin r))) (dflt : Fin r)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z:max => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

variable (htab : ∀ z : Fin N → Fin q, TabReads T untyped (typedDecoProgram T lo tl P)
    (tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ) tab)
  (hlens : ∀ a, lens.getD a 0 = (typedDecoProgram T lo tl P).len a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The words of an atom of a term have the same length at all tuples of the domain**: a letter, or a reference to a
node of the typed program, of the length of the node. -/
theorem length_wordsAt_atom [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
      z₀ lam ρ k₀) (hgs : ∀ g, g ∈ gs) {z : Fin N → Fin q} (hz : 𝔻 z) {j : ℕ}
    (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) :
    ((wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j []).length =
      ((wordsAt T readers hreaders untyped hun tab lens PT (DZ z₀) lam (pruneSel PT (σ' z₀))).getD j []).length := by
  cases hx : ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1 with
  | some a =>
      obtain ⟨s, -, hw, -⟩ := h.letter_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
        slotVal pairVal gs lab rds dflt htab hlens hz hj hx
      obtain ⟨s₀, -, hw₀, -⟩ := h.letter_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
        slotVal pairVal gs lab rds dflt htab hlens h.dom hj hx
      rw [hw, hw₀]
      rfl
  | none =>
      obtain ⟨_i, _kz, _ν, -, -, -, -, hw⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻
        tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs hz hj hx
      obtain ⟨_i₀, _kz₀, _ν₀, -, -, -, -, hw₀⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻
        tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs h.dom hj hx
      rw [hw, hw₀, SymPlGH.Evaluation.Odd.Record.length_den_ref,
        SymPlGH.Evaluation.Odd.Record.length_den_ref]

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The comb of a term of the walk has its data at its root** (for Lemma 14.36): when the untyped
letters of the term are lines and its untyped selected word, typed from its left lift, is on the domain the selection
of a fixed word at positions whose codes combine under the operation. -/
theorem combAtRoot_of_termAt [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
      z₀ lam ρ k₀) (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
    {bs : List (Option (TermBlock RT H))} {b : ℕ}
    (hc : CombIn (blocksEntries bs) b ρ (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))))
    (hne : atomsFrom T untyped tab lens lam (σ' z₀) ≠ [])
    (hline : ∀ a ∈ TSel.letters (untypeSel readers untyped hun (DecoSel.den PT (DZ z₀) (σ' z₀))), ∀ l,
      M.isLine (T.lo l a))
    (hposR : ∃ (wF : List (Fin RT.letters))
        (posF : (Fin N → Fin q) → (j : Fin wF.length) → Fin (RT.readerCount (wF.get j))),
      (∀ z, 𝔻 z → T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den PT (DZ z) (σ' z))) lam =
        selectedAt wF (posF z)) ∧
      ∀ z₁ z₂ z₃, 𝔻 z₁ → 𝔻 z₂ → 𝔻 z₃ → ∀ j,
        posCode hq wF (posF fun x => op (z₁ x) (z₂ x) (z₃ x)) j =
          op (posCode hq wF (posF z₁) j) (posCode hq wF (posF z₂) j) (posCode hq wF (posF z₃) j)) :
    CombAtRoot bs PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds) 𝔻
      T M hq op b ρ (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))) := by
  set as₀ := atomsFrom T untyped tab lens lam (σ' z₀) with has₀
  have hlenE : (preEntries k₀ as₀).length = as₀.length := length_preEntries k₀ as₀
  have hne' : preEntries k₀ as₀ ≠ [] := fun he => hne (List.eq_nil_of_length_eq_zero (by rw [← hlenE, he]; rfl))
  have hAL : ∀ j, j < as₀.length → ∃ tw' : TSel readers,
      (wordsAt T readers hreaders untyped hun tab lens PT (DZ z₀) lam (pruneSel PT (σ' z₀))).getD j [] =
          T.selWord readers hreaders tw' (termEntry (preEntries k₀ as₀) j).2.2 ∧
        (termEntry (preEntries k₀ as₀) j).2.1 = wordPerm T.σ (TSel.letters tw') *
          (termEntry (preEntries k₀ as₀) j).2.2 ∧
        ∀ a ∈ TSel.letters tw', ∀ l, M.isLine (T.lo l a) := fun j hj =>
    atomLine_term lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
      htab hlens hunlo h h.dom hline hj
  choose! tw' hw hright hl using hAL
  have hword : ∀ j < as₀.length, ∀ z, 𝔻 z →
      termWordOf (blocksEntries bs) PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds)
        (memOfLab hτ pairVal lab rds) (b + j) z =
      (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j [] :=
    fun j hj z hz => termWordOf_term lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal
      pairVal gs hrc lab rds dflt htab hlens hlo hdual hmate hunlo hsd h hgs hslot hpair hc hz hj
  have hlaws := atomLaws_term (M := M) lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal
    pairVal gs
    (fun _ _ => True) (fun _ _ => false) hrc lab rds dflt htab hlens hlo hdual hmate hunlo hsd h hgs hslot hpair
    (fun _ _ h' => by simp at h')
  -- the letters of the root at the reference tuple
  have hroot₀ : SelWord.letters (termWordOf (blocksEntries bs) PT (fun z => DZ z) (fun g => g.left)
      (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds) (combRoot b (preEntries k₀ as₀).length) z₀) =
      combWord T (fun j => TSel.letters (tw' j)) (preEntries k₀ as₀) := by
    rw [termWordOf_combRoot PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds)
      (memOfLab hτ pairVal lab rds) hc hne' z₀, combWord, SelWord.letters, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range, hlenE] at hj
    simp only [Function.comp_apply]
    rw [hword j hj z₀ h.dom, hw j hj]
    exact T.letters_selWord readers hreaders _ _ rfl
  obtain ⟨wF, posF, hsel, hcomb⟩ := hposR
  have hroot : ∀ z, 𝔻 z → termWordOf (blocksEntries bs) PT (fun z => DZ z) (fun g => g.left)
      (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds) (combRoot b (preEntries k₀ as₀).length) z =
      selectedAt wF (posF z) := fun z hz => by
    rw [hlenE, (termRoot_term lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs hrc
      lab rds dflt htab hlens hlo hdual hmate hunlo hsd h hgs hslot hpair hc hz).1, hsel z hz]
  have hW : wF = combWord T (fun j => TSel.letters (tw' j)) (preEntries k₀ as₀) := by
    rw [← hroot₀, hroot z₀ h.dom, letters_selectedAt]
  refine ⟨fun j => TSel.letters (tw' j), fun j hj => hright j (by omega), fun j hj => hlaws.chain j hj,
    hlaws.last hne', fun j hj z hz => ?_, fun y hy => ?_, ?_⟩
  · rw [hlenE] at hj
    rw [hword j hj z hz, length_wordsAt_atom lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
      slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd h hgs hz hj, hw j hj,
      length_selWord_typed T hreaders]
    simp [TSel.letters]
  · obtain ⟨_, hm, hy'⟩ := List.mem_flatten.mp hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range, hlenE] at hj
    obtain ⟨a, ha, l', rfl⟩ := exists_lo_of_mem_word T _ _ hy'
    exact hl j hj a ha l'
  · rw [← hW]
    exact ⟨posF, hroot, hcomb⟩

end Atoms

end SymPlGH.Record.Direct
