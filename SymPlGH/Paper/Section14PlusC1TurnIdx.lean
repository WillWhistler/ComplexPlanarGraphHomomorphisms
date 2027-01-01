module

public import SymPlGH.Paper.Section14PlusHidProgram
public import SymPlGH.Paper.Section14PlusHidTurnIdx

/-!
# The turn index carried by a letter as a program (proof of Lemma 14.36, Lemma 14.55 (b))

The carriers of the turn coordinates of an expression are those of its leaves in order, and the carriers of the leaf
number `o` are letters `(o, i)` (`tiLeafCarT_fst`). So the first index of a letter `(o, i)` among the carriers is the
number of the turn coordinates of the leaves before `o` and the first place of `i` among the carriers of the leaf `o`,
read off its token (`tiLeafIdx`, `tiRec_closed`). From the tokens of the plus text and the lengths of the words this is a
program (`tiScanP`), and at every outcome it prints the turn index `plusTurnIdxAt` carried by a letter, `0` at a letter
that carries none (`c1TurnIdxP_exists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run
  subP subP_run ltP ltP_run leP leP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run natProgram natProgram_run takeP takeP_run lengthProgram lengthProgram_run)

/-! ## The index of a letter among the carriers -/

section Index

/-- A leaf with no data. -/
def linfoNil : LInfo := (0, (0, 0, (0, false), (0, false)), 0, 0)

/-- **The first place of the letter `i` among the carriers of a leaf**, from its token. -/
def tiLeafIdx (lens : List ℕ) (q : LInfo) (i : ℕ) : Option ℕ :=
  if q.2.1.1 = 4 then (if i < lens.getD q.2.1.2.2.1.1 0 then some i else none)
  else if q.2.1.1 = 5 then
    (if i < lens.getD q.2.1.2.2.1.1 0 then some (lens.getD q.2.1.2.2.1.1 0 - 1 - i) else none)
  else if q.2.1.1 = 2 then (if i = lens.getD q.2.1.2.2.1.1 0 then some 0 else none)
  else none

/-- The first index of a value in a list, from a place where it is and no place before. -/
theorem tiIdxOf_of_getElem? {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ (l : List α) (k : ℕ), l[k]? = some a → (∀ j < k, l[j]? ≠ some a) → l.idxOf a = k
  | [], _, h, _ => by simp at h
  | b :: l, 0, h, _ => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp
  | b :: l, k + 1, h, hne => by
      have hb : b ≠ a := fun e => hne 0 (by omega) (by simp [e])
      rw [List.idxOf_cons_ne _ (by simpa using hb)]
      congr 1
      exact tiIdxOf_of_getElem? l k (by simpa using h) (fun j hj => by simpa using hne (j + 1) (by omega))

theorem tiLeafCarT_fst (lens : List ℕ) (q : LInfo) : ∀ x ∈ leafCarT lens q, x.1 = q.1 := by
  intro x hx
  unfold leafCarT at hx
  split_ifs at hx <;> simp at hx
  all_goals first
    | (obtain ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ := hx <;> rfl)
    | (obtain ⟨i, -, rfl⟩ := hx; rfl)
    | (subst hx; rfl)

/-- **The first place of a letter among the carriers of a leaf**, where it is one. -/
theorem tiLeafIdx_spec (lens : List ℕ) (q : LInfo) (i : ℕ) :
    (if (q.1, i) ∈ leafCarT lens q then some ((leafCarT lens q).idxOf (q.1, i)) else none) = tiLeafIdx lens q i := by
  unfold tiLeafIdx leafCarT
  generalize lens.getD q.2.1.2.2.1.1 0 = n
  by_cases h4 : q.2.1.1 = 4
  · simp only [h4, ↓reduceIte]
    by_cases hi : i < n
    · rw [if_pos (by simp; omega), if_pos hi]
      congr 1
      apply tiIdxOf_of_getElem?
      · rw [List.getElem?_append_left (by simpa using hi)]; simp [hi]
      · intro j hj
        rw [List.getElem?_append_left (by simp; omega)]; simp [show j < n by omega]; omega
    · rw [if_neg (by simp; omega), if_neg hi]
  · by_cases h5 : q.2.1.1 = 5
    · simp only [h5, ↓reduceIte, show ¬ (5 : ℕ) = 4 by omega]
      by_cases hi : i < n
      · rw [if_pos (by simp; omega), if_pos hi]
        congr 1
        apply tiIdxOf_of_getElem?
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
          simp [show n - 1 - (n - 1 - i) < n by omega]; omega
        · intro j hj
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega)]
          simp [show n - 1 - j < n by omega]; omega
      · rw [if_neg (by simp; omega), if_neg hi]
    · by_cases h2 : q.2.1.1 = 2
      · simp only [h2, ↓reduceIte, show ¬ (2 : ℕ) = 4 by omega, show ¬ (2 : ℕ) = 5 by omega]
        by_cases hi : i = n
        · subst hi; simp
        · rw [if_neg (by simpa using hi), if_neg hi]
      · simp [h4, h5, h2]

/-- **The first index of a letter among the carriers of the leaves numbered from `s`**, leaf by leaf. -/
def tiRec (lens : List ℕ) : ℕ → List LInfo → ℕ × ℕ → Option ℕ
  | _, [], _ => none
  | s, q :: qs, ℓ => if ℓ.1 = s then tiLeafIdx lens q ℓ.2 else (tiRec lens (s + 1) qs ℓ).map (leafCnt lens q + ·)

theorem tiRec_spec (lens : List ℕ) : ∀ (qs : List LInfo) (s : ℕ), (∀ k (hk : k < qs.length), qs[k].1 = s + k) →
    ∀ ℓ : ℕ × ℕ, (if ℓ ∈ qs.flatMap (leafCarT lens) then some ((qs.flatMap (leafCarT lens)).idxOf ℓ) else none) =
      tiRec lens s qs ℓ
  | [], _, _, ℓ => by simp [tiRec]
  | q :: qs, s, hq, ℓ => by
      have hq0 : q.1 = s := by
        have h0 := hq 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        omega
      have hqs : ∀ k (hk : k < qs.length), qs[k].1 = (s + 1) + k := fun k hk => by
        have := hq (k + 1) (by simp; omega); simp at this; omega
      have hnot : ∀ x ∈ qs.flatMap (leafCarT lens), s < x.1 := by
        intro x hx
        obtain ⟨q', hq', hx'⟩ := List.mem_flatMap.mp hx
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq'
        rw [tiLeafCarT_fst lens _ x hx', hqs k hk]; omega
      rw [tiRec, List.flatMap_cons]
      by_cases hs : ℓ.1 = s
      · have hn : ℓ ∉ qs.flatMap (leafCarT lens) := fun h => by have := hnot _ h; omega
        have hℓ : ℓ = (q.1, ℓ.2) := Prod.ext (by rw [hq0, hs]) rfl
        simp only [hs, ↓reduceIte]
        rw [← tiLeafIdx_spec, ← hℓ]
        by_cases hm : ℓ ∈ leafCarT lens q
        · simp only [List.mem_append, hm, true_or, ↓reduceIte, List.idxOf_append_of_mem hm]
        · simp [hm, hn]
      · have hn : ℓ ∉ leafCarT lens q := fun h => hs (by rw [tiLeafCarT_fst lens q ℓ h, hq0])
        simp only [hs, ↓reduceIte]
        rw [← tiRec_spec lens qs (s + 1) hqs ℓ]
        by_cases hm : ℓ ∈ qs.flatMap (leafCarT lens)
        · simp only [List.mem_append, hm, or_true, ↓reduceIte, List.idxOf_append, hn, length_leafCarT,
            Option.map_some, Option.some.injEq]
          omega
        · simp [hm, hn]

/-- **The first index of a letter in closed form**: the numbers of the turn coordinates of the leaves before its leaf,
and its first place among the carriers of its leaf. -/
theorem tiRec_closed (lens : List ℕ) : ∀ (qs : List LInfo) (s : ℕ) (ℓ : ℕ × ℕ),
    tiRec lens s qs ℓ = if s ≤ ℓ.1 ∧ ℓ.1 - s < qs.length then
      (tiLeafIdx lens (qs.getD (ℓ.1 - s) linfoNil) ℓ.2).map (((qs.take (ℓ.1 - s)).map (leafCnt lens)).sum + ·)
    else none
  | [], s, ℓ => by simp [tiRec]
  | q :: qs, s, ℓ => by
      rw [tiRec]
      by_cases hs : ℓ.1 = s
      · rw [if_pos hs, if_pos (by simp; omega)]
        simp [hs]
      · rw [if_neg hs, tiRec_closed lens qs (s + 1) ℓ]
        by_cases h : s + 1 ≤ ℓ.1 ∧ ℓ.1 - (s + 1) < qs.length
        · rw [if_pos h, if_pos (by simp; omega)]
          have e : ℓ.1 - s = (ℓ.1 - (s + 1)) + 1 := by omega
          rw [e, List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Option.map_map]
          congr 1
          funext k
          simp only [Function.comp_apply]
          omega
        · rw [if_neg h, if_neg (by simp; omega)]
          rfl

/-- **The turn index carried by a letter from the leaves with their tokens**, `0` at a letter that carries none. -/
def tiVal (lens : List ℕ) (qs : List LInfo) (ℓ : ℕ × ℕ) : ℕ :=
  (if ℓ.1 < qs.length then
      (tiLeafIdx lens (qs.getD ℓ.1 linfoNil) ℓ.2).map (((qs.take ℓ.1).map (leafCnt lens)).sum + ·)
    else none).getD 0

theorem tiVal_eq (lens : List ℕ) (qs : List LInfo) (hq : ∀ k (hk : k < qs.length), qs[k].1 = k) (ℓ : ℕ × ℕ) :
    tiVal lens qs ℓ =
      (if ℓ ∈ qs.flatMap (leafCarT lens) then some ((qs.flatMap (leafCarT lens)).idxOf ℓ) else none).getD 0 := by
  rw [tiRec_spec lens qs 0 (fun k hk => by rw [hq k hk]; omega) ℓ, tiRec_closed, tiVal]
  simp

end Index

/-! ## The program -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (leaves : Program Z (List LInfo) eZ (listBitEncoding LIB))
  (lens : Program Z (List ℕ) eZ LNB) (lP : Program Z (ℕ × ℕ) eZ NNB)

/-- **The turn index carried by a letter, as a program**, from the leaves with their tokens, the lengths of the words
and the letter. -/
def tiScanP : Program Z ℕ eZ NB :=
  let o : Program Z ℕ eZ NB := (projectFirst NB NB).comp lP
  let i : Program Z ℕ eZ NB := (projectSecond NB NB).comp lP
  let q : Program Z LInfo eZ LIB := getDP o leaves linfoNil
  let n : Program Z ℕ eZ NB := qLen q lens
  let t : Program Z ℕ eZ NB := qTag q
  let base : Program Z ℕ eZ NB :=
    sumP (mapWithProgram (takeP o leaves) (leafCntP (entProgram LIB) (inProgram lens)))
  let ok : Program Z Bool eZ BB :=
    andP (ltP o (lengthProgram leaves))
      (ifProgram (isNatProgram t 4) (ltP i n)
        (ifProgram (isNatProgram t 5) (ltP i n)
          (ifProgram (isNatProgram t 2) (andP (leP i n) (leP n i)) (constant _ BB false))))
  let w : Program Z ℕ eZ NB :=
    ifProgram (isNatProgram t 4) i (ifProgram (isNatProgram t 5) (subP (subP n (natProgram 1)) i) (natProgram 0))
  ifProgram ok (addP base w) (natProgram 0)

theorem tiScanP_run (z : Z) : (tiScanP leaves lens lP).run z = tiVal (lens.run z) (leaves.run z) (lP.run z) := by
  simp only [tiScanP, ifProgram_run, andP_run, ltP_run, leP_run, lengthProgram_run, isNatProgram_run, addP_run,
    subP_run, natProgram_run, getDP_run, Program.comp_run, projectFirst_run, projectSecond_run, sumP_run,
    mapWithProgram_run, takeP_run, leafCntP_run, entProgram_run, inProgram_run, constant_run, tiVal, tiLeafIdx]
  generalize lP.run z = ℓ
  obtain ⟨o, i⟩ := ℓ
  simp only
  by_cases ho : o < (leaves.run z).length
  · simp only [ho, decide_true, Bool.true_and, ↓reduceIte, List.getD_eq_getElem?_getD]
    generalize (leaves.run z)[o]?.getD linfoNil = q
    by_cases h4 : q.2.1.1 = 4
    · simp only [h4, ↓reduceIte]
      split_ifs <;> simp_all
    · by_cases h5 : q.2.1.1 = 5
      · simp only [h5, ↓reduceIte, show ¬ (5 : ℕ) = 4 by omega]
        split_ifs <;> simp_all
      · by_cases h2 : q.2.1.1 = 2
        · simp only [h2, ↓reduceIte, show ¬ (2 : ℕ) = 4 by omega, show ¬ (2 : ℕ) = 5 by omega]
          split_ifs <;> simp_all
          omega
        · simp [h4, h5, h2]
  · simp [ho]

end Prog

/-! ## At every outcome -/

section Root

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

/-- The leaves of the plus text with their tokens, the lengths of the words, the letter. -/
def c1TiInP : Program (Input D × (ℕ × ℕ)) (FC (Equiv.Perm (ClassVariant D DL DR C))
    ((plusTDatum X (routeTyping X) (concExtra X)).Perms ⋊[actHom (concHτ X).act (concHτ X).mul]
      Equiv.Perm (ClassVariant D DL DR C)))
    (prodBitEncoding (InputBits D) NNB) (fcB _ _) :=
  (plusFullCtxP X S).comp ((projectFirst (InputBits D) NNB).fanout (constant _ _ []))

/-- **The turn index carried by a letter of the plus text, as a program on the input and the letter.** -/
def c1TiP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) NNB) NB :=
  tiScanP (leafInfoP (cToks (sDC (fSr (c1TiInP X S)))))
    ((projectFirst LNB _).comp ((projectSecond programBits _).comp (sDC (fSr (c1TiInP X S)))))
    (projectSecond (InputBits D) NNB)

set_option maxHeartbeats 8000000 in
/-- **At every outcome the program prints the turn index carried by a letter of the plus text** (`plusTurnIdxAt`),
`0` at a letter that carries none (proof of Lemma 14.36). -/
theorem c1TiP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (ℓ : ℕ × ℕ) :
    (c1TiP X S).run (x, ℓ) =
      (plusTurnIdxAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) ℓ).getD 0 := by
  have hs : (fSr (c1TiInP X S)).run (x, ℓ) = Record.srCtx (concreteCat X) (recordKit X Cp.tagPeriod) r := by
    simp only [c1TiInP, Program.comp_run, Program.fanout_run, projectFirst_run, constant_run,
      plusFullCtxP_run X S h]
    rfl
  have ht : (cToks (sDC (fSr (c1TiInP X S)))).run (x, ℓ) = (runText X Cp r).tokens := by
    rw [Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, hs]
    rfl
  have hl : ((projectFirst LNB _).comp ((projectSecond programBits _).comp (sDC (fSr (c1TiInP X S))))).run (x, ℓ) =
      wordLens (runWs X Cp r) := by
    rw [Program.comp_run, Program.comp_run, Program.comp_run, Program.comp_run, hs]
    rfl
  rw [c1TiP, tiScanP_run, leafInfoP_run _ (runText X Cp r) _ ht, hl, projectSecond_run,
    tiVal_eq _ _ (fun k hk => by simp [searchLeaves])]
  unfold plusTurnIdxAt
  rw [hidCarriers_info]

/-- **The turn index carried by a letter of the plus text as a program** (proof of Lemma 14.36). -/
theorem c1TurnIdxP_exists :
    ∃ tiP : Program (Input D × (ℕ × ℕ)) ℕ (prodBitEncoding (InputBits D) NNB) NB,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) → ∀ ℓ : ℕ × ℕ,
        tiP.run (x, ℓ) = (plusTurnIdxAt X (routeTyping X) (concExtra X) (runWs X Cp r) (runText X Cp r) ℓ).getD 0 :=
  ⟨c1TiP X S, fun _ _ _ h ℓ => c1TiP_run X S h ℓ⟩

end Root

end SymPlGH.Paper.Section14Record
