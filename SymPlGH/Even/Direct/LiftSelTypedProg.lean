module

public import SymPlGH.Even.Direct.LiftSelTypedP

/-!
# The term operations at the lifts as programs

Lemma 14.37, at the typed datum (Lemma 14.34). The operations of the walk at the lifts on the
annotated tokens of typed terms (`LiftSelTypedP`) are computed in polynomial time: the product of a list of lifts by
one fold (`permFoldProgram`), the permutation of the untyped letters of an explicit word (`selPermProgram`), its move letter by
letter at the running lifts (`moveLitProgram`), the annotation of a token from the table of the permutations of the words
with the node and the lift of its address read by one division (`annTokProgram`), the dropping of a reference to an empty
node (`pruneTokProgram`), the cuts at the context and the table of an environment at the lifts (`cutATokProgram`), the
concatenation (`catAP`) and the move of the annotated tokens at the running lifts (`moveATokProgram`, `moveATokSP`). On these
programs the term operations of the walk at the lifts are those of the typed terms (`walkOpsL_liftSelTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef DecoTok Tok litTok refTok catTok DCtx tokBits termBits
  permsBits slotBits selWordBits dctxBits getDP getDP_run isNatProgram isNatProgram_run subP subP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run lensOf)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run zipP zipP_run)

/-! ## The product of a list of lifts -/

section Fold

variable {H : Type} [Group H] [Fintype H]

/-- One step of the product of a list of lifts: the next lift on the left. -/
def permStepProgram : Program (H × H) H (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) :=
  mulHProgram.comp ((projectSecond _ _).fanout (projectFirst _ _))

/-- Running the program `permStepProgram (H := H)` on `(acc, π)` returns `π * acc`. -/
theorem permStepProgram_run (acc π : H) : (permStepProgram (H := H)).run (acc, π) = π * acc := by
  simp [permStepProgram]

/-- The intermediate states of the permutation fold are bounded by a monomial in the input size. -/
theorem permFold_bound : TM2ThreadedListFold.IntermediateStateSizeBound (liftBits H) (liftBits H)
    (permStepProgram (H := H)).run (monomialMajorant (liftBitBound H) 1) := by
  intro init entries consumed remaining _
  have h1 := liftBits_size_le (TM2ThreadedListFold.stateAfter (permStepProgram (H := H)).run init consumed)
  rw [monomialMajorant_eval, pow_one]
  exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- **The product of a list of lifts** after a lift, as a program. -/
def permFoldProgram : Program (H × List H) H (TM2ThreadedListFold.inputEncoding (liftBits H) (liftBits H)) (liftBits H) :=
  threadedListFold (liftBits H) (liftBits H) (permStepProgram (H := H)) (liftBitBound H) 1 permFold_bound

/-- Folding the permutation step multiplies by the list permutation. -/
theorem foldl_permStep : ∀ (πs : List H) (acc : H),
    πs.foldl (fun s e => (permStepProgram (H := H)).run (s, e)) acc = listPerm πs * acc
  | [], acc => by simp [listPerm]
  | π :: πs, acc => by
      rw [List.foldl_cons, permStepProgram_run, foldl_permStep πs, listPerm, mul_assoc]

/-- Running the program `permFoldProgram (H := H)` on `(acc, πs)` returns `listPerm πs * acc`. -/
theorem permFoldProgram_run (acc : H) (πs : List H) : (permFoldProgram (H := H)).run (acc, πs) = listPerm πs * acc := by
  simp only [permFoldProgram, threadedListFold_run, TM2ThreadedListFold.foldWords]
  exact foldl_permStep πs acc

end Fold

/-! ## Explicit words -/

section Words

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x))

omit [Fintype H] in
/-- The permutation of a selection is the list permutation of its letters. -/
theorem selPerm_eq_listPerm : ∀ s : SelWord RT, selPerm T un s = listPerm (s.map fun x => T.σ (un x.1))
  | [] => rfl
  | x :: s => by
      have ih := selPerm_eq_listPerm s
      unfold selPerm at ih ⊢
      simp only [SelWord.letters, List.map_cons, wordPerm_cons, listPerm] at ih ⊢
      rw [ih]

/-- A selected word of the typed datum read in the encoding of its framed list. -/
def swToListProgram : Program (SelWord RT) (SelWord RT) (selWordBits (R := RT)) (listBitEncoding (slotBits (R := RT))) :=
  Program.ofEncodedWord _ (encodeAsBits (selWordBits (R := RT))) id fun _ => rfl

omit [Group H] [Fintype H] in
/-- Running the program `swToListProgram` on `s` returns `s`. -/
@[simp] theorem swToListProgram_run (s : SelWord RT) : (swToListProgram (RT := RT)).run s = s := rfl

/-- **The permutation of the untyped letters of an explicit word**, as a program. -/
def selPermProgram : Program (SelWord RT) H (listBitEncoding (slotBits (R := RT))) (liftBits H) :=
  (permFoldProgram (H := H)).comp ((constant _ (liftBits H) 1).fanout
    (mapWithProgram (Program.identity _) ((ofFiniteDomain (slotBits (R := RT)) (liftBits H)
      fun x => T.σ (un x.1)).comp (projectFirst _ _))))

/-- Running the program `selPermProgram T un` on `s` returns `selPerm T un s`. -/
theorem selPermProgram_run (s : SelWord RT) : (selPermProgram T un).run s = selPerm T un s := by
  simp only [selPermProgram, Program.comp_run, Program.fanout_run, constant_run, mapWithProgram_run, Program.identity_run,
    ofFiniteDomain_run, projectFirst_run, permFoldProgram_run, mul_one]
  rw [selPerm_eq_listPerm]

/-- **The move of one selected letter** by a label at the lift it arrives at. -/
def slotMoveF (g : RT.Perms) (l : H) (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) :
    Σ a : Fin RT.letters, Fin (RT.readerCount a) :=
  ⟨x.1, finCongr (hun x.1).symm (finCongr (hreaders l (un x.1))
    (RT.readerAct g (T.lo l (un x.1)) (finCongr (hreaders l (un x.1)).symm (finCongr (hun x.1) x.2))))⟩

omit [Fintype H] in
/-- Moving literals is pairing the selection with its running lifts. -/
theorem moveLit_eq_zip (g : RT.Perms) : ∀ (l : H) (s : SelWord RT),
    moveLit T readers hreaders un hun g l s =
      (s.zip (runLifts l (s.map fun x => T.σ (un x.1)))).map fun p => slotMoveF T readers hreaders un hun g p.2 p.1
  | _, [] => rfl
  | l, x :: s => by
      simp only [List.map_cons, runLifts, List.zip_cons_cons, moveLit]
      rw [moveLit_eq_zip g _ s]
      rfl

/-- **An explicit word moved by a label letter by letter at the running lifts**, as a program. -/
def moveLitProgram : Program ((RT.Perms × H) × SelWord RT) (SelWord RT)
    (prodBitEncoding (prodBitEncoding (permsBits (R := RT)) (liftBits H)) (listBitEncoding (slotBits (R := RT))))
    (listBitEncoding (slotBits (R := RT))) :=
  let I := prodBitEncoding (prodBitEncoding (permsBits (R := RT)) (liftBits H)) (listBitEncoding (slotBits (R := RT)))
  let g : Program _ RT.Perms I (permsBits (R := RT)) := (projectFirst _ _).comp (projectFirst _ _)
  let cur : Program _ H I (liftBits H) := (projectSecond _ _).comp (projectFirst _ _)
  let s : Program _ (SelWord RT) I (listBitEncoding (slotBits (R := RT))) := projectSecond _ _
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram s ((ofFiniteDomain (slotBits (R := RT)) (liftBits H) fun x => T.σ (un x.1)).comp (projectFirst _ _))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (cur.fanout πs)
  mapWithProgram (zipP 1 s lifts)
    ((ofFiniteDomain (prodBitEncoding (prodBitEncoding (slotBits (R := RT)) (liftBits H)) (permsBits (R := RT)))
      (slotBits (R := RT)) fun z => slotMoveF T readers hreaders un hun z.2 z.1.2 z.1.1).comp
        ((entProgram _).fanout (inProgram g)))

/-- Running the program `moveLitProgram T readers hreaders un hun` on `((g, l), s)` returns `moveLit T
readers hreaders un hun g l s`. -/
theorem moveLitProgram_run (g : RT.Perms) (l : H) (s : SelWord RT) :
    (moveLitProgram T readers hreaders un hun).run ((g, l), s) = moveLit T readers hreaders un hun g l s := by
  simp only [moveLitProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, ofFiniteDomain_run, entProgram_run, inProgram_run]
  rw [moveLit_eq_zip]

end Words

/-! ## Annotated tokens -/

section ATokens

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

variable (RT H) in
/-- The encoding of an annotated token. -/
abbrev aTokBits : BitEncoding (Tok RT × (H × H)) := prodBitEncoding (tokBits RT) (liftPairBits H)

variable (RT H) in
/-- The encoding of the annotated tokens of a term. -/
abbrev aToksBits : BitEncoding (List (Tok RT × (H × H))) := listBitEncoding (aTokBits RT H)

/-- The lift of an address is read off the list of lifts. -/
theorem addrLift_eq_getD (a : ℕ) : addrLift H a = (liftsList H).getD ((a - 1) % Fintype.card H) 1 := by
  unfold addrLift liftsList
  have hc : (a - 1) % Fintype.card H < Fintype.card H := Nat.mod_lt _ Fintype.card_pos
  rw [List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

/-- **The annotation of a token** as a program, read off the table of the permutations of the words. -/
def annTokProgram : Program (Tok RT × List (H × H)) (Tok RT × (H × H)) (prodBitEncoding (tokBits RT) (liftTableBits H))
    (aTokBits RT H) :=
  let I := prodBitEncoding (tokBits RT) (liftTableBits H)
  let tP : Program _ (Tok RT) I (tokBits RT) := projectFirst _ _
  let tab : Program _ (List (H × H)) I (liftTableBits H) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp tP
  let sw : Program _ (SelWord RT) I (selWordBits (R := RT)) := (projectFirst _ _).comp ((projectSecond _ _).comp tP)
  let a : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tP))
  let b : Program _ Bool I BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp tP)))
  let dm : Program _ (ℕ × ℕ) I (prodBitEncoding NB NB) :=
    naturalDivMod.comp ((subP a (constant _ NB 1)).fanout (constant _ NB (Fintype.card H)))
  let pair : Program _ (H × H) I (liftPairBits H) := getDP ((projectFirst _ _).comp dm) tab (1, 1)
  let addrL : Program _ H I (liftBits H) :=
    getDP ((projectSecond _ _).comp dm) (constant _ (listBitEncoding (liftBits H)) (liftsList H)) 1
  let perm : Program _ H I (liftBits H) :=
    ifProgram (isNatProgram tag 0) ((selPermProgram T un).comp ((swToListProgram (RT := RT)).comp sw))
      (ifProgram (isNatProgram tag 1) (ifProgram (isNatProgram a 0) (constant _ _ 1)
        (ifProgram b ((projectFirst _ _).comp pair) ((projectSecond _ _).comp pair))) (constant _ _ 1))
  let lift : Program _ H I (liftBits H) :=
    ifProgram (isNatProgram tag 1) (ifProgram b addrL ((ofFiniteDomain (liftPairBits H) (liftBits H) fun z : H × H => z.1⁻¹ * z.2).comp
      (perm.fanout addrL))) (constant _ _ 1)
  tP.fanout (perm.fanout lift)

/-- Running the program `annTokProgram T un` on `(t, tab)` returns `annTok T un tab t`. -/
theorem annTokProgram_run (t : Tok RT) (tab : List (H × H)) : (annTokProgram T un).run (t, tab) = annTok T un tab t := by
  obtain ⟨tag, s, a, m, b⟩ := t
  unfold annTokProgram tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, isNatProgram_run,
    getDP_run, constant_run, subP_run, naturalDivMod_run, ofFiniteDomain_run, selPermProgram_run, swToListProgram_run]
  simp only [annTok, tokPermA, tokLiftA, addrNode, addrLift_eq_getD]
  by_cases h0 : tag = 0
  · subst h0
    simp
  by_cases h1 : tag = 1
  · subst h1
    cases b <;> by_cases ha : a = 0 <;> simp [ha]
  · simp [h0, h1]

/-- **The dropping of a reference to an empty node** as a program. -/
def pruneTokProgram : Program (Tok RT × List ℕ) (Tok RT) (prodBitEncoding (tokBits RT) (listBitEncoding NB)) (tokBits RT) :=
  let I := prodBitEncoding (tokBits RT) (listBitEncoding NB)
  let tP : Program _ (Tok RT) I (tokBits RT) := projectFirst _ _
  let lens : Program _ (List ℕ) I (listBitEncoding NB) := projectSecond _ _
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp tP
  let a : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp tP))
  ifProgram (isNatProgram tag 1) (ifProgram (isNatProgram (getDP a lens 0) 0) (constant _ (tokBits RT) (litTok [])) tP) tP

omit [Group H] [Fintype H] in
/-- Running the program `pruneTokProgram (RT := RT)` on `(t, lens)` returns `pruneTok lens t`. -/
theorem pruneTokProgram_run (t : Tok RT) (lens : List ℕ) : (pruneTokProgram (RT := RT)).run (t, lens) = pruneTok lens t := by
  obtain ⟨tag, s, a, m, b⟩ := t
  unfold pruneTokProgram tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, Program.comp_run, projectFirst_run, projectSecond_run, isNatProgram_run, getDP_run, constant_run]
  unfold pruneTok
  by_cases h1 : tag = 1
  · subst h1
    simp
  · simp [h1]

/-- **The concatenation of annotated tokens** as a program: the tokens side by side and one concatenation token. -/
def catAP : Program (List (Tok RT × (H × H)) × List (Tok RT × (H × H))) (List (Tok RT × (H × H)))
    (prodBitEncoding (aToksBits RT H) (aToksBits RT H)) (aToksBits RT H) :=
  (appendFramedList (aTokBits RT H)).comp ((appendFramedList (aTokBits RT H)).fanout
    (constant _ (aToksBits RT H) [(catTok, (1, 1))]))

/-- Running the program `catAP (RT := RT) (H := H)` on `(xs, ys)` returns `xs ++ ys ++ [(catTok, (1,
1))]`. -/
theorem catAP_run (xs ys : List (Tok RT × (H × H))) :
    (catAP (RT := RT) (H := H)).run (xs, ys) = xs ++ ys ++ [(catTok, (1, 1))] := by
  simp [catAP]

/-- **An annotated token moved by a label at the lift of the walk before it**, as a program. -/
def moveATokProgram : Program (((Tok RT × (H × H)) × H) × (RT.Perms × (H × List (Tok RT × (H × H)))))
    (Tok RT × (H × H))
    (prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H))
      (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H) (aToksBits RT H)))) (aTokBits RT H) :=
  let I := prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H))
    (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H) (aToksBits RT H)))
  let x : Program _ (Tok RT × (H × H)) I (aTokBits RT H) := (projectFirst _ _).comp (projectFirst _ _)
  let cur : Program _ H I (liftBits H) := (projectSecond _ _).comp (projectFirst _ _)
  let g : Program _ RT.Perms I (permsBits (R := RT)) := (projectFirst _ _).comp (projectSecond _ _)
  let t : Program _ (Tok RT) I (tokBits RT) := (projectFirst _ _).comp x
  let ann : Program _ (H × H) I (liftPairBits H) := (projectSecond _ _).comp x
  let lam : Program _ H I (liftBits H) := (projectSecond _ _).comp ann
  let tag : Program _ ℕ I NB := (projectFirst _ _).comp t
  let sw : Program _ (SelWord RT) I (selWordBits (R := RT)) := (projectFirst _ _).comp ((projectSecond _ _).comp t)
  let a : Program _ ℕ I NB := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let m : Program _ RT.Perms I (permsBits (R := RT)) := (projectFirst _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp t)))
  let b : Program _ Bool I BB := (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp t)))
  let mk (tg : Program _ ℕ I NB) (w : Program _ (SelWord RT) I (selWordBits (R := RT))) (adr : Program _ ℕ I NB)
      (mm : Program _ RT.Perms I (permsBits (R := RT))) (o : Program _ Bool I BB) : Program _ (Tok RT) I (tokBits RT) :=
    tg.fanout (w.fanout (adr.fanout (mm.fanout o)))
  let litW : Program _ (SelWord RT) I (selWordBits (R := RT)) :=
    (swRecodeProgram (RT := RT)).comp ((moveLitProgram T readers hreaders un hun).comp ((g.fanout cur).fanout
      ((swToListProgram (RT := RT)).comp sw)))
  let newM : Program _ RT.Perms I (permsBits (R := RT)) :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding (prodBitEncoding (liftBits H) (liftBits H))
      (permsBits (R := RT))) (permsBits (R := RT))) (permsBits (R := RT))
      fun z => act (z.1.1.1⁻¹ * z.1.1.2) z.1.2 * z.2).comp (((lam.fanout cur).fanout g).fanout m)
  ifProgram (isNatProgram tag 0) ((mk (constant _ NB 0) litW (constant _ NB 0) (constant _ _ default) (constant _ BB false)).fanout
    ann) (ifProgram (isNatProgram tag 1) ((mk (constant _ NB 1) (constant _ _ []) a newM b).fanout ann) x)

/-- Running the program `moveATokProgram T readers hreaders un hun act` on `((x, cur), (g, (l, xs)))`
returns `moveATok T readers hreaders un hun act g cur x`. -/
theorem moveATokProgram_run (x : Tok RT × (H × H)) (cur : H) (g : RT.Perms) (l : H) (xs : List (Tok RT × (H × H))) :
    (moveATokProgram T readers hreaders un hun act).run ((x, cur), (g, (l, xs))) =
      moveATok T readers hreaders un hun act g cur x := by
  obtain ⟨⟨tag, s, a, m, b⟩, ann⟩ := x
  unfold moveATokProgram aToksBits aTokBits tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, isNatProgram_run,
    constant_run, ofFiniteDomain_run, moveLitProgram_run, swToListProgram_run, swRecodeProgram_run]
  unfold moveATok
  by_cases h0 : tag = 0
  · subst h0
    simp [litTok]
  by_cases h1 : tag = 1
  · subst h1
    simp
  · simp [h0, h1]

omit [Group H] [Fintype H] in
/-- A zip with a function is a map over the swapped zip. -/
theorem zipWith_eq_map_zip_swap {A B C : Type} (f : A → B → C) :
    ∀ (l₁ : List A) (l₂ : List B), List.zipWith f l₁ l₂ = (l₂.zip l₁).map fun p => f p.2 p.1
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by simp [zipWith_eq_map_zip_swap f l₁ l₂]

/-- **The move of annotated tokens at a lift**, as a program: every token at the running lift before it. -/
def moveATokSP : Program (RT.Perms × (H × List (Tok RT × (H × H)))) (List (Tok RT × (H × H)))
    (prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H) (aToksBits RT H))) (aToksBits RT H) :=
  let I := prodBitEncoding (permsBits (R := RT)) (prodBitEncoding (liftBits H) (aToksBits RT H))
  let l : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectSecond _ _)
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := (projectSecond _ _).comp (projectSecond _ _)
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  mapWithProgram (zipP 1 xs ((runLiftsProgram (H := H)).comp (l.fanout πs))) (moveATokProgram T readers hreaders un hun act)

/-- Running the program `moveATokSP T readers hreaders un hun act` on `(g, (l, xs))` returns
`moveAToks T readers hreaders un hun act g l xs`. -/
theorem moveATokSP_run (g : RT.Perms) (l : H) (xs : List (Tok RT × (H × H))) :
    (moveATokSP T readers hreaders un hun act).run (g, (l, xs)) = moveAToks T readers hreaders un hun act g l xs := by
  simp only [moveATokSP, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, entProgram_run]
  rw [moveAToks, zipWith_eq_map_zip_swap]
  refine List.map_congr_left fun p _ => ?_
  obtain ⟨x, cur⟩ := p
  exact moveATokProgram_run T readers hreaders un hun act x cur g l xs

end ATokens

/-! ## The cuts at an environment at the lifts -/

section Cuts

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} {n : ℕ} {H : Type} [Group H] [Fintype H]
  [DecidableEq H] (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n) (Tb : EvenTables M hsize Λ val)
  (LB : EvenProg.LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) (d : ℕ)

/-- **A cut of annotated tokens at an environment at the lifts**, as a program: the given cut at the context of the
base of the environment, the references to empty nodes dropped, every token annotated from the table of the
environment. -/
def cutATokProgram (cut : Program (EvenProg.TQ RT) (List (Tok RT)) (EvenProg.tqBits RT) (termBits RT)) :
    Program (EvenProg.WEnvL Tb Gl R₀ H d × (List (Tok RT × (H × H)) × ℕ)) (List (Tok RT × (H × H)))
      (prodBitEncoding (EvenProg.wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (aToksBits RT H) NB)) (aToksBits RT H) :=
  let I := prodBitEncoding (EvenProg.wenvLBits Tb LB Gl R₀ H d) (prodBitEncoding (aToksBits RT H) NB)
  let env : Program _ (EvenProg.WEnvL Tb Gl R₀ H d) I (EvenProg.wenvLBits Tb LB Gl R₀ H d) := projectFirst _ _
  let base : Program _ (EvenProg.TDBase Tb Gl) I (EvenProg.tdBaseBits Tb LB Gl) :=
    (EvenProg.elBaseProgram Tb LB Gl R₀ H d).comp env
  let ctx : Program _ (DCtx RT) I (dctxBits RT) :=
    (projectFirst (dctxBits RT) _).comp ((projectFirst (EvenProg.rctxBits Tb LB) _).comp
      ((projectFirst _ (prodBitEncoding CompileProg.wIsB (prodBitEncoding (EvenProg.otabBits RT)
        (EvenProg.otabBits RT)))).comp base))
  let tab : Program _ (List (H × H)) I (liftTableBits H) := (EvenProg.elTabProgram Tb LB Gl R₀ H d).comp env
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := (projectFirst _ _).comp (projectSecond _ _)
  let k : Program _ ℕ I NB := (projectSecond _ _).comp (projectSecond _ _)
  let toks : Program _ (List (Tok RT)) I (termBits RT) := mapWithProgram xs ((projectFirst _ _).comp (entProgram _))
  let lens : Program _ (List ℕ) I (listBitEncoding NB) := (projectFirst _ _).comp ((projectSecond _ _).comp ctx)
  mapWithProgram (cut.comp (ctx.fanout (toks.fanout k)))
    ((annTokProgram T un).comp (((pruneTokProgram (RT := RT)).comp ((entProgram _).fanout (inProgram lens))).fanout (inProgram tab)))

/-- Running the program `cutATokProgram T un Tb LB Gl R₀ d cut` on `(e, (xs, k))` returns the value of
`cutATok` given in the statement. -/
theorem cutATokProgram_run (cut : Program (EvenProg.TQ RT) (List (Tok RT)) (EvenProg.tqBits RT) (termBits RT))
    (e : EvenProg.WEnvL Tb Gl R₀ H d) (xs : List (Tok RT × (H × H))) (k : ℕ) :
    (cutATokProgram T un Tb LB Gl R₀ d cut).run (e, (xs, k)) =
      cutATok T un cut.run ((EvenProg.elBaseProgram Tb LB Gl R₀ H d).run e).1.1.1
        ((EvenProg.elTabProgram Tb LB Gl R₀ H d).run e) xs k := by
  simp only [cutATokProgram, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    entProgram_run, inProgram_run, annTokProgram_run, pruneTokProgram_run]
  rfl

end Cuts

/-! ## The term operations of the walk at the lifts -/

section Ops

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))

end Ops

end SymPlGH.Record.Direct
