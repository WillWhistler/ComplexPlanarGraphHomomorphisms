module

public import SymPlGH.Even.Direct.Route.RouteRetypeRefs
public import SymPlGH.Even.Direct.LiftSelTypedProg

/-!
# The retyping of the inputs of the walk as a program

Lemma 14.37, at the typed datum (Section 14). The retyping of an input of
the walk at a right lift (`rtR`, token by token by `retypeRef`) is computed on the annotated tokens of its term in
polynomial time: every token at the running lift of its untyped letters from the left lift of the term, the left lift
read off the product of the permutations of the tokens (`rtAToks`). An explicit word is typed letter by letter at the
running lifts (`retypeLitProgram`); a reference to a nonempty node is replaced by the reference to the copy of its node at
the lift of its port, read off its annotation, with its member moved by the twist from its start lift, and its start
lift becomes the running lift (`retypeATok`, `retypeATokProgram`). At the typed decorated program, on a table of the
permutations of the words reading the references, the annotated tokens of the retyped term are the retyped annotated
tokens (`rtAToks_encTyped`, `rtAToksProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef DecoTok Tok litTok refTok catTok tokBits permsBits slotBits
  selWordBits isNatProgram isNatProgram_run subP subP_run getDP getDP_run)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run zipP zipP_run)

section Addr

/-- **The typed address of a node at a lift**, as a program. -/
def typedAddrProgram (H : Type) [Fintype H] : Program (ℕ × H) ℕ (prodBitEncoding NB (liftBits H)) NB :=
  EvenProg.addP (multiplication.comp ((projectFirst _ _).fanout (constant _ NB (Fintype.card H))))
    ((ofFiniteDomain (liftBits H) NB fun l : H => 1 + (Fintype.equivFin H l : ℕ)).comp (projectSecond _ _))

theorem typedAddrProgram_run {H : Type} [Fintype H] (i : ℕ) (l : H) : (typedAddrProgram H).run (i, l) = typedAddr i l := by
  simp only [typedAddrProgram, EvenProg.addP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run, multiplication_run, ofFiniteDomain_run, typedAddr]
  omega

end Addr

section Retype

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT n H) (readers : Fin n → ℕ) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin n) (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)

/-- **One selected letter typed at a lift**: its untyped letter typed at the lift, with its reader. -/
def slotRetypeF (l : H) (x : Σ a : Fin RT.letters, Fin (RT.readerCount a)) :
    Σ a : Fin RT.letters, Fin (RT.readerCount a) :=
  ⟨T.lo l (un x.1), finCongr (hreaders l (un x.1)).symm (finCongr (hun x.1) x.2)⟩

omit [Fintype H] in
/-- An explicit word typed from a lift is typed letter by letter at the running lifts. -/
theorem selWord_untypeSel_eq_zip : ∀ (l : H) (s : SelWord RT),
    T.selWord readers hreaders (untypeSel readers un hun s) l =
      (s.zip (runLifts l (s.map fun x => T.σ (un x.1)))).map fun p => slotRetypeF T readers hreaders un hun p.2 p.1
  | _, [] => rfl
  | l, x :: s => by
      change T.selWord readers hreaders (⟨un x.1, finCongr (hun x.1) x.2⟩ :: untypeSel readers un hun s) l = _
      simp only [LiftedLetters.selWord, List.map_cons, runLifts, List.zip_cons_cons]
      rw [selWord_untypeSel_eq_zip _ s]
      rfl

/-- **An explicit word typed from a lift letter by letter at the running lifts**, as a program. -/
def retypeLitProgram : Program (H × SelWord RT) (SelWord RT)
    (prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))) (listBitEncoding (slotBits (R := RT))) :=
  let I := prodBitEncoding (liftBits H) (listBitEncoding (slotBits (R := RT)))
  let cur : Program _ H I (liftBits H) := projectFirst _ _
  let s : Program _ (SelWord RT) I (listBitEncoding (slotBits (R := RT))) := projectSecond _ _
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram s ((ofFiniteDomain (slotBits (R := RT)) (liftBits H) fun x => T.σ (un x.1)).comp (projectFirst _ _))
  let lifts : Program _ (List H) I (listBitEncoding (liftBits H)) := (runLiftsProgram (H := H)).comp (cur.fanout πs)
  mapWithProgram (zipP 1 s lifts)
    ((ofFiniteDomain (prodBitEncoding (slotBits (R := RT)) (liftBits H)) (slotBits (R := RT))
      fun z => slotRetypeF T readers hreaders un hun z.2 z.1).comp (entProgram _))

theorem retypeLitProgram_run (l : H) (s : SelWord RT) :
    (retypeLitProgram T readers hreaders un hun).run (l, s) = T.selWord readers hreaders (untypeSel readers un hun s) l := by
  simp only [retypeLitProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, ofFiniteDomain_run, entProgram_run]
  rw [selWord_untypeSel_eq_zip]

/-- **An annotated token retyped at the running lift `cur`**, the lengths of the nodes read off `lens`: an explicit
word typed letter by letter from `cur`; a reference to a node with a nonempty word replaced by the reference to the
copy of its node at the lift of its port read from `cur` (the lift `cur` forward, the permutation of the token times
`cur` for the dual), its member moved by the twist from its
start lift to `cur`, its start lift becoming `cur`; any other token kept. -/
def retypeATok (lens : List ℕ) (cur : H) (x : Tok RT × (H × H)) : Tok RT × (H × H) :=
  if x.1.1 = 0 then (litTok (T.selWord readers hreaders (untypeSel readers un hun x.1.2.1) cur), x.2)
  else if x.1.1 = 1 ∧ x.1.2.2.1 ≠ 0 ∧ lens.getD x.1.2.2.1 0 ≠ 0 then
    ((1, [], typedAddr (addrNode H x.1.2.2.1) (if x.1.2.2.2.2 then cur else x.2.1 * cur),
      act (x.2.2⁻¹ * cur)⁻¹ x.1.2.2.2.1, x.1.2.2.2.2), (x.2.1, cur))
  else x

/-- **Annotated tokens retyped from a left lift**: every token at the running lift of the untyped letters before it. -/
def rtAt (lens : List ℕ) (l : H) (xs : List (Tok RT × (H × H))) : List (Tok RT × (H × H)) :=
  List.zipWith (retypeATok T readers hreaders un hun act lens) (runLifts l (xs.map fun x => x.2.1)) xs

theorem rtAt_append (lens : List ℕ) (l : H) (xs ys : List (Tok RT × (H × H))) :
    rtAt T readers hreaders un hun act lens l (xs ++ ys) =
      rtAt T readers hreaders un hun act lens l xs ++
        rtAt T readers hreaders un hun act lens (listPerm (xs.map fun x => x.2.1) * l) ys := by
  unfold rtAt
  rw [List.map_append, runLifts_append, List.zipWith_append]
  rw [length_runLifts, List.length_map]

/-- **The annotated tokens of an input retyped at a right lift**: every token retyped at the running lift of its
untyped letters from the left lift of the term at `ρ`, read off the product of the permutations of the tokens. -/
def rtAToks (lens : List ℕ) (ρ : H) (xs : List (Tok RT × (H × H))) : List (Tok RT × (H × H)) :=
  rtAt T readers hreaders un hun act lens ((listPerm (xs.map fun x => x.2.1))⁻¹ * ρ) xs

/-- **An annotated token retyped at a running lift**, as a program on the token, the lift and a context. -/
def retypeATokProgram {C : Type} {eC : BitEncoding C} (lensP : Program C (List ℕ) eC (listBitEncoding NB)) :
    Program (((Tok RT × (H × H)) × H) × C) (Tok RT × (H × H))
      (prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H)) eC) (aTokBits RT H) :=
  let I := prodBitEncoding (prodBitEncoding (aTokBits RT H) (liftBits H)) eC
  let x : Program _ (Tok RT × (H × H)) I (aTokBits RT H) := (projectFirst _ _).comp (projectFirst _ _)
  let cur : Program _ H I (liftBits H) := (projectSecond _ _).comp (projectFirst _ _)
  let t : Program _ (Tok RT) I (tokBits RT) := (projectFirst _ _).comp x
  let ann : Program _ (H × H) I (liftPairBits H) := (projectSecond _ _).comp x
  let π : Program _ H I (liftBits H) := (projectFirst _ _).comp ann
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
    (swRecodeProgram (RT := RT)).comp ((retypeLitProgram T readers hreaders un hun).comp
      (cur.fanout ((swToListProgram (RT := RT)).comp sw)))
  let node : Program _ ℕ I NB :=
    (projectFirst _ _).comp (naturalDivMod.comp ((subP a (constant _ NB 1)).fanout (constant _ NB (Fintype.card H))))
  let mu : Program _ H I (liftBits H) := ifProgram b cur (mulHProgram.comp (π.fanout cur))
  let newA : Program _ ℕ I NB := (typedAddrProgram H).comp (node.fanout mu)
  let lenA : Program _ ℕ I NB := getDP a (lensP.comp (projectSecond _ _)) 0
  let newM : Program _ RT.Perms I (permsBits (R := RT)) :=
    (ofFiniteDomain (prodBitEncoding (prodBitEncoding (liftBits H) (liftBits H)) (permsBits (R := RT)))
      (permsBits (R := RT)) fun z => act (z.1.1⁻¹ * z.1.2)⁻¹ z.2).comp ((lam.fanout cur).fanout m)
  ifProgram (isNatProgram tag 0) ((mk (constant _ NB 0) litW (constant _ NB 0) (constant _ _ default) (constant _ BB false)).fanout
    ann) (ifProgram (isNatProgram tag 1) (ifProgram (isNatProgram a 0) x (ifProgram (isNatProgram lenA 0) x
      ((mk (constant _ NB 1) (constant _ _ []) newA newM b).fanout (π.fanout cur)))) x)

theorem retypeATokProgram_run {C : Type} {eC : BitEncoding C} (lensP : Program C (List ℕ) eC (listBitEncoding NB))
    (x : Tok RT × (H × H)) (cur : H) (c : C) :
    (retypeATokProgram T readers hreaders un hun act lensP).run ((x, cur), c) =
      retypeATok T readers hreaders un hun act (lensP.run c) cur x := by
  obtain ⟨⟨tag, s, a, m, b⟩, ann⟩ := x
  unfold retypeATokProgram aTokBits tokBits EvenProg.decoTokBits
  simp only [ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, isNatProgram_run,
    constant_run, ofFiniteDomain_run, retypeLitProgram_run, swToListProgram_run, swRecodeProgram_run, subP_run, naturalDivMod_run,
    typedAddrProgram_run, mulHProgram_run, getDP_run]
  unfold retypeATok
  by_cases h0 : tag = 0
  · subst h0
    simp [litTok]
  by_cases h1 : tag = 1
  · subst h1
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hl : (lensP.run c).getD a 0 = 0
      · rw [List.getD_eq_getElem?_getD] at hl
        simp [ha, hl]
      · rw [List.getD_eq_getElem?_getD] at hl
        cases b <;> simp [ha, hl, addrNode]
  · simp [h0, h1]

/-- **The retyping of the annotated tokens of an input at a right lift**, as a program. -/
def rtAToksProgram : Program ((H × List ℕ) × List (Tok RT × (H × H))) (List (Tok RT × (H × H)))
    (prodBitEncoding (prodBitEncoding (liftBits H) (listBitEncoding NB)) (aToksBits RT H)) (aToksBits RT H) :=
  let I := prodBitEncoding (prodBitEncoding (liftBits H) (listBitEncoding NB)) (aToksBits RT H)
  let ρ : Program _ H I (liftBits H) := (projectFirst _ _).comp (projectFirst _ _)
  let xs : Program _ (List (Tok RT × (H × H))) I (aToksBits RT H) := projectSecond _ _
  let πs : Program _ (List H) I (listBitEncoding (liftBits H)) :=
    mapWithProgram xs ((projectFirst _ _).comp ((projectSecond _ _).comp (entProgram _)))
  let l : Program _ H I (liftBits H) :=
    mulHProgram.comp ((invHProgram.comp ((permFoldProgram (H := H)).comp ((constant _ _ (1 : H)).fanout πs))).fanout ρ)
  mapWithProgram (zipP 1 xs ((runLiftsProgram (H := H)).comp (l.fanout πs)))
    (retypeATokProgram T readers hreaders un hun act ((projectSecond _ _).comp (projectFirst _ _)))

theorem rtAToksProgram_run (ρ : H) (lens : List ℕ) (xs : List (Tok RT × (H × H))) :
    (rtAToksProgram T readers hreaders un hun act).run ((ρ, lens), xs) = rtAToks T readers hreaders un hun act lens ρ xs := by
  simp only [rtAToksProgram, mapWithProgram_run, zipP_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, runLiftsProgram_run, entProgram_run, mulHProgram_run, invHProgram_run, permFoldProgram_run, constant_run,
    mul_one]
  rw [rtAToks, rtAt, zipWith_eq_map_zip_swap]
  exact List.map_congr_left fun p _ => retypeATokProgram_run T readers hreaders un hun act _ p.1 p.2 _

end Retype

section Typed

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ

include hunlo hlo hdual hmate in
/-- **The retyped annotated tokens of a term are the annotated tokens of the retyped term** at the typed decorated
program, on a table of the permutations of the words reading the references (Section 14): a reference to the copy of
node `i` at `ν` has the permutation of its port and the start lift `ν` (the lift after its word for the dual); its
port read from `l` is the copy at `l` forward and at the permutation of the dual word times `l` for the dual, whose
start lift is `l`. -/
theorem retypeAToks_encTyped {tab : List (H × H)} (htab : TabReads T untyped PT DT tab) {lens : List ℕ}
    (hlens : ∀ a, lens.getD a 0 = (PT).len a) :
    ∀ (σ : DecoSel RT RT.Perms) (l : H), NoDupRef σ →
      rtAt T readers hreaders untyped hun act lens l (encTyped T untyped tab σ) =
        encTyped T untyped tab (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)
  | .lit s, l, _ => by
      have hp : selPerm T untyped (T.selWord readers hreaders (untypeSel readers untyped hun s) l) =
          selPerm T untyped s := by
        rw [selPerm_eq_letters T readers untyped hun, selPerm_eq_letters T readers untyped hun,
          untypeSel_selWord T readers hreaders untyped hun hunlo]
      simp only [rtAt, encTyped, DecoSel.tokens, List.map_cons, List.map_nil, runLifts, List.zipWith_cons_cons,
        List.zipWith_nil_right, retypeRef]
      simp [retypeATok, annTok, tokPermA, tokLiftA, litTok, hp]
  | .ref a k b, l, _ => by
      have hlo' : ∀ x l, (DT).lo (tl x l) = T.lo l (lo x) := hlo
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · simp only [rtAt, encTyped, DecoSel.tokens, List.map_cons, List.map_nil, runLifts, List.zipWith_cons_cons,
          List.zipWith_nil_right]
        unfold retypeRef retypeATok
        simp only [ha', ↓reduceIte]
        rcases ha' with h | h
        · subst h
          simp [annTok]
          exact ⟨rfl, rfl, rfl⟩
        · have hl0 : lens[a]?.getD 0 = 0 := by rw [← List.getD_eq_getElem?_getD, hlens, h]
          simp [annTok, hl0]
          exact ⟨rfl, rfl, rfl⟩
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        have hla : lens.getD a 0 ≠ 0 := by rw [hlens]; exact fun h' => ha' (Or.inr h')
        set i := (a - 1) / Fintype.card H with hi
        set ν := addrLift H a with hν
        have ea : typedAddr i ν = a := typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)
        set μ := portLiftAt T lo P i b l with hμ
        have hpermA : ∀ (a' : ℕ) (m : RT.Perms), addrNode H a' = i → a' ≠ 0 →
            tokPermA T untyped tab (refTok a' m b) = wordPerm T.σ (portLetters lo P i b) := by
          intro a' m hn ha'
          rw [htab]
          have ea' : typedAddr i (addrLift H a') = a' := by
            rw [← hn]; exact typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha')
          rw [← ea', selPerm_den_typedAddr T untyped lo tl P DT hmate hdual hlo' hunlo]
        have hπ := hpermA a k rfl ha
        have hlift : tokLiftA T untyped tab (refTok a k b) = if b then ν else decoNodePerm T lo P i * ν := by
          rw [tokLiftA_ref T untyped PT DT htab, ← ea, refLift_typedAddr T untyped lo tl P DT hmate hdual hlo' hunlo]
        have hmu : (if b then l else wordPerm T.σ (portLetters lo P i b) * l) = μ := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, hμ, portLiftAt]
            rw [wordPerm_portLetters_false T lo P hmate]
            simp [decoNodePerm, portLetters, decoWordAt]
          · simp [hμ, portLiftAt]
        have hmem : (if b then ν else decoNodePerm T lo P i * ν)⁻¹ * l = ν⁻¹ * μ := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, hμ, portLiftAt, mul_inv_rev, mul_assoc]
            simp [decoNodePerm, portLetters, decoWordAt]
          · simp [hμ, portLiftAt]
        have hna : addrNode H (typedAddr i μ) = i := addrNode_typedAddr i μ
        have hnew0 : typedAddr i μ ≠ 0 := (typedAddr_pos i μ).ne'
        have hπ' := hpermA (typedAddr i μ) (act (ν⁻¹ * μ)⁻¹ k) hna hnew0
        have hlift' : tokLiftA T untyped tab (refTok (typedAddr i μ) (act (ν⁻¹ * μ)⁻¹ k) b) = l := by
          rw [tokLiftA_ref T untyped PT DT htab, refLift_typedAddr T untyped lo tl P DT hmate hdual hlo' hunlo]
          exact refLift_portLiftAt lo P i b l
        unfold retypeRef
        simp only [ha', ↓reduceIte]
        change [retypeATok T readers hreaders untyped hun act lens l (annTok T untyped tab (refTok a k b))] =
          [annTok T untyped tab (refTok (typedAddr i μ) (act (ν⁻¹ * μ)⁻¹ k) b)]
        unfold annTok
        rw [hπ', hlift']
        unfold retypeATok
        simp only [refTok, ha, hla, ne_eq, not_false_eq_true, and_self, one_ne_zero, ↓reduceIte]
        rw [show tokPermA T untyped tab (1, [], a, k, b) = wordPerm T.σ (portLetters lo P i b) from hπ,
          show tokLiftA T untyped tab (1, [], a, k, b) = if b then ν else decoNodePerm T lo P i * ν from hlift]
        simp only [hmem, addrNode, ← hi]
        revert hmu
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro hmu
          rw [hmu]
        · simp only [↓reduceIte]
          intro hmu
          rw [hmu]
  | .cat x y, l, h => by
      have hx := retypeAToks_encTyped htab hlens x l h.1
      have hy := retypeAToks_encTyped htab hlens y (listPerm ((encTyped T untyped tab x).map fun x => x.2.1) * l) h.2
      rw [encTyped_cat, rtAt_append, rtAt_append, hx, hy, listPerm_encTyped T untyped PT DT htab x h.1]
      change _ = encTyped T untyped tab (.cat (retypeRef T readers hreaders untyped hun act PT DT lo P l x)
        (retypeRef T readers hreaders untyped hun act PT DT lo P (selPerm T untyped (DecoSel.den PT DT x) * l) y))
      rw [encTyped_cat]
      simp [rtAt, runLifts, retypeATok, catTok]
  | .dupRef _ _ _ _, _, h => h.elim

include hunlo hlo hdual hmate in
/-- **The annotated tokens of an input retyped at a right lift are the retyped annotated tokens** (`rtAToks`), when
the label `1` acts trivially, at the typed decorated program on a table reading the references. -/
theorem rtAToks_encTyped (hS : T.ActsOnSorts readers hreaders act)
    (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
      T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map untyped) (refLift T untyped PT DT a b))
    (hact1 : ∀ g, act 1 g = g) {tab : List (H × H)} (htab : TabReads T untyped PT DT tab) {lens : List ℕ}
    (hlens : ∀ a, lens.getD a 0 = (PT).len a) (ρ : H)
    (τ : (liftSelTyped T readers hreaders untyped hun act PT DT hunlo hS hcons).Sel) :
    rtAToks T readers hreaders untyped hun act lens ρ (encTyped T untyped tab τ.1) =
      encTyped T untyped tab (rtR T readers hreaders untyped hun act PT DT hunlo hS hcons lo P ρ τ).1 := by
  rw [rtR_val T readers hreaders untyped hun act PT DT hunlo hS hcons lo P hact1, rtAToks,
    listPerm_encTyped T untyped PT DT htab τ.1 τ.2,
    ← retypeAToks_encTyped lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate htab hlens τ.1 _ τ.2,
    selPerm_eq_letters T readers untyped hun]
  rfl

end Typed

end SymPlGH.Record.Direct
