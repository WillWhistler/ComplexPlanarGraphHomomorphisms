module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramCross
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTreeProg
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# The local tensors of the expansion as programs (Section 14.10)

The crossings of a colour letter with a list of ports (`crossLeftTP`, `crossRightTP`), a local tensor with the
pieces at its legs (`readsAtTP`, `wrapOccTP`, `occAtTP`), and the tokens of the events of a detached tree
(`evToksP`, `expandEvsP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {X : Type} {eX : BitEncoding X}
  (ws : Program X WordProgram eX programBits)

/-! ## Crossings with a list of ports -/

/-- **The crossing of a colour letter with a list of ports from its right.** -/
def crossLeftTP (s c : Bool) (ps : Program X (List (ℕ × Bool)) eX RB) : Program X (List CToken) eX TB :=
  nestP (appP (appP (idPortsTP (inProgram (emptyAddrP CP ws)) (revProgram ((projectSecond PB RB).comp (entProgram _))))
      (crossLeft1TP CP (inProgram ws) ((projectFirst PB RB).comp (entProgram _)) s c)) (constant _ TB [tensTok]))
    (consP (tokOn 3 (entProgram PB)) (constant _ TB [tensTok, compTok])) (idT (colourPortP CP ws s c)) (revProgram ps)

@[simp] theorem crossLeftTP_run (s c : Bool) (ps : Program X (List (ℕ × Bool)) eX RB) (x : X) :
    (crossLeftTP CP ws s c ps).run x = Cat.crossLeftT (ws.run x) s c (ps.run x) := by
  rw [crossLeftTP, nestP_run]
  simp [PlusCatalogue.crossLeftT, PlusCatalogue.crossLeftRevT, constant_run]

/-- **The crossing of a colour letter with a list of ports from its left.** -/
def crossRightTP (s c : Bool) (ps : Program X (List (ℕ × Bool)) eX RB) : Program X (List CToken) eX TB :=
  nestP (appP (crossRight1TP CP (inProgram ws) ((projectFirst PB RB).comp (entProgram _)) s c)
      (appP (idPortsTP (inProgram (emptyAddrP CP ws)) ((projectSecond PB RB).comp (entProgram _)))
        (consP (tokC tensTok) (singleProgram (tokOn 3 ((projectFirst PB RB).comp (entProgram _)))))))
    (constant _ TB [tensTok, compTok]) (idT (colourPortP CP ws s c)) ps

@[simp] theorem crossRightTP_run (s c : Bool) (ps : Program X (List (ℕ × Bool)) eX RB) (x : X) :
    (crossRightTP CP ws s c ps).run x = Cat.crossRightT (ws.run x) s c (ps.run x) := by
  rw [crossRightTP, nestP_run]
  simp [PlusCatalogue.crossRightT, constant_run]

/-! ## Local tensors with the pieces at their legs -/

theorem range_zip_eq_mapIdx {α : Type} (l : List α) : (List.range l.length).zip l = l.mapIdx fun k a => (k, a) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp

variable (lt : Program ((ℕ × Letter) × X) (List CToken) (prodBitEncoding (prodBitEncoding NB PB) eX) TB)

/-- **The pieces at the legs of a word**, from the leg `offset` on, the piece at a leg by `lt`. -/
def readsAtTP (offset : Program X ℕ eX NB) (u : Program X Word eX WB) : Program X (List CToken) eX TB :=
  appP (flatMapWithProgram (enumProgram u) (lt.comp (((addP (inProgram offset) ((projectFirst NB PB).comp (entProgram _))).fanout
      ((projectSecond NB PB).comp (entProgram _))).fanout (projectSecond _ eX))))
    (consP (tokOn 3 (portP (emptyAddrP CP ws) false)) (mapWithProgram u (tokC tensTok)))

@[simp] theorem readsAtTP_run (offset : Program X ℕ eX NB) (u : Program X Word eX WB) (x : X) :
    (readsAtTP CP ws lt offset u).run x =
      readsAtT (fun o a => lt.run ((o, a), x)) (Cat.emptyAddr (ws.run x)) (offset.run x) (u.run x) := by
  simp [readsAtTP, readsAtT, range_zip_eq_mapIdx, List.flatMap_map, List.map_const', Function.comp_def,
    List.mapIdx_eq_zipIdx_map]

/-- **A local tensor with the pieces at its legs.** -/
def wrapOccTP (k : Program X ℕ eX NB) (u v : Program X Word eX WB) : Program X (List CToken) eX TB :=
  appP (readsAtTP CP ws lt (natProgram 0) u) (consP ((constant eX NB 0).fanout (k.fanout (constant eX _ ((0, false), (0, false)))))
    (appP (readsAtTP CP ws lt (lengthProgram u) v) (constant eX TB [compTok, compTok])))

@[simp] theorem wrapOccTP_run (k : Program X ℕ eX NB) (u v : Program X Word eX WB) (x : X) :
    (wrapOccTP CP ws lt k u v).run x =
      wrapOccT (fun o a => lt.run ((o, a), x)) (Cat.emptyAddr (ws.run x)) (k.run x) (u.run x) (v.run x) := by
  simp [wrapOccTP, wrapOccT, natProgram_run, constant_run]

/-- **A local tensor of the catalogue, if it has it**, with the pieces at its legs. -/
def occAtTP (k : Program X (Option ℕ) eX (optionBitEncoding NB)) (u v : Program X Word eX WB) :
    Program X (Option (List CToken)) eX OTB :=
  obindProgram k 0 ((optionSome TB).comp (wrapOccTP CP (inProgram ws) (lt.comp (((projectFirst (prodBitEncoding NB PB) _)).fanout
    ((projectSecond NB eX).comp (projectSecond (prodBitEncoding NB PB) _))))
    (entProgram NB) (inProgram u) (inProgram v)))

@[simp] theorem occAtTP_run (k : Program X (Option ℕ) eX (optionBitEncoding NB)) (u v : Program X Word eX WB) (x : X) :
    (occAtTP CP ws lt k u v).run x = (k.run x).map fun kk =>
      wrapOccT (fun o a => lt.run ((o, a), x)) (Cat.emptyAddr (ws.run x)) kk (u.run x) (v.run x) := by
  simp [occAtTP]
  cases k.run x <;> rfl

/-! ## The absorbed crossings of a listed readout -/

theorem readoutSplit_eq (ws : WordProgram) (p : ℕ) :
    readoutSplit ws p =
      if (SymPlGH.Record.Direct.wordNodeCode (ws.getD p .empty)).1 = 3 ∧
          (SymPlGH.Record.Direct.wordNodeCode (ws.getD (SymPlGH.Record.Direct.wordNodeCode (ws.getD p .empty)).2.1 .empty)).1 = 3 then
        some ((SymPlGH.Record.Direct.wordNodeCode (ws.getD p .empty)).2.2,
          (SymPlGH.Record.Direct.wordNodeCode (ws.getD (SymPlGH.Record.Direct.wordNodeCode (ws.getD p .empty)).2.1 .empty)).2.2)
      else none := by
  unfold readoutSplit
  cases h : ws.getD p .empty with
  | cat l x =>
      simp only [SymPlGH.Record.Direct.wordNodeCode]
      cases h2 : ws.getD l .empty with
      | cat a z => simp [SymPlGH.Record.Direct.wordNodeCode]
      | empty => simp [SymPlGH.Record.Direct.wordNodeCode]
      | letter a o => cases o <;> simp [SymPlGH.Record.Direct.wordNodeCode]
      | dual a => simp [SymPlGH.Record.Direct.wordNodeCode]
  | empty => simp [SymPlGH.Record.Direct.wordNodeCode]
  | letter a o => cases o <;> simp [SymPlGH.Record.Direct.wordNodeCode]
  | dual a => simp [SymPlGH.Record.Direct.wordNodeCode]

/-- One step of the absorbed crossings: the node `X` of the next crossing and the readout inside it. -/
def chainStep (st : Option (ℕ × List ℕ)) (ws : WordProgram) : Option (ℕ × List ℕ) :=
  st.bind fun pxs => (readoutSplit ws pxs.1).map fun xz => (xz.2, pxs.2 ++ [xz.1])

theorem foldl_chainStep_none (ws : WordProgram) : ∀ d : ℕ, (List.replicate d ws).foldl chainStep none = none
  | 0 => rfl
  | d + 1 => by rw [List.replicate_succ, List.foldl_cons]; exact foldl_chainStep_none ws d

/-- **The fold of the steps is the chain of absorbed crossings.** -/
theorem foldl_chainStep (ws : WordProgram) : ∀ (d p : ℕ) (xs : List ℕ),
    ((List.replicate d ws).foldl chainStep (some (p, xs))).map Prod.snd = (readoutChain ws d p).map (xs ++ ·)
  | 0, p, xs => by simp [readoutChain]
  | d + 1, p, xs => by
      rw [List.replicate_succ, List.foldl_cons, readoutChain]
      cases h : readoutSplit ws p with
      | none => simp [chainStep, h, foldl_chainStep_none]
      | some xz =>
          simp only [chainStep, Option.bind_some, h, Option.map_some]
          rw [foldl_chainStep ws d xz.2 (xs ++ [xz.1])]
          simp [Option.map_map, Function.comp_def]

/-- **A chain of absorbed crossings is shorter than the program** when the program refers backwards. -/
theorem readoutChain_le (ws : WordProgram) (hb : Backward ws) : ∀ (d p : ℕ),
    readoutChain ws d p ≠ none → d ≤ p ∧ (0 < d → p < ws.length)
  | 0, p, _ => ⟨Nat.zero_le _, fun h => absurd h (lt_irrefl 0)⟩
  | d + 1, p, h => by
      rw [readoutChain] at h
      cases hs : readoutSplit ws p with
      | none => rw [hs] at h; simp at h
      | some xz =>
          rw [hs] at h
          have hc : readoutChain ws d xz.2 ≠ none := by
            intro hn; simp [hn] at h
          obtain ⟨ih1, -⟩ := readoutChain_le ws hb d xz.2 hc
          unfold readoutSplit at hs
          by_cases hp : p < ws.length
          · have hget : ws.getD p .empty = ws[p] := by simp [List.getD_eq_getElem?_getD, hp]
            rw [hget] at hs
            have hbp := hb p hp
            revert hs hbp
            cases ws[p] with
            | cat l x =>
                intro hs hbp
                obtain ⟨hl, -⟩ := hbp
                have hl' : l < ws.length := by omega
                have hget2 : ws.getD l .empty = ws[l] := by simp [List.getD_eq_getElem?_getD, hl']
                simp only [hget2] at hs
                have hbl := hb l hl'
                revert hs hbl
                cases ws[l] with
                | cat a z =>
                    intro hs hbl
                    simp only [Option.some.injEq] at hs
                    subst hs
                    obtain ⟨-, hz⟩ := hbl
                    exact ⟨by omega, fun _ => hp⟩
                | _ => intro hs; simp at hs
            | _ => intro hs; simp at hs
          · have hget : ws.getD p .empty = .empty := by simp [List.getD_eq_getElem?_getD, hp]
            rw [hget] at hs
            simp at hs

theorem lsize_getD_elem_le {α : Type} (e : BitEncoding α) (l : List α) (i : ℕ) (d : α) :
    e.size (l.getD i d) ≤ (listBitEncoding e).size l + e.size d := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
      rw [listBitEncoding_size_cons']
      cases i with
      | zero => simp; omega
      | succ i => have := ih i; simp only [List.getD_cons_succ]; omega

theorem wordNodeBits_size (n : WordNode ℕ ℕ) : wordNodeBits.size n =
    2 * NB.size (SymPlGH.Record.Direct.wordNodeCode n).1 + 1 + (2 * NB.size (SymPlGH.Record.Direct.wordNodeCode n).2.1 + 1 + NB.size (SymPlGH.Record.Direct.wordNodeCode n).2.2) := by
  show (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size (SymPlGH.Record.Direct.wordNodeCode n) = _
  rw [prodBitEncoding_size, prodBitEncoding_size]

/-- The state of the chain of absorbed crossings. -/
abbrev ChB : BitEncoding (Option (ℕ × List ℕ)) := optionBitEncoding (prodBitEncoding NB LNB)

/-- **The split of a readout node**, as a program. -/
def splitRP {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (p : Program Y ℕ eY NB) :
    Program Y (Option (ℕ × ℕ)) eY (optionBitEncoding (prodBitEncoding NB NB)) :=
  let c1 := SymPlGH.Record.Direct.CompileProg.wordNodeCodeProgram.comp (getDP p wsP .empty)
  let c2 := SymPlGH.Record.Direct.CompileProg.wordNodeCodeProgram.comp
    (getDP ((projectFirst NB NB).comp ((projectSecond NB _).comp c1)) wsP .empty)
  ifProgram (andP (isNatProgram ((projectFirst NB _).comp c1) 3) (isNatProgram ((projectFirst NB _).comp c2) 3))
    ((optionSome _).comp (((projectSecond NB NB).comp ((projectSecond NB _).comp c1)).fanout
      ((projectSecond NB NB).comp ((projectSecond NB _).comp c2))))
    (constant eY _ none)

@[simp] theorem splitRP_run {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits)
    (p : Program Y ℕ eY NB) (y : Y) : (splitRP wsP p).run y = readoutSplit (wsP.run y) (p.run y) := by
  rw [readoutSplit_eq]
  simp only [splitRP, ifProgram_run, andP_run, isNatProgram_run, Program.comp_run, getDP_run,
    SymPlGH.Record.Direct.CompileProg.wordNodeCodeProgram_run, projectFirst_run, projectSecond_run]
  split_ifs <;> simp_all [constant_run]

/-- **One step of the chain**, as a program on the state and a copy of the program. -/
def chainStepProgram : Program (Option (ℕ × List ℕ) × WordProgram) (Option (ℕ × List ℕ)) (prodBitEncoding ChB programBits)
    ChB :=
  obindProgram (projectFirst ChB programBits) (0, [])
    (obindProgram (splitRP (inProgram (projectSecond ChB programBits)) ((projectFirst NB LNB).comp (entProgram _))) (0, 0)
      ((optionSome _).comp (((projectSecond NB NB).comp (entProgram _)).fanout
        (appP ((projectSecond NB LNB).comp (inProgram (entProgram _))) (singleProgram ((projectFirst NB NB).comp (entProgram _)))))))

@[simp] theorem chainStepProgram_run (st : Option (ℕ × List ℕ)) (w : WordProgram) :
    chainStepProgram.run (st, w) = chainStep st w := by
  cases st <;> simp [chainStepProgram, chainStep]
  cases readoutSplit w _ <;> rfl

theorem sz_prog (w : WordProgram) : programBits.size w = (listBitEncoding wordNodeBits).size w := rfl

theorem chainStep_size (st : Option (ℕ × List ℕ)) (w : WordProgram) :
    ChB.size (chainStep st w) ≤ ChB.size st + 8 * programBits.size w + 8 * wordNodeBits.size .empty + 8 := by
  cases st with
  | none => simp [chainStep]
  | some pxs =>
      obtain ⟨p, xs⟩ := pxs
      simp only [chainStep, Option.bind_some]
      rw [readoutSplit_eq]
      split_ifs with h
      · have e1 := lsize_getD_elem_le wordNodeBits w p .empty
        have e2 := lsize_getD_elem_le wordNodeBits w (SymPlGH.Record.Direct.wordNodeCode (w.getD p .empty)).2.1 .empty
        rw [wordNodeBits_size] at e1 e2
        simp only [Option.bind_some, Option.map_some, optionBitEncoding_size_some, prodBitEncoding_size, lsize_snoc]
        simp only [sz_NB, sz_LNB, sz_prog] at *
        omega
      · simp

/-- **The chain of absorbed crossings**, as a program: `d` steps when `d` is at most the length of the program. -/
def readoutChainP (d p : Program X ℕ eX NB) : Program X (Option (List ℕ)) eX (optionBitEncoding LNB) :=
  ifProgram (leP d (lengthProgram ws))
    ((mapOptionProgram (projectSecond NB LNB) (0, [])).comp
      ((linFold ChB programBits chainStepProgram 8 (8 * wordNodeBits.size .empty + 8)
        (fun st w => by rw [chainStepProgram_run]; exact chainStep_size st w)).comp
        (((optionSome _).comp (p.fanout (constant eX LNB []))).fanout
          (mapWithProgram ((framedPrefixRange wordNodeBits).comp (d.fanout ws)) (inProgram ws)))))
    (constant eX _ none)

theorem readoutChainP_run (d p : Program X ℕ eX NB) (x : X) (hb : Backward (ws.run x)) :
    (readoutChainP ws d p).run x = readoutChain (ws.run x) (d.run x) (p.run x) := by
  have hrun : (fun s y => chainStepProgram.run (s, y)) = chainStep := by funext s y; simp
  unfold readoutChainP
  rw [ifProgram_run]
  simp only [leP_run, lengthProgram_run]
  by_cases hd : d.run x ≤ (ws.run x).length
  · rw [if_pos (by simpa using hd)]
    simp only [Program.comp_run, Program.fanout_run, optionSome_run, constant_run, linFold_run, hrun,
      mapWithProgram_run, framedPrefixRange_run, inProgram_run, mapOptionProgram_run]
    have hl : (List.map (fun _ => ws.run x) (List.range (min (d.run x) (ws.run x).length))) =
        List.replicate (d.run x) (ws.run x) := by
      rw [Nat.min_eq_left hd, List.map_const', List.length_range]
    rw [hl]
    have := foldl_chainStep (ws.run x) (d.run x) (p.run x) []
    simp only [List.nil_append, Option.map_id'] at this
    have hps : (projectSecond NB LNB).run = Prod.snd := rfl
    rw [hps]
    exact this
  · rw [if_neg (by simpa using hd)]
    simp only [constant_run]
    by_contra hne
    obtain ⟨h1, h2⟩ := readoutChain_le (ws.run x) hb (d.run x) (p.run x) (Ne.symm hne)
    have h3 := h2 (by omega)
    omega

/-! ## The tokens of the events of a detached tree -/

theorem expandEvs_eq (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    (i : ℕ) (s : Bool) : ∀ (j : ℕ) (evs : List Ev),
    Cat.expandEvs ws leg i s j evs =
      if (evs.mapIdx fun m e => Cat.evToks ws leg i s (j + ((evs.take m).map evCost).sum) e).all Option.isSome then
        some ((evs.mapIdx fun m e => Cat.evToks ws leg i s (j + ((evs.take m).map evCost).sum) e).flatMap
          (fun o => o.getD []), j + (evs.map evCost).sum)
      else none
  | j, [] => by simp [PlusCatalogue.expandEvs]
  | j, e :: es => by
      rw [PlusCatalogue.expandEvs, expandEvs_eq Cat ws leg i s (j + evCost e) es, List.mapIdx_cons]
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.take_succ_cons, List.map_cons,
        List.sum_cons, List.all_cons, List.flatMap_cons, List.map_take]
      have hidx : (es.mapIdx fun m e' => Cat.evToks ws leg i s (j + (evCost e + ((es.map evCost).take m).sum)) e') =
          (es.mapIdx fun m e' => Cat.evToks ws leg i s (j + evCost e + ((es.map evCost).take m).sum) e') := by
        congr 1; funext m e'; rw [Nat.add_assoc]
      rw [hidx]
      cases Cat.evToks ws leg i s j e with
      | none => simp
      | some t =>
          by_cases h : (es.mapIdx fun m e' => Cat.evToks ws leg i s (j + evCost e + ((es.map evCost).take m).sum)
            e').all Option.isSome
          · simp only [Nat.add_assoc] at h ⊢; simp [h]
          · simp only [Nat.add_assoc] at h ⊢; simp [h]

/-- The local tensors of an event, as a program. -/
def evCostOneP : Program Ev ℕ evBits NB :=
  let f := (injOutP evFieldsBits Ev.fields Ev.fields_injective).comp (Program.identity evBits)
  ifProgram (isNatProgram ((projectFirst NB _).comp f) 1) (natProgram 1)
    (ifProgram (isNatProgram ((projectFirst NB _).comp f) 2)
      (addP ((projectSecond NB NB).comp ((projectSecond NB _).comp ((projectSecond TB _).comp
        ((projectSecond NB _).comp f)))) (natProgram 1)) (natProgram 0))

@[simp] theorem evCostOneP_run (e : Ev) : evCostOneP.run e = evCost e := by
  have hf : ∀ e, ((injOutP evFieldsBits Ev.fields Ev.fields_injective).comp (Program.identity evBits)).run e =
      e.fields := fun _ => rfl
  cases e <;> simp [evCostOneP, ifProgram_run, hf, Ev.fields, evCost, natProgram_run]

section Expand

variable {Y : Type} {eY : BitEncoding Y}

/-- **The tokens of a list of events** from the counter `j0`, the tokens of an event at its counter by `tok`. -/
def expandEvsP (evs : Program Y (List Ev) eY evsB) (j0 : Program Y ℕ eY NB)
    (tok : Program ((ℕ × Ev) × Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB) :
    Program Y (Option (List CToken × ℕ)) eY (optionBitEncoding (prodBitEncoding TB NB)) :=
  let ts := mapWithProgram (enumProgram evs) (tok.comp (((addP (inProgram j0) (naturalListSum.comp ((mapFramedList evCostOneP).comp
    (takeP ((projectFirst NB evBits).comp (entProgram _)) (inProgram evs))))).fanout ((projectSecond NB evBits).comp (entProgram _))).fanout
      (projectSecond _ eY)))
  ifProgram (allBoolFramedListProgram.comp ((mapFramedList (optionIsSome TB)).comp ts))
    ((optionSome _).comp (((flattenFramedList _).comp ((mapFramedList (optionGetD TB [])).comp ts)).fanout
      (addP j0 (naturalListSum.comp ((mapFramedList evCostOneP).comp evs)))))
    (constant eY _ none)

theorem expandEvsP_run (evs : Program Y (List Ev) eY evsB) (j0 : Program Y ℕ eY NB)
    (tok : Program ((ℕ × Ev) × Y) (Option (List CToken)) (prodBitEncoding (prodBitEncoding NB evBits) eY) OTB)
    (F : ℕ → Ev → Option (List CToken)) (y : Y) (hF : ∀ c e, tok.run ((c, e), y) = F c e) :
    (expandEvsP evs j0 tok).run y =
      if ((evs.run y).mapIdx fun m e => F (j0.run y + (((evs.run y).take m).map evCost).sum) e).all Option.isSome then
        some (((evs.run y).mapIdx fun m e => F (j0.run y + (((evs.run y).take m).map evCost).sum) e).flatMap
          (fun o => o.getD []), j0.run y + ((evs.run y).map evCost).sum)
      else none := by
  have hc : evCostOneP.run = evCost := funext evCostOneP_run
  unfold expandEvsP
  rw [ifProgram_run]
  simp only [Program.comp_run, allBoolFramedListProgram_run, mapFramedList_run, mapWithProgram_run, enumProgram_run,
    Program.fanout_run, addP_run, inProgram_run, naturalListSum_run, takeP_run, entProgram_run, projectFirst_run,
    projectSecond_run, hF, hc, optionIsSome_run, optionGetD_run, flattenFramedList_run, optionSome_run,
    constant_run, List.map_map, foldl_and_true, List.mapIdx_eq_zipIdx_map]
  simp only [List.map_take, List.all_map, Function.comp_def, id_eq, List.flatMap, optionIsSome_run,
    optionGetD_run, List.map_map]

end Expand

end SymPlGH.Paper.Section14Record
