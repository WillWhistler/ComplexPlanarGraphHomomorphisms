module

public import SymPlGH.Paper.Section14PlusC1CupDataPort
public import SymPlGH.Paper.Section14PlusLocalExpandP
public import SymPlGH.Paper.Section14PlusWrapLeafTable

/-!
# Programs of the data of the nodes read by the rows of the cups (Lemma 14.36)

The number of letters of the string of a cup (`cupLenP`, read off the lengths of the words of the program of the
expansion at the flattened node), the test of the two cuts of a closing (`cupCloseP`), the number of leaves of the
written-out local tensor in the port of a child (`portLeafP`, from the tokens of the table) and the number of leaves of
the written-out identity before a cup placed in an identity port (`placePortP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run andP andP_run)
open SymPlGH.Record.Direct.CoreProg (wordLens word_length wordLensProgram wordLensProgram_run mapWithProgram
  mapWithProgram_run inProgram inProgram_run entProgram entProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run minP minP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run addP addP_run subP subP_run
  leP leP_run)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit}
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)
  (lens : Program I (List ℕ) eI LNB)
  (legsP : Program I (List (Option (List Item × List Item))) eI LAccB)
  (tabP : Program I (List (TokParts P)) eI (LTB P))

/-! ## The number of letters of the string of a cup -/

/-- **The number of letters of the string of a cup**, as a program on `(x, p)`. -/
def cupLenP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB :=
  getDP (CP.flatAddr.comp ((programP (recP.comp (projectFirst eI NB))).fanout (projectSecond eI NB)))
    (lens.comp (projectFirst eI NB)) 0

theorem cupLenP_run (x : I) (p : ℕ) (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hp : p < (recP.run x).program.length) :
    (cupLenP CP recP lens).run (x, p) = (Cat.flatW ((recP.run x).program.word p)).length := by
  simp only [cupLenP, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    programP_run, CP.flatAddr_run, hl]
  rw [← word_length, Cat.word_flatAddr _ p hp]
  rfl

/-! ## The cuts of a closing -/

/-- **The test of the two cuts of a closing** `close a n p`, as a program on `(x, i)`. -/
def cupCloseP : Program (I × ℕ) Bool (prodBitEncoding eI NB) BB :=
  let E := getDP (projectSecond eI NB) (exprsP (recP.comp (projectFirst eI NB))) (.cup 0)
  let leg := envLP (legsP.comp (projectFirst eI NB)) E 0
  let ws := programP (recP.comp (projectFirst eI NB))
  let m : Program ((List Item × List Item) × (I × ℕ)) ℕ (prodBitEncoding LegsB (prodBitEncoding eI NB)) NB :=
    let w := getDP (numP (inProgram E) 2) (wordLensProgram.comp (inProgram ws)) 0
    addP w w
  (optionIsSome _).comp (obindProgram (placeItemsP ws (numP E 1) leg) ([], [])
    (placeItemsP (inProgram ws) m ((optionSome LegsB).comp (entProgram LegsB))))

theorem cupCloseP_run (x : I) (i : ℕ) {a n p : ℕ}
    (hE : (recP.run x).exprs[i]? = some (.close a n p))
    (hL : (legsP.run x).getD a none = (recP.run x).exprLegs K a) :
    (cupCloseP recP legsP).run (x, i) = (((recP.run x).exprLegs K a).bind fun la =>
      (splitItems (recP.run x).program n la.2).bind fun c =>
        (splitItems (recP.run x).program (2 * ((recP.run x).program.word p).length) c.2).map fun d => (c, d)).isSome := by
  have he : (recP.run x).exprs.getD i (.cup 0) = .close a n p := by
    simp only [List.getD_eq_getElem?_getD, hE, Option.getD_some]
  simp only [cupCloseP, Program.comp_run, optionIsSome_run, obindProgram_run, placeItemsP_run, envLP_run,
    projectFirst_run, programP_run, getDP_run, projectSecond_run, exprsP_run, numP_run, he, ENode.fields,
    List.getD_cons_zero, List.getD_cons_succ, hL, optionSome_run, entProgram_run, inProgram_run, addP_run,
    wordLensProgram_run, Option.bind_some]
  rw [← word_length, two_mul, ← Option.bind_assoc]
  cases ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program n la.2) with
  | none => rfl
  | some c => simp

/-! ## The leaves of a written-out local tensor in a port -/

section PortLeaves

variable {Z : Type} {eZ : BitEncoding Z} (lensZ : Program Z (List ℕ) eZ LNB)

/-- A part, the default of the programs. -/
def dfltSPiece : SPiece P := ⟨.local, none, [], []⟩

/-- **The leaves of a token of a symbolic local tensor in a port**, as a program. -/
def portTokLeavesP : Program (DTok P × Z) ℕ (prodBitEncoding (dtokBits P) eZ) NB :=
  let t := entProgram (eI := eZ) (dtokBits P)
  let tag := (projectFirst NB _).comp t
  let po := (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp t))
  let f := (injOutP _ SPiece.fields SPiece.fields_injective).comp ((optionGetD (spieceBits P) dfltSPiece).comp po)
  let kind := (projectFirst NB _).comp f
  let ex := (optionGetD compressBits (.identity (0, false))).comp ((projectFirst _ _).comp ((projectSecond NB _).comp f))
  let tg := (projectSecond swBits swBits).comp ((projectSecond _ _).comp ((projectSecond NB _).comp f))
  let lc := leafToksP ((cTokensP (S := P.R.signature)).comp ex)
  let half := (projectFirst NB NB).comp (naturalDivMod.comp ((sWLenP (inProgram lensZ) tg).fanout (natProgram 2)))
  let cup := ifProgram (isNatProgram half 0) (natProgram 1) (subP (addP half (addP half half)) (natProgram 2))
  let atom := ifProgram ((optionIsSome _).comp po) (ifProgram (isNatProgram kind 0) lc cup) (natProgram 0)
  let idl := sWLenP (inProgram lensZ) (getDP (natProgram 0) ((projectFirst _ _).comp ((projectSecond NB _).comp t)) [])
  ifProgram (isNatProgram tag 9) atom
    (ifProgram (isNatProgram tag 10) (ifProgram (isNatProgram idl 0) (natProgram 1) idl) (natProgram 0))

theorem cTokensP_run' (e : CExpr P.R.signature) : (cTokensP (S := P.R.signature)).run e = e.tokens := rfl

theorem portTokLeavesP_run (ws : WordProgram) (t : DTok P) (z : Z)
    (hl : lensZ.run z = wordLens (Cat.plusProgram ws)) :
    (portTokLeavesP lensZ).run (t, z) = portTokLeaves Cat ws t := by
  obtain ⟨tag, strs, po, loc, len⟩ := t
  have hw : ∀ (wP : Program (DTok P × Z) (List SItem) (prodBitEncoding (dtokBits P) eZ) swBits),
      (sWLenP (inProgram lensZ) wP).run ((tag, strs, po, loc, len), z) = sWLen Cat ws (wP.run ((tag, strs, po, loc, len), z)) :=
    fun wP => sWLenP_run ws _ wP _ (by rw [inProgram_run, hl])
  simp only [portTokLeavesP, portTokLeaves]
  simp only [ifProgram_run, isNatProgram_run, Program.comp_run, projectFirst_run, projectSecond_run,
    entProgram_run, hw, getDP_run, natProgram_run, optionIsSome_run, optionGetD_run, Program.fanout_run,
    naturalDivMod_run, subP_run, addP_run, leafToksP_run, decide_eq_true_eq]
  by_cases h9 : tag = 9
  · subst h9
    cases po with
    | none => simp
    | some a =>
        simp only [Option.isSome_some, ite_true]
        have e1 : ∀ w : DTok P × Z, ((injOutP _ SPiece.fields SPiece.fields_injective).comp
            ((optionGetD (spieceBits P) dfltSPiece).comp ((projectFirst (optionBitEncoding (spieceBits P))
              (prodBitEncoding (listBitEncoding compressBits) NB)).comp ((projectSecond (listBitEncoding swBits)
                (prodBitEncoding (optionBitEncoding (spieceBits P)) (prodBitEncoding (listBitEncoding compressBits) NB))).comp
                  ((projectSecond NB _).comp (entProgram (eI := eZ) (dtokBits P))))))).run w =
            (w.1.2.2.1.getD dfltSPiece).fields := fun _ => rfl
        simp only [e1, SPiece.fields, cTokensP_run', ← leafCount_eq_leafToks]
        by_cases hk : pieceKindCode a.kind = 0
        · simp [hk]
        · simp only [hk, cupLeaves, ite_false]
          by_cases h0 : sWLen Cat ws a.tgt / 2 = 0
          · simp [h0, hk]
          · simp [h0, hk]; omega
  · by_cases h10 : tag = 10
    · subst h10
      cases strs <;> simp <;> split_ifs <;> omega
    · simp [h9, h10]

/-- **The leaves of the written-out local tensor in a port, from its optional tokens**, as a program. -/
def portLeavesOfP (ts : Program Z (Option (List (DTok P))) eZ (optionBitEncoding (dtoksBits P))) : Program Z ℕ eZ NB :=
  ifProgram ((optionIsSome _).comp ts)
    (naturalListSum.comp (mapWithProgram ((optionGetD _ []).comp ts) (portTokLeavesP lensZ)))
    (natProgram 0)

theorem portLeavesOfP_run (ws : WordProgram)
    (ts : Program Z (Option (List (DTok P))) eZ (optionBitEncoding (dtoksBits P))) (z : Z)
    (hl : lensZ.run z = wordLens (Cat.plusProgram ws))
    {st : Option (STerm P)} {t : Option (Term Letter (Piece P))}
    (hts : ts.run z = st.map Term.stoks) (hr : SOptRel (TermRel (spellW Cat ws) (LocalRep Cat ws)) st t) :
    (portLeavesOfP lensZ ts).run z = (t.map fun t => leafCount (flatten Cat ws t)).getD 0 := by
  rcases optRel_cases hr with ⟨hs, ht⟩ | ⟨s', t', hs, ht, hst⟩
  · simp [portLeavesOfP, ifProgram_run, hts, hs, ht, optionIsSome_run, natProgram_run]
  · simp only [portLeavesOfP, ifProgram_run, Program.comp_run, optionIsSome_run, hts, hs, ht, Option.map_some,
      Option.isSome_some, ite_true, naturalListSum_run, mapWithProgram_run, optionGetD_run, Option.getD_some,
      portTokLeavesP_run lensZ ws _ _ hl, leafCount_flatten_rel Cat ws s' t' hst]

end PortLeaves

/-! ## The leaves of the local tensor in the port of a child, and of an identity before a placed cup -/

section Nodes

/-- **The number of leaves of the written-out local tensor in the port of the child `a` of the node `i`**, as a program
on `(x, (i, a))`. -/
def portLeafP : Program (I × (ℕ × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding NB NB)) NB :=
  portLeavesOfP (lens.comp (projectFirst eI _))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (getDP ((projectSecond NB NB).comp (projectSecond eI _))
      (tabP.comp (projectFirst eI (prodBitEncoding NB NB))) tokNone)))

theorem portLeafP_run (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    (x : I) (i : ℕ) {E : ENode} (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hr : KeyRefsS Cat K (recP.run x) leg cands (tabP.run x) i E) (a : ℕ) (ha : a ∈ E.refs) :
    (portLeafP lens tabP).run (x, (i, a)) = Record.portLeaves Cat K (recP.run x) leg cands i a := by
  obtain ⟨sa, hs, hsa⟩ := hr a ha
  rw [portLeafP, portLeavesOfP_run _ (recP.run x).program _ _ (by simp [hl]) (st := sa.port) _ hsa.2.2]
  · rfl
  · simp only [Program.comp_run, projectSecond_run, getDP_run, projectFirst_run, hs, SNodeParts.toks]

/-- **The number of leaves of the written-out identity before a cup placed in an identity port**, as a program on
`(x, i)` at a node `placeCup p a n`. -/
def placePortP : Program (I × ℕ) (Option ℕ) (prodBitEncoding eI NB) (optionBitEncoding NB) :=
  let xp := projectFirst eI NB
  let E := keyNodeAtP recP
  let ws := programP (recP.comp xp)
  let A := keyRefAtP recP tabP 1
  let l := keyLegAtP recP legsP 1
  let lz : Program ((List Item × List Item) × (I × ℕ)) (List ℕ) (prodBitEncoding LegsB (prodBitEncoding eI NB)) LNB :=
    inProgram (lens.comp xp)
  let m := sWLenP lz (portsP CP (inProgram ws) srcE)
  let ts := (projectSecond _ _).comp ((projectSecond _ _).comp (inProgram (eA := LegsB) A))
  let tl := (optionGetD (dtoksBits P) []).comp ts
  let hd := getDP (natProgram 0) tl ((0, [], none, [], 0) : DTok P)
  let ok := andP ((optionIsSome _).comp ts)
    (andP (isNatProgram (lengthProgram tl) 1) (isNatProgram ((projectFirst NB _).comp hd) 10))
  let w := getDP (natProgram 0) ((projectFirst _ _).comp ((projectSecond NB _).comp hd)) []
  let v := minP (sWLenP lz w) m
  obindProgram (placeItemsP ws (numP E 2) l) ([], [])
    (ifProgram ok ((optionSome NB).comp (ifProgram (isNatProgram v 0) (natProgram 1) v)) (constant _ _ none))

theorem placePortP_run (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
    (x : I) (i : ℕ) {p a n : ℕ} (he : (recP.run x).exprs[i]? = some (.placeCup p a n))
    (hl : lens.run x = wordLens (Cat.plusProgram (recP.run x).program))
    (hL : ∀ a, (legsP.run x).getD a none = (recP.run x).exprLegs K a)
    (hr : KeyRefsS Cat K (recP.run x) leg cands (tabP.run x) i (.placeCup p a n)) :
    (placePortP CP recP lens legsP tabP).run (x, i) = Record.placePortData' Cat K (recP.run x) leg cands i a n := by
  obtain ⟨sa, hs, hsa⟩ := hr a (by simp [ENode.refs])
  have hA : (keyRefAtP recP tabP 1).run (x, i) = sa.toks Cat (recP.run x).program := by
    rw [keyRefAtP_run _ _ _ _ he]; exact hs
  have hw : ∀ (y : (List Item × List Item) × (I × ℕ)) (wP : Program ((List Item × List Item) × (I × ℕ)) (List SItem)
      (prodBitEncoding LegsB (prodBitEncoding eI NB)) swBits), y.2.1 = x →
      (sWLenP (inProgram (lens.comp (projectFirst eI NB))) wP).run y = sWLen Cat (recP.run x).program (wP.run y) := by
    rintro ⟨c, z⟩ wP hy
    exact sWLenP_run _ _ wP _ (by simp only at hy; simp [inProgram_run, hy, hl])
  simp only [placePortP, obindProgram_run, placeItemsP_run, keyLegAtP_run _ _ _ _ he 1 hL, numP_run,
    keyNodeAtP_run _ _ _ he, Program.comp_run, projectFirst_run, programP_run, ENode.fields, List.getD_cons_succ,
    List.getD_cons_zero]
  unfold Record.placePortData'
  rcases hc : ((recP.run x).exprLegs K a).bind (fun la => splitItems (recP.run x).program n la.2) with _ | c
  · rfl
  · simp only [Option.bind_some]
    simp only [ifProgram_run, andP_run, Program.comp_run, optionIsSome_run, projectSecond_run, inProgram_run, hA,
      SNodeParts.toks, portsProgram_run, srcE, entProgram_run, projectFirst_run, optionGetD_run, lengthProgram_run,
      isNatProgram_run, getDP_run, natProgram_run, CoreProg.minP_run, optionSome_run, constant_run,
      hw (c, (x, i)) _ rfl, decide_eq_true_eq]
    generalize hP : (programP (recP.comp (projectFirst eI NB))).run (x, i) = ws'
    obtain rfl : ws' = (recP.run x).program := by rw [← hP]; rfl
    generalize hm : sWLen Cat (recP.run x).program (Cat.ports (recP.run x).program c.1) = m
    obtain rfl : m = (discLetters Cat (recP.run x).program c.1).length := by rw [← hm]; rfl
    rcases optRel_cases hsa.2.2 with ⟨h1, h2⟩ | ⟨s', t', h1, h2, hst⟩
    · simp [h1, h2]
    · rw [h1, h2]
      cases s' with
      | ident w' =>
          cases t' with
          | ident w =>
              simp only [TermRel] at hst
              subst hst
              simp only [Option.map_some, Option.isSome_some, Option.getD_some, Term.stoks, List.length_singleton]
              simp only [List.getD_cons_zero, decide_true, Bool.and_self, ite_true, flatten, leafCount_idPorts_max,
                length_leafPorts, sWLen, List.length_take, Option.some.injEq]
              generalize (spellW Cat (recP.run x).program w').length = A
              generalize (discLetters Cat (recP.run x).program c.1).length = B
              rcases Nat.lt_or_ge A B with h | h
              · simp [Nat.min_def, show A ≤ B by omega]; split_ifs <;> omega
              · simp [Nat.min_def]; split_ifs <;> omega
          | _ => exact hst.elim
      | atom sp =>
          cases t' with
          | atom _ => simp [Term.stoks]
          | _ => exact hst.elim
      | comp f g =>
          cases t' with
          | comp _ _ => simp [Term.stoks]
          | _ => exact hst.elim
      | tensor f g =>
          cases t' with
          | tensor _ _ => simp [Term.stoks]
          | _ => exact hst.elim

end Nodes

end SymPlGH.Paper.Section14Composite
