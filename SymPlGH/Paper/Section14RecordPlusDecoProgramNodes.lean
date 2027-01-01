module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramEvents
public import SymPlGH.Paper.Section14RecordPlusDecoProgramTemplates
public import SymPlGH.Even.Direct.Compile.CompileProgramWindowsFold

/-!
# The templates of the nodes that read no earlier node, as programs (Section 14.10)

A fixed tensor or map of the kit, a cup, an identity, a map `β` and a map `φ_ψ` are expanded without the earlier
nodes. Their words are read from the windows of the program (`windowsOf`) where they are short, and the maps of the
kit by its programs (`RecordKit.PlusPrograms`).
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC andP andP_run
  WInfo winfo WIB wIsB windowsOf windowsOf_getD)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run lengthProgram lengthProgram_run takeP takeP_run
  wordLens word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run isNatProgram isNatProgram_run notP notP_run leP leP_run)

/-- **The programs of a kit** that the expansion reads: the letter of a wire, the items of the source and target of the
map `β` of the string of a node, and the source of the map `φ_ψ` of a detached tree. -/
structure RecordKit.PlusPrograms (K : RecordKit) where
  wire : Program ℕ Letter NB PB
  wire_run : ∀ w, wire.run w = K.wire w
  trItems : Program (WordProgram × (ℕ × (ℕ × Bool))) (List Item × List Item)
    (prodBitEncoding programBits (prodBitEncoding NB (prodBitEncoding NB BB))) LegsB
  trItems_run : ∀ ws p w inv, trItems.run (ws, (p, (w, inv))) =
    (kitItems ws p (!inv) (K.transport (ws.word p) w inv).src, kitItems ws p inv (K.transport (ws.word p) w inv).tgt)
  detSrc : Program (RTree × (WordProgram × ℕ)) Word (prodBitEncoding rtreeBits (prodBitEncoding programBits NB)) WB
  detSrc_run : ∀ t ws w, detSrc.run (t, (ws, w)) = (K.detached t ws w).src

/-! ## Short words -/

/-- **The word of a list of nodes of the program, each cut after `b` letters.** -/
def legWordW (b : ℕ) (ws : WordProgram) (s : List ℕ) : Word := s.flatMap fun q => (ws.word q).take b

theorem legWordW_eq (b : ℕ) (ws : WordProgram) (s : List ℕ) (h : (legWord ws s).length ≤ b) :
    legWordW b ws s = legWord ws s := by
  unfold legWordW legWord
  apply List.flatMap_congr
  intro q hq
  apply List.take_of_length_le
  have : (ws.word q).length ≤ (s.flatMap ws.word).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
  unfold legWord at h
  omega

section Words

variable {Y : Type} {eY : BitEncoding Y} (b : ℕ) (wins : Program Y (List WInfo) eY wIsB)

/-- The word of a node of the program cut after `b` letters, from the windows. -/
def shortWordP (q : Program Y ℕ eY NB) : Program Y Word eY WB :=
  (projectFirst RB _).comp (getDP q wins (winfo b []))

theorem shortWordP_run (ws : Y → WordProgram) (q : Program Y ℕ eY NB) (y : Y)
    (hw : wins.run y = windowsOf b (ws y)) : (shortWordP b wins q).run y = ((ws y).word (q.run y)).take b := by
  simp only [shortWordP, Program.comp_run, getDP_run, projectFirst_run, hw]
  rw [windowsOf_getD]
  rfl

/-- The word of a list of nodes of the program, each cut after `b` letters, from the windows. -/
def legWordWP (s : Program Y (List ℕ) eY LNB) : Program Y Word eY WB :=
  flatMapWithProgram s (shortWordP b (inProgram wins) (entProgram NB))

theorem legWordWP_run (ws : Y → WordProgram) (s : Program Y (List ℕ) eY LNB) (y : Y)
    (hw : wins.run y = windowsOf b (ws y)) : (legWordWP b wins s).run y = legWordW b (ws y) (s.run y) := by
  unfold legWordWP legWordW
  rw [flatMapWithProgram_run]
  apply List.flatMap_congr
  intro q _
  exact shortWordP_run b (inProgram wins) (fun z => ws z.2) (entProgram NB) (q, y) hw

end Words

/-! ## Cups, identities and fixed tensors -/

section Fixed

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {Y : Type} {eY : BitEncoding Y}
  (ws : Program Y WordProgram eY programBits) (b : ℕ) (wins : Program Y (List WInfo) eY wIsB)
  (iP : Program Y ℕ eY NB) (e : Program Y ENode eY enodeBits)
  (legT : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) TB)

/-- The template of fixed tokens. -/
abbrev litTP {Z : Type} {eZ : BitEncoding Z} (t : Program Z (List CToken) eZ TB) : Program Z (Option (List Seg)) eZ TmB :=
  someSegsP (singleProgram (segInlP t))

/-- The template of a cup of a node of the program. -/
def cupTP : Program Y (Option (List Seg)) eY TmB := litTP (cupT (portP (flatAddrP CP ws (numP e 0)) false))

/-- The template of the identity on a node of the program. -/
def identTP : Program Y (Option (List Seg)) eY TmB := litTP (idT (portP (flatAddrP CP ws (numP e 0)) false))

/-- The word of a list of letters of the kit in the letters of the datum. -/
def flatWP {Z : Type} {eZ : BitEncoding Z} (u : Program Z Word eZ WB) : Program Z Word eZ WB :=
  flatMapWithProgram u (CP.wl.comp (entProgram PB))

@[simp] theorem flatWP_run {Z : Type} {eZ : BitEncoding Z} (u : Program Z Word eZ WB) (z : Z) :
    (flatWP CP u).run z = Cat.flatW (u.run z) := by
  simp [flatWP, PlusCatalogue.flatW, CP.wl_run]

/-- The first list of nodes of the fields of a node of the expressions. -/
abbrev srcNodesP : Program Y (List ℕ) eY LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp (enodeFieldsP e)))

/-- The second list of nodes of the fields of a node of the expressions. -/
abbrev tgtNodesP : Program Y (List ℕ) eY LNB :=
  (projectFirst LNB _).comp ((projectSecond LNB _).comp ((projectSecond LNB _).comp ((projectSecond NB _).comp
    (enodeFieldsP e))))

/-- **The template of a fixed tensor or map of the kit**, its words cut after `b` letters. -/
def fixedTP : Program Y (Option (List Seg)) eY TmB :=
  obindProgram (occAtTP CP ws (legAtP iP legT (Program.identity eY) (natProgram 0))
      (CP.fixed.comp ((numP e 0).fanout ((legWordWP b wins (srcNodesP e)).fanout (legWordWP b wins (tgtNodesP e)))))
      (flatWP CP (legWordWP b wins (srcNodesP e))) (flatWP CP (legWordWP b wins (tgtNodesP e)))) []
    (litTP (entProgram TB))

variable (legOf : Y → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))

theorem cupTP_run (y : Y) (p : ℕ) (he : e.run y = .cup p) :
    (cupTP CP ws e).run y =
      (Cat.nodePlus (ws.run y) (legOf y) K legs env (iP.run y) (e.run y)).map fun x => [Sum.inl x.tokens] := by
  simp [cupTP, he, ENode.fields, PlusCatalogue.nodePlus, CExpr.tokens]

theorem identTP_run (y : Y) (p : ℕ) (he : e.run y = .ident p) :
    (identTP CP ws e).run y =
      (Cat.nodePlus (ws.run y) (legOf y) K legs env (iP.run y) (e.run y)).map fun x => [Sum.inl x.tokens] := by
  simp [identTP, he, ENode.fields, PlusCatalogue.nodePlus, CExpr.tokens]

theorem fixedTP_run (y : Y) (hleg : ∀ i j o a, legT.run ((i, (j, (o, a))), y) = (legOf y i j o a).tokens)
    (hw : wins.run y = windowsOf b (ws.run y)) (t : ℕ) (sl gl : List ℕ)
    (he : e.run y = .fixed t sl gl ∨ e.run y = .fixedMap t sl gl)
    (hs : (legWord (ws.run y) sl).length ≤ b) (hg : (legWord (ws.run y) gl).length ≤ b) :
    (fixedTP CP ws b wins iP e legT).run y =
      (Cat.nodePlus (ws.run y) (legOf y) K legs env (iP.run y) (e.run y)).map fun x => [Sum.inl x.tokens] := by
  have hwU := legWordWP_run b wins (fun z => ws.run z) (srcNodesP e) y hw
  have hwV := legWordWP_run b wins (fun z => ws.run z) (tgtNodesP e) y hw
  have hfs : (e.run y).fields.2.2.1 = sl ∧ (e.run y).fields.2.2.2.1 = gl ∧ (e.run y).fields.2.1.getD 0 0 = t := by
    rcases he with he | he <;> simp [he, ENode.fields]
  have key : (Cat.nodePlus (ws.run y) (legOf y) K legs env (iP.run y) (e.run y)) =
      Cat.occSelAt (ws.run y) (legOf y) (iP.run y) 0 (Cat.fixed t (legWord (ws.run y) sl) (legWord (ws.run y) gl))
        (Cat.flatW (legWord (ws.run y) sl)) (Cat.flatW (legWord (ws.run y) gl)) := by
    rcases he with he | he <;> rw [he] <;> rfl
  rw [key]
  have h2 : (Cat.occSelAt (ws.run y) (legOf y) (iP.run y) 0 (Cat.fixed t (legWord (ws.run y) sl)
      (legWord (ws.run y) gl)) (Cat.flatW (legWord (ws.run y) sl)) (Cat.flatW (legWord (ws.run y) gl))).map
      (fun x => ([Sum.inl x.tokens] : List Seg)) = ((Cat.occSelAt (ws.run y) (legOf y) (iP.run y) 0
      (Cat.fixed t (legWord (ws.run y) sl)
      (legWord (ws.run y) gl)) (Cat.flatW (legWord (ws.run y) sl)) (Cat.flatW (legWord (ws.run y) gl))).map
        CExpr.tokens).map (fun tk => ([Sum.inl tk] : List Seg)) := by
    rw [Option.map_map]; rfl
  rw [h2, tokens_occSelAt]
  simp only [fixedTP, obindProgram_run, occAtTP_run, Program.comp_run, Program.fanout_run, numP_run, CP.fixed_run,
    flatWP_run, hwU, hwV, legAtP_run, hleg, Program.identity_run, natProgram_run, srcNodesP, tgtNodesP,
    enodeFieldsP_run, projectFirst_run, projectSecond_run, hfs, legWordW_eq b _ _ hs, legWordW_eq b _ _ hg]
  cases Cat.fixed t (legWord (ws.run y) sl) (legWord (ws.run y) gl) <;> simp

end Fixed

/-! ## The map `β` of the string of a node -/

section TransportT

/-- The genuine dual of a word. -/
def dualWordP {W : Type} {eW : BitEncoding W} (u : Program W Word eW WB) : Program W Word eW WB :=
  mapWithProgram (revProgram u) (dualPortP (entProgram PB))

@[simp] theorem dualWordP_run {W : Type} {eW : BitEncoding W} (u : Program W Word eW WB) (x : W) :
    (dualWordP u).run x = WordNode.dualWord (u.run x) := by
  simp [dualWordP, WordNode.dualWord]

/-- The address of the crossing node of a port with a letter. -/
def transAddrP {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {W : Type} {eW : BitEncoding W}
    (wsW : Program W WordProgram eW programBits) (q : Program W ℕ eW NB) (b : Bool) (a : Program W Letter eW PB)
    (after : Bool) : Program W ℕ eW NB :=
  addP (addP (addP (natMulProgram (natProgram 18) (addP (addP (emptyAddrP CP wsW) (natProgram 1)) (natProgram Cat.letters.length)))
    (natMulProgram (natProgram (4 * Cat.letters.length)) q)) (natProgram (2 * Cat.letters.length * b.toNat)))
    (addP (natMulProgram (natProgram 2) ((firstIndexFramedList PB).comp (a.fanout (constant eW WB Cat.letters))))
      (natProgram (!after).toNat))

@[simp] theorem transAddrP_run {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {W : Type}
    {eW : BitEncoding W} (wsW : Program W WordProgram eW programBits) (q : Program W ℕ eW NB) (b : Bool)
    (a : Program W Letter eW PB) (after : Bool) (x : W) :
    (transAddrP CP wsW q b a after).run x = Cat.transAddr (wsW.run x) (q.run x) b (a.run x) after := by
  simp [transAddrP, natProgram_run, PlusCatalogue.transAddr, PlusCatalogue.n1, PlusCatalogue.emptyAddr]
  ring

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  {Y : Type} {eY : BitEncoding Y} (ws : Program Y WordProgram eY programBits) (e : Program Y ENode eY enodeBits)

/-- The orientation of a map `β`. -/
abbrev invP : Program Y Bool eY BB := isNatProgram (numP e 2) 1

/-- The string of the letter of the wire of a map `β` in the letters of the datum. -/
abbrev wireWP : Program Y Word eY WB := CP.wl.comp (KP.wire.comp (numP e 1))

/-- The current of the wire of a map `β`, the first letter of its string. -/
abbrev wireMP : Program Y ℕ eY NB := (projectFirst NB BB).comp (getDP (natProgram 0) (wireWP CP KP e) (0, false))

/-- The current after a map `β`: the current of the wire past the string of the node (its dual string for the inverse). -/
abbrev wireNP (b : Bool) : Program Y ℕ eY NB :=
  CP.trNode.comp (ws.fanout ((numP e 0).fanout ((constant _ BB b).fanout (wireMP CP KP e))))

/-- The current of the transport past the string of a node, back across its dual from the current of the wire. -/
abbrev wireBP : Program Y ℕ eY NB :=
  CP.trNode.comp (ws.fanout ((numP e 0).fanout ((constant _ BB true).fanout (wireMP CP KP e))))

/-- The current of the transport of `wireBP` forward past the string of the node. -/
abbrev wireFP : Program Y ℕ eY NB :=
  CP.trNode.comp (ws.fanout ((numP e 0).fanout ((constant _ BB false).fanout (wireBP CP KP ws e))))

/-- **The template of a map `β`** of the string of a node past a wire: one transport table followed by the reader of
the transported current, with a cup and a cap of the string of the node for the inverse; at a wire of the dual current
of a bank, the inverse is the forward transport with its two current legs bent. -/
def transportTP : Program Y (Option (List Seg)) eY TmB :=
  let fp := flatAddrP CP ws (numP e 0)
  let M := wireMP CP KP e
  let tA (inv : Bool) (a : Program Y (ℕ × Bool) eY PB) (after : Bool) : Program Y (ℕ × Bool) eY PB :=
    portP (transAddrP CP ws fp inv a after) false
  let Mb := wireBP CP KP ws e
  ifProgram (isNatProgram (lengthProgram (wireWP CP KP e)) 1)
    (ifProgram (notP ((projectSecond NB BB).comp (getDP (natProgram 0) (wireWP CP KP e) (0, false))))
      (ifProgram (CP.bank.comp M) (ifProgram (invP e)
        (litTP (compT (tensT (cupT (portP fp false)) (tensT (idT (portP (leafAddrP CP ws (portP M false)) false))
            (idT (portP fp false))))
          (compT (tensT (idT (portP fp false)) (tensT (compT (tableT Cat.transLabel (tA true (portP M false) true)
              (tA true (portP (wireNP CP KP ws e true) false) false))
              (tensT (readT CP (portP (wireNP CP KP ws e true) false)) (idT (portP fp true))))
              (idT (portP fp false))))
            (tensT (idT (portP fp false)) (tensT (idT (portP (leafAddrP CP ws (portP (wireNP CP KP ws e true) false))
              false)) (capT (portP fp false)))))))
        (litTP (compT (tableT Cat.transLabel (tA false (portP M false) true)
          (tA false (portP (wireNP CP KP ws e false) false) false))
          (tensT (readT CP (portP (wireNP CP KP ws e false) false)) (idT (portP fp false)))))) (constant _ TmB none))
      (ifProgram (SymPlGH.Record.Direct.CompileProg.andP (invP e) (SymPlGH.Record.Direct.CompileProg.andP
          ((optionIsSome NB).comp (CP.inclusion.comp ((CP.side.comp (KP.wire.comp (numP e 1))).fanout
            (KP.wire.comp (numP e 1))))) (SymPlGH.Record.Direct.CompileProg.andP
          (CP.bank.comp Mb) (equal.comp ((wireFP CP KP ws e).fanout M)))))
        (litTP (compT (tensT (idT (portP (leafAddrP CP ws (portP M true)) false))
            (tensT (idT (portP fp false)) (cupT (portP (leafAddrP CP ws (portP Mb false)) false))))
          (compT (tensT (idT (portP (leafAddrP CP ws (portP M true)) false))
              (tensT (compT (tableT Cat.transLabel (tA false (portP Mb false) true) (tA false (portP M false) false))
                (tensT (readT CP (portP M false)) (idT (portP fp false))))
                (idT (portP (leafAddrP CP ws (portP Mb true)) false))))
            (tensT (capT (portP (leafAddrP CP ws (portP M false)) false))
              (tensT (idT (portP fp false)) (idT (portP (leafAddrP CP ws (portP Mb true)) false)))))))
        (constant _ TmB none)))
    (constant _ TmB none)

variable (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (iP : ℕ)
  (legs : ℕ → Option (List Item × List Item)) (env : ℕ → Option (CExpr P.R.signature))

theorem transportTP_run (y : Y) (p w : ℕ) (inv : Bool) (he : e.run y = .transport p w inv) :
    (transportTP CP KP ws e).run y =
      (Cat.nodePlus (ws.run y) leg K legs env iP (e.run y)).map fun x => [Sum.inl x.tokens] := by
  have hF : (e.run y).fields.2.1 = [p, w, inv.toNat] := by simp [he, ENode.fields]
  rw [he]
  simp only [PlusCatalogue.nodePlus]
  rcases hwl : Cat.wl (K.wire w) with _ | ⟨⟨M, bb⟩, _ | ⟨z, rest⟩⟩
  · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run]
  · cases bb
    · by_cases hbk : Cat.bank M
      · cases inv
        · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run,
            CP.trNode_run, CExpr.tokens, getDP_run, natProgram_run, PlusCatalogue.flatW, CP.bank_run, hbk]
        · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run,
            CP.trNode_run, CExpr.tokens, getDP_run, natProgram_run, PlusCatalogue.flatW, CP.bank_run, hbk]
      · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, getDP_run, natProgram_run,
          CP.bank_run, hbk]
    · by_cases hc : inv = true ∧ (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome ∧
          Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW ((ws.run y).word p))) M) ∧
          Cat.trW (Cat.flatW ((ws.run y).word p)) (Cat.trW (WordNode.dualWord (Cat.flatW ((ws.run y).word p))) M) = M
      · obtain ⟨rfl, hin, hbk, hrt⟩ := hc
        simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, CP.trNode_run,
          CExpr.tokens, getDP_run, natProgram_run, PlusCatalogue.flatW, CP.bank_run, hbk, equal_run,
          SymPlGH.Record.Direct.CompileProg.andP_run, CP.inclusion_run, CP.side_run, optionIsSome, hin]
      · by_cases h1 : inv = true
        · subst h1
          by_cases hin : (Cat.inclusion (Cat.side (K.wire w)) (K.wire w)).isSome = true
          · by_cases hbk : Cat.bank (Cat.trW (WordNode.dualWord (Cat.flatW ((ws.run y).word p))) M)
            · have hrt : ¬ Cat.trW (Cat.flatW ((ws.run y).word p))
                  (Cat.trW (WordNode.dualWord (Cat.flatW ((ws.run y).word p))) M) = M :=
                fun h => hc ⟨rfl, hin, hbk, h⟩
              simp only [PlusCatalogue.flatW] at hbk hrt
              simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, CP.trNode_run,
                getDP_run, natProgram_run, CP.bank_run, equal_run, SymPlGH.Record.Direct.CompileProg.andP_run,
                CP.inclusion_run, CP.side_run, optionIsSome, hin, hbk, hrt]
              exact fun hb hr => hc ⟨rfl, hin, hb, hr⟩
            · simp only [PlusCatalogue.flatW] at hbk
              simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, CP.trNode_run,
                getDP_run, natProgram_run, CP.bank_run, equal_run, SymPlGH.Record.Direct.CompileProg.andP_run,
                CP.inclusion_run, CP.side_run, optionIsSome, hin, hbk]
              exact fun hb hr => hc ⟨rfl, hin, hb, hr⟩
          · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, CP.trNode_run,
                getDP_run, natProgram_run, CP.bank_run, equal_run, SymPlGH.Record.Direct.CompileProg.andP_run,
                CP.inclusion_run, CP.side_run, optionIsSome, hin]
        · simp only [Bool.not_eq_true] at h1
          subst h1
          simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run, CP.trNode_run,
                getDP_run, natProgram_run, CP.bank_run, equal_run, SymPlGH.Record.Direct.CompileProg.andP_run,
                CP.inclusion_run, CP.side_run, optionIsSome]
  · simp [transportTP, ifProgram_run, hwl, numP_run, hF, KP.wire_run, CP.wl_run, constant_run]

end TransportT

/-! ## The map `φ_ψ` of a detached tree -/

section Detached

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {K : RecordKit} (KP : K.PlusPrograms)
  {Z : Type} {eZ : BitEncoding Z} {Y : Type} {eY : BitEncoding Y} (lift : Program Z Y eZ eY)
  (ws : Program Y WordProgram eY programBits) (iP : Program Y ℕ eY NB)
  (legT : Program ((ℕ × (ℕ × (ℕ × Letter))) × Y) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eY) TB)
  (tZ : Program Z RTree eZ rtreeBits) (mZ : Program Z Letter eZ PB)

/-- The pieces at the legs, read in a context `Z` of `Y`. -/
abbrev legTZ : Program ((ℕ × (ℕ × (ℕ × Letter))) × Z) (List CToken)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB PB))) eZ) TB :=
  legT.comp ((projectFirst _ eZ).fanout (lift.comp (projectSecond _ eZ)))

/-- **The map `φ_ψ` of a detached tree** of the side `s` on the wire `m`. -/
def detBodyP (s : Bool) : Program Z (Option (List CToken)) eZ OTB :=
  let wsZ := ws.comp lift
  let iZ := iP.comp lift
  obindProgram (occAtTP CP wsZ (legAtP iP legT lift (natProgram 0)) (CP.inclusion.comp ((constant _ BB s).fanout mZ))
      (CP.wl.comp mZ) (constant _ WB [Cat.colourLetter s true, Cat.colourLetter s false])) []
    (obindProgram (inProgram (occAtTP CP wsZ (legAtP iP legT lift (natProgram 1)) (constant _ _ ((Cat.eqOne s).map Fin.val))
        (constant _ WB []) (constant _ WB [Cat.colourLetter s false]))) []
      (obindProgram (inProgram (inProgram (asmEvsP (treeEvsP tZ) (natProgram 2) (evTokPs CP wsZ iZ (legTZ lift legT) s)))) ([], 0)
        (let lift3 := inProgram (inProgram (inProgram lift))
         obindProgram (occAtTP CP (ws.comp lift3) (legAtP iP legT lift3 ((projectSecond TB NB).comp (entProgram _)))
            (constant _ _ ((Cat.eqTwo s).map Fin.val)) (constant _ WB [Cat.colourLetter s true, Cat.colourLetter s false])
            (constant _ WB [])) []
          (obindProgram (inProgram (inProgram (inProgram (inProgram (itemsOfEvsP (treeEvsP tZ)))))) []
            (let wsW := inProgram (inProgram (inProgram (inProgram (inProgram wsZ))))
             let incl := inProgram (inProgram (inProgram (inProgram (entProgram TB))))
             let one := inProgram (inProgram (inProgram (entProgram TB)))
             let tm := (projectFirst TB NB).comp (inProgram (inProgram (entProgram _)))
             let two := inProgram (entProgram TB)
             let Yp := portsP CP wsW ((mapFramedList itemDualP).comp ((reverseFramedList itemBits).comp (entProgram ItemsB)))
             (optionSome TB).comp
              (compT incl (compT (tensT (idT (colourPortP CP wsW s true))
                  (tensT (compT one tm) (idT (colourPortP CP wsW s false))))
                (compT (tensT (idT (colourPortP CP wsW s true)) (crossLeftTP CP wsW s false Yp))
                  (tensT two (idPortsTP (emptyAddrP CP wsW) Yp))))))))))

variable (legOf : Y → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem detBodyP_run (s : Bool) (z : Z)
    (hleg : ∀ i j o a, legT.run ((i, (j, (o, a))), lift.run z) = (legOf (lift.run z) i j o a).tokens)
    (hb : Backward (ws.run (lift.run z))) :
    (detBodyP CP lift ws iP legT tZ mZ s).run z =
      (let y := lift.run z
       let W := ws.run y
       let i := iP.run y
       ((Cat.occAt W (legOf y) i 0 (Cat.inclusion s (mZ.run z)) (Cat.wl (mZ.run z))
          [Cat.colourLetter s true, Cat.colourLetter s false]).bind fun incl =>
        (Cat.occAt W (legOf y) i 1 (Cat.eqOne s) [] [Cat.colourLetter s false]).bind fun one =>
          (Cat.treeMap W (legOf y) i s (tZ.run z) 2).bind fun tm =>
            (Cat.occAt W (legOf y) i tm.2 (Cat.eqTwo s) [Cat.colourLetter s true, Cat.colourLetter s false] []).bind
              fun two => (tZ.run z).items.map fun l =>
              let Y := Cat.ports W (dualItems l)
              CExpr.comp incl
                (.comp (.tensor (.identity (Cat.colourPort W s true))
                    (.tensor (.comp one tm.1) (.identity (Cat.colourPort W s false))))
                  (.comp (.tensor (.identity (Cat.colourPort W s true)) (Cat.crossLeft W s false Y))
                    (.tensor two (Cat.idPorts W Y))))).map CExpr.tokens) := by
  dsimp only
  set y := lift.run z
  set W := ws.run y
  set i := iP.run y
  have hleg2 : ∀ i' j o a, legT.run ((i', (j, (o, a))), lift.run z) = (legOf y i' j o a).tokens := hleg
  have hT := treeMap_eq_asm Cat W (legOf y) i s (tZ.run z) 2
  have hI := items_eq_evs (tZ.run z)
  have hE : (asmEvsP (treeEvsP tZ) (natProgram 2) (evTokPs CP (ws.comp lift) (iP.comp lift) (legTZ lift legT) s)).run z
      = Cat.asmEvs W (legOf y) i s 2 (treeEvs (tZ.run z)) := by
    rw [asmEvsP_evTokPs_run CP (ws.comp lift) (iP.comp lift) (legTZ lift legT) s (fun z' => legOf (lift.run z'))
      (treeEvsP tZ) (natProgram 2) z (fun i j o a => by simpa [legTZ] using hleg2 i j o a) hb]
    simp only [natProgram_run, treeEvsP_run]
    rfl
  have h1 := tokens_occAt Cat W (legOf y) i 0 (Cat.inclusion s (mZ.run z)) (Cat.wl (mZ.run z))
    [Cat.colourLetter s true, Cat.colourLetter s false]
  have h2 := tokens_occAt Cat W (legOf y) i 1 (Cat.eqOne s) [] [Cat.colourLetter s false]
  cases hi : Cat.inclusion s (mZ.run z) with
  | none => simp [detBodyP, CP.inclusion_run, hi, PlusCatalogue.occAt]
  | some ki =>
      cases ho : Cat.eqOne s with
      | none => simp [detBodyP, CP.inclusion_run, hi, ho, PlusCatalogue.occAt]
      | some ko =>
          cases htm : Cat.treeMap W (legOf y) i s (tZ.run z) 2 with
          | none =>
              rw [htm] at hT
              simp [detBodyP, CP.inclusion_run, hi, ho, PlusCatalogue.occAt, hE, ← hT]
          | some tm =>
              rw [htm] at hT
              cases htw : Cat.eqTwo s with
              | none => simp [detBodyP, CP.inclusion_run, hi, ho, htw, PlusCatalogue.occAt, hE, ← hT, constant_run]
              | some kt =>
                cases hit : (tZ.run z).items with
                | none =>
                    rw [hit] at hI
                    simp [detBodyP, CP.inclusion_run, hi, ho, htw, PlusCatalogue.occAt, hE, ← hT, ← hI, constant_run]
                | some l =>
                    rw [hit] at hI
                    have hd : itemDualP.run = Item.dual := funext itemDualP_run
                    simp [detBodyP, CP.inclusion_run, hi, ho, htw, PlusCatalogue.occAt, hE, ← hT, ← hI, CP.wl_run,
                      hleg2, tokens_wrapOcc, CExpr.tokens, tokens_crossLeft, tokens_idPorts, constant_run, hd,
                      dualItems]
                    all_goals rfl

end Detached

end SymPlGH.Paper.Section14Record
