module

public import SymPlGH.Paper.Section14RecordPlusEntryPublicCoords
public import SymPlGH.Paper.Section14RecordPlusEntryTurnFit
public import SymPlGH.Paper.Section14DecorationsConcrete
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpOKConcrete

/-!
# The turn coordinates of `D⁺` along chains at the records of the run (Section 14.10, Lemma 14.47;
Lemmas 14.37, 14.47)

A word node whose letter (the first letter of the target of a table, the letter of a bend) is no colour letter is no
leaf of its own on a colour run (`Record.not_colourHead_table`, `Record.not_colourHead_bend`, and a read bend on a
flattened node never is, `Record.not_colourHead_flat`).

At the matrix of an even datum, at every closed record of the run of Lemma 14.23, every turn coordinate of the
expansion `D⁺` carried by a letter at a word node that is no leaf of its own on a colour run is reached from the reader
of the start variable of the label of its datum by a chain of letters whose transport follows the value of the
coordinate at the names (`publicCoord_concrete`; in the form of `chains_of_coords`, `publicHcoord_concrete`), with
no further premise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Heads

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **A read bend on a flattened node is no leaf of its own on a colour run.** -/
theorem Record.not_colourHead_flat {e : ℕ × ℕ × CExpr P.R.signature} {q : ℕ × Bool}
    (hq : e.2.2 = .cup q ∨ e.2.2 = .cap q) (hfl : isLitNode (Cat.plusProgram r.program) q.1 = false) :
    ¬ Record.ColourHead Cat K r e := by
  rintro ⟨h, -⟩
  rw [h q hq] at hfl
  cases hfl

/-- **A table whose new letter is no colour letter is no leaf of its own on a colour run.** -/
theorem Record.not_colourHead_table (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hcov : r.Covered Cat K) {off o l : ℕ} {s t : ℕ × Bool}
    (he : (off, o, CExpr.table l s t) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {A : Letter}
    (hA : (portWordAt (Record.tws Cat K r) t)[0]? = some A) (hcol : Cat.isColour A = false) :
    ¬ Record.ColourHead Cat K r (off, o, CExpr.table l s t) := by
  rintro ⟨-, h⟩
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  have hT := (table_plusD_tagged htr hcov hmem).1
  have hAl : A ∈ Cat.letters := port_listed (Cat := Cat) (L := leavesFrom (Record.plusTagged Cat K r).2 0) hinj hl (leavesFrom_nodup _ 0) t A (List.mem_of_getElem? hA)
  simp only [Record.extraTarget] at h
  rw [colAt_of_leaf (leavesFrom_nodup _ 0) hT, show Record.tws Cat K r = Cat.plusProgram r.program from rfl] at h
  have hA' : (portWordAt (Cat.plusProgram r.program) t)[0]? = some A := hA
  simp [leafLetterF, hA', colF_letter hinj hAl, hcol] at h

/-- **A bend whose letter is no colour letter is no leaf of its own on a colour run.** -/
theorem Record.not_colourHead_bend (hinj : Cat.LettersApart) (htr : Cat.TransColour) (hl : Cat.WordsListed r.program)
    (hcov : r.Covered Cat K) {off o : ℕ} {d : CExpr P.R.signature} {q : ℕ × Bool} (hq : d = .cup q ∨ d = .cap q)
    (he : (off, o, d) ∈ wordNodesFrom (Record.plusD Cat K r) 0 0) {A : Letter}
    (hA : (portWordAt (Record.tws Cat K r) q)[0]? = some A) (hcol : Cat.isColour A = false) :
    ¬ Record.ColourHead Cat K r (off, o, d) := by
  rintro ⟨-, h⟩
  have hmem := mem_leaves_of_wordNodes _ 0 0 _ he
  have hT := Record.bend_tagged htr hcov hq hmem
  have hAl : A ∈ Cat.letters := port_listed (Cat := Cat) (L := leavesFrom (Record.plusTagged Cat K r).2 0) hinj hl (leavesFrom_nodup _ 0) q A (List.mem_of_getElem? hA)
  have hA' : (portWordAt (Cat.plusProgram r.program) q)[0]? = some A := hA
  have htg : Record.extraTarget Cat K r (off, o, d) = (o, 0) := by
    rcases hq with rfl | rfl <;> rfl
  rw [htg, colAt_of_leaf (leavesFrom_nodup _ 0) hT] at h
  rcases hq with rfl | rfl <;> simp [leafLetterF, hA', colF_letter hinj hAl, hcol] at h

end Heads

section Concrete

open SymPlGH.TwoSorted SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Decorations
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- The typed letters of the names at the matrix of the datum. -/
abbrev concTl : Letter → Equiv.Perm (ClassVariant D DL DR C) → Letter :=
  routeTypedLetter (routeKeyData X (routeTyping X)).names (routePerm X)

/-- The cups of the letters of `D⁺` at the matrix of the datum. -/
abbrev concCup : ∀ a : Letter, OExpr (plusDataKit X (routeBlocks X) (routeBanks X)).R.signature []
    [(plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf a,
      (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter a)] :=
  letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
    ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
      (conj := starRingEnd (routeLetters X).K.K))

theorem concReaders (l : Equiv.Perm (ClassVariant D DL DR C))
    (a : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters) :
    (plusTDatum X (routeTyping X) (concExtra X)).readerCount ((concTL X).lo l a) =
      (plusDataKit X (routeBlocks X) (routeBanks X)).R.readerCount a :=
  plusTD_readerCount_lifted X (routeTyping X) (concExtra X) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) l a

/-- **The turn coordinates of `D⁺` off the colour runs along chains at every closed record of the run of Lemma 14.23**
(Lemma 14.47, Lemmas 14.37 and 14.47), at the matrix of the datum: a letter `x` carrying the turn coordinate
`m` of `D⁺` at a word node that is no leaf of its own on a colour run is reached, from the reader `x₀` of the start
variable of the label of the datum of `m`, by a chain of letters whose transport follows the value of the coordinate
over the base of leaves at the names. -/
theorem publicCoord_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))))) {xl : ℕ × ℕ} {m : ℕ}
    (hxm : (xl, m) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) plusTabTurns
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0, ∀ i,
      LeafTurn (R₀ := (plusDataKit X (routeBlocks X) (routeBanks X)).R)
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) plusTabTurns e.2.1 e.2.2 xl i →
        ¬ Record.ColourHead (concreteCat X) (recordKit X Cp.tagPeriod) r e) :
    ∃ (t : DecoLetter) (a'' : ℕ) (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool))
      (a a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters),
      (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X) (concReaders X)
        (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
        (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0)[m]? = some (.inl (a'', t)) ∧
      (x₀, t.2.1.1) ∈ varLetters (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 ∧
      LetterChainOK (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (plusPasses (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) x₀ s xl ∧
      LeafEntry (concTL X) (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 x₀ a ∧
      Follows (chainTransport (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (plusAct X (routeTyping X) (concExtra X))
          (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y s)
        (turnValue (Equiv.Perm (ClassVariant D DL DR C)) (plusTau X (routeTyping X) (concExtra X))
          (leafBase (Record.publicN (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r))
          (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X) (concReaders X)
            (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
              (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
            (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
            (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0)
          (Record.publicLeaf (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) m) a a' := by
  obtain ⟨hcl, -, -, -, hinv, hplus, -, -, hlt, hs, ht⟩ := S.pieces.outcome_spec h
  obtain ⟨-, hR, hLW⟩ := plusRunInvW_closed hcl hplus.runs
  have hl := plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program
  have hold := plusCatalogue_oldWords X (routeBlocks X) (routeBanks X) r.program
  have hinj := plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X)
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hf : ∀ ws, (concreteCat X).flat ws = flatD (routeBlocks X).wl ws := fun ws => rfl
  have ha : ∀ ws, (concreteCat X).flatAddr ws = flatAddrD (routeBlocks X).wl ws := fun ws => rfl
  obtain ⟨E, ps, hE⟩ := Record.plusWith_closes (concreteCat X)
    (Record.runStarts (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) r hl hold hinv.typed
    hplus.covered hlt ⟨hs, ht⟩
  have htyp : LetTyped (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) :=
    letTyped_of_expandVars _ _ _ hE
  have hEs : (CExpr.expandVars (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r)).isSome := by
    exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
  have hflatT := flatTops_flatD (concreteCat X) (routeBlocks X).wl hf ha r.program
  have hlc : ∀ ℓ, ℓ < (concreteCat X).n0 r.program → ∀ c o,
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD ℓ .empty = .letter c o →
      (concreteCat X).isColour (c, o) = false := by
    intro ℓ hℓ c o hg
    rw [tws_getD_flatD hf hℓ] at hg
    have hℓ' : ℓ < (flatD (routeBlocks X).wl r.program).length := by rw [← n0_eq_flatD hf]; exact hℓ
    rw [List.getD_eq_getElem _ _ hℓ'] at hg
    have hm : WordNode.letter c o ∈ flatD (routeBlocks X).wl r.program := hg ▸ List.getElem_mem hℓ'
    obtain ⟨c', o', -, hmem⟩ := flatD_letters (routeBlocks X).wl r.program c o hm
    exact plusCatalogue_wl_isColour X (routeBlocks X) (routeBanks X) (c', o') (c, o) hmem
  have hcap : ∀ q, nTurns (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) (.cap q) =
      (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q).length +
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q).length := by
    intro q
    simp only [nTurns, wordCoords, turnCoords]
    exact readSlots_wordCapAt_length _ _ _ _ (by
      cases (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) q) <;> simp [railWord])
  have htab : ∀ off o l s t, (off, o, CExpr.table l s t) ∈
      wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 →
      nTurns (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) (.table l s t) = 1 ∧
      portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t ≠ [] ∧
        l = (concreteCat X).transLabel := by
    intro off o l s t he
    have hEe := expands_of_mem_wordNodes _ _ _ 0 0 hEs _ he
    simp only [CExpr.expandVars, Option.isSome_map] at hEe
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp hEe
    have he'' : plusTableT X (routeTyping X) (concExtra X) l
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) s)
        (portWordAt (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) t) = some e' := he'
    obtain ⟨hl', hc⟩ := plusTableT_cases X (routeTyping X) (concExtra X) he''
    refine ⟨plus_nTurns_table X (routeTyping X) (concExtra X) _ (concCup X) he', ?_, hl'⟩
    rcases hc with hc | ⟨-, ht'⟩
    · obtain ⟨s', Y, -, hv, -⟩ := crossTable_shape X (routeTyping X) (concExtra X) hc
      rw [hv]; exact List.cons_ne_nil _ _
    · obtain ⟨Y, N, -, hv, -⟩ := transportTableAt_shape _ _ _ _ _ _ _ ht'
      rw [hv]; exact List.cons_ne_nil _ _
  have hfit := plusTurns_fit_kit X (routeBlocks X) (routeBanks X) (recordKit X Cp.tagPeriod) r (concTL X) (concTl X)
    (fun y => plusWord_hmate X (routeTyping X) (concExtra X) y)
    (fun y l => plusWord_hdual X (routeTyping X) (concExtra X) y l) (concReaders X)
    (Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r) lifts (concCup X) hinv.typed
    hplus.covered hEs
  have hσ' : ∀ x, (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) *
      (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) = 1 :=
    plusLifts_mate X (routeTyping X) (concExtra X)
  have hdualL' : ∀ (l : Equiv.Perm (ClassVariant D DL DR C)) (x : Letter),
      (concTL X).lo ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) * l)
        ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) =
      (plusTDatum X (routeTyping X) (concExtra X)).dual
        ((concTL X).lo l ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x)) :=
    fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x
  have hds' : ∀ b, (plusTDatum X (routeTyping X) (concExtra X)).letterSort
      ((plusTDatum X (routeTyping X) (concExtra X)).dual b) = (plusTDatum X (routeTyping X) (concExtra X)).letterSort b :=
    plusTDatum_sort_dual X (routeTyping X) (concExtra X)
  have hmate' : ∀ x, (concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (dualLetter x)) =
      ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x))⁻¹ :=
    fun y => plusWord_hmate X (routeTyping X) (concExtra X) y
  have hdual' : ∀ x l, concTl X (dualLetter x)
      ((concTL X).σ ((plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf x) * l) = dualLetter (concTl X x l) :=
    fun y l => plusWord_hdual X (routeTyping X) (concExtra X) y l
  have hwt : r.WellTyped (recordKit X Cp.tagPeriod) := hinv.typed
  have hcov : r.Covered (concreteCat X) (recordKit X Cp.tagPeriod) := hplus.covered
  have hinvR : PlusRunInvW (concreteCat X) (recordKit X Cp.tagPeriod) r := hplus.runs
  have hcl' : r.IsClosed root := hcl
  have hLC : Record.LegWiresC (concreteCat X) (recordKit X Cp.tagPeriod) r := legWiresC_closed hcl hplus.runs
  have hR' : Record.Ribbons (concreteCat X) (recordKit X Cp.tagPeriod) r := hR
  have hLW' : Record.LeafWires (concreteCat X) (recordKit X Cp.tagPeriod) r := hLW
  have hwords : (nodeValue (recordKit X Cp.tagPeriod) r r.rootNode).src = [] ∧
      (nodeValue (recordKit X Cp.tagPeriod) r r.rootNode).tgt = [] := ⟨hs, ht⟩
  exact Record.publicCoord (Cat := concreteCat X) (wl := (routeBlocks X).wl) (K := recordKit X Cp.tagPeriod)
    (hPR := concPrincipal X) (concTL X) (concHτ X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
    (concTl X) hinj htr hl hold hwt hcov hlt hwords hLW' hLC hR' hcl' hinvR hflatT hf ha htyp hσ' hdualL' hds' hlc
    hmate' hdual' (concReaders X) (concCup X) hcap htab lifts hfit y hxm hnc

/-- **The turn coordinates of `D⁺` off the colour runs in the form of `chains_of_coords` at every closed record of the
run of Lemma 14.23** (Lemma 14.47, Lemmas 14.37 and 14.47), at the matrix of the datum: for a tuple carrying
at every reader variable a slot of its reader and coordinates `ps` of the variables increasing, one per variable, a
letter `x` carrying the turn coordinate `m` at a word node that is no leaf of its own on a colour run is reached from a
reader of the start variable of the label of the datum of `m`, whose coordinate has the kind of a reader `xs`, by a
chain of letters whose transport follows the value of the coordinate from a typed letter of the sort of `xs`. -/
theorem publicHcoord_concrete (S : Section14Concrete X Cp) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (lifts : List (List (Equiv.Perm (ClassVariant D DL DR C))))
    (a₀ : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters) (ps : List ℕ) (hps : ps.Pairwise (· < ·))
    (hlen : ps.length = (CExpr.varKinds (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r)).length)
    (y : List (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (hy : ∀ (v : ℕ) (a' : Fin (plusDataKit X (routeBlocks X) (routeBanks X)).R.letters),
      (CExpr.varKinds (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r))[v]? = some (some a') →
      ∃ yv : Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X))), y[v]? = some yv ∧
        yv.val < (plusDataKit X (routeBlocks X) (routeBanks X)).R.readerCount a')
    {xl : ℕ × ℕ} {m : ℕ}
    (hxm : (xl, m) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) plusTabTurns
      (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0)
    (hnc : ∀ e ∈ wordNodesFrom (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0, ∀ i,
      LeafTurn (R₀ := (plusDataKit X (routeBlocks X) (routeBanks X)).R)
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) plusTabTurns e.2.1 e.2.2 xl i →
        ¬ Record.ColourHead (concreteCat X) (recordKit X Cp.tagPeriod) r e) :
    ∃ (x₀ : ℕ × ℕ) (s : List (FlowStep × Bool)) (xs a a' : Fin (plusTDatum X (routeTyping X) (concExtra X)).letters)
      (is : Fin ((plusTDatum X (routeTyping X) (concExtra X)).readerCount xs)),
      (x₀, svOf (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X)
        (concReaders X)
        (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
        (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0) m) ∈
          varLetters (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 ∧
      LetterChainOK (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (plusPasses (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) x₀ s xl ∧
      (xl, m) ∈ turnLetters (plusDataKit X (routeBlocks X) (routeBanks X)).X
        (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) (concCup X) plusTabTurns
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0 0 ∧
      coordKind (concTL X) (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)) a₀
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) ps
        (ps.getD (svOf (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X)
          (concReaders X)
          (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
            (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
          (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0) m) 0) = .reader xs ∧
      (y[svOf (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X)
          (concReaders X)
          (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
            (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
          (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0) m]?).map Fin.val = some is.val ∧
      (plusTDatum X (routeTyping X) (concExtra X)).letterSort a =
        (plusTDatum X (routeTyping X) (concExtra X)).letterSort xs ∧
      Follows (chainTransport (concTL X) (textLabelCode (plusTDatum X (routeTyping X) (concExtra X)))
          (plusAct X (routeTyping X) (concExtra X))
          (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
            (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
          (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
          (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y s)
        (turnValue (Equiv.Perm (ClassVariant D DL DR C)) (plusTau X (routeTyping X) (concExtra X))
          (leafBase (Record.publicN (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r))
          (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
          (turnDataL (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf (concTl X) (concReaders X)
            (renameMembers (· + Record.publicM (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
              (Record.plusTurnsR (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)) lifts
            (Record.plusP0R (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) r)
            (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0)
          (Record.publicLeaf (concreteCat X) (routeBlocks X).wl (recordKit X Cp.tagPeriod) (concTL X) (concHτ X)
            (textLabelCode (plusTDatum X (routeTyping X) (concExtra X))) r y) m) a a' := by
  obtain ⟨t, a'', x₀, s, a, a', h1, h2, h3, h4, h5⟩ := publicCoord_concrete X S h lifts y hxm hnc
  obtain ⟨hsv, xs, is, hk, hyv, hsa⟩ := startKinds_of (concTL X)
    (inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
    (outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
      (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
    (plusDataKit X (routeBlocks X) (routeBanks X)).X (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (concReaders X) a₀ (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) ps hps hlen _ y hy m t a'' x₀ a h1
    h2 h4
  exact ⟨x₀, s, xs, a, a', is, by rw [hsv]; exact h2, h3, hxm, hk, hyv, hsa, h5⟩

end Concrete

end SymPlGH.Paper.Section14Record
