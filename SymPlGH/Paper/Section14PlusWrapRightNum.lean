module

public import SymPlGH.Paper.Section14PlusWrapFrontWit
public import SymPlGH.Paper.Section14PlusWrapQ1Name
public import SymPlGH.Paper.Section14PlusDiscTotalRunFull
public import SymPlGH.Paper.Section14PlusDiscVarRunFinal
public import SymPlGH.Paper.Section14PlusRootInputBeta
public import SymPlGH.Paper.Section14PlusRootInputPair
public import SymPlGH.Paper.Section14PlusC1SeamRootRun
public import SymPlGH.Paper.Section14PlusExpReaders
public import SymPlGH.Paper.Section14PlusColourCoords
public import SymPlGH.Paper.Section14PlusHidTurnMapParts
public import SymPlGH.Paper.Section14PlusC3RootLink
public import SymPlGH.Paper.Section14PlusC1EntryFacts
public import SymPlGH.Paper.Section14PlusC1SeamFoldVals
public import SymPlGH.Paper.Section14PlusC1SeamSide
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapSlotOn
public import SymPlGH.Paper.Section14PlusWrapBandInnerFrontOn
public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The right end numbers of the letters of a band read off the label of a key (Lemma 14.36, Lemma 14.47)

At an input with an outcome of the run, at a wrap of a disc `da` by a band `Xs` of old letters at an entry of the list at
the root with seams, the number of the right end of the letter `i` of the band (the front numbers `plusSeamFrZ` at the
front position `|Xs| + |vd| + (|Xs| - 1 - i)`), at every tuple of the disc of the root naming the relabelled labels of
a tuple of the domain, is the slot of the name decoded from the label of a key at the place of the entry of the letter
of `D⁺` at the cup of the letter (`plusWrapRightNum_q1`). The front variable there is a reader off the variables
(`plusKeyFrontVars_reader_on`), its name is the name at the reader of the cup of the letter, witnessed at a turn index of
`D⁺` (`plusWrapFront_wit`), the steps of the chains and the readers of the variables correspond
(`letterStepSimOnS_witOn_full`, `hvar_letterMap_run_final`), related variables have one code (`plusRun_hcodes`), and the
name is decoded at the entry of the letter (`plusPresNum_wrapQ1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## The readers of a front -/

section Generic

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (TL : LiftedLetters RD n H) {S : CouponSignature n} {u v : List (Fin n)} (E : Expr S u v) (r₀ : H)

/-- **Every coordinate of a front with its kinds is a reader.** -/
theorem frontKinds_reader : ∀ (ρ : H) (ls : List (Fin n)) (fv : List ℕ), FrontKinds TL E r₀ ρ ls fv →
    ∀ m < ls.length, ∃ y, TL.kindAt r₀ E (fv.getD m 0) = .reader y
  | _, [], _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | ρ, b :: w, fv, h, m, hm => by
      obtain ⟨-, hk, hrest⟩ := h
      cases m with
      | zero => exact ⟨_, hk⟩
      | succ m =>
          obtain ⟨y, hy⟩ := frontKinds_reader ρ w fv.tail hrest m (by simpa using hm)
          refine ⟨y, ?_⟩
          rw [← hy]
          cases fv <;> rfl

end Generic

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐊𝐫" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 4000000 in
/-- **The coordinates of the front of a disc of the pruned family are readers** (Lemmas 13.17, 14.44): at a closed text
whose closed expression is the expansion of the term of a valid disc `Δ` of parts with empty front, its parts denoting
values and its pairings closings or rotations, every coordinate of the front of a disc of the pruned family of `Δ`
below the length of its front is a reader. -/
theorem plusKeyFrontVars_reader_on (r₀ : Record) {c : CExpr (𝐔).signature}
    (t : ClosedTextOn X ((concreteCat X).plusProgram r₀.program) c) {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) r₀.program dimE) (leaf : 𝔻 → Bool) {Δ : 𝔻} (hv : Δ.Valid (𝐊𝐫 r₀))
    (hfront : Δ.front (𝐊𝐫 r₀) = []) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊𝐫 r₀)))
    (hp : PlusPairings (concreteCat X) r₀.program Δ) (heq : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊𝐫 r₀)))
    {δ : 𝔻} {p : List Step} (hm : (δ, p) ∈ discPrunedFamily leaf Δ) {m : ℕ} (hml : m < (δ.front (𝐊𝐫 r₀)).length) :
    ∃ y, (𝐓𝐋𝐔).kindAt 1 t.E ((plusKeyFrontVars X r₀ t.E leaf Δ p).getD m 0) = .reader y := by
  subst heq
  have hcap : ∀ w, (plusX X (routeTyping X) (concExtra X)).cap w =
      some (readCap (plusLo X (routeTyping X) (concExtra X))
        (letterCapOf (plusLo X (routeTyping X) (concExtra X)) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) r₀.program (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp t.hE 1
  have hk := frontVarsAt_kinds (𝐓𝐋𝐔) t.E 1 (𝐊𝐫 r₀) (plusX X (routeTyping X) (concExtra X)).letterOf leaf _ Δ hv
    hfront hc hm
  exact frontKinds_reader (𝐓𝐋𝐔) t.E 1 _ _ _ hk m (by rw [List.length_map]; exact hml)

/-! ## The codes of related variables -/

section Codes

local notation "𝐫𝐓" => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod))
local notation "𝐫𝐃" => rotDiscKeysS (concreteCat X) r.program
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod)
  (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI
local notation "𝐟𝐢𝐥𝐥" => fun _ : plusTextTupleOf t.hE => plusFillTuple tD.hE (fun _ => some (textLabelCode (𝐓𝐃) 1)) s₁
local notation "𝐁₁" => plusRunBridge' (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD 𝐟𝐢𝐥𝐥 ok
local notation "𝐰" => runWs X Cp r

set_option maxHeartbeats 4000000 in
/-- **Related variables have one code at the tuples of `Inv`** (the input `hcodes` of `plusTurnName_witOnN`, Lemma
14.47), for the bridge of the data of the root read through the keys, filled with the chosen blocks with the code of
`1`: the code of the tuple of the disc at a variable related to a variable of `T` is the code there. -/
theorem plusRun_hcodes {r : Record} {root : ℕ} (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (hroot : tD.IsRoot' (plusSeamCands X) root) (s₁ : Fin (𝐓𝐃).slotWidth) (ok : plusTextTupleOf t.hE → Prop)
    (words : List GroupWordNode) :
    ∀ zT, plusInv (le_refl _) (𝐗) (𝐰) t.hE words zT → ∀ vD vT, plusKappaRel X (𝐁₁) vD vT →
      slotVal (List.ofFn (plusCodes (𝐰) tD.hE ((𝐁₁).tuple zT))) vD = slotVal (List.ofFn (plusCodes (𝐰) t.hE zT)) vT := by
  intro zT hz vD vT hκ
  obtain ⟨hvD, hm⟩ := hκ
  obtain ⟨v', hv', hvT⟩ := Option.map_eq_some_iff.mp hm
  subst hvT
  have hlab := plusRunBridge'_labMaps (plusSeamCands X) (𝐫𝐓) (𝐫𝐃) root t tD (𝐟𝐢𝐥𝐥) ok
    (keyedPair_root (plusSeamCands X) root t tD hroot) (fun _ _ _ v _ => plusFillTuple_blocks tD.hE _ s₁ v)
  have e : plusCodes (𝐰) tD.hE ((𝐁₁).tuple zT) ⟨vD, hvD⟩ = plusCodes (𝐰) t.hE zT v' := by
    rw [PlusTextBridge.plusCodes_tuple _ hlab hz hv']
    rfl
  unfold slotVal
  rw [List.getElem?_ofFn, List.getElem?_ofFn]
  simp only [hvD, v'.isLt, dite_true, Option.map_some, Option.getD_some, e]

end Codes

/-! ## The right end numbers at the data of the root -/

section Core

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
  (words : List GroupWordNode) (x₀ : ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot) (s₁ : Fin (𝐓𝐃).slotWidth)
  (dflt : (r : Record) → (t : PlusClosedText X Cp r) →
    (s : Fin (plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).starts) →
      Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).code s)))
  (wlP : Program (Input D × (List Step × ℕ)) (ℕ × ℕ)
    (prodBitEncoding (InputBits D) (prodBitEncoding stepsBits NB)) (prodBitEncoding NB NB))
  (s₀ : (𝐓𝐃).sorts)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
/-- The flattened term of the disc of the root. -/
local notation "𝐜𝐑" => flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)
/-- The map of letters of `D⁺` to the flattened term of the disc of the root. -/
local notation "𝐥𝐦𝐫" => Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
  (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
  (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (plusSeamCands X)) (extMapAll rotateM closeM detachedM) (𝐜𝐑)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- **The sort of the reader of a variable of a closed text**, `s₀` off the readers. -/
def plusVarSort {r : Record} (t : PlusClosedText X Cp r) (v : ℕ) : (𝐓𝐃).sorts :=
  match ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit with
  | .reader b => (𝐓𝐃).letterSort b
  | _ => s₀

theorem plusVarSort_spec {r : Record} (t : PlusClosedText X Cp r) (v : ℕ) :
    ∀ b', ((𝐓𝐋𝐔).liftKinds 1 t.E).getD (t.ps.getD v 0) .unit = .reader b' →
      (𝐓𝐃).letterSort b' = plusVarSort X s₀ t v := by
  intro b' hb
  unfold plusVarSort
  rw [hb]

/-- **The letter of `D⁺` at the cup of a letter of a band is given by `wlP`** (the premise on `wlP`): at every outcome,
every wrap by a band of old letters in the pruned family of the disc with seams of the root and every letter `i` of the
band, the map of letters sends the letter printed by `wlP` to the cup letter of `i`, and that letter is the letter of a
cup of a node of the program with the letter `Xs[i]`. -/
def PlusWrapCupLetterP : Prop :=
  ∀ {x : Input D} {r : Record} {root : ℕ} (_h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (_hΔ : tD.IsRoot' (plusSeamCands X) root)
    (rotateM closeM detachedM : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
    {Xs : Word} {da : 𝔻} {p : List Step}
    (_hkey : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ)
    (_hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames) {i : ℕ} (hi : i < Xs.length),
    (𝐥𝐦𝐫) (wlP.run (x, (p, i))) = (compressedBase (𝐜𝐑) p 0 + 1 + 2 * i, 0) ∧
      ∃ w bb, ((wlP.run (x, (p, i))).1, CExpr.cup (w, bb)) ∈ leavesFrom (runText X Cp r) 0 ∧ w < (𝐂).n0 r.program ∧
        (portWordAt (runWs X Cp r) (w, bb))[(wlP.run (x, (p, i))).2]? = some Xs[i]

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The right end number of a letter of a band is the slot of the name decoded from the label of a key** (Lemma
14.36, Lemma 14.47): at an input with an outcome of the run and a closed text `tT`, at a tuple `zT` of `Inv` of `tT`
and a tuple `zD` of the closed text of the data of the root naming the labels of the image of `zT`, at an entry of the
list at the root with seams whose disc is the wrap of `da` by a band `Xs` of old letters (the expansion of `da` from
`[]` to `vd`) and a letter `i` of the band, when the place `k` of the occurrences `q1` of a key is the entry of the letter
printed by `wlP` (`wrapQ1DescP`), the front number `plusSeamFrZ` at the right end `|Xs| + |vd| + (|Xs| - 1 - i)` of
the letter is, at every letter, the slot of the name decoded at `k` from the label of the key at `zT`. -/
theorem plusWrapRightNum_core (htlW : PlusWrapCupLetterP X H wlP) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tT : PlusClosedText X Cp r) (zT : PlusTextTuple X r tT)
    (hzT : plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words zT) (zD : (rd x r tT).tD.Tuple)
    (hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD =
      plusLab (runWs X Cp r) (rd x r tT).tD.hE ((rd x r tT).B.tuple zT))
    {t : ℕ} (ht : t < (𝐋' x).length) {Xs : Word} {da : 𝔻}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da) (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (𝐂) r.program (da.term (𝐊𝐫 r))) = some (⟨[], vd, ed⟩, pd))
    {i : ℕ} (hi : i < Xs.length)
    {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ}
    (hkq : q1[k]? = some ((wrapQ1DescP X H.concrete wlP).run (x, (((𝐋' x)[t]).2.1, i))))
    (hKl : (c1Q1Atoms X q1).length ≤ K)
    (hMl : (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M)
    (c : Fin (𝐔).letters) :
    plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - i)) c =
      decSlot (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) c
        (c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length k
          ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k)
          (plusVarSort X s₀ tT ((wrapQ1DescP X H.concrete wlP).run (x, (((𝐋' x)[t]).2.1, i))).2)
          (plusPairLab X r tT.hE words hK hM h12 (hidR X (plusHidR X x₀) r tT)
            (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) zT)) := by
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) s₁
    (fun _ _ _ h => plusDiscText_starts H h) h tT
  revert zD hzD
  rw [hrd]
  intro zD hzD
  -- the key in the pruned family of the disc of the root
  have hmem : (𝐋' x)[t] ∈ (𝐋' x) := List.getElem_mem ht
  generalize (𝐋' x)[t] = key at hk hkq hmem ⊢
  obtain ⟨δ, p, ω⟩ := key
  simp only at hk hkq ⊢
  subst hk
  have hfam : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ := by
    have hm' := hmem
    unfold plusRunList' at hm'
    have h1 := (mem_plusDiscList.mp hm').1
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot] at h1
  obtain ⟨dimE, hP, hv, hfront, hden, hpp, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  -- the witness at the cup of the letter
  obtain ⟨w, b, j, mD, hmD, hleaf, hw, -, -, hword, hcol, -, hnames, hcarT, hwit⟩ :=
    plusWrapFront_wit X H h tT tD hroot (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) wlP hfam hold he hi
      (htlW h tD hroot _ _ _ hfam hold hi)
  have hwit' := hwit
  obtain ⟨-, -, -, -, -, hmTl, -⟩ := hwit'
  -- the front variable is a reader off the variables
  have hlen : vd.length = (da.front (𝐊𝐫 r)).length :=
    (plusBand_inner_length_on X r rfl hP hv hden hfam he).trans (dFrontLen_length (𝐊𝐫 r) da)
  have hvr := plusKeyFrontVars_reader_on X r tD.toOn hP (plusRunLeaf X) hv hfront hden hpp rfl hfam
    (m := Xs.length + vd.length + (Xs.length - 1 - i))
    (by simp only [Disc.front, dualStr, List.length_append, List.length_reverse, List.length_map]; omega)
  have hvps := plusWrapSlot_off_vars_on X tD.toOn (hnames zD).1
  have hsd : plusSeamRootDisc X (Cp := Cp) r = tD.Δ :=
    (plusSeamRootDisc_eq X H h).trans (plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot)
  show plusPresNum (runWs X Cp r) tD.hE (plusHidOn X r tD.toOn) zD
    ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).getD
      (Xs.length + vd.length + (Xs.length - 1 - i)) 0) c = _
  rw [hsd]
  rw [wrapQ1DescP_run] at hkq ⊢
  exact plusPresNum_wrapQ1 X H.concrete r tT words h tD _ (dflt r tT) hone _
    (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words) (fun _ h => h)
    (letterStepSimOnS_witOn_full X H h tT tD hroot s₁ (fun _ => True) _ _ _ words _ (fun _ h => h))
    (hvar_letterMap_run_final X H h tT tD hroot _ (fun _ => True) _ _ _)
    (plusRun_hcodes X tT tD hroot s₁ (fun _ => True) words)
    hwit hvps hvr (fun z => (hnames z).2) hleaf hw hword hcol hmTl hcarT hzT hzD hK hM h12 q1 ti js hkq hKl hMl
    (hidR X (plusHidR X x₀) r tT) (hidR_var X (plusHidR X x₀) r tT zT _) _ (plusVarSort_spec X s₀ tT _) c

set_option maxHeartbeats 16000000 in
/-- **The right end numbers read off the labels of the keys, at a closed text**: the conclusion of
`plusWrapRightNum_core` at every labels `ℓT` named by a tuple `zT` and every tuple `zD` of the data of the root naming
their relabelling. -/
def PlusWrapRightNumAt (x : Input D) (r : Record) (tT : PlusClosedText X Cp r) (zT : PlusTextTuple X r tT) : Prop :=
  ∀ ℓT : Fin tT.ps.length → Fin 𝐭𝐥, plusLab (runWs X Cp r) tT.hE zT = some ℓT →
    ∀ zD : (rd x r tT).tD.Tuple, plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
    ∀ {t : ℕ} (ht : t < (𝐋' x).length) {Xs : Word} {da : 𝔻},
      ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da → (∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames) →
    ∀ {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ},
      CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (𝐂) r.program (da.term (𝐊𝐫 r))) = some (⟨[], vd, ed⟩, pd) →
    ∀ {i : ℕ}, i < Xs.length →
    ∀ {r₁ r₂ r' K M : ℕ} (hK : 𝐬𝐰 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
      (q1 : List ((ℕ × List (ℕ × ℕ) × ℕ) × ℕ)) (ti js : List ℕ) {k : ℕ},
      q1[k]? = some ((wrapQ1DescP X H.concrete wlP).run (x, (((𝐋' x)[t]).2.1, i))) →
      (c1Q1Atoms X q1).length ≤ K → (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length ≤ M →
    ∀ c : Fin (𝐔).letters,
      plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - i)) c =
        decSlot (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) c
          (c1Q1NameDec X r₁ r₂ (c1Q1Atoms X q1).length (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)).2.length
            k ((ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length + js.length + k)
            (plusVarSort X s₀ tT ((wrapQ1DescP X H.concrete wlP).run (x, (((𝐋' x)[t]).2.1, i))).2)
            (plusPairLab X r tT.hE words hK hM h12 (hidR X (plusHidR X x₀) r tT)
              (c1KeyT X (c1Q1Atoms X q1) ti (js ++ q1.map Prod.snd)) zT))

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The right end numbers of the letters of the bands are read off the labels of the keys at the tuples of the
domain** (Lemma 14.36, Lemma 14.47): at an input whose text closes at `tT`, at every tuple `z` of the domain of the fold,
`PlusWrapRightNumAt` holds at its tuple of `tT`; the tuples of the data of the root naming the relabelled labels name the
labels of the image of the tuple (`plusRootRunOf_rel`). -/
theorem plusWrapRightNum_fold (htlW : PlusWrapCupLetterP X H wlP) {x : Input D} {r : Record}
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐬𝐰) (hz : plusFoldDom X H.concrete words x z) :
    PlusWrapRightNumAt X H words x₀ s₁ wlP s₀ x r tT (plusFoldTupleT X H.concrete hT z) := by
  intro ℓT hℓ zD hzD0 t ht Xs da hk hold vd ed pd he i hi r₁ r₂ r' K M hK hM h12 q1 ti js k hkq hKl hMl c
  obtain ⟨root, h⟩ := plusFoldText_outcome X H.concrete hT
  have hInv := (plusFoldDom_seam X H.concrete words hT z).mp hz
  have hrel := plusRootRunOf_rel X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) words
    (fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot s₁) hT _ ℓT hInv hℓ
  exact plusWrapRightNum_core X H words x₀ s₁ dflt wlP s₀ htlW h tT _ hInv zD (hzD0.trans hrel.symm) ht hk hold he hi
    hK hM h12 q1 ti js hkq hKl hMl c

include dflt in
/-- **The right end numbers of the letters of the bands, at the closed text of an input** (the form of the facts of
`plusWrapBandSlotsAt_of_raw`): at an input whose text closes, at every tuple of the domain of the fold,
`PlusWrapRightNumAt` holds at the closed text (`plusTextNamedOf`). -/
theorem plusWrapRightNum_named (htlW : PlusWrapCupLetterP X H wlP) {x : Input D}
    (hclose : ∃ (r : Record) (tT : PlusClosedText X Cp r), plusFoldText X H.concrete x = some ⟨r, tT⟩)
    (z : Fin (plusFoldArity X H.concrete x) → Fin 𝐬𝐰) (hz : plusFoldDom X H.concrete words x z) :
    plusTextNamedOf X (fun r tT zT => PlusWrapRightNumAt X H words x₀ s₁ wlP s₀ x r tT zT)
      (plusFoldText X H.concrete x) z := by
  obtain ⟨r, tT, hT⟩ := hclose
  have hG := plusWrapRightNum_fold X H words x₀ s₁ dflt wlP s₀ htlW hT z hz
  have key : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) (hT' : o = some ⟨r, tT⟩)
      (z' : Fin (plusTextArity X o) → Fin 𝐬𝐰),
      PlusWrapRightNumAt X H words x₀ s₁ wlP s₀ x r tT
        (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐬𝐰) hT') z') →
      plusTextNamedOf X (fun r tT zT => PlusWrapRightNumAt X H words x₀ s₁ wlP s₀ x r tT zT) o z' := by
    rintro _ rfl z' hG'
    exact hG'
  exact key _ hT z hG

/-- The turn coordinates of the closed text of the expansion of a record. -/
local notation "𝐰𝐜𝐓" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The letters carrying the turn coordinates of the text of the expansion. -/
local notation "𝐓𝐬𝐓" => turnLetters (𝐗) (runWs X Cp r) (letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) plusTabTurns (runText X Cp r) 0 0

include dflt in
set_option maxHeartbeats 64000000 in
/-- **The right end number of a letter of a band at the data of the root is the number of the expansion at a turn
of the letter of `D⁺` at the cup of the letter** (Lemma 14.36, Lemma 14.47): under the hypotheses of
`plusWrapRightNum_core` (without the key), at every turn index `mT` carried by the letter `ℓT` printed by `wlP` at the
position of the entry and the letter `i`, and every list `fvT` of coordinates of the expansion with the turn coordinate
of `mT` at the right end `|Xs| + |vd| + (|Xs| - 1 - i)`, the front number `plusSeamFrZ` there is, at every letter, the
number `plusFrontVarNums` of the expansion at `fvT` with the names of the runs (`plusRouteHid`). -/
theorem plusWrapRightNum_T (htlW : PlusWrapCupLetterP X H wlP) {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) (tT : PlusClosedText X Cp r) (zT : PlusTextTuple X r tT)
    (hzT : plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words zT) (zD : (rd x r tT).tD.Tuple)
    (hzD : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD =
      plusLab (runWs X Cp r) (rd x r tT).tD.hE ((rd x r tT).B.tuple zT))
    {t : ℕ} (ht : t < (𝐋' x).length) {Xs : Word} {da : 𝔻}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Xs (.ident Xs) da) (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd} {pd : List ℕ}
    (he : CExpr.expandVars (𝐗) (runWs X Cp r) (flatten (𝐂) r.program (da.term (𝐊𝐫 r))) = some (⟨[], vd, ed⟩, pd))
    {i : ℕ} (hi : i < Xs.length) {mT : ℕ} (hmT : mT < (𝐰𝐜𝐓).length)
    (hcar : (wlP.run (x, (((𝐋' x)[t]).2.1, i)), mT) ∈ 𝐓𝐬𝐓) (c : Fin (𝐔).letters) :
    plusSeamFrZ X (Cp := Cp) r (rd x r tT).tD ((𝐋' x)[t]) zD (Xs.length + vd.length + (Xs.length - 1 - i)) c =
      plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) zT ((𝐰𝐜𝐓)[mT]) c := by
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) s₁
    (fun _ _ _ h => plusDiscText_starts H h) h tT
  revert zD hzD
  rw [hrd]
  intro zD hzD
  have hmem : (𝐋' x)[t] ∈ (𝐋' x) := List.getElem_mem ht
  generalize (𝐋' x)[t] = key at hk hcar hmem ⊢
  obtain ⟨δ, p, ω⟩ := key
  simp only at hk hcar ⊢
  subst hk
  have hfam : (Disc.wrap [] Xs (.ident Xs) da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ := by
    have hm' := hmem
    unfold plusRunList' at hm'
    have h1 := (mem_plusDiscList.mp hm').1
    rwa [plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot] at h1
  obtain ⟨dimE, hP, hv, hfront, hden, hpp, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  obtain ⟨w, b, j, mD, hmD, hleaf, hw, -, -, hword, hcol, hturnD, hnames, -, -⟩ :=
    plusWrapFront_wit X H h tT tD hroot (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) wlP hfam hold he hi
      (htlW h tD hroot _ _ _ hfam hold hi)
  obtain ⟨hlab, hrch⟩ := c1TurnCup_lab_reach X H.concrete h hleaf hw hword hcol
  have hwit : PlusTurnWitOnN X tT tD (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words)
      (Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
        (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
        (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
          (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X))
        (extMapAll (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none))
        (flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)))
      _ mT :=
    ⟨mD, hmD, rfl, _, hlab, hmT, hcar, hturnD, fun zT _ => hrch _⟩
  have hlen : vd.length = (da.front (𝐊𝐫 r)).length :=
    (plusBand_inner_length_on X r rfl hP hv hden hfam he).trans (dFrontLen_length (𝐊𝐫 r) da)
  have hvr := plusKeyFrontVars_reader_on X r tD.toOn hP (plusRunLeaf X) hv hfront hden hpp rfl hfam
    (m := Xs.length + vd.length + (Xs.length - 1 - i))
    (by simp only [Disc.front, dualStr, List.length_append, List.length_reverse, List.length_map]; omega)
  have hvps := plusWrapSlot_off_vars_on X tD.toOn (hnames zD).1
  have hsd : plusSeamRootDisc X (Cp := Cp) r = tD.Δ :=
    (plusSeamRootDisc_eq X H h).trans (plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot)
  have e1 := plusRootPres_wrapQ1 X H.concrete r tT words h tD _ (dflt r tT) hone _
    (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words) (fun _ h => h)
    (letterStepSimOnS_witOn_full X H h tT tD hroot s₁ (fun _ => True) _ _ _ words _ (fun _ h => h))
    (hvar_letterMap_run_final X H h tT tD hroot _ (fun _ => True) _ _ _)
    (plusRun_hcodes X tT tD hroot s₁ (fun _ => True) words)
    hwit hvps hvr (fun z => (hnames z).2) hzT hzD
  -- the coordinate of the turn of the expansion
  have hjm : (𝐰𝐜𝐓)[mT] ∈ 𝐰𝐜𝐓 := List.getElem_mem hmT
  have hnT : ¬ ∃ j' : Fin tT.ps.length, tT.ps.get j' = (𝐰𝐜𝐓)[mT] := by
    rintro ⟨j', hj'⟩
    exact plusWrapSlot_off_vars_on X tT.toOn hjm (hj' ▸ List.get_mem tT.ps j')
  obtain ⟨y, hy⟩ := kindAt_reader_of_mem_readSlots (𝐓𝐋𝐔) 1 tT.E _
    (plusWordCoords_sub_readSlots X (routeTyping X) (concExtra X) _ _ tT.hE _ hjm)
  have hT1 := plusRootPres_hidden (plusRouteHid X r tT) zT hnT hy
  have hnd : (𝐰𝐜𝐓).Nodup := nodup_wordCoords (𝐗) (runWs X Cp r) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (runWs X Cp r) g) (runText X Cp r) tT.hE
  have hname : plusRouteHid X r tT zT ((𝐰𝐜𝐓)[mT]) = plusPairName (runWs X Cp r) tT.hE zT (2 * mT) := by
    rw [plusPairName_turn]
    unfold plusRouteHid plusHiddenName
    rw [hnd.idxOf_getElem mT hmT]
  show plusPresNum (runWs X Cp r) tD.hE (plusHidOn X r tD.toOn) zD
    ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).getD
      (Xs.length + vd.length + (Xs.length - 1 - i)) 0) c = _
  rw [hsd]
  unfold plusPresNum
  rw [e1, hT1, hname]

end Core

end SymPlGH.Paper.Section14Record
