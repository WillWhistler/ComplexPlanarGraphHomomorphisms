module

public import SymPlGH.Paper.Section14PlusWrapChooseCode
public import SymPlGH.Paper.Section14PlusTableChoose
public import SymPlGH.Paper.Section14PlusDirEntriesPlus
public import SymPlGH.Paper.Section14PlusWrapFoldBand
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBandOn

/-!
# Lemma 14.36 at the table of `D⁺`: the choice at the wraps as a program at the input of the query

The branch of the wraps of the choice of the fold (`plusChooseP`, tag `2`) is the program `plusWrapWB`: the fold over
the codes of the data of the letters of the band of the wrap (`plusWrapFoldChooseP`), from the station of the entry
(`plusWrapStationP`), the state moved by each letter to the right lift past its dual end and the station reached
through its matching (`plusWrapLetterNext`), the codes of the directions moved by the map `Ω` of the letter
(`plusWrapLetterMap`, `plusDirStepCode`). It prints the choice `(H, f)`: `H` the state at the inside, `f` the run of
the steps (`plusWrapWB_run`). At the data of the letters of a band, `H` is the right lift and the station of the
wrapped disc and the composite of the maps of the letters is the map of `plusBand_identity_on` (`plusWrapWB_band`), so
`f` has the hypothesis `hact` (`plusWrapWB_hact`). At an entry of a wrap the choice of the fold is that of the branch
of the wraps (`plusChooseP_run_wrap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
  SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record (TSel)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐍𝐦" => Fin (2 * (routeKeyData X (routeTyping X)).names.length)
local notation "𝐍" => natBitEncoding
local notation "𝐋" => listBitEncoding natBitEncoding
local notation "𝐋𝐋" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding)
  (listBitEncoding (finBitEncoding (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
/-- The stations. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)

/-! ## The choice at an entry of a wrap -/

section Choose

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) (isA isB : Program 𝐈𝐧 Bool 𝐈𝐁 BB) {r' : ℕ}
  (c1B wB cB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r'))

/-- **The choice at an entry of a wrap is that of the branch of the wraps**: at an entry of the list that is not of
Rule 1 (`isA` false) and is a wrap (`isB` true). -/
theorem plusChooseP_run_wrap (x : Input D) (t : ℕ) (ht : t < (ep.run x).length) (zs : List (Fin 𝐝))
    (ha : isA.run ((t, (ep.run x)[t]), x) = false) (hb : isB.run ((t, (ep.run x)[t]), x) = true) :
    (plusChooseP X ep e₀ isA isB c1B wB cB).run ((x, t), zs) = wB.run ((x, t), zs) := by
  rw [plusChooseP_run X ep e₀ isA isB c1B wB cB x t ht zs, ha, hb]
  rfl

end Choose

/-! ## The program of the branch of the wraps: the fold over the letters of the band -/

section Branch

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)

variable (ep : Program (Input D) (List 𝐄𝐭) (InputBits D)
    (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))
  (e₀ : 𝐄𝐭) {Ac : Type} [Fintype Ac]
  (dec : Ac → SymPlGH.Paper.StepsDiscs.BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂))

/-- **The state moved by a letter of a band**, at the code of its datum: the right lift and the station
(`bandLetterNext`). -/
abbrev plusWrapLetterNext (a : Ac) (st : 𝐎) : 𝐎 :=
  SymPlGH.Paper.StepsDiscs.bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (dec a) st

/-- **The map `Ω` of a letter of a band at its state**, at the code of its datum (`bandLetterMap`). -/
abbrev plusWrapLetterMap (a : Ac) (st : 𝐎) : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  SymPlGH.Paper.StepsDiscs.bandLetterMap (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
    (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (dec a) st

/-- **The station of the entry at the input of the query**: the right lift and the station of the wrap. -/
def plusWrapStationP : Program ((Input D × ℕ) × List (Fin 𝐝)) 𝐎 𝐐𝐁 (finTypeBits 𝐎) :=
  ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))).comp (plusEntryQP X ep e₀)

theorem plusWrapStationP_run (x : Input D) (t : ℕ) (zs : List (Fin 𝐝)) :
    (plusWrapStationP X ep e₀).run ((x, t), zs) = ((ep.run x).getD t e₀).2 := by
  simp only [plusWrapStationP, Program.comp_run, plusEntryQP_run, projectFirst_run, projectSecond_run]

variable (lettersP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List Ac) 𝐐𝐁 (listBitEncoding (finTypeBits Ac)))
  {nR nP r' : ℕ} (hD : nR * nP ≤ r') (hP : 0 < nP) (hR : 0 < nR) (dirs : Fin nR → (𝐌).PRow) (tops : Fin nP → 𝐏)
  (sR : 𝐎) {Cls : Type} [Fintype Cls] (hrC : Fintype.card Cls * (nR * nP) ^ (nR * nP) ≤ r') (clOf : 𝐎 → Cls)

/-- **The datum of a letter with the top label of the regrouped inner disc `tops g`**: the top part of the code of the
direction gives the top label of the inner disc, so the data of the letters carry no top label. -/
def plusWrapLetterDT (a : Ac) (g : Fin nP) : SymPlGH.Paper.StepsDiscs.BandLetterD (R := 𝐓𝐃) (𝐫𝐝) (𝐑𝐂) :=
  (⟨(dec a).1.1, (dec a).1.2.1, tops g⟩, (dec a).2)

/-- **The map `Ω` of a letter at its state and the top part `g`** (`bandLetterMap` at `plusWrapLetterDT`). -/
abbrev plusWrapLetterMapT (a : Ac) (st : 𝐎) (g : Fin nP) : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  SymPlGH.Paper.StepsDiscs.bandLetterMap (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
    (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂) (plusWrapLetterDT X dec tops a g) st

/-- **The branch of the wraps of the choice of the fold** (tag `2`): the fold over the codes of the data of the
letters of the band printed by `lettersP`, from the station of the entry, with the step of the codes of the directions
under the maps of the letters at the top part of the code (`plusDirStepCodeT`); the choice is the class `clOf` of the
state at the inside, the station of the wrapped disc, and the run of the steps, the map of the codes of the
directions. -/
def plusWrapWB : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r') :=
  plusWrapFoldChooseP (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
    lettersP (plusWrapStationP X ep e₀) sR hrC clOf

/-- **The branch of the wraps prints the choice `(H, f)`**: `H` the class of the state at the inside of the letters from the station
of the entry, `f` the run of the steps of the codes. -/
theorem plusWrapWB_run (q : (Input D × ℕ) × List (Fin 𝐝)) :
    (plusWrapWB X ep e₀ dec lettersP dirs tops sR hrC clOf).run q =
      plusWrapChoiceOf hrC (clOf <| threadNext (plusWrapLetterNext X dec) (lettersP.run q) ((plusWrapStationP X ep e₀).run q))
        (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)) :=
  plusWrapFoldChooseP_run _ _ lettersP _ sR hrC clOf q

/-- **At the data of the letters of a band, the station of the choice is the station of the wrapped disc and the
composite of the maps of the letters is that of the band**: when the codes printed by `lettersP`, read with the top
label `tops g`, are the data of the letters of the band `Xs` (the numbers `tL`, `tRr` of the ends, the discrete data
`ps`, the front `vd` of the wrapped disc), one for each letter, the state at the inside from the station `(ρ, c)` of
the entry is the right lift and the station of the wrapped disc (`bandInLift`, `bandInStation`), and the composite of
the maps of the letters at `g` along the states is `bandComp (bandMapsOf …)`, the map of `plusBand_identity_on`. -/
theorem plusWrapWB_band (q : (Input D × ℕ) × List (Fin 𝐝)) (g : Fin nP) (Xs : List Letter)
    (vd : List (Fin (𝐔).letters)) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (SymPlGH.Paper.StepsDiscs.bandG ((𝐑𝐂) x)) × 𝐏))
    (hlet : (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a g) =
      SymPlGH.Paper.StepsDiscs.bandLetterData vd Xs tL tRr ps)
    (hne : Xs ≠ []) (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length) :
    threadNext (plusWrapLetterNext X dec) (lettersP.run q) ((plusWrapStationP X ep e₀).run q) =
        (SymPlGH.Paper.StepsDiscs.bandInLift (𝐓𝐋𝐔) (𝐫𝐝) tRr ((plusWrapStationP X ep e₀).run q).1,
          SymPlGH.Paper.StepsDiscs.bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) tRr
            ((plusWrapStationP X ep e₀).run q).1 ((plusWrapStationP X ep e₀).run q).2) ∧
      linComp (threadMaps (plusWrapLetterNext X dec) (fun a st => plusWrapLetterMapT X dec tops a st g) (lettersP.run q)
          ((plusWrapStationP X ep e₀).run q)) =
        SymPlGH.Paper.StepsDiscs.bandComp (SymPlGH.Paper.StepsDiscs.bandMapsOf
          (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫)
          (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2 ps) := by
  refine ⟨?_, ?_⟩
  · refine (threadNext_map (fun a => plusWrapLetterDT X dec tops a g)
      (SymPlGH.Paper.StepsDiscs.bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) _ _).trans ?_
    rw [hlet]
    exact SymPlGH.Paper.StepsDiscs.threadNext_bandLetterData _ _ Xs _ tL tRr _ ps hne hL hRr hps
  · refine (congrArg linComp (threadMaps_map (fun a => plusWrapLetterDT X dec tops a g)
      (SymPlGH.Paper.StepsDiscs.bandLetterNext (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂))
      (SymPlGH.Paper.StepsDiscs.bandLetterMap (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
        (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (𝐑𝐂)) _ _)).trans ?_
    rw [hlet]
    exact (congrArg SymPlGH.Paper.StepsDiscs.bandComp
      (SymPlGH.Paper.StepsDiscs.bandMapsOf_eq_threadMaps _ _ _ _ _ Xs _ tL tRr _ ps)).symm

/-- **The map of the branch of the wraps has the hypothesis `hact`** (Rule 2 along a band, Lemma 14.51): at the data of
the letters of a band (read with the top label `tops g` at every top part `g` of a code with the top `ki`), when the
directions are lines, the value `vw` of the wrap is a nonzero multiple of the map of `plusBand_identity_on` at the
value `vi` of the wrapped disc and does not vanish, the top `kw` of the wrap is the top `ki` of the wrapped disc, and
the steps of the direction of every code of a direction of `vi` with the top `ki` along every tail of the letters stay
among the directions, the map of the choice carries the direction and the top of the wrapped disc to those of the
wrap. -/
theorem plusWrapWB_hact (hline : ∀ k, lineDir 𝐊𝐤 (dirs k) = dirs k) (q : (Input D × ℕ) × List (Fin 𝐝))
    (Xs : List Letter) (vd : List (Fin (𝐔).letters)) (tL tRr : TSel (𝐫𝐝))
    (ps : List (Σ x : Letter, Expr.Labels 𝐏 (𝐫𝐝) (SymPlGH.Paper.StepsDiscs.bandG ((𝐑𝐂) x)) × 𝐏))
    (vw vi : (𝐌).PRow) (kw ki : 𝐏)
    (hlet : ∀ e : Fin (nR * nP), plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (lettersP.run q).map (fun a => plusWrapLetterDT X dec tops a e.modNat) =
        SymPlGH.Paper.StepsDiscs.bandLetterData vd Xs tL tRr ps)
    (hne : Xs ≠ []) (hL : tL.length = Xs.length) (hRr : tRr.length = Xs.length) (hps : ps.length = Xs.length)
    (hΩ : ∃ c : 𝐊𝐤, c ≠ 0 ∧ vw = c • SymPlGH.Paper.StepsDiscs.bandComp (SymPlGH.Paper.StepsDiscs.bandMapsOf
          (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫)
          (𝐑𝐂) (w := vd) Xs ((plusWrapStationP X ep e₀).run q).1 tL tRr ((plusWrapStationP X ep e₀).run q).2 ps) vi)
    (hvw : vw ≠ 0) (hk : kw = ki)
    (hclose : ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki → ∀ j < (lettersP.run q).length,
        dirSteps 𝐊𝐤 ((threadMaps (plusWrapLetterNext X dec) (fun a st => plusWrapLetterMapT X dec tops a st e.modNat)
          (lettersP.run q) ((plusWrapStationP X ep e₀).run q)).drop j)
          (plusCodeDir hP hR dirs (Fin.castLE hD e)) ∈ Set.range dirs) :
    ∀ e : Fin (nR * nP), (∃ a : 𝐊𝐤, a ≠ 0 ∧ vi = a • plusCodeDir hP hR dirs (Fin.castLE hD e)) →
      plusCodeTop hP tops (Fin.castLE hD e) = ki →
      (∃ b : 𝐊𝐤, b ≠ 0 ∧ vw = b • plusCodeDir hP hR dirs (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e))) ∧
        plusCodeTop hP tops (Fin.castLE hD
          (threadRun (plusWrapLetterNext X dec) (plusDirStepCodeT (K := 𝐊𝐤) dirs (plusWrapLetterMapT X dec tops))
            (lettersP.run q) ((plusWrapStationP X ep e₀).run q) e)) = kw :=
  plusWrap_hact_of_foldT hD hP hR dirs tops (plusWrapLetterMapT X dec tops) hline (lettersP.run q) _ vw vi kw ki hvw hk
    (fun e hte => by
      rw [(plusWrapWB_band X ep e₀ dec lettersP tops q e.modNat Xs vd tL tRr ps (hlet e hte) hne hL hRr hps).2]
      exact hΩ)
    hclose

end Branch

end SymPlGH.Paper.Section14Record
