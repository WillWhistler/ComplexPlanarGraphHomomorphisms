module

public import SymPlGH.Paper.Section14PlusTableRootGateH
public import SymPlGH.Paper.Section14PlusTableQueryH
public import SymPlGH.Paper.Section14PlusDiscCodeSteps

/-!
# Lemma 14.36 at the table of `D⁺`: the programs of the entries with the gate and of the query

The entry of the gate as a program (`plusGateEntryHP`), the entries with the gate (`plusEntsGP`), the program of the
part of the discs printed from them (`plusDiscGP_run`), the query of the labels with the codes of the entries
(`plusQueryG_read`), and the code of the gate as the code of the root (`plusCodesG_root`): the facts `hP`, `hread`,
`hdirmap` and `hcodeRoot` of the instance with the gate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

variable {W A Ω' : Type} [DecidableEq Ω'] (Δ : Input D → Disc W A) (leaf : Disc W A → Bool)
  (stations : Input D → Disc W A → List Step → List Ω') (ω₀ : Ω')

variable {r₁ r₂ Kp M : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : textLabelCount 𝐓𝐃 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (nk : Input D → List (PlusPairKey X))
  (labP : Program (Input D) (List Unit) (InputBits D) (listBitEncoding unitBitEncoding))

/-- The layout of the fold with the root gate and the keys with names. -/
local notation "𝐋𝐲" => (plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (Disc W A × List Step × Ω')) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)).extendLab
  (fun x => ((plusCatP X S x₀ restP).run x).length + (nk x).length)

/-- The maps of the first part with the keys with names. -/
local notation "𝐋𝐌" => plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon)
  (plusDtH X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (Disc W A × List Step × Ω'))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) hKp hM h12 hid nk)

variable (dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r'))
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r') (dir : Fin r' → Vf)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
  (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List Ω')

/-- The position of the root in the list of the discs, as a program: `|ents| - |st₀| + j`. -/
def plusRootPosP : Program (Input D) ℕ (InputBits D) NB :=
  natAddP (subtract.comp (((lengthFramedList _).comp entsP).fanout (constant _ NB st₀.length)))
    (constant _ NB (st₀.idxOf ω₀))

/-- The piece of the gate at the code `k`: the direction class `k` of the root. -/
def plusGatePieceP : Program (Fin r' × (ℕ × ℕ)) FramePiece
    (prodBitEncoding (finBitEncoding r') (prodBitEncoding NB NB)) framePieceBits :=
  (constant _ (listBitEncoding NB) []).fanout (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram
    (natAddP (natAddP (natAddP ((projectFirst _ _).comp (projectSecond _ _))
      (natMulP ((projectSecond _ _).comp (projectSecond _ _)) (constant _ NB (r' + 1)))) (constant _ NB 1))
      ((ofFiniteDomain (finBitEncoding r') NB fun k : Fin r' => (k : ℕ)).comp (projectFirst _ _))))

/-- **The entry of the gate as a program**: the shape `s₀`, the row of the root at every choice, and the direction
classes of the root at the codes `k` with `topC k`. -/
def plusGateEntryHP : Program (Input D) (FoldDiscEntry Sh.count) (InputBits D) (foldDiscEntryBits Sh.count) :=
  (constant _ (finBitEncoding Sh.count) s₀).fanout ((constant _ NB 0).fanout
    (((mapFramedList (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram (projectSecond unitBitEncoding NB))).comp
      ((attachRetainedToFramedList _ _).comp
        ((constant _ (listBitEncoding unitBitEncoding) (List.replicate r' ())).fanout
          (plusRootPosP ω₀ Sh entsP st₀)))).fanout
    ((optionSome frameDefBits).comp ((mapFramedList (plusGatePieceP (r' := r'))).comp
      ((attachRetainedToFramedList _ _).comp
        ((constant _ (listBitEncoding (finBitEncoding r'))
          ((List.finRange r').filter fun k => decide (topC k))).fanout
          ((plusDiscBaseHP X S Cp₀ finite hcoupon (r' := r') labP).fanout
            (plusRootPosP ω₀ Sh entsP st₀))))))))

/-- **The program of the entry of the gate prints the entry of the gate.** -/
theorem plusGateEntryHP_run
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hst : ∀ x, stations x (Δ x) [] = st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length) (x : Input D) :
    (plusGateEntryHP X S Cp₀ finite hcoupon (ω₀ := ω₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x =
      plusGateEntryH X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ nk Sh topC s₀ x := by
  have hrp : (plusRootPosP ω₀ Sh entsP st₀).run x =
      plusRootPos (Δ x) leaf (stations x) ω₀ := by
    simp only [plusRootPosP, natAddP_run, Program.comp_run, Program.fanout_run, subtract_run, constant_run,
      lengthFramedList_run, plusRootPos, hlenE, hst]
  have hb := plusDiscBaseHP_run X S Cp₀ finite hcoupon x₀ restP (r' := r') (Option (Disc W A × List Step × Ω'))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) nk labP hlabP x
  simp only [plusGateEntryHP, plusGateEntryH, Program.fanout_run, Program.comp_run, constant_run, optionSome_run,
    mapFramedList_run, attachRetainedToFramedList_run, List.map_map, hrp]
  simp only [Prod.mk.injEq, true_and, Option.some.injEq]
  refine ⟨?_, ?_⟩
  · simp [SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run, projectSecond_run]
  · refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, plusGatePieceP, Program.fanout_run, Program.comp_run, constant_run,
      SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run, natAddP_run, natMulP_run, projectFirst_run,
      projectSecond_run, ofFiniteDomain_run, hb]
    simp only [PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, PlusFoldLayout.extendLab, plusFoldLy]

/-- **The entries with the gate as a program.** -/
def plusEntsGP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.appP entsP (SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram
    (plusGateEntryHP X S Cp₀ finite hcoupon (ω₀ := ω₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀)))

theorem plusEntsGP_run
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hst : ∀ x, stations x (Δ x) [] = st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length) (x : Input D) :
    (plusEntsGP X S Cp₀ finite hcoupon (ω₀ := ω₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀)).run x =
      entsP.run x ++ [plusGateEntryH X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ nk Sh topC s₀ x] := by
  rw [plusEntsGP, SymPlGH.Evaluation.Odd.Record.EvenProg.appP_run,
    SymPlGH.Evaluation.Odd.Record.EvenProg.singleProgram_run,
    plusGateEntryHP_run X S Cp₀ finite hcoupon (x₀ := x₀) (restP := restP) (Δ := Δ) (leaf := leaf) (stations := stations) (ω₀ := ω₀) (nk := nk) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀) hlabP hst hlenE x]


variable [NeZero r'] (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))) (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')

/-- The entries with the gate. -/
local notation "𝐄𝐆" => plusEntsGP X S Cp₀ finite hcoupon (ω₀ := ω₀) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀)

/-- **The part of the discs is printed by a program** from the entries with the gate (the fact `hP`). -/
theorem plusDiscGP_exists
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hst : ∀ x, stations x (Δ x) [] = st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length) :
    ∃ discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'),
      ∀ x B, discP.run (x, B) = discBlocks Sh dir (entsP.run x ++
        [plusGateEntryH X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ nk Sh topC s₀ x]) B := by
  obtain ⟨P, hP⟩ := exists_discBlocksP Sh dir 𝐄𝐆
  exact ⟨P, fun x B => by
    rw [hP, plusEntsGP_run X S Cp₀ finite hcoupon (x₀ := x₀) (restP := restP) (Δ := Δ) (leaf := leaf) (stations := stations) (ω₀ := ω₀) (nk := nk) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀) hlabP hst hlenE x]⟩

/-- **The code of the gate is the code of the root** (the fact `hcodeRoot`), when the table at the shape of the gate
returns the code of its one row. -/
theorem plusCodesG_root
    (hlabP : ∀ x, (labP.run x).length = ((plusCatP X S x₀ restP).run x).length + (nk x).length)
    (hst : ∀ x, stations x (Δ x) [] = st₀) (h₀ : ω₀ ∈ st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length)
    (hout₀ : ∀ v c, out s₀ v [c] = c) (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusDirCodes X S Sh 𝐄𝐆 chooseP out x (entsP.run x).length z =
      plusDirCodes X S Sh 𝐄𝐆 chooseP out x (plusRootPos (Δ x) leaf (stations x) ω₀) z := by
  have hE := plusEntsGP_run X S Cp₀ finite hcoupon (x₀ := x₀) (restP := restP) (Δ := Δ) (leaf := leaf) (stations := stations) (ω₀ := ω₀) (nk := nk) (labP := labP) (Sh := Sh) (entsP := entsP) (topC := topC) (s₀ := s₀) (st₀ := st₀) hlabP hst hlenE x
  have hrp : plusRootPos (Δ x) leaf (stations x) ω₀ < (entsP.run x).length :=
    (hlenE x).symm ▸ plusRootPos_lt (Δ x) leaf (stations x) (hst x ▸ h₀)
  have hN : (entsP.run x).length < (𝐄𝐆.run x).length := by rw [hE]; simp
  have hget : (𝐄𝐆.run x)[(entsP.run x).length] =
      plusGateEntryH X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ nk Sh topC s₀ x := by
    simp only [hE, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have hrow : ∀ v : Fin r', (𝐄𝐆.run x)[(entsP.run x).length].row v = [plusRootPos (Δ x) leaf (stations x) ω₀] := by
    intro v
    rw [hget]
    simp only [plusGateEntryH, FoldDiscEntry.row]
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  unfold plusDirCodes
  rw [codeList_step Sh 𝐄𝐆 chooseP out x (List.ofFn z) hN (fun p hp => by rw [hrow] at hp; simp at hp; omega),
    hrow]
  rw [show (𝐄𝐆.run x)[(entsP.run x).length].1 = s₀ by rw [hget]; rfl]
  simp only [List.map_cons, List.map_nil]
  exact hout₀ _ _

end SymPlGH.Paper.Section14Record
