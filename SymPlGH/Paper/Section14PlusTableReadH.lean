module

public import SymPlGH.Paper.Section14PlusTableQueryH
public import SymPlGH.Paper.Section14PlusFoldLayoutExtend

/-!
# The query of the labels of the fold at `D⁺` with the keys with names (Lemma 14.36)

At the layout with the keys with names after the catalogue (`PlusFoldLayout.extendLab`), the maps of the first part
are `plusLabMapH`: at a label within the catalogue the map of the catalogue, beyond it, at the place `i` of the keys
with names, the code of the pair of the map of the label key of the key number `i` and of the code of the names of the
runs at its coordinates. The query `plusQueryH_read` reads them from a program of the label keys of the keys with names
and a program of the codes of the names; both are built here from a program of the keys with names and a program of
the names of the runs at a coordinate.

* `plusHidQP`, `plusHidQP_read`: **the code of the names at the coordinates of a key with names**, as a program;
* `plusNkLabP`, `plusNkLabP_run`: the label keys of the keys with names, as a program;
* `plusQueryH_read_of_names`: **the query of the labels of the fold at `D⁺` with the keys with names** (`plusQueryH_read`
  at these programs), from a program of the keys with names and a program of the names of the runs;
* `extendLab_choice`: the members of a label key of a layout with more label keys are the fibres of a choice equal to
  its map (the fact `hchoice` at an entry whose choice is read at a label key).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run subP subP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run lengthProgram lengthProgram_run)

attribute [local instance] Classical.propDecidable

/-! ## The choice read at a label key of a layout with more label keys -/

section Layout

variable {Context : Type} (Ly : PlusFoldLayout Context) (n : Context → ℕ) {d r : ℕ} {arity : Context → ℕ}
  {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop}
  {discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop}
  {dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}

/-- **The members of a label key of a layout with more label keys are the fibres of a choice equal to its map** (the
fact `hchoice`): when the choice agrees on the domain with the map of the label `i < n x`, the member at the index
`labIdx i v` is the set of the tuples of the domain at which the choice is `v`. -/
theorem extendLab_choice (hr : 0 < r) (x : Context) {i : ℕ} (hi : i < n x)
    (choice : (Fin (arity x) → Fin d) → Fin r) (hch : ∀ z, dom x z → choice z = labMap x i z) (v : Fin r)
    (z : Fin (arity x) → Fin d) :
    (Ly.extendLab n).layoutRel r dom labMap clsSet discSet dirMap x ((Ly.extendLab n).labIdx r x i v) z ↔
      dom x z ∧ choice z = v :=
  layoutRel_choice_of_labKey (Ly.extendLab n) hr x (by simpa only [PlusFoldLayout.extendLab, List.length_range] using hi)
    choice (fun z hz => by simpa only [PlusFoldLayout.extendLab, List.getElem_range] using hch z hz) v z

end Layout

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
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

/-- The encoding of a key with names. -/
abbrev pairKeyB : BitEncoding (PlusPairKey X) := prodBitEncoding (lKeyB X) (listBitEncoding NB)

/-- The encoding of the input of a query. -/
local notation "𝐐𝐁" => prodBitEncoding (prodBitEncoding (InputBits D) NB) (listBitEncoding (finBitEncoding 𝐝))

variable (x₀ : 𝐒𝐥) (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r₁ r₂ r' Kp M K : ℕ} (hKp : 𝐝 ^ Kp ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r') (hK : 𝐝 ^ K ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin 𝐭𝐥)
  (words : List GroupWordNode) (nk : Input D → List (PlusPairKey X))
  (nkP : Program (Input D) (List (PlusPairKey X)) (InputBits D) (listBitEncoding (pairKeyB X)))
  (hidP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin 𝐭𝐥) 𝐐𝐁 (finBitEncoding 𝐭𝐥))

/-! ## The code of the names at the coordinates of a key with names -/

section Hid

/-- The input of a query. -/
abbrev plusQxP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Input D) 𝐐𝐁 (InputBits D) :=
  (projectFirst _ _).comp (projectFirst _ _)

/-- The label of a query. -/
abbrev plusQlP : Program ((Input D × ℕ) × List (Fin 𝐝)) ℕ 𝐐𝐁 NB := (projectSecond _ _).comp (projectFirst _ _)

/-- The tuple of a query. -/
abbrev plusQzP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List (Fin 𝐝)) 𝐐𝐁 (listBitEncoding (finBitEncoding 𝐝)) :=
  projectSecond _ _

/-- **The code of the names at the coordinates of the key with names at a place** (the query input carries the
place): the names of the runs at the coordinates, read by `hidP`, coded as a list of at most `M` values; `0` without a
closed text. -/
def plusHidQP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r₂) 𝐐𝐁 (finBitEncoding r₂) :=
  let jsP : Program ((Input D × ℕ) × List (Fin 𝐝)) (List ℕ) 𝐐𝐁 (listBitEncoding NB) :=
    (projectSecond _ _).comp (getDP (plusQlP X) (nkP.comp (plusQxP X)) ([], []))
  let valsP := mapWithProgram jsP (hidP.comp
    (((inProgram (plusQxP X)).fanout (entProgram NB)).fanout (inProgram (plusQzP X))))
  ifProgram ((plusHasTextP X S).comp (plusQxP X))
    ((finListCodeP (textLabelCount_pos_plus X) hM).comp valsP)
    (constant _ _ ⟨0, plusHidLab_pos X hM⟩)

/-- **The program reads the code of the names at the coordinates of the key with names** on the domain of the fold,
when `nkP` prints the keys with names and `hidP` the names of the runs at every tuple of `Inv`. -/
theorem plusHidQP_read (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (x : Input D) (i : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) (hz : plusFoldDom X S words x z) :
    (plusHidQP X S hM nkP hidP).run ((x, i), List.ofFn z) = plusTextHidLab X hM hid (nk x) (plusFoldText X S x) i z := by
  simp only [plusHidQP, ifProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    getDP_run, constant_run, mapWithProgram_run, inProgram_run, entProgram_run, plusHasTextP_run, hnk]
  have aux : ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)), plusFoldText X S x = o →
      ∀ (z : Fin (plusTextArity X o) → Fin 𝐝), plusTextDom X words o z →
      (if o.isSome = true then
          (finListCodeP (textLabelCount_pos_plus X) hM).run
            (((nk x).getD i ([], [])).2.map fun j => hidP.run ((x, j), List.ofFn z))
        else ⟨0, plusHidLab_pos X hM⟩) = plusTextHidLab X hM hid (nk x) o i z := by
    intro o ho z hz
    rcases o with _ | ⟨r, t⟩
    · rfl
    · simp only [Option.isSome_some, ite_true]
      have hv : (((nk x).getD i ([], [])).2.map fun j => hidP.run ((x, j), List.ofFn z)) =
          List.ofFn fun k : Fin ((nk x).getD i ([], [])).2.length => hid r t z (((nk x).getD i ([], [])).2.get k) := by
        apply List.ext_getElem (by simp)
        intro k h1 h2
        simp only [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem]
        exact hhid x r t ho z hz _
      rw [hv]
      by_cases hj : ((nk x).getD i ([], [])).2.length ≤ M
      · rw [finListCodeP_run _ hM hj]
        simp only [plusTextHidLab, hj, dite_true]
        rfl
      · rw [finListCodeP_long _ hM (by rw [List.length_ofFn]; exact hj)]
        simp only [plusTextHidLab, hj, dite_false]
  exact aux (plusFoldText X S x) rfl z hz

end Hid

/-! ## The query of the maps with the keys with names -/

section LabQueryH

/-- The label keys of the keys with names, as a program. -/
def plusNkLabP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)) :=
  (mapFramedList (projectFirst (lKeyB X) (listBitEncoding NB))).comp nkP

theorem plusNkLabP_run (hnk : ∀ x, nkP.run x = nk x) (x : Input D) :
    (plusNkLabP X nkP).run x = (nk x).map Prod.fst := by
  simp only [plusNkLabP, Program.comp_run, mapFramedList_run, hnk]
  rfl

/-! ## The query of the labels of the fold with the keys with names -/

variable {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] [NeZero r'] (Sh : DiscShapes Kf Vf r')
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D) (listBitEncoding (foldDiscEntryBits Sh.count)))
  (chooseP : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r') 𝐐𝐁 (finBitEncoding r'))
  (out : Fin Sh.count → Fin r' → List (Fin r') → Fin r')

/-- **The query of the labels of the fold at `D⁺` with the keys with names, from the names of the runs**
(Lemma 14.36; the fact `hread` of `plusTable_14_36_at_plus_gateH`): `plusQueryH_read` at the label keys of the keys with
names printed by `plusNkLabP` and the codes of their names read by `plusHidQP`, when `nkP` prints the keys with names
and `hidP` the names of the runs at every tuple of `Inv`. -/
theorem plusQueryH_read_of_names (hnk : ∀ x, nkP.run x = nk x)
    (hhid : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ z : PlusTextTuple X r t,
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words z →
      ∀ j, hidP.run ((x, j), List.ofFn z) = hid r t z j)
    (H : ℕ) (hout : ∀ s v cs, H < cs.length → out s v cs = 0) :
    ∃ query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
        (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
        (finBitEncoding r'),
      ∀ x i a, plusFoldDom X S words x a →
        query.run ((x, i), List.ofFn a) =
          PlusFoldLayout.layoutLab r'
            (plusLabMapH X hKp hM h12 hid words S hK (fun x => (plusCatP X S x₀ restP).run x) nk)
            (plusDirCodes X S Sh entsP chooseP out) x i a :=
  plusQueryH_read X S x₀ restP hK hKp hM h12 hid words nk (plusNkLabP X nkP) (plusHidQP X S hM nkP hidP) Sh entsP
    chooseP out (plusNkLabP_run X nk nkP hnk) (plusHidQP_read X S hM hid words nk nkP hidP hnk hhid) H hout

end LabQueryH

end SymPlGH.Paper.Section14Record
