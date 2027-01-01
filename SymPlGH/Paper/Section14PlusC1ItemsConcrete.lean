module

public import SymPlGH.Paper.Section14PlusC1Entry
public import SymPlGH.Paper.Section14PlusDiscC1KeyLayout
public import SymPlGH.Paper.Section14PlusDiscC1ItemsE

/-!
# The items and the last leg of a key of Rule 1 at a local label, from finite data (proof of Lemma 14.36)

The numbers of the front of a key of Rule 1 at the positions of its legs are read off its local label through the
kinds of its legs and the sizes of the name component of its key (`c1NumOfEx`); the items and the last leg of the key
at a local label are then functions of its arrangement code, these finite data and the local label (`c1ItemsFE`,
`c1TailFE`), the tables of the shapes of the entries of Rule 1.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod



open SymPlGH.Paper.StepsDiscs

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C
variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)


local notation "𝐏" => plusDataAt X 𝐑 𝐞𝐱
local notation "𝐃𝐱" => Disc Letter (SymPlGH.Paper.Section14Composite.Piece 𝐏)
local notation "𝐎" => Equiv.Perm 𝐕 × Fin (𝐌).blocks

local notation "𝐔" => plusRD X 𝐑 𝐞𝐱
local notation "𝐋" x => plusRunList X H.concrete x
local notation "𝐈𝐧" => C1CandIn 𝐏 (𝐎) (Input D)
local notation "𝐈𝐧𝐁" => c1CandBits 𝐏 (𝐎) (InputBits D)
local notation "𝐲" x:max i:max hi:max =>
  (((i, plusRunEntry X H.concrete x ((𝐋 x)[i]'hi)), x) : 𝐈𝐧)


local notation "𝐄" => (𝐔).withMirrors.signature
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a

/-- **The finite data of the legs of a key of Rule 1**: the kinds of its legs (at a variable of the text or at a hidden
reader), the number of the turn indices in the name component of its key, and the length of that component. -/
abbrev C1LegEx (Dn M : ℕ) : Type := BoundedList Bool Dn × Fin (M + 1) × Fin (M + 1)

/-- **The numbers of the front of a key of Rule 1 at a local label**, read off the local label by the data of its
legs. -/
def c1NumOfEx {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M) (l : Fin r') :
    ℕ → ∀ x, Fin ((𝐫𝐝) x) :=
  c1NumOfE X r₁ r₂ ex.2.2 (fun m => ex.1.1.getD m false) (c1LegPosE a.1 a.2) ex.2.1 l

/-- **The items of a key of Rule 1 at a local label**, from its arrangement code and the data of its legs. -/
def c1ItemsFE {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : List (C1RItem 𝐄 (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (Equiv.Perm 𝐕) (𝐌).blocks) :=
  c1ItemsE (M := 𝐌) (S := 𝐄) (𝐓𝐋𝐔) a.1 a.2 (c1NumOfEx X r₁ r₂ a ex l)

/-- **The last leg of a key of Rule 1 at a local label**, from its arrangement code and the data of its legs. -/
def c1TailFE {Dn M r' : ℕ} (r₁ r₂ : ℕ) (a : ArrCode (𝐔).letters) (ex : C1LegEx Dn M)
    (_ : Equiv.Perm 𝐕) (l : Fin r') : C1RTail 𝐄 (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) :=
  c1TailE (R := plusTDatum X 𝐑 𝐞𝐱) (S := 𝐄) a.1 a.2 (c1NumOfEx X r₁ r₂ a ex l)

/-! ## The data of the legs, as a program -/

section LegExP

open SymPlGH.Record.Direct.CompileProg (BB)

variable {I : Type} {eI : BitEncoding I} (Dn M : ℕ)

/-- A list of at most `Dn` kinds, as the list itself. -/
def c1KindsVal (k : BoundedList Bool Dn) : List Bool := k.1

/-- **A list of kinds cut at `Dn`**, as a program (the empty list past `Dn`). -/
def c1KindsCutP : Program (List Bool) (BoundedList Bool Dn) (listBitEncoding BB) (finTypeBits _) :=
  exactFiniteTagLookupProgram (listBitEncoding BB) (finTypeBits _)
    (Finset.univ : Finset (BoundedList Bool Dn)).toList (c1KindsVal Dn) ⟨[], Nat.zero_le _⟩

theorem c1KindsCutP_run (ks : List Bool) (h : ks.length ≤ Dn) : (c1KindsCutP Dn).run ks = ⟨ks, h⟩ := by
  have hm : ks ∈ (Finset.univ : Finset (BoundedList Bool Dn)).toList.map (c1KindsVal Dn) :=
    List.mem_map.mpr ⟨⟨ks, h⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have hv := exactFiniteTagLookupProgram_value (listBitEncoding BB) (finTypeBits _)
    (Finset.univ : Finset (BoundedList Bool Dn)).toList (c1KindsVal Dn) ⟨[], Nat.zero_le _⟩ ks hm
  exact Subtype.ext hv

/-- **A number at most `M`**, as a program (`0` past `M`). -/
def c1FinCutP : Program ℕ (Fin (M + 1)) NB (finTypeBits _) :=
  exactFiniteTagLookupProgram NB (finTypeBits _) (List.finRange (M + 1)) Fin.val 0

theorem c1FinCutP_run (k : ℕ) (h : k ≤ M) : (c1FinCutP M).run k = ⟨k, Nat.lt_succ_of_le h⟩ := by
  have hm : k ∈ (List.finRange (M + 1)).map Fin.val := by simp; omega
  exact Fin.ext (exactFiniteTagLookupProgram_value NB (finTypeBits _) (List.finRange (M + 1)) Fin.val 0 k hm)

variable (kindsP : Program I (List Bool) eI (listBitEncoding BB)) (nTP lenP : Program I ℕ eI NB)

/-- **The data of the legs of the key of an input**, as a program. -/
def c1LegExP : Program I (C1LegEx Dn M) eI (finTypeBits _) :=
  (ofFiniteDomain (prodBitEncoding (finTypeBits (BoundedList Bool Dn))
      (prodBitEncoding (finTypeBits (Fin (M + 1))) (finTypeBits (Fin (M + 1))))) (finTypeBits _) id).comp
    (((c1KindsCutP Dn).comp kindsP).fanout (((c1FinCutP M).comp nTP).fanout ((c1FinCutP M).comp lenP)))

theorem c1LegExP_run (y : I) (hk : (kindsP.run y).length ≤ Dn) (hT : nTP.run y ≤ M) (hl : lenP.run y ≤ M) :
    (c1LegExP Dn M kindsP nTP lenP).run y =
      (⟨kindsP.run y, hk⟩, ⟨nTP.run y, Nat.lt_succ_of_le hT⟩, ⟨lenP.run y, Nat.lt_succ_of_le hl⟩) := by
  simp only [c1LegExP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, id, c1KindsCutP_run Dn _ hk,
    c1FinCutP_run M _ hT, c1FinCutP_run M _ hl]

end LegExP

end SymPlGH.Paper.Section14Record
