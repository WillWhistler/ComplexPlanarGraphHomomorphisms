module

public import SymPlGH.Paper.Section14PlusC1Shape
public import SymPlGH.Paper.Section14PlusC1Pieces
public import SymPlGH.Paper.Section14PlusC1ArrConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilyCandRun

/-!
# The programs of an entry of Rule 1 of the list of the keys (proof of Lemma 14.36)

On the input of the conversion of a key of the list of the keys to an entry of the fold (its index, its entry of the
family with its station, and the input), an entry of Rule 1 has its shape (`c1ShapeP`: the cut items of the arrangement
of its body, the members of the family of local matrices for its local labels, its station), its rows (`c1RowsInP`:
the earlier rows of the candidate keys, for every choice) and its pieces (`c1PcInP`: the symbolic pieces of the shape
at the index of the local label and the indices of the direction relations of the candidate rows, a piece using a
later row dropped).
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

open SymPlGH.Evaluation.Summation (FramePiece frameDefBits)

variable {N Dn : ℕ} (arrP : Program (Input D × ℕ) (ArrBItems (𝐏).R.letters N Dn) (prodBitEncoding (InputBits D) NB)
  (arrItemsBits (𝐏).R.letters N Dn))

/-- **The cut items of the arrangement of the body of the key of an input of the conversion.** -/
def c1ArrInP : Program 𝐈𝐧 (ArrBItems (𝐏).R.letters N Dn) 𝐈𝐧𝐁 (arrItemsBits (𝐏).R.letters N Dn) :=
  arrP.comp ((projectSecond _ _).fanout ((projectFirst _ _).comp (projectFirst _ _)))

theorem c1ArrInP_run (y : 𝐈𝐧) : (c1ArrInP X arrP).run y = arrP.run (y.2, y.1.1) := by
  simp [c1ArrInP]

variable {r nb : ℕ} (bankP : Program 𝐈𝐧 (Fin r → Fin nb) 𝐈𝐧𝐁 (finTypeBits (Fin r → Fin nb)))
  {Ex : Type} [Fintype Ex] [DecidableEq Ex] (exP : Program 𝐈𝐧 Ex 𝐈𝐧𝐁 (finTypeBits Ex))

/-- **The shape of the key of an input of the conversion**: the cut items of the arrangement of its body with the
further finite data of its key, the members printed by the bank program for its local labels, and its station. -/
def c1ShapeP : Program 𝐈𝐧 (PlusC1Code X 𝐑 𝐞𝐱 (N := N) (Dn := Dn) (r := r) (nb := nb) (Ex := Ex)) 𝐈𝐧𝐁
    (finTypeBits _) :=
  (ofFiniteDomain (prodBitEncoding (prodBitEncoding (arrItemsBits (𝐏).R.letters N Dn) (finTypeBits Ex))
      (prodBitEncoding (finTypeBits (Fin r → Fin nb)) (finTypeBits (𝐎)))) (finTypeBits _)
      (fun p : (ArrBItems (𝐏).R.letters N Dn × Ex) × (Fin r → Fin nb) × (𝐎) =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2))).comp
    (((c1ArrInP X arrP).fanout exP).fanout
      (bankP.fanout ((projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _)))))

theorem c1ShapeP_run (y : 𝐈𝐧) :
    (c1ShapeP X arrP bankP exP).run y =
      ((arrP.run (y.2, y.1.1), exP.run y), bankP.run y, y.1.2.2.1, y.1.2.2.2) := by
  simp only [c1ShapeP, Program.comp_run, Program.fanout_run, ofFiniteDomain_run, c1ArrInP_run, projectFirst_run,
    projectSecond_run]
  rfl

variable (ep : Program (Input D) (List (DiscEntry 𝐏 × (𝐎))) (InputBits D)
      (listBitEncoding (prodBitEncoding (discEntryBits _) (finTypeBits _))))

/-- **The rows of an entry of Rule 1**: every one of the `r` choices has the rows of the candidate keys, only the
earlier rows kept. -/
def c1RowsInP : Program 𝐈𝐧 (List (List ℕ)) 𝐈𝐧𝐁 (listBitEncoding (listBitEncoding NB)) :=
  safeC1RowsP c1CandParentP (c1CandRowsP ep (c1ArrInP X arrP) r)

theorem c1RowsInP_hrow (y : 𝐈𝐧) (v : ℕ) : ∀ p ∈ ((c1RowsInP X arrP (r := r) ep).run y).getD v [], p < y.1.1 :=
  safeC1RowsP_hrow _ _ y v

variable (dir : Fin r → (𝐌).PRow) (topC : Fin r → (plusTDatum X 𝐑 𝐞𝐱).Perms) (brep : Fin nb → (𝐌).LMat)
  (itemsF : ArrCode (𝐔).letters → Ex → Equiv.Perm 𝐕 → Fin r →
    List (C1RItem (𝐔).withMirrors.signature (plusTDatum X 𝐑 𝐞𝐱).Perms (fun a => (𝐔).readerCount a) (Equiv.Perm 𝐕) (𝐌).blocks))
  (tailF : ArrCode (𝐔).letters → Ex → Equiv.Perm 𝐕 → Fin r →
    C1RTail (𝐔).withMirrors.signature (plusTDatum X 𝐑 𝐞𝐱).Perms (fun a => (𝐔).readerCount a))
  (baseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB) (lP : Program (ℕ × 𝐈𝐧) ℕ (prodBitEncoding NB 𝐈𝐧𝐁) NB)

/-- **The pieces of an entry of Rule 1**: the symbolic pieces of its shape at the index of the local label and the raw
indices of the direction relations of the candidate rows, a piece using a row that is not earlier dropped. -/
def c1PcInP : Program 𝐈𝐧 (Option (List FramePiece)) 𝐈𝐧𝐁 (optionBitEncoding frameDefBits) :=
  c1PiecesP (c1ShapeP X arrP bankP exP) (safeC1CutP r baseP c1CandParentP)
    (c1Tab X 𝐑 𝐞𝐱 dir topC brep itemsF tailF) lP
    (rawC1DirP (𝐌).blocks r baseP (c1CandRowP ep (c1ArrInP X arrP)) c1CandParentP)

theorem c1PcInP_run (y : 𝐈𝐧) :
    (c1PcInP X arrP bankP exP ep dir topC brep itemsF tailF baseP lP).run y =
      some (safeC1Pieces (plusDiscIdx (r := r) (baseP.run y) y.1.1)
        ((c1Tab X 𝐑 𝐞𝐱 dir topC brep itemsF tailF ((c1ShapeP X arrP bankP exP).run y)).map
          (c1SymPiece (fun l => lP.run (l, y)) (fun d =>
            (rawC1DirP (𝐌).blocks r baseP (c1CandRowP ep (c1ArrInP X arrP)) c1CandParentP).run (d, y))))) := by
  rw [c1PcInP, c1PiecesP_run, safeC1CutP_run]
  rfl

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- **The arrangement code of the cut items of a bounded list** is the list with the word of no letter. -/
theorem c1ArrOf_itemsClip {n : ℕ} (l : List (ArrItem n)) (hb : ∀ x ∈ l, x.Bnd N) (hl : l.length ≤ Dn) :
    c1ArrOf (itemsClip (N := N) (Dn := Dn) l) = (l, [[]]) := by
  obtain ⟨L, hL⟩ := itemsClip_isSome l hb hl
  rw [hL, c1ArrOf, Option.map_some, Option.getD_some, itemsClip_eq_some hL]

/-- The base of the local labels of a given entry: none. -/
def c1LocBaseP : Program 𝐈𝐧 ℕ 𝐈𝐧𝐁 NB := constant _ NB 0

end SymPlGH.Paper.Section14Record
