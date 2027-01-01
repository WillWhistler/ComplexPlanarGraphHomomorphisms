module

public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14DiscHiddenTurns
public import SymPlGH.Paper.Section14DiscLinkedDefs

/-!
# The expansion and the disc of its root: the labelled simulation (Lemma 14.36, with Lemmas 14.43 and 14.55)

The table `F` of the expansion `D⁺` is read on its text (`runText`): the tree of the expressions, a transport table
at every port passed by a side of the map of a rotated form. The discs of Lemma 14.43 write `D⁺` as the composite of
the parts of the family of the root (`flatten` of the term of the disc of the root): at the map of a rotated form the
inclusions of the wires of its sides, the crossings of their colour legs and the adjoints of the inclusions
(Section 14.10, the expansion). Both texts have the same value (Lemma 14.43). Their variables differ: the text of the
disc has variables at the inclusions, and its composites carry identities and cups letter by letter.

A **bridge** from a closed text `T` to a closed text `D` carries:

* `ι`, the position of `T` read at each position of `D`, where there is one, and `π`, the permutation of the slots
  between the lifts of the two positions (the identity where the lifts agree), and `πc`, that of the codes at a
  variable of `D`;
* `w`, the slots at the other positions of `D`, as a function of a tuple of `T`;
* `κ`, the variable of `T` read at each variable of `D`, where there is one;
* `coord`, the coordinate of the closed expression of `T` at a coordinate of that of `D`, where there is one.

The tuple `B.tuple z` of `D` is `z` read through `ι` and moved by `π`, and `w z` elsewhere. `T` may have positions that `D` does not
read (the readers at the intermediate currents of a transport), and `D` positions that `T` does not have (the
inclusions).

* `PlusTextBridge.E1`: on the support of `T` the table of `T` at `z` is the table of `D` at `B.tuple z`; a tuple is in
  the support of `T` exactly when it lies in `Inv`, carries the forced names (`ok`) and its tuple is in the support
  of `D`; every tuple of the support of `D` is the tuple of a tuple of the support of `T`;
* `PlusTextBridge.E2`: the support of `T` maps into `Inv` of `D`; on the support of `T` a tuple of `T` is determined by its
  tuple of `D` (`Forced`: the positions of `T` alone carry the names forced by the run); the labels named at the
  variables, the names of the runs and the prescribed labels of the root agree at corresponding variables and
  coordinates;
* `PlusTextBridge.E3`: `B.tuple` is a bijection between the supports with equal values (`PlusTextBridge.e3_of_e1`,
  `PlusTextBridge.supp_iff_of_e1`).

At a record of the run: `PlusDiscText`, the closed text of a disc; `PlusDiscText.IsRoot`, the disc of the root node of
the record; `PlusTextDiscBridged`, at every outcome the closed text of the expansion is bridged to the closed text of
the disc of the root with `E1` and `E2` at every list of words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.UnitEquation

attribute [local instance] Classical.propDecidable

section Bridge

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- **The number of positions at the lifts of a closed text.** -/
abbrev plusTextArityOf {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) : ℕ :=
  ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j

/-- **The tuples of a closed text**: a slot at every position at the lifts. -/
abbrev plusTextTupleOf {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) : Type :=
  Fin (plusTextArityOf hE) → Fin (plusTDatum X R ex).slotWidth

/-- **The names of the runs of a closed text**: the codes read from the turns of the chains (Lemma 14.55 (b)). -/
abbrev plusTextHidOf (ws : WordProgram) {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) :
    plusTextTupleOf hE → ℕ → Fin (textLabelCount (plusTDatum X R ex)) :=
  plusHiddenName ws hE (plusDiscTurns ws hE)

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}

set_option maxHeartbeats 400000 in
/-- **A bridge from a closed text `T` to a closed text `D`**: the position of `T` read at each position of `D`, where
there is one (`ι`), with the permutation of the slots between the lifts of the two positions (`π`) and of the codes
of a keyed variable (`πc`); the slots at the other positions of `D` as a function of a tuple of `T` (`w`); the variable of `T`
read at each variable of `D`, where there is one (`κ`); the coordinate of the closed expression of `T` at a
coordinate of that of `D`, where there is one (`coord`); and the condition on a tuple of `T` that its positions that
`D` does not read carry the names forced by the run (`ok`). -/
structure PlusTextBridge (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) where
  ι : Fin (plusTextArityOf hD) → Option (Fin (plusTextArityOf hT))
  π : Fin (plusTextArityOf hD) → Equiv.Perm (Fin (plusTDatum X R ex).slotWidth)
  πc : Fin psD.length → Equiv.Perm (Fin (textLabelCount (plusTDatum X R ex)))
  w : plusTextTupleOf hT → plusTextTupleOf hD
  κ : Fin psD.length → Option (Fin psT.length)
  coord : ℕ → Option ℕ
  ok : plusTextTupleOf hT → Prop

variable {hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT)}
  {hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)}

namespace PlusTextBridge

variable (B : PlusTextBridge hT hD)

/-- **The tuple of `D` at a tuple `z` of `T`**: at a position read off `T` the slot of `z` there moved by the
permutation of the position, the slots `w z` elsewhere. -/
def tuple (z : plusTextTupleOf hT) : plusTextTupleOf hD :=
  fun k => match B.ι k with
    | some j => B.π k (z j)
    | none => B.w z k

theorem tuple_of_some (z : plusTextTupleOf hT) {k : Fin (plusTextArityOf hD)} {j : Fin (plusTextArityOf hT)}
    (hk : B.ι k = some j) : B.tuple z k = B.π k (z j) := by
  unfold tuple
  rw [hk]

theorem tuple_of_none (z : plusTextTupleOf hT) {k : Fin (plusTextArityOf hD)} (hk : B.ι k = none) :
    B.tuple z k = B.w z k := by
  unfold tuple
  rw [hk]

/-- **E1, the values**: on the support of the table of `T`, the table of `T` at `z` is the table of `D` at
`B.tuple z`. -/
def TableEq : Prop :=
  ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → plusLiftedTable wsT hT z = plusLiftedTable wsD hD (B.tuple z)

/-- **E1, the support of `T`**: a tuple of `T` is in the support of its table exactly when it lies in `Inv`, carries
the forced names, and its tuple of `D` is in the support of the table of `D`. -/
def SuppIff (words : List GroupWordNode) : Prop :=
  ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 ↔
    plusInv (le_refl _) (plusX X R ex) wsT hT words z ∧ B.ok z ∧ plusLiftedTable wsD hD (B.tuple z) ≠ 0

/-- **E1, the other extensions**: every tuple of the support of the table of `D` is the tuple of a tuple of the
support of the table of `T`. -/
def TableZero : Prop :=
  ∀ y : plusTextTupleOf hD, plusLiftedTable wsD hD y ≠ 0 → ∃ z, plusLiftedTable wsT hT z ≠ 0 ∧ y = B.tuple z

/-- **E1**: the labelled simulation of the tables. -/
structure E1 (words : List GroupWordNode) : Prop where
  tableEq : B.TableEq
  suppIff : B.SuppIff words
  tableZero : B.TableZero

/-- **E2, `Inv`**: every tuple of the support of the table of `T` maps into `Inv` of `D`. -/
def InvMaps (words : List GroupWordNode) : Prop :=
  ∀ z : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → plusInv (le_refl _) (plusX X R ex) wsD hD words (B.tuple z)

/-- **E2, the positions of `T` alone carry forced names**: on the support of the table of `T` a tuple is determined by
its tuple of `D` (the readers of `T` at the intermediate currents of a transport carry the names that the run forces,
the names translated at the transports). -/
def Forced : Prop :=
  ∀ z z' : plusTextTupleOf hT, plusLiftedTable wsT hT z ≠ 0 → plusLiftedTable wsT hT z' ≠ 0 →
    B.tuple z = B.tuple z' → z = z'

/-- **E2, the labels**: the label named by `B.tuple z` at a variable of `D` read off `T` is the label named by `z` at
that variable of `T`, moved by the permutation of the codes of the variable. -/
def LabMaps : Prop :=
  ∀ (z : plusTextTupleOf hT) (cz : Fin psT.length → Fin (textLabelCount (plusTDatum X R ex))),
    plusLab wsT hT z = some cz →
      ∃ cz', plusLab wsD hD (B.tuple z) = some cz' ∧ ∀ v v', B.κ v = some v' → cz' v = B.πc v (cz v')

/-- **E2, the coordinates of the variables**: the coordinate of a variable of `D` read off `T` corresponds to the
coordinate of that variable of `T`. -/
def VarCoords : Prop :=
  ∀ (v : Fin psD.length) (v' : Fin psT.length), B.κ v = some v' → B.coord (psD.get v) = some (psT.get v')

/-- **E2, the names of the runs**: on `Inv` of `T`, the names of the runs at keyed variables agree, moved by the
permutation of the codes of the variable. -/
def NamesMap (words : List GroupWordNode) : Prop :=
  ∀ z : plusTextTupleOf hT, plusInv (le_refl _) (plusX X R ex) wsT hT words z →
    ∀ v v', B.κ v = some v' → plusTextHidOf wsD hD (B.tuple z) (psD.get v) = B.πc v (plusTextHidOf wsT hT z (psT.get v'))

/-- **E2, the root**: on `Inv` of `T`, the prescribed labels of the root at keyed variables agree, moved by the
permutation of the codes of the variable (the labelling of the root is their completion, Lemma 14.55). -/
def RootMap (words : List GroupWordNode) : Prop :=
  ∀ z : plusTextTupleOf hT, plusInv (le_refl _) (plusX X R ex) wsT hT words z →
    ∀ v v', B.κ v = some v' →
      plusRootPres wsD hD (plusTextHidOf wsD hD) (B.tuple z) (psD.get v) =
        (plusRootPres wsT hT (plusTextHidOf wsT hT) z (psT.get v')).map (B.πc v)

/-- **E2**: `Inv`, the forced names of the positions of `T` alone, the labels, the coordinates of the variables, the
names of the runs and the root are carried along the bridge. -/
structure E2 (words : List GroupWordNode) : Prop where
  inv : B.InvMaps words
  forced : B.Forced
  lab : B.LabMaps
  vars : B.VarCoords
  names : B.NamesMap words
  root : B.RootMap words

/-- **E3, the supports**: `B.tuple` is a bijection from the support of the table of `T` onto the support of the
table of `D` with equal values, and the support of `T` is read off `Inv`, the forced names and the support of `D`. -/
structure E3 (words : List GroupWordNode) : Prop where
  supp : B.SuppIff words
  value : B.TableEq
  image : B.TableZero
  inj : B.Forced

variable {B}

/-- **E1 and E2 give E3.** -/
theorem e3_of_e1 {words : List GroupWordNode} (h1 : B.E1 words) (h2 : B.E2 words) : B.E3 words :=
  ⟨h1.suppIff, h1.tableEq, h1.tableZero, h2.forced⟩

/-- **The support of `T` in terms of the support of `D`** (from E1). -/
theorem supp_iff_of_e1 {words : List GroupWordNode} (h : B.E1 words) (z : plusTextTupleOf hT) :
    plusLiftedTable wsT hT z ≠ 0 ↔
      plusInv (le_refl _) (plusX X R ex) wsT hT words z ∧ B.ok z ∧ plusLiftedTable wsD hD (B.tuple z) ≠ 0 :=
  h.suppIff z

end PlusTextBridge

end Bridge

/-! ## At the records of the run -/

section Run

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

/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

set_option maxHeartbeats 1000000 in
/-- **The closed text of a disc** of a record: the closed expression and the coordinates of the variables of the
expansion of its term over the program of the record. -/
structure PlusDiscText (Cp : FramedCyclicPresentation D period') (r : Record) where
  Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
  E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []
  ps : List ℕ
  hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
    (flatten (concreteCat X) r.program (Δ.term (𝐊 r))) = some (⟨[], [], E⟩, ps)

variable {X}

/-- **The disc of a closed text is the disc of the node `root`** of the record (Lemma 14.43), with the legs of the
discs. -/
def PlusDiscText.IsRoot {r : Record} (t : PlusDiscText X Cp r) (root : ℕ) : Prop :=
  Record.discAt (concreteCat X) (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
    (recordKit X Cp.tagPeriod) r root = some t.Δ

variable (X) in
/-- **The closed text of the expansion is bridged to the closed text of the disc of the root** at every outcome of
the run: a bridge with `E1` and, at every list of words, `E2`. -/
def PlusTextDiscBridged (S : Section14Concrete X Cp) : Prop :=
  ∀ (x : Input D) (r : Record) (root : ℕ), (S.pieces.run x).outcome = some (r, root) →
    ∀ t : PlusClosedText X Cp r, ∃ (tD : PlusDiscText X Cp r), tD.IsRoot root ∧
      ∃ B : PlusTextBridge t.hE tD.hE, ∀ words, B.E1 words ∧ B.E2 words

end Run

end SymPlGH.Paper.Section14Record
