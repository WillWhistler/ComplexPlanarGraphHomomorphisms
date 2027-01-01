module

public import SymPlGH.Problem.Original.OriginalHostBracket
public import SymPlGH.Problem.Original.OriginalHostPaidProduct
public import SymPlGH.Problem.SavedHostNativeCoordinates
public import SymPlGH.Problem.NativeSource.NativeSourceOneBankChart
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.ArchivedHostLeafPaths

/-!
# Realize the issued saved host interval on its own complete tape
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted FieldReaderCycle FramedProductData RightEntranceCarriers
open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.NativeFringeEntry
open scoped Matrix Kronecker

variable {q period phasePeriod n : ℕ} [Nonempty (Fin q)]
  {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {V : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {C : D.RightEntranceCarriers V period phasePeriod}
  {L : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  (chart : C.OriginalHostPacketChart L)

local notation "SRC" => C.source L
local notation "Base" => nativeSourceOne C.large
local notation "Segment" => NativeSourceOneSegment (SRC) (Base)
local notation "Rows" => Fin q × Fin q

variable {tape : WordDag ℕ n} {ports : ℕ → PortRow D.residuePalette}
  (directory : ℕ → NativeArchivedHostStrip tape ports (C.source L) (nativeSourceOne C.large))
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt
    (sources := C.source L) (one := nativeSourceOne C.large) (nativeFringeControl L V f.2.1))

abbrev PaidSavedHostInterval.intervalWord (tree : SavedHostTree) : Segment :=
  tree.nativePassageWord L V directory (fun f => (fringe f).entry.sourceOneSegment)
open PaidSavedHostInterval

abbrev intervalMatrix (tree : SavedHostTree) : Matrix (Rows) (intervalWord directory fringe tree).val.Index ℂ :=
  Matrix.of fun ab x => tree.nativeWordValue L V directory fringe x ab.1 ab.2

set_option maxRecDepth 1850 in
/-- Use the original decoder and the original paid row or column
embedding at that decoder's exact one-shore output. -/
def fringeTile (side : Bool)
    (F : NativeHostFringeAt (sources := SRC) (one := Base) (nativeFringeControl L V side)) :
    F.entry.sourceOneSegment.basedPacket.cut.PaidMap chart.cut
      (Matrix.of fun ab : Rows => fun x => ({F with input := x} : NativeHostFringeAt _).hostFactor ab.1 ab.2) := by
  cases side
  · let paid := F.entry.placement.paid.series (originalHostPaidRegularRow chart)
    exact paid
  · let paid := F.entry.placement.paid.series (originalHostPaidRegularColumn chart)
    exact paid

set_option maxRecDepth 2000 in
def productTile (A B : Segment)
    {f : Matrix (Rows) A.val.Index ℂ} {g : Matrix (Rows) B.val.Index ℂ}
    (left : A.basedPacket.cut.PaidMap chart.cut f) (right : B.basedPacket.cut.PaidMap chart.cut g) :
    (A.cat L V B).basedPacket.cut.PaidMap chart.cut
      (Matrix.of fun ab x =>
        ((Matrix.of fun i j : Fin q => f (i,j) ((A.catCoordinates L V B) x).1) *
          (Matrix.of fun i j : Fin q => g (i,j) ((A.catCoordinates L V B) x).2)) ab.1 ab.2) := by
  rcases A with ⟨⟨a,b,w,u,p,X,F⟩,start,stop⟩
  rcases B with ⟨⟨c,d,z,v,r,Y,G⟩,fromOne,toOne⟩
  change a = (Base) at start
  change b = (Base) at stop
  change c = (Base) at fromOne
  change d = (Base) at toOne
  subst a b c d
  let paid := (left.tensor right).series (originalHostPaidProduct chart)
  have table : staticHostCompositionMatrix * (f ⊗ₖ g) =
      Matrix.of (fun ab : Rows => fun xy : X × Y =>
        ((Matrix.of fun i j : Fin q => f (i,j) xy.1) *
          (Matrix.of fun i j : Fin q => g (i,j) xy.2)) ab.1 ab.2) := by
    ext ⟨i,j⟩ ⟨x,y⟩
    change ((staticHostCompositionMatrix : Matrix (Rows) (Rows × Rows) ℂ) * (f ⊗ₖ g)) (i,j) (x,y) =
      ((Matrix.of fun a b : Fin q => f (a,b) x) * (Matrix.of fun a b : Fin q => g (a,b) y)) i j
    simp [Matrix.mul_apply,staticHostCompositionMatrix,Fintype.sum_prod_type,
      ite_and,ite_mul]
  exact table ▸ paid

private def numberedGadget {a : ℕ} {word : Fin a → Bool} (G : ResidueBoundaryGadget D.residuePalette word) :=
  (G.input,List.ofFn (NativeRailPiece.localSocketNumber ∘ G.ports))

omit [Nonempty (Fin q)] in
private theorem paidMap_matrixCast_numbered {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → D.residuePalette.PortCurrent} {t : Fin b → D.residuePalette.PortCurrent}
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding u p X)
    (B : NativePacketCut D.residuePalette D.presentation.field.complexEmbedding v t Y)
    {f g : Matrix Y X ℂ} (same : f = g) (F : A.PaidMap B f) :
    numberedGadget ((same ▸ F : A.PaidMap B g).placed.gadget) = numberedGadget F.placed.gadget := by
  cases same
  rfl

set_option maxRecDepth 2700 in
omit [Nonempty (Fin q)] in
private theorem productTile_numbered (A B : Segment)
    {f : Matrix Rows A.val.Index ℂ} {g : Matrix Rows B.val.Index ℂ}
    (left : A.basedPacket.cut.PaidMap chart.cut f) (right : B.basedPacket.cut.PaidMap chart.cut g) :
    numberedGadget ((productTile chart A B left right).placed.gadget) =
      numberedGadget ((left.placed.parallel right.placed).series (originalHostPaidProduct chart).placed).gadget := by
  rcases A with ⟨⟨a,b,w,u,p,X,F⟩,start,stop⟩
  rcases B with ⟨⟨c,d,z,v,r,Y,G⟩,fromOne,toOne⟩
  change a = (Base) at start
  change b = (Base) at stop
  change c = (Base) at fromOne
  change d = (Base) at toOne
  subst a b c d
  unfold productTile
  exact paidMap_matrixCast_numbered _ _ _ ((left.tensor right).series (originalHostPaidProduct chart))

set_option maxRecDepth 2100 in
def bracketTile (A W : Segment) {f : Matrix (Rows) A.val.Index ℂ}
    (child : A.basedPacket.cut.PaidMap chart.cut f) :
    (W.dual.cat L V (A.cat L V W)).basedPacket.cut.PaidMap chart.cut
      (Matrix.of fun ab x =>
        let sides := W.dual.catCoordinates L V (A.cat L V W) x
        let inner := A.catCoordinates L V W sides.2
        W.basedPacket.sourceOneArchiveRead.whole.block (W.dualCoordinates sides.1) inner.2
          (Matrix.of fun i j => f (i,j) inner.1) ab.1 ab.2) := by
  rcases A with ⟨⟨a,b,w,u,p,X,F⟩,start,stop⟩
  rcases W with ⟨⟨c,d,z,v,r,Y,G⟩,fromOne,toOne⟩
  change a = (Base) at start
  change b = (Base) at stop
  change c = (Base) at fromOne
  change d = (Base) at toOne
  subst a b c d
  exact originalHostBracket G chart child

attribute [local irreducible] NativeSourceOneSegment.cat NativeSourceOneSegment.dual

set_option maxRecDepth 2600 in
/-- The actual saved tree becomes a paid native operator. Its input
is the whole signed tape, and its field numerator uses the same native
entries as the issued interval's pointwise scalar. -/
def paidInterval : (tree : SavedHostTree) →
    (intervalWord directory fringe tree).basedPacket.cut.PaidMap chart.cut
      (intervalMatrix directory fringe tree)
  | .leaf none _ => originalHostPaidUnit chart
  | .leaf (some f) _ => fringeTile chart f.2.1 (fringe f)
  | .unary j _ body => by
    let tiled := bracketTile chart (intervalWord directory fringe body) (directory j).sourceOneSegment
      (f := intervalMatrix directory fringe body) (paidInterval body)
    exact tiled
  | .binary _ _ first last => by
    let tiled := productTile chart (intervalWord directory fringe first) (intervalWord directory fringe last)
      (f := intervalMatrix directory fringe first) (g := intervalMatrix directory fringe last)
      (paidInterval first) (paidInterval last)
    exact tiled

set_option maxRecDepth 2700 in
/-- A binary archived body has the literal graph and contour of
its two paid children followed by the host product. The checked
matrix-coordinate transport preserves the original marked numbers. -/
theorem paidInterval_binary_numbered (tag : Unit) (hints : List Unit) (first last : SavedHostTree) :
    let actual := (paidInterval chart directory fringe (.binary tag hints first last)).placed.gadget
    let joined := (((paidInterval chart directory fringe first).placed.parallel
      (paidInterval chart directory fringe last).placed).series (originalHostPaidProduct chart).placed).gadget
    actual.input = joined.input ∧
      List.ofFn (NativeRailPiece.localSocketNumber ∘ actual.ports) =
        List.ofFn (NativeRailPiece.localSocketNumber ∘ joined.ports) := by
  have read := productTile_numbered chart (intervalWord directory fringe first) (intervalWord directory fringe last)
    (paidInterval chart directory fringe first) (paidInterval chart directory fringe last)
  exact ⟨congrArg Prod.fst read,congrArg Prod.snd read⟩

/-- The complete saved interval with its literal operand, exact matrix
reader and measured payment. The word table that supplies the reader
is independent of the resulting interval. -/
abbrev PaidIntervalRead :=
  Σ word : Segment, Σ value : word.val.Index → Matrix (Fin q) (Fin q) ℂ,
    word.basedPacket.cut.PaidMap chart.cut (Matrix.of fun ab x => value x ab.1 ab.2)

end SymPlGH.Record.SavedHostTree
