module

public import SymPlGH.Paper.Section14PlusTextDiscBridge

/-!
# The variables of the expansion and of the disc of its root, by their local tensors (Lemma 14.36, with Lemma 14.43)

Every variable of a closed text (a local tensor, a reader or a selection on a leg) comes from a local tensor of a node
of the expressions. Its **key** (`PlusVarKey`) names it: the local tensor `j` of the node `i` (`occ`), the leg `o` of
that local tensor with the number of the variable of its piece (`leg`), the reader after the transport of a current past the `m`-th port of a side `s` of the map of
a rotated form (`trans`), the reader of a transport (`transport`), and the local tensors of the map of a rotated form
(`rot`). The keys of a text list its variables in the order of their coordinates (`CExpr.expandVars`): a composite and a
tensor product list those of their first factor first.

* `plusVarCount`: the number of variables of a compressed expression;
* `legKeysAt`, `occKeys`: the keys of a local tensor with its legs (`PlusCatalogue.wrapOcc`);
* `treeKeys`, `forestKeys`: the keys of a detached tree (`PlusCatalogue.treeMap`; the disc of the tree,
  `detTree`, lists them in the same order);
* `nodeTextKeys`, `textKeysFrom`: the keys of the expansion node after node (`PlusCatalogue.nodePlus`), the map of a
  rotated form by a given function `rotT`;
* `KeyParts`, `nodeDiscKeys`, `discKeysFrom`: the keys of the parts of the nodes in the family of discs (`nodeParts`):
  of the disc, of the discs and legs of a construction (C1), and of the local tensor in the port, the map of a rotated
  form by a given function `rotD`;
* `Record.textKeys`, `Record.discKeys`: the keys of the expansion of a record and of the disc of its node `root`;
* `plusRunBridge`: the bridge from the closed text of the expansion to the closed text of the disc of the root, read
  through the keys: a variable of the disc reads the variable of the expansion with the same key, a position at the lifts
  the position with the same offset in the block of that variable, and the slots at the other positions are given
  (`fill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations

attribute [local instance] Classical.propDecidable

/-- **The key of a variable**, by the local tensor it comes from. -/
inductive PlusVarKey
  /-- The local tensor `j` of the node `i`. -/
  | occ (i j : ℕ)
  /-- The variable `t` of the piece on the leg `o` of the local tensor `j` of the node `i`. -/
  | leg (i j o t : ℕ)
  /-- The reader after the transport of a current past the port `m` of the side `s` of the map of a rotated form. -/
  | trans (i : ℕ) (s : Bool) (m : ℕ)
  /-- The reader of the transport of the node `i`. -/
  | transport (i : ℕ)
  /-- The local tensor `j` of the map of a rotated form at the node `i` (`none`), or the variable `t` of the piece on
  its leg `o` (`some (o, t)`). -/
  | rot (i j : ℕ) (o : Option (ℕ × ℕ))
  deriving DecidableEq

section Keys

/-- **The number of variables of a compressed expression**: one at a local tensor and at a reader, one per letter at a
selection, none at a table, an identity, a cup or a cap. -/
def plusVarCount {n : ℕ} {S : CouponSignature n} : CExpr S → ℕ
  | .occ _ => 1
  | .read _ => 1
  | .select ls => ls.length
  | .table _ _ _ => 0
  | .identity _ => 0
  | .cup _ => 0
  | .cap _ => 0
  | .comp f g => plusVarCount f + plusVarCount g
  | .tensor f g => plusVarCount f + plusVarCount g

end Keys

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The keys of the legs of a word** of the local tensor `j` of the node `i`, from the leg `offset` on: one for each
variable of the piece on the leg, numbered. -/
def legKeysAt (i j : ℕ) : ℕ → Word → List PlusVarKey
  | _, [] => []
  | offset, a :: rest =>
      (List.range (plusVarCount (leg i j offset a))).map (.leg i j offset ·) ++ legKeysAt i j (offset + 1) rest

/-- **The keys of a local tensor with its legs** (`PlusCatalogue.wrapOcc`): the legs of the source, the tensor, the
legs of the target. -/
def occKeys (i j : ℕ) (u v : Word) : List PlusVarKey :=
  legKeysAt leg i j 0 u ++ [.occ i j] ++ legKeysAt leg i j u.length v

mutual
/-- **The keys of a subtree** of a detached tree of the side `s`, with the counter of its local tensors
(`PlusCatalogue.treeMap`). -/
def treeKeys (i : ℕ) (s : Bool) : RTree → ℕ → List PlusVarKey × ℕ
  | .equality cs, j => forestKeys i s cs j
  | .crossing _ _ _ c, j => treeKeys i s c j
  | .readout _ k _ d, j =>
      (occKeys leg i j [Cat.colourLetter s false] (Cat.wl (Cat.readoutWire s k)), j + d + 1)
  | .corner _, j => ([], j)

/-- The keys of the further subtrees at an equality tensor (`PlusCatalogue.forestMap`): the equality tensor of three
legs, the further subtrees, the first. -/
def forestKeys (i : ℕ) (s : Bool) : RForest → ℕ → List PlusVarKey × ℕ
  | .nil, j => ([], j)
  | .cons t .nil, j => treeKeys i s t j
  | .cons t rest, j =>
      (occKeys leg i j [Cat.colourLetter s false] [Cat.colourLetter s false, Cat.colourLetter s false] ++
          (forestKeys i s rest (treeKeys i s t (j + 1)).2).1 ++ (treeKeys i s t (j + 1)).1,
        (forestKeys i s rest (treeKeys i s t (j + 1)).2).2)
end

variable (K : RecordKit)

/-- The keys of the last local tensors of a detached tree on the wire `m`: the inclusion, the equality tensor of one
leg, and the equality tensor of two legs at the counter `c`. -/
def detTopKeys (i : ℕ) (m : Letter) (c : ℕ) : List PlusVarKey × List PlusVarKey × List PlusVarKey :=
  (occKeys leg i 0 (Cat.wl m) [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false],
    occKeys leg i 1 [] [Cat.colourLetter (Cat.side m) false],
    occKeys leg i c [Cat.colourLetter (Cat.side m) true, Cat.colourLetter (Cat.side m) false] [])

/-! ## The expansion node after node -/

/-- **The keys of the expansion of one node** (`PlusCatalogue.nodePlus`), given those of the earlier nodes; the map of
a rotated form by `rotT` (from the node, its arguments and the keys of the earlier nodes). -/
def nodeTextKeys (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (env : ℕ → List PlusVarKey) (i : ℕ) : ENode → List PlusVarKey
  | .fixed _ s g => occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .fixedMap _ s g => occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))
  | .cup _ => []
  | .ident _ => []
  | .rotMap tR tL j k => rotT i tR tL j k env
  | .juxt a b => env a ++ env b
  | .mtensor a b => env a ++ env b
  | .placeCup _ a _ => env a
  | .rotate a _ => env a
  | .close a _ _ => env a
  | .apply m a => env a ++ env m
  | .mcomp a b => env a ++ env b
  | .scalar _ a => env a
  | .bend a _ => env a
  | .transport _ _ _ => [.transport i]
  | .detached t w =>
      match (K.detached t ws w).src with
      | [m] =>
          (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
            (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
            (treeKeys Cat leg i (Cat.side m) t 2).1 ++
            (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2
      | _ => []

/-- The keys of the expansions of all nodes of an expression list, written after those of an earlier prefix. -/
def textKeysFrom (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) :
    ℕ → List (List PlusVarKey) → List ENode → List (List PlusVarKey)
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      textKeysFrom rotT (i + 1) (acc ++ [nodeTextKeys Cat ws leg K rotT (fun j => acc.getD j []) i e]) rest

/-! ## The parts of the nodes in the family of discs -/

/-- **The keys of the parts of a node**: of its disc, of the discs and legs of its construction (C1), and of the local
tensor in its port. -/
structure KeyParts where
  disc : List PlusVarKey
  body : List PlusVarKey
  port : List PlusVarKey

/-- The keys of a disc that is no local tensor in a port (`discParts`). -/
def KeyParts.ofDisc (d : List PlusVarKey) : KeyParts := ⟨d, d, []⟩

/-- The keys of a composite of two nodes (`compParts`): the local tensor of the first in its port, then the discs and
legs of the second. -/
def KeyParts.comp (na nm : KeyParts) : KeyParts := KeyParts.ofDisc (na.port ++ nm.body)

/-- **The keys of the parts of one node** (`nodeParts`), given those of the earlier nodes (`env`) and the parts of the
earlier nodes (`penv`, for the choice of `regroupParts`); the map of a rotated form by `rotD` (from the node, its
arguments and the keys of the disc of its map). -/
def nodeDiscKeys (legs : ℕ → Option (List Item × List Item))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (penv : ℕ → NodeParts P) (env : ℕ → KeyParts) (i : ℕ) : ENode → KeyParts
  | .fixed _ s g =>
      ⟨occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)),
        occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)),
        occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))⟩
  | .fixedMap _ s g =>
      ⟨occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)),
        occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g)),
        occKeys leg i 0 (Cat.flatW (legWord ws s)) (Cat.flatW (legWord ws g))⟩
  | .cup _ => ⟨[], [], []⟩
  | .ident _ => ⟨[], [], []⟩
  | .juxt a b => ⟨(env a).disc ++ (env b).disc, (env a).body ++ (env b).body, []⟩
  | .mtensor a b => ⟨(env a).disc ++ (env b).disc, (env a).body ++ (env b).body, (env a).port ++ (env b).port⟩
  | .placeCup _ a _ => ⟨(env a).disc, (env a).disc, (env a).port⟩
  | .rotate a _ => KeyParts.ofDisc (env a).disc
  | .close a _ _ => KeyParts.ofDisc (env a).disc
  | .apply m a => KeyParts.comp (env a) (env m)
  | .mcomp a b =>
      match (penv a).disc, (penv b).port, (legs b).map Prod.snd with
      | some Δ, some t, some T =>
          if t.atoms = 0 ∧ GapsOK Cat ws Δ T then KeyParts.ofDisc (env a).disc else KeyParts.comp (env a) (env b)
      | _, _, _ => KeyParts.comp (env a) (env b)
  | .scalar _ a => env a
  | .bend a _ => KeyParts.ofDisc (env a).disc
  | .transport _ _ _ => ⟨[], [], []⟩
  | .detached t w =>
      match (K.detached t ws w).src with
      | [m] =>
          KeyParts.ofDisc ((detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).1 ++
            (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.1 ++
            (detTopKeys Cat leg i m (treeKeys Cat leg i (Cat.side m) t 2).2).2.2 ++
            (treeKeys Cat leg i (Cat.side m) t 2).1)
      | _ => ⟨[], [], []⟩
  | .rotMap tR tL j k => KeyParts.ofDisc (rotD i tR tL j k (env j).disc)

/-- The keys of the parts of all nodes of an expression list, written after those of an earlier prefix. -/
def discKeysFrom (legs : ℕ → Option (List Item × List Item))
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (penv : ℕ → NodeParts P) :
    ℕ → List KeyParts → List ENode → List KeyParts
  | _, acc, [] => acc
  | i, acc, e :: rest =>
      discKeysFrom legs rotD penv (i + 1)
        (acc ++ [nodeDiscKeys Cat ws leg K legs rotD penv (fun j => acc.getD j ⟨[], [], []⟩) i e]) rest

/-! ## At a record -/

/-- **The keys of the expansion of a record** (`Record.plusWith` with the starts `Record.runStarts`), at its root node. -/
def Record.textKeys (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey) (r : Record) :
    List PlusVarKey :=
  (textKeysFrom Cat r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)) K rotT 0 []
    r.exprs).getD r.rootNode []

/-- **The keys of the disc of the node `root`** of a record (`Record.discAt` with the legs `Record.discLeg`). -/
def Record.discKeys (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (r : Record) (root : ℕ) :
    List PlusVarKey :=
  ((discKeysFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) rotD
    (fun j => (partsFrom Cat r.program (Record.discLeg Cat K r) K (r.exprLegs K) (Record.gapPlan Cat K r) 0 []
      r.exprs).getD j ⟨none, none, none⟩) 0 [] r.exprs).getD root ⟨[], [], []⟩).disc

/-! ## The bridge read through the keys -/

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

variable {wsT wsD : WordProgram} {cT cD : CExpr (plusRD X R ex).signature}
  {ET ED : Expr (plusRD X R ex).signature [] []} {psT psD : List ℕ}

/-- **The width of the block of a variable** of a closed text at the lifts. -/
abbrev plusVarWidth {ws : WordProgram} {c : CExpr (plusRD X R ex).signature}
    {E : Expr (plusRD X R ex).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (v : Fin ps.length) : ℕ :=
  (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) v

/-- **The variable of `T` with the key of a variable of `D`**, where there is one. -/
def keyVarMap (keysT keysD : List PlusVarKey) (v : Fin psD.length) : Option (Fin psT.length) :=
  match keysD[v.val]? with
  | some key => if h : keysT.idxOf key < psT.length then some ⟨keysT.idxOf key, h⟩ else none
  | none => none

set_option maxHeartbeats 2000000 in
/-- **The position of `T` read at a position of `D`**: the same offset in the block of the variable of `T` with the
same key, where the offset lies in that block. -/
def keyPosMap (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (k : Fin (plusTextArityOf hD)) : Option (Fin (plusTextArityOf hT)) :=
  match keyVarMap (psT := psT) keysT keysD (finSigmaFinEquiv.symm k).1 with
  | some v' =>
      if h : (finSigmaFinEquiv.symm k).2.val < plusVarWidth hT v' then
        some (finSigmaFinEquiv ⟨v', ⟨(finSigmaFinEquiv.symm k).2.val, h⟩⟩)
      else none
  | none => none

/-- **The coordinate of `T` at a coordinate of `D`**: at the coordinate of a variable of `D`, the coordinate of the
variable of `T` with the same key. -/
def keyCoordMap (keysT keysD : List PlusVarKey) (j : ℕ) : Option ℕ :=
  if h : ∃ v : Fin psD.length, psD.get v = j then
    (keyVarMap (psT := psT) keysT keysD (Classical.choose h)).map psT.get
  else none

set_option maxHeartbeats 2000000 in
/-- **The bridge read through the keys** from a closed text `T` to a closed text `D`, with the keys of their
variables, the permutations of the slots between the lifts of keyed positions (`perm`) and of the codes of keyed
variables (`permC`), the slots at the positions of `D` that read no position of `T` (`fill`), and the condition of the
forced names at the positions of `T` that `D` does not read (`ok`). -/
def keyBridge (hT : CExpr.expandVars (plusX X R ex) wsT cT = some (⟨[], [], ET⟩, psT))
    (hD : CExpr.expandVars (plusX X R ex) wsD cD = some (⟨[], [], ED⟩, psD)) (keysT keysD : List PlusVarKey)
    (perm : Fin (plusTextArityOf hD) → Equiv.Perm (Fin (plusTDatum X R ex).slotWidth))
    (permC : Fin psD.length → Equiv.Perm (Fin (textLabelCount (plusTDatum X R ex))))
    (fill : plusTextTupleOf hT → plusTextTupleOf hD) (ok : plusTextTupleOf hT → Prop) : PlusTextBridge hT hD where
  ι := keyPosMap hT hD keysT keysD
  π := perm
  πc := permC
  w := fill
  ok := ok
  κ := keyVarMap keysT keysD
  coord := keyCoordMap (psT := psT) (psD := psD) keysT keysD

end Bridge

section Run

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option maxHeartbeats 2000000 in
/-- **The bridge from the closed text of the expansion of a record to the closed text of the disc of its node `root`**,
read through the keys (`Record.textKeys`, `Record.discKeys`), the maps of rotated forms by `rotT` and `rotD`, the
permutations of the slots and codes between the lifts of keyed positions by `perm` and `permC`, the slots at the
positions of the disc that read no position of the expansion by `fill`, the forced names by `ok`. -/
def plusRunBridge (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) {r : Record} (root : ℕ)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r)
    (perm : Fin (plusTextArityOf tD.hE) → Equiv.Perm (Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth))
    (permC : Fin tD.ps.length → Equiv.Perm (Fin (textLabelCount (plusTDatum X (routeTyping X) (concExtra X)))))
    (fill : plusTextTupleOf t.hE → plusTextTupleOf tD.hE) (ok : plusTextTupleOf t.hE → Prop) :
    PlusTextBridge t.hE tD.hE :=
  keyBridge t.hE tD.hE (Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r)
    (Record.discKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotD r root) perm permC fill ok

end Run

end SymPlGH.Paper.Section14Record
