module

public import SymPlGH.Paper.Section14PlusFoldEnvCls
public import SymPlGH.Paper.Section14PlusFoldEnvClsDenote
public import SymPlGH.Paper.Section14PlusFoldEnvDiscs
public import SymPlGH.Paper.Section14PlusSupportFoldParts

/-!
# The segment of the sets of the classes reached (proof of Lemma 14.36)

The second part of the list of the fold, printed by `clsDefsP`, is a segment of definitions (`FoldSegment`) placed at
the start `clsBase` of the second part of the layout: wherever the relations before it are those of the layout, it
denotes the relations of the layout at its indices (`clsDefs_denotesAt_layout`), its unions are preserved where the
sets of the classes reached are (`clsDefs_closed_layout`), and it has no fibre (`clsDefs_noFibre`). The segment
(`plusClsSegment`) needs the relations of the layout before `clsBase` (`plusClsNeed`); its relations are those of the
layout from `clsBase` on, so the set of every key of the second part is the relation of the segment at its position
(`plusClsSegment_rel_key`), and the segment has its need at the layout (`plusClsNeed_layout`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Core (LabelCongruence)

attribute [local instance] Classical.propDecidable

variable {d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  {Context : Type} (bits : BitEncoding Context) (Ly : PlusFoldLayout Context) {arity : Context → ℕ}
  (φ : Fin d → Fin d → Fin d → Fin d)
  (dom : (x : Context) → (Fin (arity x) → Fin d) → Prop)
  (lab : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (labMap dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r)
  (discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop)
  (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (codeN : Nm → Fin r) (codeG : G → Fin r)
  (nodesP : Program Context (List NodeC) bits (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
  (posNameP : Program (Context × ℕ) ℕ (prodBitEncoding bits NB) NB)
  (posBP : Program (Context × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding bits (prodBitEncoding (prodBitEncoding NB NB) NB)) NB)
  (offRP offDP : Program ((Context × ℕ) × Off) Off (prodBitEncoding (prodBitEncoding bits NB) (finTypeBits Off))
    (finTypeBits Off))
  (leafP : Program ((Context × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding bits NB) (finTypeBits (G × Off × Ω × K))) (listBitEncoding (finTypeBits Nm)))

/-! ## The keys of the second part -/

omit [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K] [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm]
  [Fintype Off] [Nonempty Off] in
theorem plusClsKeyCount_pos [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K] [Group G] [Fintype G] [Fintype Off]
    [Nonempty Off] : 0 < Fintype.card (G × Off × Ω × K) :=
  Fintype.card_pos_iff.mpr ⟨(1, Classical.arbitrary Off, Classical.arbitrary Ω, Classical.arbitrary K)⟩

/-- **The keys of the second part** for `n` nodes: node by node, the keys of a node in their order (the keys of
`clsDefs`). -/
def plusClsKeys (n : ℕ) : List (ℕ × (G × Off × Ω × K)) :=
  List.ofFn fun i : Fin (n * Fintype.card (G × Off × Ω × K)) =>
    (i.val / Fintype.card (G × Off × Ω × K), (Fintype.equivFin (G × Off × Ω × K)).symm
      ⟨i.val % Fintype.card (G × Off × Ω × K), Nat.mod_lt _ plusClsKeyCount_pos⟩)

/-! ## The data of the strings -/

/-- **The data of the strings at a context** that the segment of the classes reached reads: the diagram and the
string reach of the context (names of any finite type `Nm`, coded in the labels by `codeN`) with the fixed classes,
stations and representatives; the programs of the names of the leaves, of the codes of the nodes, of the offsets and
of the places of the label keys reading them; a matching of the strings; the keys of the second part in the order of
`clsDefs` (through `kc`); at the leaves the codes of the names and at the valid slots the codes of the bijections the
maps of the first part at their places; and the sets of the classes reached preserved. -/
structure PlusClsData (x : Context) where
  Dg : RibbonDiagram
  F : StringReach Dg (Fin (arity x) → Fin d) Ω K G Nm Off
  hcls : F.cls = cls
  hst : F.station = station
  hrep : F.rep = rep
  hleaf : ∀ Y κ, leafP.run ((x, Y), κ) = leafNames cls F.lm Y κ
  hnodes : nodesP.run x = Dg.nodes.map PNode.code
  posName : ℕ → ℕ
  posB : ℕ → ℕ → ℕ → ℕ
  hname : ∀ Y, posNameP.run (x, Y) = posName Y
  hb : ∀ Y c ch, posBP.run (x, ((Y, c), ch)) = posB Y c ch
  hR : ∀ Y o, offRP.run ((x, Y), o) = F.offR Y o
  hD : ∀ Y o, offDP.run ((x, Y), o) = F.offD Y o
  M : F.StringMatch
  kc : Ly.ClsKey → ℕ × ClsKey F
  hkeys : (Ly.clsKeys x).map kc = List.ofFn fun i : Fin (Dg.nNodes * clsKeyCount F) =>
    (i.val / clsKeyCount F, (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩)
  hposName : ∀ Y < Dg.nNodes, Dg.progNode Y = .leaf → posName Y < (Ly.labKeys x).length
  hnu : ∀ Y < Dg.nNodes, Dg.progNode Y = .leaf → ∀ z, dom x z → ∀ _h : posName Y < (Ly.labKeys x).length,
    labMap x (Ly.labCode (Ly.labKeys x)[posName Y]) z = codeN (F.nu Y z)
  hposB : ∀ Y < Dg.nNodes, ∀ c ch, Dg.slotChild Y c = some ch → posB Y c ch < (Ly.labKeys x).length
  hbv : ∀ Y < Dg.nNodes, ∀ c ch, Dg.slotChild Y c = some ch → ∀ z, dom x z →
    ∀ _h : posB Y c ch < (Ly.labKeys x).length,
    labMap x (Ly.labCode (Ly.labKeys x)[posB Y c ch]) z = codeG (Dg.bSlot (F.lv z) Y c ch)
  hpres : ∀ Y < Dg.nNodes, ∀ (a : G) (ς : Off) (ω : Ω), F.station ς ω → ∀ H : K,
    PreservesRelation φ (F.stringSet (dom x) Y a ς ω H)

variable {bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP}

/-- **The keys of the second part in the order of `clsDefs`** when they are the keys `plusClsKeys` of the nodes of the
diagram (the field `hkeys`, with `kc` the identity). -/
theorem plusClsKeys_map_id {x : Context} {Dg : RibbonDiagram}
    {F : StringReach Dg (Fin (arity x) → Fin d) Ω K G Nm Off} :
    (plusClsKeys (G := G) (Off := Off) (Ω := Ω) (K := K) Dg.nNodes).map id =
      List.ofFn fun i : Fin (Dg.nNodes * clsKeyCount F) =>
        (i.val / clsKeyCount F, (clsKeyEquiv F).symm ⟨i.val % clsKeyCount F, Nat.mod_lt _ (clsKeyCount_pos F)⟩) := by
  rw [List.map_id]
  rfl

/-- **The program of the second part prints `clsDefs` at the layout** at every context with its data. -/
theorem PlusClsData.run {x : Context}
    (Dt : PlusClsData bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP x)
    (B : ℕ) :
    (clsDefsP cls station rep codeN codeG bits nodesP posNameP posBP offRP offDP leafP).run (x, B) =
      clsDefs (r := r) Dt.F (layoutNameIdxC Ly x Dt.posName codeN) (layoutBIdx Ly x codeG Dt.posB) B Dt.Dg.nNodes :=
  clsDefsP_run cls station rep codeN codeG bits nodesP posNameP posBP offRP offDP leafP Ly x Dt.Dg Dt.F Dt.hcls Dt.hst
    Dt.hrep Dt.hleaf x Dt.posName Dt.posB Dt.hnodes Dt.hname Dt.hb Dt.hR Dt.hD B

/-- **The keys of the second part are as many as the members of the segment**: the nodes times the keys of a
node. -/
theorem PlusClsData.length_keys {x : Context}
    (Dt : PlusClsData bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP x) :
    (Ly.clsKeys x).length = (nodesP.run x).length * Fintype.card (G × Off × Ω × K) := by
  rw [← List.length_map Dt.kc, Dt.hkeys, List.length_ofFn, Dt.hnodes, List.length_map]
  rfl

variable (bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP)

/-- **The set of a key of the second part**: the set of the classes reached from a reached summand, read off the
string reach of the context at the node and the key of the key (`kc`). -/
def plusClsSet (Dt : ∀ x, PlusClsData bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP
    offDP leafP x) (x : Context) (k : Ly.ClsKey) (z : Fin (arity x) → Fin d) : Prop :=
  (Dt x).F.station ((Dt x).kc k).2.2.1 ((Dt x).kc k).2.2.2.1 ∧
    (Dt x).F.stringSet (dom x) ((Dt x).kc k).1 ((Dt x).kc k).2.1 ((Dt x).kc k).2.2.1 ((Dt x).kc k).2.2.2.1
      ((Dt x).kc k).2.2.2.2 z

variable (Dt : ∀ x, PlusClsData bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP
  leafP x)

set_option hygiene false in
/-- The family of the members of the list at the layout, with the sets of the keys of the second part. -/
local notation "𝐑" => Ly.layoutRel r dom labMap (plusClsSet bits Ly φ dom labMap cls station rep codeN codeG nodesP
  posNameP posBP offRP offDP leafP Dt) discSet dirMap

/-- **The need of the segment of the classes reached**: it starts at `clsBase` and the relations before it are those
of the layout. -/
def plusClsNeed (x : Context) (B : ℕ) (R : ℕ → (Fin (arity x) → Fin d) → Prop) : Prop :=
  B = Ly.clsBase r x ∧ ∀ j < B, R j = 𝐑 x j

/-- **The segment has its need at the layout**, placed at `clsBase`. -/
theorem plusClsNeed_layout (x : Context) :
    plusClsNeed bits Ly φ dom labMap dirMap discSet cls station rep codeN codeG nodesP posNameP posBP offRP offDP
      leafP Dt x (Ly.clsBase r x) (𝐑 x) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- **The segment of the sets of the classes reached** (Lemma 14.36, the members of the first kind of the list):
the program `clsDefsP`, the relations of the layout from `clsBase` on, no keys. -/
def plusClsSegment (hr : 0 < r) (hcodeN : Function.Injective codeN) (hcode : Function.Injective codeG) :
    FoldSegment bits φ arity dom lab (plusClsNeed bits Ly φ dom labMap dirMap discSet cls station rep codeN codeG
      nodesP posNameP posBP offRP offDP leafP Dt) Empty (finTypeBits Empty) where
  P := clsDefsP cls station rep codeN codeG bits nodesP posNameP posBP offRP offDP leafP
  rel x k := 𝐑 x (Ly.clsBase r x + k)
  denote x B R hN hR := by
    obtain ⟨rfl, hbelow⟩ := hN
    rw [(Dt x).run] at hR ⊢
    have hD := clsDefs_denotesAt_layoutC (Ly := Ly) x hr (lab := lab x) (labMap := labMap)
      (clsSet := plusClsSet bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP Dt)
      (discSet := discSet) (dirMap := dirMap) (Dt x).M (Dt x).kc (Dt x).hkeys (fun _ _ => Iff.rfl) codeN hcodeN
      (Dt x).posName (Dt x).hposName (Dt x).hnu codeG hcode (Dt x).posB (Dt x).hposB (Dt x).hbv
    refine DenotesAt.congr_lt hD fun k hk => ?_
    by_cases hkB : k < Ly.clsBase r x
    · exact hbelow k hkB
    · have e := hR (k - Ly.clsBase r x) (by omega)
      rw [show Ly.clsBase r x + (k - Ly.clsBase r x) = k by omega] at e
      exact e
  closed x B k h _ := by
    rw [(Dt x).run, length_clsDefs] at h
    exact clsDefs_closed_layoutC (Ly := Ly) x (op := φ) (labMap := labMap)
      (clsSet := plusClsSet bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP Dt)
      (discSet := discSet) (dirMap := dirMap) (Dt x).kc (Dt x).hkeys (fun _ _ => Iff.rfl)
      (layoutNameIdxC Ly x (Dt x).posName codeN) (layoutBIdx Ly x codeG (Dt x).posB) (Dt x).hpres k
      (by rw [length_clsDefs]; exact h)
  cong x B R _ _ k h ref href := by
    exfalso
    have hn := clsDefs_noFibre (Dt x).F (layoutNameIdxC Ly x (Dt x).posName codeN) (layoutBIdx Ly x codeG (Dt x).posB)
      B (Dt x).Dg.nNodes k (by rw [← (Dt x).run]; exact h)
    simp only [← (Dt x).run] at hn
    rw [hn] at href
    exact absurd href (by simp)
  named _ e _ := e.elim
  idxP := constant _ NB 0
  idx_spec _ _ e := e.elim

/-- **The set of every key of the second part is the relation of the segment at its position** (the identity `hkC`
of the assembly). -/
theorem plusClsSegment_rel_key (hr : 0 < r) (hcodeN : Function.Injective codeN) (hcode : Function.Injective codeG)
    (x : Context) (k : ℕ) (hk : k < (Ly.clsKeys x).length) :
    plusClsSet bits Ly φ dom labMap cls station rep codeN codeG nodesP posNameP posBP offRP offDP leafP Dt x
        (Ly.clsKeys x)[k] =
      (plusClsSegment bits Ly φ dom lab labMap dirMap discSet cls station rep codeN codeG nodesP posNameP posBP offRP
        offDP leafP Dt hr hcodeN hcode).rel x k := by
  show _ = 𝐑 x (Ly.clsBase r x + k)
  rw [show Ly.clsBase r x + k = Ly.clsIdx r x k from rfl, Ly.layoutRel_cls r x hk]

end SymPlGH.Paper.Section14Record
