module

public import SymPlGH.Paper.Section14PlusFoldEnvClsDenote
public import SymPlGH.Paper.Section14DecorationsCode
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.Compile.CompileProgramBasic
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# The program of the sets of the classes reached, in the layout of the list of the fold (proof of Lemma 14.36)

The second part of the list of the fold over the discs lists, node by node of the program and for every key
`(a, ς, ω, ℋ)` of a node, the set `S_{Y,a,ς,ω,ℋ}` as a union of pieces read off the rule of the node (`clsDefs`). Its
members are printed in polynomial time from the codes of the nodes of the program (`PNode.code`), the offsets at the
right end of the nodes (`offRP`, `offDP`) and the positions of the label keys of the names of the leaves and of the
bijections of the slots (`posNameP`, `posBP`): the keys of a node are finitely many and fixed, so the pieces of the
rule at a key are read off finite tables and index arithmetic (`clsPiecesC`, `clsDefsC`, `clsDefsP`). The program
prints the members of `clsDefs` at the layout (`clsDefsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Summation
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (finTypeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (consP consP_run singleProgram singleProgram_run isNatProgram isNatProgram_run andBP andBP_run)

attribute [local instance] Classical.propDecidable

section Cls

variable {n d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (lm : ℕ → Nm → Off → Ω → Ω) (codeN : Nm → Fin r) (codeG : G → Fin r)

set_option hygiene false in
/-- The keys of a node. -/
local notation "𝐊" => G × Off × Ω × K

set_option hygiene false in
/-- The number of keys of a node. -/
local notation "𝐌" => Fintype.card (G × Off × Ω × K)

/-! ## The members at the codes of the nodes -/

/-- A class occurs at an offset. -/
def attainedAt (o : Off) (H : K) : Prop := ∃ ω, station o ω ∧ cls ω = H

/-- The names of the leaf `Y` whose matching carries the summand of a key into its class. -/
def leafNames (Y : ℕ) (κ : 𝐊) : List Nm :=
  (Finset.univ : Finset Nm).toList.filter fun x => decide (cls (lm Y x κ.2.1 κ.2.2.1) = κ.2.2.2)

/-- The pieces of a key whose rule does not apply: the whole of `Inv` when the summand lies in the class. -/
def clsFallback (κ : 𝐊) : List FramePiece := if cls κ.2.2.1 = κ.2.2.2 then [([], [])] else []

/-- The choices of a concatenation whose class occurs at the offset after the second arm. -/
def catChoices (o : Off) : List (G × G × K) :=
  ((Finset.univ : Finset (G × G × K)).toList).filter fun t => decide (attainedAt cls station o t.2.2)

/-- The choices of a dual, when the class of the key occurs at the offset at its left end. -/
def dualChoices (κ : 𝐊) (o : Off) : List G :=
  if attainedAt cls station o κ.2.2.2 then (Finset.univ : Finset G).toList else []

/-- The key of the second arm of a concatenation. -/
def catKeyR (κ : 𝐊) (t : G × G × K) : 𝐊 := (κ.1 * t.2.1, κ.2.1, κ.2.2.1, t.2.2)

/-- The key of the first arm of a concatenation, at the offset after the second arm. -/
def catKeyL (κ : 𝐊) (t : G × G × K) (o : Off) : 𝐊 := (κ.1 * t.1, o, rep o t.2.2, κ.2.2.2)

/-- The key of the node of a dual, at the offset at its left end. -/
def dualKey (κ : 𝐊) (a' : G) (o : Off) : 𝐊 := (κ.1 * a', o, rep o κ.2.2.2, cls κ.2.2.1)

/-- The key of the child of a decoration (a concatenation whose second part is the node itself). -/
def decoKey (κ : 𝐊) (a₁ : G) : 𝐊 := (κ.1 * a₁, κ.2.1, κ.2.2.1, κ.2.2.2)

/-- The position of a key among the keys of a node. -/
def keyPos (κ : 𝐊) : ℕ := (Fintype.equivFin 𝐊 κ).val

variable (posName : ℕ → ℕ) (posB : ℕ → ℕ → ℕ → ℕ) (offR offD : ℕ → Off → Off)

/-- **The pieces of the member of a node at a key, at the code of the node**: as `clsPieces` at the indices of the
layout. -/
def clsPiecesC (base Y : ℕ) (c : NodeC) (κ : 𝐊) : List FramePiece :=
  if station κ.2.1 κ.2.2.1 then
    if c.1 = 1 then (leafNames cls lm Y κ).map fun v => ([], [1 + posName Y * r + (codeN (κ.1⁻¹ • v)).val])
    else if c.1 = 2 then
      if c.2.1 < Y ∧ c.2.2 < Y then
        (catChoices cls station (offR c.2.2 κ.2.1)).map fun t =>
          ([], [1 + posB Y 0 c.2.1 * r + (codeG t.1).val, 1 + posB Y 1 c.2.2 * r + (codeG t.2.1).val,
            base + (c.2.2 * 𝐌 + keyPos (catKeyR κ t)),
            base + (c.2.1 * 𝐌 + keyPos (catKeyL rep κ t (offR c.2.2 κ.2.1)))])
      else if c.2.1 < Y ∧ c.2.2 = Y then
        ((Finset.univ : Finset G).toList).map fun a₁ =>
          ([], [1 + posB Y 0 c.2.1 * r + (codeG a₁).val, base + (c.2.1 * 𝐌 + keyPos (decoKey κ a₁))])
      else clsFallback cls κ
    else if c.1 = 3 then
      if c.2.1 < Y then
        (dualChoices cls station κ (offD c.2.1 κ.2.1)).map fun a' =>
          ([], [1 + posB Y 0 c.2.1 * r + (codeG a').val,
            base + (c.2.1 * 𝐌 + keyPos (dualKey cls rep κ a' (offD c.2.1 κ.2.1)))])
      else clsFallback cls κ
    else clsFallback cls κ
  else []

variable {Context : Type} (Ly : PlusFoldLayout Context) {D : RibbonDiagram}

omit [Nonempty Ω] [Nonempty K] [Nonempty Off] in
/-- **The pieces at the code of a node are the pieces of its rule** in the layout, for a string reach with these
classes, stations, representatives, matchings of the names and offsets. -/
theorem clsPiecesC_code (F : StringReach D (Fin n → Fin d) Ω K G Nm Off) (hcls : F.cls = cls)
    (hst : F.station = station) (hrep : F.rep = rep) (hlm : F.lm = lm) (hR : F.offR = offR) (hD : F.offD = offD)
    (x : Context) (base Y : ℕ) (κ : 𝐊) :
    clsPiecesC cls station rep lm codeN codeG posName posB offR offD base Y (D.progNode Y).code κ =
      clsPieces F (layoutNameIdxC Ly x posName codeN) (layoutBIdx Ly x codeG posB) base Y κ := by
  subst hcls hst hrep hlm hR hD
  unfold clsPiecesC clsPieces
  by_cases hS : F.station κ.2.1 κ.2.2.1
  · simp only [hS, ite_true]
    rcases D.progNode Y with _ | _ | ⟨a, b⟩ | a
    · simp [PNode.code, clsFallback]
    · simp [PNode.code, leafNames, layoutNameIdxC, PlusFoldLayout.labIdx]
    · simp only [PNode.code]
      by_cases h : a < Y ∧ b < Y
      · simp [h, catChoices, attainedAt, StringReach.Attained, layoutBIdx, PlusFoldLayout.labIdx, clsKeyIdx,
          keyPos, catKeyR, catKeyL, clsKeyEquiv]
        rfl
      · by_cases hd : a < Y ∧ b = Y
        · simp [h, hd, layoutBIdx, PlusFoldLayout.labIdx, clsKeyIdx, keyPos, decoKey, clsKeyEquiv]
        · simp [h, hd, clsFallback]
    · simp only [PNode.code]
      by_cases h : a < Y
      · by_cases hA : F.Attained (F.offD a κ.2.1) κ.2.2.2
        · have hA' : attainedAt F.cls F.station (F.offD a κ.2.1) κ.2.2.2 := hA
          simp [h, hA, hA', dualChoices, layoutBIdx, PlusFoldLayout.labIdx, clsKeyIdx, keyPos, dualKey,
            clsKeyEquiv]
        · have hA' : ¬ attainedAt F.cls F.station (F.offD a κ.2.1) κ.2.2.2 := hA
          simp [h, hA, hA', dualChoices]
      · simp [h, clsFallback]
  · simp [hS]

/-- The keys of a node in their order. -/
def keysList : List 𝐊 := List.ofFn fun j : Fin 𝐌 => (Fintype.equivFin 𝐊).symm j

/-- **The members of the second part at the codes of the nodes**: node by node in their order, and at every node the
keys in their order. -/
def clsDefsC (nodes : List NodeC) (base : ℕ) : FoldDefs r :=
  ((nodes.mapIdx fun i c => (i, c)).flatMap fun t => (keysList (G := G) (Off := Off) (Ω := Ω) (K := K)).map
    fun κ => (κ, t)).map fun p =>
      (clsPiecesC cls station rep lm codeN codeG posName posB offR offD base p.2.1 p.2.2 p.1, none)

omit [Nonempty Ω] [Nonempty K] [Nonempty Off] in
theorem ofFn_mul_eq_flatMap {α : Type} {N M : ℕ} (hM : 0 < M) (f : ℕ → Fin M → α) :
    (List.ofFn fun i : Fin (N * M) => f (i.val / M) ⟨i.val % M, Nat.mod_lt _ hM⟩) =
      (List.range N).flatMap fun Y => List.ofFn fun j : Fin M => f Y j := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton]
      have e : (N + 1) * M = N * M + M := by ring
      rw [show (List.ofFn fun i : Fin ((N + 1) * M) => f (i.val / M) ⟨i.val % M, Nat.mod_lt _ hM⟩) =
          List.ofFn fun i : Fin (N * M + M) => f (i.val / M) ⟨i.val % M, Nat.mod_lt _ hM⟩ from by rw [e],
        List.ofFn_add]
      congr 1
      refine List.ofFn_inj.mpr (funext fun j => ?_)
      simp only [Fin.natAdd]
      have h1 : (N * M + j.val) / M = N := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have h3 : (⟨(N * M + j.val) % M, Nat.mod_lt _ hM⟩ : Fin M) = j :=
        Fin.ext (show (N * M + j.val) % M = j.val by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])
      simp only [h1, h3]

/-- **The members at the codes of the nodes of the diagram are the members of `clsDefs`** in the layout. -/
theorem clsDefsC_code (F : StringReach D (Fin n → Fin d) Ω K G Nm Off) (hcls : F.cls = cls)
    (hst : F.station = station) (hrep : F.rep = rep) (hlm : F.lm = lm) (hR : F.offR = offR) (hD : F.offD = offD)
    (x : Context) (base : ℕ) :
    clsDefsC cls station rep lm codeN codeG posName posB offR offD (D.nodes.map PNode.code) base =
      clsDefs (r := r) F (layoutNameIdxC Ly x posName codeN) (layoutBIdx Ly x codeG posB) base D.nNodes := by
  unfold clsDefsC clsDefs
  rw [ofFn_mul_eq_flatMap (clsKeyCount_pos F)
    (fun Y j => (clsPieces F (layoutNameIdxC Ly x posName codeN) (layoutBIdx Ly x codeG posB) base Y
      ((clsKeyEquiv F).symm j), (none : Option (FibreRef r))))]
  rw [List.map_flatMap]
  have hidx : (D.nodes.map PNode.code).mapIdx (fun i c => (i, c)) =
      (List.range D.nNodes).map fun i => (i, (D.progNode i).code) := by
    apply List.ext_getElem
    · simp [RibbonDiagram.nNodes]
    · intro i h₁ h₂
      simp [RibbonDiagram.progNode, RibbonDiagram.nNodes] at h₁ ⊢
      rw [List.getElem?_eq_getElem h₁]
      rfl
  rw [hidx, List.flatMap_map]
  refine List.flatMap_congr fun Y _ => ?_
  unfold keysList
  rw [List.map_map, List.map_ofFn]
  refine List.ofFn_inj.mpr (funext fun j => ?_)
  simp only [Function.comp]
  rw [clsPiecesC_code cls station rep lm codeN codeG posName posB offR offD Ly F hcls hst hrep hlm hR hD x base Y]
  rfl

end Cls

/-! ## The program -/

section Program

variable {n d r : ℕ} {Ω K : Type} [Fintype Ω] [Nonempty Ω] [Fintype K] [Nonempty K]
  {G Nm Off : Type} [Group G] [Fintype G] [MulAction G Nm] [Fintype Nm] [Fintype Off] [Nonempty Off]
  (cls : Ω → K) (station : Off → Ω → Prop) (rep : Off → K → Ω) (codeN : Nm → Fin r) (codeG : G → Fin r)
  {I : Type} (eI : BitEncoding I)
  (nodesP : Program I (List NodeC) eI (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))))
  (posNameP : Program (I × ℕ) ℕ (prodBitEncoding eI NB) NB)
  (posBP : Program (I × ((ℕ × ℕ) × ℕ)) ℕ (prodBitEncoding eI (prodBitEncoding (prodBitEncoding NB NB) NB)) NB)
  (offRP offDP : Program ((I × ℕ) × Off) Off (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits Off))
    (finTypeBits Off))
  (leafP : Program ((I × ℕ) × (G × Off × Ω × K)) (List Nm)
    (prodBitEncoding (prodBitEncoding eI NB) (finTypeBits (G × Off × Ω × K))) (listBitEncoding (finTypeBits Nm)))

set_option hygiene false in
local notation "𝐊" => G × Off × Ω × K

set_option hygiene false in
local notation "𝐌" => Fintype.card (G × Off × Ω × K)

set_option hygiene false in
/-- The encoding of the codes of the nodes. -/
local notation "𝐍𝐂" => prodBitEncoding NB (prodBitEncoding NB NB)

set_option hygiene false in
/-- The encoding of the keys of a node. -/
local notation "𝐊𝐁" => finTypeBits (G × Off × Ω × K)

set_option hygiene false in
/-- The encoding of the entries: a key, a node with its code, the input and the index of the part. -/
local notation "𝐖𝐁" => prodBitEncoding (prodBitEncoding 𝐊𝐁 (prodBitEncoding NB 𝐍𝐂)) (prodBitEncoding eI NB)

set_option hygiene false in
/-- The entries. -/
local notation "𝐖" => ((G × Off × Ω × K) × (ℕ × NodeC)) × (I × ℕ)

/-- The key of an entry. -/
def wK : Program 𝐖 𝐊 𝐖𝐁 𝐊𝐁 := (projectFirst _ _).comp (projectFirst _ _)

/-- The node of an entry. -/
def wY : Program 𝐖 ℕ 𝐖𝐁 NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

/-- The code of the node of an entry. -/
def wC : Program 𝐖 NodeC 𝐖𝐁 𝐍𝐂 := (projectSecond _ _).comp ((projectSecond _ _).comp (projectFirst _ _))

/-- The input of an entry. -/
def wX : Program 𝐖 I 𝐖𝐁 eI := (projectFirst _ _).comp (projectSecond _ _)

/-- The index of the part of an entry. -/
def wBase : Program 𝐖 ℕ 𝐖𝐁 NB := (projectSecond _ _).comp (projectSecond _ _)

/-- The first child of the node of an entry. -/
def wC1 : Program 𝐖 ℕ 𝐖𝐁 NB := (projectFirst _ _).comp ((projectSecond _ _).comp (wC (Ω := Ω) (K := K) (G := G) (Off := Off) eI))

/-- The second child of the node of an entry. -/
def wC2 : Program 𝐖 ℕ 𝐖𝐁 NB := (projectSecond _ _).comp ((projectSecond _ _).comp (wC (Ω := Ω) (K := K) (G := G) (Off := Off) eI))

/-- The kind of the node of an entry. -/
def wTag : Program 𝐖 ℕ 𝐖𝐁 NB := (projectFirst _ _).comp (wC (Ω := Ω) (K := K) (G := G) (Off := Off) eI)

/-- Sum of two natural programs. -/
def natAddP {α : Type} {e : BitEncoding α} (f g : Program α ℕ e NB) : Program α ℕ e NB := add.comp (f.fanout g)

/-- Product of two natural programs. -/
def natMulP {α : Type} {e : BitEncoding α} (f g : Program α ℕ e NB) : Program α ℕ e NB :=
  multiplication.comp (f.fanout g)

@[simp] theorem natAddP_run {α : Type} {e : BitEncoding α} (f g : Program α ℕ e NB) (a : α) :
    (natAddP f g).run a = f.run a + g.run a := by
  simp [natAddP, add_run]

@[simp] theorem natMulP_run {α : Type} {e : BitEncoding α} (f g : Program α ℕ e NB) (a : α) :
    (natMulP f g).run a = f.run a * g.run a := by
  simp [natMulP]

/-- `1 + p * r + v`: the index of a value of a label key in the first part. -/
def labIdxP {α : Type} {e : BitEncoding α} (p v : Program α ℕ e NB) : Program α ℕ e NB :=
  natAddP (natAddP (constant _ NB 1) (natMulP p (constant _ NB r))) v

@[simp] theorem labIdxP_run {α : Type} {e : BitEncoding α} (p v : Program α ℕ e NB) (a : α) :
    (labIdxP (r := r) p v).run a = 1 + p.run a * r + v.run a := by
  simp [labIdxP]

/-- `base + (Y * M + keyPos κ)`: the index of the member of a node at a key. -/
def keyIdxP {α : Type} {e : BitEncoding α} (base Y : Program α ℕ e NB) (κ : Program α 𝐊 e 𝐊𝐁) :
    Program α ℕ e NB :=
  natAddP base (natAddP (natMulP Y (constant _ NB 𝐌)) ((ofFiniteDomain 𝐊𝐁 NB keyPos).comp κ))

omit [Nonempty Ω] [Nonempty K] [Group G] [Nonempty Off] in
@[simp] theorem keyIdxP_run {α : Type} {e : BitEncoding α} (base Y : Program α ℕ e NB) (κ : Program α 𝐊 e 𝐊𝐁)
    (a : α) : (keyIdxP base Y κ).run a = base.run a + (Y.run a * 𝐌 + keyPos (κ.run a)) := by
  simp [keyIdxP, ofFiniteDomain_run]

/-- The position of the label key of the name of a leaf, at an entry. -/
def wPosName : Program 𝐖 ℕ 𝐖𝐁 NB :=
  posNameP.comp ((wX (Ω := Ω) (K := K) (G := G) (Off := Off) eI).fanout (wY eI))

/-- The position of the label key of the bijection of the slot `c` with child `ch`, at an entry. -/
def wPosB (c : ℕ) (ch : Program 𝐖 ℕ 𝐖𝐁 NB) : Program 𝐖 ℕ 𝐖𝐁 NB :=
  posBP.comp ((wX eI).fanout (((wY eI).fanout (constant _ NB c)).fanout ch))

/-- The pieces of the leaf branch. -/
def leafBranchP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  (mapFramedList ((constant _ (listBitEncoding NB) []).fanout (singleProgram
    (labIdxP (r := r) ((wPosName eI posNameP).comp (projectSecond _ _))
      ((ofFiniteDomain (prodBitEncoding (finTypeBits Nm) 𝐊𝐁) NB fun p : Nm × 𝐊 => (codeN (p.2.1⁻¹ • p.1)).val).comp
        ((projectFirst _ _).fanout ((wK eI).comp (projectSecond _ _)))))))).comp
    ((attachRetainedToFramedList (finTypeBits Nm) 𝐖𝐁).comp
      ((leafP.comp (((wX eI).fanout (wY eI)).fanout (wK eI))).fanout
        (Program.identity _)))

/-- The offset after the second arm of the node of an entry. -/
def wOffR : Program 𝐖 Off 𝐖𝐁 (finTypeBits Off) :=
  offRP.comp (((wX eI).fanout (wC2 eI)).fanout
    ((ofFiniteDomain 𝐊𝐁 (finTypeBits Off) fun κ : 𝐊 => κ.2.1).comp (wK eI)))

/-- The offset at the left end of the node of a dual, at an entry. -/
def wOffD : Program 𝐖 Off 𝐖𝐁 (finTypeBits Off) :=
  offDP.comp (((wX eI).fanout (wC1 eI)).fanout
    ((ofFiniteDomain 𝐊𝐁 (finTypeBits Off) fun κ : 𝐊 => κ.2.1).comp (wK eI)))

/-- The pieces of the concatenation branch. -/
def catBranchP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  let TB := finTypeBits (G × G × K)
  let tP : Program ((G × G × K) × 𝐖) (G × G × K) (prodBitEncoding TB 𝐖𝐁) TB := projectFirst _ _
  let eP : Program ((G × G × K) × 𝐖) 𝐖 (prodBitEncoding TB 𝐖𝐁) 𝐖𝐁 := projectSecond _ _
  let entry : Program ((G × G × K) × 𝐖) FramePiece (prodBitEncoding TB 𝐖𝐁) framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout
      (consP (labIdxP (r := r) ((wPosB eI posBP 0 (wC1 eI)).comp eP)
          ((ofFiniteDomain TB NB fun t : G × G × K => (codeG t.1).val).comp tP))
        (consP (labIdxP (r := r) ((wPosB eI posBP 1 (wC2 eI)).comp eP)
            ((ofFiniteDomain TB NB fun t : G × G × K => (codeG t.2.1).val).comp tP))
          (consP (keyIdxP ((wBase eI).comp eP) ((wC2 eI).comp eP)
              ((ofFiniteDomain (prodBitEncoding 𝐊𝐁 TB) 𝐊𝐁 fun p : 𝐊 × (G × G × K) => catKeyR p.1 p.2).comp
                (((wK eI).comp eP).fanout tP)))
            (singleProgram (keyIdxP ((wBase eI).comp eP) ((wC1 eI).comp eP)
              ((ofFiniteDomain (prodBitEncoding (prodBitEncoding 𝐊𝐁 TB) (finTypeBits Off)) 𝐊𝐁
                  fun p : (𝐊 × (G × G × K)) × Off => catKeyL rep p.1.1 p.1.2 p.2).comp
                ((((wK eI).comp eP).fanout tP).fanout ((wOffR eI offRP).comp eP))))))))
  (mapFramedList entry).comp ((attachRetainedToFramedList TB 𝐖𝐁).comp
    (((ofFiniteDomain (finTypeBits Off) (listBitEncoding TB) (catChoices cls station)).comp (wOffR eI offRP)).fanout
      (Program.identity _)))

/-- The pieces of the dual branch. -/
def dualBranchP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  let TB := finTypeBits G
  let tP : Program (G × 𝐖) G (prodBitEncoding TB 𝐖𝐁) TB := projectFirst _ _
  let eP : Program (G × 𝐖) 𝐖 (prodBitEncoding TB 𝐖𝐁) 𝐖𝐁 := projectSecond _ _
  let entry : Program (G × 𝐖) FramePiece (prodBitEncoding TB 𝐖𝐁) framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout
      (consP (labIdxP (r := r) ((wPosB eI posBP 0 (wC1 eI)).comp eP)
          ((ofFiniteDomain TB NB fun a : G => (codeG a).val).comp tP))
        (singleProgram (keyIdxP ((wBase eI).comp eP) ((wC1 eI).comp eP)
          ((ofFiniteDomain (prodBitEncoding (prodBitEncoding 𝐊𝐁 TB) (finTypeBits Off)) 𝐊𝐁
              fun p : (𝐊 × G) × Off => dualKey cls rep p.1.1 p.1.2 p.2).comp
            ((((wK eI).comp eP).fanout tP).fanout ((wOffD eI offDP).comp eP))))))
  (mapFramedList entry).comp ((attachRetainedToFramedList TB 𝐖𝐁).comp
    (((ofFiniteDomain (prodBitEncoding 𝐊𝐁 (finTypeBits Off)) (listBitEncoding TB)
        fun p : 𝐊 × Off => dualChoices cls station p.1 p.2).comp ((wK eI).fanout (wOffD eI offDP))).fanout
      (Program.identity _)))

/-- The pieces of the decoration branch. -/
def decoBranchP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  let TB := finTypeBits G
  let tP : Program (G × 𝐖) G (prodBitEncoding TB 𝐖𝐁) TB := projectFirst _ _
  let eP : Program (G × 𝐖) 𝐖 (prodBitEncoding TB 𝐖𝐁) 𝐖𝐁 := projectSecond _ _
  let entry : Program (G × 𝐖) FramePiece (prodBitEncoding TB 𝐖𝐁) framePieceBits :=
    (constant _ (listBitEncoding NB) []).fanout
      (consP (labIdxP (r := r) ((wPosB eI posBP 0 (wC1 eI)).comp eP)
          ((ofFiniteDomain TB NB fun a : G => (codeG a).val).comp tP))
        (singleProgram (keyIdxP ((wBase eI).comp eP) ((wC1 eI).comp eP)
          ((ofFiniteDomain (prodBitEncoding 𝐊𝐁 TB) 𝐊𝐁 fun p : 𝐊 × G => decoKey p.1 p.2).comp
            (((wK eI).comp eP).fanout tP)))))
  (mapFramedList entry).comp ((attachRetainedToFramedList TB 𝐖𝐁).comp
    ((constant _ (listBitEncoding TB) ((Finset.univ : Finset G).toList)).fanout (Program.identity _)))

/-- The pieces of the fallback. -/
def fallbackP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  (ofFiniteDomain 𝐊𝐁 (listBitEncoding framePieceBits) (clsFallback cls)).comp (wK eI)

/-- **The pieces of the member of an entry**, by the kind of its node. -/
def clsPiecesP : Program 𝐖 (List FramePiece) 𝐖𝐁 (listBitEncoding framePieceBits) :=
  ifProgram ((ofFiniteDomain 𝐊𝐁 BB fun κ : 𝐊 => decide (station κ.2.1 κ.2.2.1)).comp (wK eI))
    (ifProgram (isNatProgram (wTag eI) 1) (leafBranchP codeN eI posNameP leafP)
      (ifProgram (isNatProgram (wTag eI) 2)
        (ifProgram (andBP (lessThan.comp ((wC1 eI).fanout (wY eI)))
            (lessThan.comp ((wC2 eI).fanout (wY eI))))
          (catBranchP cls station rep codeG eI posBP offRP)
          (ifProgram (andBP (lessThan.comp ((wC1 eI).fanout (wY eI))) (equal.comp ((wC2 eI).fanout (wY eI))))
            (decoBranchP codeG eI posBP) (fallbackP cls eI)))
        (ifProgram (isNatProgram (wTag eI) 3)
          (ifProgram (lessThan.comp ((wC1 eI).fanout (wY eI))) (dualBranchP cls station rep codeG eI posBP offDP)
            (fallbackP cls eI))
          (fallbackP cls eI))))
    (constant _ _ [])

/-- **The program of the second part of the list** (Lemma 14.36): at an input and the index of the part, for every
node of the program in its order and every key of a node in its order, the member of the node at the key. -/
def clsDefsP : Program (I × ℕ) (FoldDefs r) (prodBitEncoding eI NB) (foldDefsBits r) :=
  (mapFramedList ((clsPiecesP cls station rep codeN codeG eI posNameP posBP offRP offDP leafP).fanout
      (constant _ (optionBitEncoding (fibreRefBits r)) none))).comp
    ((attachRetainedToFramedList (prodBitEncoding 𝐊𝐁 (prodBitEncoding NB 𝐍𝐂)) (prodBitEncoding eI NB)).comp
      (((flattenFramedList (prodBitEncoding 𝐊𝐁 (prodBitEncoding NB 𝐍𝐂))).comp
        ((mapFramedList ((attachRetainedToFramedList 𝐊𝐁 (prodBitEncoding NB 𝐍𝐂)).comp
          ((constant _ (listBitEncoding 𝐊𝐁) (keysList (G := G) (Off := Off) (Ω := Ω) (K := K))).fanout
            (Program.identity _)))).comp
          ((enumerateFramedList 𝐍𝐂).comp (nodesP.comp (projectFirst _ _))))).fanout (Program.identity _)))

omit [Nonempty Ω] [Nonempty K] [Nonempty Off] in
theorem clsPiecesP_run (lm : ℕ → Nm → Off → Ω → Ω) (w : 𝐖)
    (hleaf : ∀ Y κ, leafP.run ((w.2.1, Y), κ) = leafNames cls lm Y κ) :
    (clsPiecesP cls station rep codeN codeG eI posNameP posBP offRP offDP leafP).run w =
      clsPiecesC cls station rep lm codeN codeG (fun Y => posNameP.run (w.2.1, Y))
        (fun Y c ch => posBP.run (w.2.1, ((Y, c), ch)))
        (fun Y o => offRP.run ((w.2.1, Y), o)) (fun Y o => offDP.run ((w.2.1, Y), o)) w.2.2 w.1.2.1 w.1.2.2 w.1.1 := by
  obtain ⟨⟨κ, Y, c⟩, x, base⟩ := w
  simp only at hleaf
  simp only [hleaf, clsPiecesP, clsPiecesC, ifProgram_run, Program.comp_run, ofFiniteDomain_run, wK, wY, wC, wC1, wC2, wTag,
    wX, wBase, wOffR, wOffD, projectFirst_run, projectSecond_run, isNatProgram_run, andBP_run,
    lessThan_run, Program.fanout_run, constant_run, fallbackP, leafBranchP, catBranchP, dualBranchP, decoBranchP,
    equal_run,
    mapFramedList_run, attachRetainedToFramedList_run, Program.identity_run, List.map_map, wPosName, wPosB,
    Bool.and_eq_true,
    decide_eq_true_eq]
  split_ifs <;> simp_all [Function.comp_def]

omit [Nonempty Ω] [Nonempty K] [Nonempty Off] in
theorem clsDefsP_run_eq (lm : ℕ → Nm → Off → Ω → Ω) (x : I) (base : ℕ)
    (hleaf : ∀ Y κ, leafP.run ((x, Y), κ) = leafNames cls lm Y κ) :
    (clsDefsP cls station rep codeN codeG eI nodesP posNameP posBP offRP offDP leafP).run (x, base) =
      clsDefsC cls station rep lm codeN codeG (fun Y => posNameP.run (x, Y)) (fun Y c ch => posBP.run (x, ((Y, c), ch)))
        (fun Y o => offRP.run ((x, Y), o)) (fun Y o => offDP.run ((x, Y), o)) (nodesP.run x) base := by
  simp only [clsDefsP, clsDefsC, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, flattenFramedList_run, enumerateFramedList_run, constant_run,
    Program.identity_run, projectFirst_run, List.map_map, List.flatMap, List.map_flatten, Function.comp_def]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  refine List.map_congr_left fun κ _ => ?_
  rw [clsPiecesP_run cls station rep codeN codeG eI posNameP posBP offRP offDP leafP lm ((κ, a), (x, base)) hleaf]

variable {Context : Type} (Ly : PlusFoldLayout Context)

/-- **The program prints the members of the second part** (`clsDefs`) at the layout, at an input with a string
reach of the fixed classes, stations, representatives and matchings of the names, whose nodes, offsets and positions
of the label keys are those the programs read at the input. -/
theorem clsDefsP_run (x : I) (Dx : RibbonDiagram) (F : StringReach Dx (Fin n → Fin d) Ω K G Nm Off)
    (hcls : F.cls = cls) (hst : F.station = station) (hrep : F.rep = rep)
    (hleaf : ∀ Y κ, leafP.run ((x, Y), κ) = leafNames cls F.lm Y κ) (ctx : Context)
    (posName : ℕ → ℕ) (posB : ℕ → ℕ → ℕ → ℕ) (hnodes : nodesP.run x = Dx.nodes.map PNode.code)
    (hname : ∀ Y, posNameP.run (x, Y) = posName Y) (hb : ∀ Y c ch, posBP.run (x, ((Y, c), ch)) = posB Y c ch)
    (hR : ∀ Y o, offRP.run ((x, Y), o) = F.offR Y o) (hD : ∀ Y o, offDP.run ((x, Y), o) = F.offD Y o)
    (base : ℕ) :
    (clsDefsP cls station rep codeN codeG eI nodesP posNameP posBP offRP offDP leafP).run (x, base) =
      clsDefs (r := r) F (layoutNameIdxC Ly ctx posName codeN) (layoutBIdx Ly ctx codeG posB) base Dx.nNodes := by
  rw [clsDefsP_run_eq cls station rep codeN codeG eI nodesP posNameP posBP offRP offDP leafP F.lm x base hleaf, hnodes]
  have e1 : (fun Y => posNameP.run (x, Y)) = posName := funext fun Y => hname Y
  have e2 : (fun Y c ch => posBP.run (x, ((Y, c), ch))) = posB := funext fun Y => funext fun c => funext fun ch =>
    hb Y c ch
  have e3 : (fun Y o => offRP.run ((x, Y), o)) = F.offR := funext fun Y => funext fun o => hR Y o
  have e4 : (fun Y o => offDP.run ((x, Y), o)) = F.offD := funext fun Y => funext fun o => hD Y o
  rw [e1, e2, e3, e4]
  exact clsDefsC_code cls station rep F.lm codeN codeG posName posB F.offR F.offD Ly F hcls hst hrep rfl rfl rfl ctx base

end Program

end SymPlGH.Paper.Section14Record
