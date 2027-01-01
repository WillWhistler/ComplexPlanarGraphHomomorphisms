module

public import SymPlGH.Paper.Section14PlusWrapFamilyOffset
public import SymPlGH.Paper.Section14RecordProgramLeafFace

/-!
# Lemma 14.36 at the table of `D⁺`: the side of the occurrence of the key of a wrap

The occurrence `o` of the key of a wrap reads its node either along the node or along its dual: the reversal flag of
the occurrence of `D⁺` of `o` (`Record.occOf`), which is the flag of the code of `o` turned once at every dual through
which its path into the node descends. The flag depends only on the kinds of the parents on the path of `o`, read from
the codes of the nodes of the diagram:

* `plusRevOf`, `occB_rev_eq`: the flag of the occurrence as a function of the kinds of the parents;
* `plusWrapSideOP`, `plusWrapSideOP_run`, `plusWrapSideOP_eq`: the flag of the key of an entry as a program on the
  entry and the input, equal to the flag of `Record.occOf` at a closed record of the run;
* `plusWrapOffBOP`, `plusWrap_offBO_station`: the offset of the entry at either side (the lift of the station along
  the dual, the offset `π_Y ρ` on the dual side along the node), with the premise `hst` at the dual side and `hω` at
  the other.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record.EvenProg (isNatProgram isNatProgram_run getDP getDP_run)
open SymPlGH.Record.Direct (unpairProgram unpairProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run)

/-! ## The flag of an occurrence from the kinds of the parents -/

/-- A parent of the kind `kd` (the first number of the code of its node) has the child slot `c`: the two slots of a
concatenation, the slot `0` of a dual. -/
def plusSlotGood (kd c : ℕ) : Bool :=
  if decide (kd = 2) then decide (c < 2) else if decide (kd = 3) then decide (c = 0) else false

/-- The child slot `c` of a parent of the kind `kd` turns the flag: the slot of a dual. -/
def plusSlotDual (kd c : ℕ) : Bool := if decide (kd = 3) then decide (c = 0) else false

/-- **The flag of an occurrence from the kinds of its parents**: the flag of the code, turned once at every dual on the
path, when every parent has its slot; `false` otherwise. -/
def plusRevOf (kind : ℕ → ℕ) (s : List (ℕ × ℕ)) (o : ℕ) : Bool :=
  if decide ((s.filter fun e => if plusSlotGood (kind e.1) e.2 then false else true).length = 0) then
    (if decide ((Nat.unpair (Nat.unpair (Nat.unpair o).2).2).2 = 1) then
      (if decide ((s.filter fun e => plusSlotDual (kind e.1) e.2).length % 2 = 1) then false else true)
    else decide ((s.filter fun e => plusSlotDual (kind e.1) e.2).length % 2 = 1))
  else false

section Flag

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The flag of the code `d`, turned `n` times. -/
def plusRevTurn (d : Bool) (n : ℕ) : Bool :=
  if d then (if decide (n % 2 = 1) then false else true) else decide (n % 2 = 1)

theorem plusRevTurn_succ (d : Bool) (n : ℕ) : plusRevTurn d (n + 1) = (plusRevTurn d n != true) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> cases d <;>
    simp [plusRevTurn, h, Nat.add_mod]

/-- When every parent has its slot, the flag read from the kinds of the parents is the flag of the code turned once
at every dual. -/
theorem plusRevOf_eq_turn (kind : ℕ → ℕ) (s : List (ℕ × ℕ)) (o : ℕ)
    (hg : ∀ e ∈ s, plusSlotGood (kind e.1) e.2 = true) :
    plusRevOf kind s o = plusRevTurn (decide ((Nat.unpair (Nat.unpair (Nat.unpair o).2).2).2 = 1))
      (s.filter fun e => plusSlotDual (kind e.1) e.2).length := by
  have h0 : (s.filter fun e => if plusSlotGood (kind e.1) e.2 then false else true) = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [hg e he]
  unfold plusRevOf plusRevTurn
  rw [h0]
  simp only [List.length_nil, decide_true, ite_true]

/-- **The flag of the occurrence of `D⁺` of an occurrence is the flag of its code turned once at every dual on its
path**, when every parent on the path has its slot and its kind is the first number of the code of its node. -/
theorem occB_rev_turn (kind : ℕ → ℕ) (o : ℕ) : ∀ s : List (ℕ × ℕ),
    (∀ e ∈ s, kind e.1 = (PNode.code (convNode ((Record.tws Cat K r).getD e.1 .empty))).1) →
    (∀ e ∈ s, plusSlotGood (kind e.1) e.2 = true) →
    (Record.occB Cat K r s o).rev = plusRevTurn (decide ((Nat.unpair (Nat.unpair (Nat.unpair o).2).2).2 = 1))
      (s.filter fun e => plusSlotDual (kind e.1) e.2).length
  | [], _, _ => by
      simp only [Record.occB, decB, List.filter_nil, List.length_nil, plusRevTurn]
      cases (decide ((Nat.unpair (Nat.unpair (Nat.unpair o).2).2).2 = 1)) <;> simp
  | (Pn, c) :: s, hk, hg => by
      have ih := occB_rev_turn kind o s (fun e he => hk e (List.mem_cons_of_mem _ he))
        (fun e he => hg e (List.mem_cons_of_mem _ he))
      have hP := hk (Pn, c) List.mem_cons_self
      have hG := hg (Pn, c) List.mem_cons_self
      simp only at hP hG
      simp only [Record.occB]
      unfold Record.slotOf
      cases hnd : (Record.tws Cat K r).getD Pn .empty with
      | empty =>
          rw [hnd] at hP
          simp [convNode, PNode.code, plusSlotGood, hP] at hG
      | letter a b =>
          rw [hnd] at hP
          simp [convNode, PNode.code, plusSlotGood, hP] at hG
      | cat a b =>
          rw [hnd] at hP
          simp only [convNode, PNode.code] at hP
          have hd : plusSlotDual (kind Pn) c = false := by simp [plusSlotDual, hP]
          simp only [List.filter_cons, hd, Bool.false_eq_true, ite_false]
          rcases c with _ | _ | c
          · simp only [subBlock]
            rw [ih]
            simp
          · simp only [subBlock]
            rw [ih]
            simp
          · simp [plusSlotGood, hP] at hG
      | dual a =>
          rw [hnd] at hP
          simp only [convNode, PNode.code] at hP
          rcases c with _ | c
          · have hd : plusSlotDual (kind Pn) 0 = true := by simp [plusSlotDual, hP]
            simp only [List.filter_cons, hd, ite_true, List.length_cons, plusRevTurn_succ]
            simp only [subBlock]
            rw [ih]
          · simp [plusSlotGood, hP] at hG

end Flag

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

/-- The summands: pairs of a lift and a block. -/
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
/-- The offsets. -/
local notation "𝐎𝐟" => Equiv.Perm (ClassVariant D DL DR C)
/-- The entries of the list of the discs. -/
local notation "𝐄𝐭" => DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) × 𝐎
/-- The input of a conversion. -/
local notation "𝐈𝐧" => (ℕ × 𝐄𝐭) × Input D
/-- The encoding of the input of a conversion. -/
local notation "𝐈𝐁" => prodBitEncoding (prodBitEncoding NB (prodBitEncoding (discEntryBits _) (finTypeBits _)))
  (InputBits D)
/-- The input of a test on a parent of the path. -/
local notation "𝐉" => (ℕ × ℕ) × 𝐈𝐧
/-- The encoding of the input of a test on a parent. -/
local notation "𝐉𝐁" => prodBitEncoding (prodBitEncoding NB NB) 𝐈𝐁
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x:max => plusRunList' X S (plusSeamCands X) x
/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X S (plusSeamCands X) x
  ((plusRunList' X S (plusSeamCands X) x)[t]'ht)), x) : 𝐈𝐧)

/-! ## The flag as a program -/

/-- The key of the entry, or the key `(0, [], 0)`. -/
def plusWrapKeyDP : Program 𝐈𝐧 WrapKey 𝐈𝐁 wrapKeyBits := (optionGetD wrapKeyBits (0, [], 0)).comp (plusWrapKeyP X)

/-- The kind of the parent of a test (the first number of the code of its node in the diagram). -/
def plusWrapKindP : Program 𝐉 ℕ 𝐉𝐁 NB :=
  (projectFirst _ _).comp (getDP ((projectFirst _ _).comp (projectFirst _ _))
    ((plusNodesDP X S).comp ((projectSecond _ _).comp (projectSecond _ _))) (0, 0, 0))

/-- The slot of the parent of a test. -/
def plusWrapSlotCP : Program 𝐉 ℕ 𝐉𝐁 NB := (projectSecond _ _).comp (projectFirst _ _)

/-- The parent of a test has its slot. -/
def plusWrapGoodP : Program 𝐉 Bool 𝐉𝐁 BB :=
  ifProgram (isNatProgram (plusWrapKindP X S) 2) (plusWrapLtP (plusWrapSlotCP X) (natProgram 2))
    (ifProgram (isNatProgram (plusWrapKindP X S) 3) (isNatProgram (plusWrapSlotCP X) 0) (constant _ BB false))

/-- The slot of the parent of a test turns the flag. -/
def plusWrapDualP : Program 𝐉 Bool 𝐉𝐁 BB :=
  ifProgram (isNatProgram (plusWrapKindP X S) 3) (isNatProgram (plusWrapSlotCP X) 0) (constant _ BB false)

/-- **The flag of the occurrence of the key of the entry**, as a program. -/
def plusWrapSideOP : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
  let path : Program 𝐈𝐧 (List (ℕ × ℕ)) 𝐈𝐁 (listBitEncoding (prodBitEncoding NB NB)) :=
    (projectFirst _ _).comp ((projectSecond _ _).comp (plusWrapKeyDP X))
  let code : Program 𝐈𝐧 ℕ 𝐈𝐁 NB := (projectSecond _ _).comp ((projectSecond _ _).comp (plusWrapKeyDP X))
  let dec : Program 𝐈𝐧 Bool 𝐈𝐁 BB := isNatProgram ((projectSecond _ _).comp (unpairProgram.comp
    ((projectSecond _ _).comp (unpairProgram.comp ((projectSecond _ _).comp (unpairProgram.comp code)))))) 1
  let nBad : Program 𝐈𝐧 ℕ 𝐈𝐁 NB := lengthProgram (filterWithProgram path
    (ifProgram (plusWrapGoodP X S) (constant _ BB false) (constant _ BB true)))
  let par : Program 𝐈𝐧 Bool 𝐈𝐁 BB :=
    isNatProgram (natModProgram (lengthProgram (filterWithProgram path (plusWrapDualP X S))) (natProgram 2)) 1
  ifProgram (isNatProgram nBad 0) (ifProgram dec (ifProgram par (constant _ BB false) (constant _ BB true)) par)
    (constant _ BB false)

/-- **The flag printed by `plusWrapSideOP`** is the flag read from the kinds of the parents, at the codes of the nodes
of the diagram. -/
theorem plusWrapSideOP_run (i : 𝐈𝐧) :
    (plusWrapSideOP X S).run i = plusRevOf (fun Pn => (((plusNodesDP X S).run i.2).getD Pn (0, 0, 0)).1)
      (i.1.2.1.2.2.2.2.getD (0, [], 0)).2.1 (i.1.2.1.2.2.2.2.getD (0, [], 0)).2.2 := by
  simp only [plusWrapSideOP, plusWrapKeyDP, plusRevOf, ifProgram_run, isNatProgram_run, Program.comp_run,
    projectFirst_run, projectSecond_run, unpairProgram_run, optionGetD_run, plusWrapKeyP_run, lengthProgram_run,
    filterWithProgram_run, natModProgram_run, natProgram_run, constant_run, plusWrapGoodP, plusWrapDualP,
    plusWrapKindP, plusWrapSlotCP, plusWrapLtP_run, getDP_run, plusSlotGood, plusSlotDual]
  rfl

set_option maxHeartbeats 4000000 in
/-- **At a closed record of the run the flag printed by `plusWrapSideOP` is the flag of the occurrence of `D⁺` of the
occurrence of the key**, when every parent on the path of the occurrence is a node of the diagram. -/
theorem plusWrapSideOP_eq {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (i : 𝐈𝐧) (hi : i.2 = x)
    (hpath : ∀ e ∈ (i.1.2.1.2.2.2.2.getD (0, [], 0)).2.1, e.1 < (concreteCat X).n0 r.program ∧
      (Record.slotOf (concreteCat X) (recordKit X Cp.tagPeriod) r e.1 e.2).isSome) :
    (plusWrapSideOP X S).run i =
      (Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r (i.1.2.1.2.2.2.2.getD (0, [], 0)).2).rev := by
  subst hi
  obtain ⟨E, ps, hE, -⟩ := lemma_14_54_concrete X S h
  have hkind : ∀ e ∈ (i.1.2.1.2.2.2.2.getD (0, [], 0)).2.1,
      (((plusNodesDP X S).run i.2).getD e.1 (0, 0, 0)).1 =
        (PNode.code (convNode ((Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD e.1 .empty))).1 := by
    intro e he
    rw [plusNodesDP_at X S i.2 _ (plusFoldText_eq X S h hE)]
    show ((((List.range ((concreteCat X).n0 r.program)).map fun j =>
        convNode ((Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD j .empty)).map PNode.code).getD e.1
        (0, 0, 0)).1 = _
    rw [List.map_map, List.getD_eq_getElem _ _ (by simpa using (hpath e he).1)]
    simp
  have hgood : ∀ e ∈ (i.1.2.1.2.2.2.2.getD (0, [], 0)).2.1,
      plusSlotGood ((((plusNodesDP X S).run i.2).getD e.1 (0, 0, 0)).1) e.2 = true := by
    intro e he
    have hs := (hpath e he).2
    rw [hkind e he]
    unfold Record.slotOf at hs
    rcases e with ⟨Pn, c⟩
    simp only at hs ⊢
    cases hnd : (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r).getD Pn .empty <;> rw [hnd] at hs <;>
      rcases c with _ | _ | c <;> simp_all [convNode, PNode.code, plusSlotGood]
  rw [plusWrapSideOP_run, Record.occOf, plusRevOf_eq_turn _ _ _ hgood,
    occB_rev_turn _ _ r (fun Pn => (((plusNodesDP X S).run i.2).getD Pn (0, 0, 0)).1) _ _
    (fun e he => (hkind e he)) hgood]

/-! ## The offset at either side -/

/-- **The offset of the entry of a wrap at either side of the occurrence of its key**, as a program: the lift `ρ` of
the station when the occurrence reads its node along the dual, the offset `π_Y ρ` on the dual side of the node
otherwise. -/
def plusWrapOffBOP : Program 𝐈𝐧 𝐎𝐟 𝐈𝐁 (finTypeBits 𝐎𝐟) :=
  ifProgram (plusWrapSideOP X S) (plusWrapRhoP X) (plusWrapOffP X S)

theorem plusWrapOffBOP_run (i : 𝐈𝐧) :
    (plusWrapOffBOP X S).run i = if (plusWrapSideOP X S).run i then i.1.2.2.1 else (plusWrapOffP X S).run i := by
  simp only [plusWrapOffBOP, ifProgram_run, plusWrapRhoP_run]

set_option maxHeartbeats 4000000 in
/-- **The station premise of an entry of a wrap at either side of the occurrence of its key**, at the offset printed
by `plusWrapOffBOP`: when the flag is set, the station `ω` of the entry is a station of the offset (the premise `hst`
of the forward matching); otherwise, at every tuple and for every bijection `g`, the inverse of the matching of the
node of the key at the offset carries `ω` to a station of the offset (the premise `hω`). -/
theorem plusWrap_offBO_station (words : List GroupWordNode) {x : Input D} {t : ℕ} (ht : t < (𝐋' x).length)
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X S (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o)) :
    ((plusWrapSideOP X S).run (𝐈 x t ht) = true → (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station
        ((plusWrapOffBOP X S).run (𝐈 x t ht)) ((𝐋' x)[t]).2.2) ∧
      ((plusWrapSideOP X S).run (𝐈 x t ht) = false → ∀ (g : plusGL X
        (plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon)
        (plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon))
        (z : Fin (plusFoldArity X S x) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth),
        (plusFAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).station ((plusWrapOffBOP X S).run (𝐈 x t ht))
          (((plusMAt X S Cp₀ finite hcoupon words x (plusFoldText X S x)).m Yn g z
            ((plusWrapOffBOP X S).run (𝐈 x t ht))).symm ((𝐋' x)[t]).2.2)) := by
  refine ⟨fun hb => ?_, fun hb g z => ?_⟩
  · rw [plusWrapOffBOP_run, hb]
    simp only [↓reduceIte]
    rw [plusFAt_station]
    exact ⟨rfl, plusRunList'_reached X S ht⟩
  · rw [plusWrapOffBOP_run, hb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact plusWrap_hω X S Cp₀ finite hcoupon words ht hkey g z

end SymPlGH.Paper.Section14Record
