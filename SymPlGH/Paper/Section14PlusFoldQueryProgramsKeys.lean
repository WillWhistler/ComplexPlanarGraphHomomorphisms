module

public import SymPlGH.Paper.Section14PlusFoldQueryPrograms
public import SymPlGH.Paper.Section14RecordPlusDecoRunStarts
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanNbrs

/-!
# The keys of the values of the fold of Lemma 14.36 that name a value, as programs

A key of a value of the text tuple names a value only at an occurrence on the ribbon of a node of the program, a slot
of a node with its child, a labelled leaf of the program, or a composite of `D⁺`. These conditions are read off the
code of the data of Lemma 14.47 at `D⁺` (and the word program of `D⁺` for the labels of the leaves, the tokens of
`D⁺` for the composites) by programs:

* `mem_path_nil_iff`, `mem_path_cons_iff`: an occurrence lies on the ribbon of a node when it is an own occurrence of
  the node, or the part at a slot of a later node of an occurrence on the ribbon of that node;
* `occValC_code`, `plusOccValP_run`: **an occurrence on the ribbon of a node**;
* `slotValC_code`, `plusSlotValP_run`: **a slot of a node with its child**;
* `plusLeafKeyP_run`: **a labelled leaf of the program**;
* `plusBandKeyValP_run`: **a composite of `D⁺`**;
* `plusNodesP_run`: the codes of the nodes of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run notP notP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run idxsProgram idxsProgram_run natPairP
  natPairP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run subP subP_run
  andBP andBP_run singleProgram singleProgram_run)

/-! ## The occurrences on the ribbon of a node -/

namespace RibbonDiagram

variable (D : RibbonDiagram)

theorem segIdx_lt_iff (Y : ℕ) (k : ℕ ⊕ (ℕ × ℕ)) :
    D.segIdx Y k < (D.descOf Y).length ↔ ∃ p ∈ D.descOf Y, key p = k := by
  unfold segIdx
  rw [← List.length_map (f := key), List.idxOf_lt_length_iff, List.mem_map]

theorem own_mem_iff (Y o : ℕ) : PathSeg.own o ∈ D.descOf Y ↔ D.segIdx Y (.inl o) < (D.descOf Y).length := by
  rw [segIdx_lt_iff]
  constructor
  · exact fun h => ⟨_, h, rfl⟩
  · rintro ⟨p, hp, hk⟩
    cases p with
    | own o' => cases hk; exact hp
    | portion _ _ _ => cases hk

theorem portion_mem_iff (Y P c : ℕ) :
    (∃ rv, PathSeg.portion P c rv ∈ D.descOf Y) ↔ D.segIdx Y (.inr (P, c)) < (D.descOf Y).length := by
  rw [segIdx_lt_iff]
  constructor
  · rintro ⟨rv, h⟩
    exact ⟨_, h, rfl⟩
  · rintro ⟨p, hp, hk⟩
    cases p with
    | own _ => cases hk
    | portion P' c' rv => simp only [key, Sum.inr.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rv, hp⟩

/-- **An own occurrence lies on the ribbon of a node exactly when it is a piece of it.** -/
theorem mem_path_nil_iff (Y o : ℕ) :
    (([], o) : Occ) ∈ D.path Y ↔ D.segIdx Y (.inl o) < (D.descOf Y).length := by
  rw [← own_mem_iff, path_eq, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    cases p with
    | own o' => simp [segPath] at hx; rw [hx]; exact hp
    | portion P c rv =>
      simp only [segPath] at hx
      split_ifs at hx <;> simp [partOcc] at hx
  · intro h
    exact ⟨_, h, by simp [segPath]⟩

/-- **The part at a slot of a later node of an occurrence lies on the ribbon of a node exactly when the slot is a
piece of the ribbon and the occurrence lies on the ribbon of the later node.** -/
theorem mem_path_cons_iff (Y P c o : ℕ) (s : List (ℕ × ℕ)) :
    (((P, c) :: s, o) : Occ) ∈ D.path Y ↔
      D.segIdx Y (.inr (P, c)) < (D.descOf Y).length ∧ Y < P ∧ P < D.nNodes ∧ ((s, o) : Occ) ∈ D.path P := by
  rw [← portion_mem_iff, path_eq, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    cases p with
    | own o' => simp [segPath] at hx
    | portion P' c' rv =>
      have hxm : (((P, c) :: s, o) : Occ) ∈ (D.gp Y P').map (partOcc P' c') := by
        simp only [segPath] at hx
        split_ifs at hx
        · exact List.mem_reverse.mp hx
        · exact hx
      obtain ⟨x', hx2, he⟩ := List.mem_map.mp hxm
      obtain ⟨s', o'⟩ := x'
      simp only [partOcc, Prod.mk.injEq, List.cons.injEq] at he
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := he
      unfold gp at hx2
      split_ifs at hx2 with hYP
      · exact ⟨⟨rv, hp⟩, hYP.1, hYP.2, hx2⟩
      · simp at hx2
  · rintro ⟨⟨rv, hp⟩, hYP, hPn, hx⟩
    refine ⟨_, hp, ?_⟩
    have hm : (((P, c) :: s, o) : Occ) ∈ (D.gp Y P).map (partOcc P c) := by
      unfold gp
      simp only [hYP, hPn, and_self, ↓reduceIte]
      exact List.mem_map.mpr ⟨_, hx, rfl⟩
    simp only [segPath]
    split_ifs
    · exact List.mem_reverse.mpr hm
    · exact hm

end RibbonDiagram

/-! ## On the code -/

section C

variable (c : DCode)

/-- The node reached after the first `i` slots of an address from the node `Y`. -/
def nodeAtC (Y : ℕ) (s : List (ℕ × ℕ)) (i : ℕ) : ℕ := if i = 0 then Y else (s.getD (i - 1) (0, 0)).1

/-- Whether a key is the key of a piece of the ribbon of `Y`, on the code. -/
def keyInC (Y k : ℕ) : Bool := decide (occIdxC c Y k < (descC c Y).length)

/-- The check of the slot `i` of an address from the node `Y`, on the code. -/
def occStepC (Y : ℕ) (s : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  keyInC c (nodeAtC Y s i) (Nat.pair 1 (Nat.pair (s.getD i (0, 0)).1 (s.getD i (0, 0)).2)) &&
    decide (nodeAtC Y s i < (s.getD i (0, 0)).1) && decide ((s.getD i (0, 0)).1 < (nodesL c).length)

/-- **Whether an occurrence lies on the ribbon of a node of the program**, on the code. -/
def occValC (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) : Bool :=
  decide (Y < (nodesL c).length) && ((List.range s.length).all (occStepC c Y s) &&
    keyInC c (nodeAtC Y s s.length) (Nat.pair 0 o))

theorem nodeAtC_cons_succ (Y P c' : ℕ) (s : List (ℕ × ℕ)) (j : ℕ) :
    nodeAtC Y ((P, c') :: s) (j + 1) = nodeAtC P s j := by
  cases j <;> simp [nodeAtC]

theorem occStepC_cons_succ (Y P c' : ℕ) (s : List (ℕ × ℕ)) (j : ℕ) :
    occStepC c Y ((P, c') :: s) (j + 1) = occStepC c P s j := by
  simp only [occStepC, nodeAtC_cons_succ, List.getD_cons_succ]

end C

variable (D : RibbonDiagram)

theorem keyInC_code (Y : ℕ) (k : ℕ ⊕ (ℕ × ℕ)) :
    keyInC D.code Y (keyCode k) = decide (D.segIdx Y k < (D.descOf Y).length) := by
  unfold keyInC
  rw [RibbonDiagram.occIdxC_code, RibbonDiagram.descC_code, List.length_map]

theorem length_nodesL_code : (nodesL D.code).length = D.nNodes := by
  simp [nodesL, RibbonDiagram.code, RibbonDiagram.nNodes]

theorem occ_all_code : ∀ (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ),
    ((List.range s.length).all (occStepC D.code Y s) && keyInC D.code (nodeAtC Y s s.length) (Nat.pair 0 o)) =
      decide (((s, o) : Occ) ∈ D.path Y)
  | Y, [], o => by
      have h := keyInC_code D Y (.inl o)
      simp only [keyCode] at h
      simp only [List.length_nil, List.range_zero, List.all_nil, Bool.true_and, nodeAtC, ↓reduceIte, h]
      exact decide_eq_decide.mpr (D.mem_path_nil_iff Y o).symm
  | Y, (P, c') :: s, o => by
      have h := keyInC_code D Y (.inr (P, c'))
      simp only [keyCode] at h
      have ih := occ_all_code P s o
      rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map, nodeAtC_cons_succ]
      have e : (occStepC D.code Y ((P, c') :: s) ∘ Nat.succ) = occStepC D.code P s := by
        funext j
        exact occStepC_cons_succ D.code Y P c' s j
      rw [e, Bool.and_assoc, ih]
      have h0 : occStepC D.code Y ((P, c') :: s) 0 =
          (decide (D.segIdx Y (.inr (P, c')) < (D.descOf Y).length) && decide (Y < P) && decide (P < D.nNodes)) := by
        simp [occStepC, nodeAtC, h, length_nodesL_code]
      rw [h0]
      simp only [D.mem_path_cons_iff, Bool.and_assoc, Bool.decide_and]

/-- **On the code, the check is whether the occurrence lies on the ribbon of the node.** -/
theorem occValC_code (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    occValC D.code Y s o = decide (Y < D.nNodes ∧ ((s, o) : Occ) ∈ D.path Y) := by
  rw [occValC, occ_all_code, length_nodesL_code, Bool.decide_and]

/-! ## The slots of the nodes on the code -/

/-- The child at the slot `c` of a node from the code of the node. -/
def slotChildC (n : NodeC) (Y c : ℕ) : Option ℕ :=
  if n.1 = 2 then
    (if c = 0 then (if n.2.1 < Y then some n.2.1 else none) else if c = 1 then (if n.2.2 < Y then some n.2.2 else none)
      else none)
  else if n.1 = 3 ∧ c = 0 then (if n.2.1 < Y then some n.2.1 else none) else none

/-- **Whether `ch` is the child at the slot `c` of the node `Y`**, on the code. -/
def slotValC (c : DCode) (Y cc ch : ℕ) : Bool :=
  decide (Y < (nodesL c).length) && decide (slotChildC ((nodesL c).getD Y (0, 0, 0)) Y cc = some ch)

theorem slotChildC_code (Y c : ℕ) : slotChildC ((nodesL D.code).getD Y (0, 0, 0)) Y c = D.slotChild Y c := by
  have e : (nodesL D.code).getD Y (0, 0, 0) = (D.progNode Y).code := by
    simp only [nodesL, RibbonDiagram.code, RibbonDiagram.progNode, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases D.nodes[Y]? <;> rfl
  rw [e]
  unfold RibbonDiagram.slotChild
  cases D.progNode Y with
  | empty => simp [slotChildC, PNode.code]
  | leaf => simp [slotChildC, PNode.code]
  | cat a b =>
    rcases c with _ | _ | c
    · by_cases h : a < Y <;> simp [slotChildC, PNode.code, h]
    · by_cases h : b < Y <;> simp [slotChildC, PNode.code, h]
    · simp [slotChildC, PNode.code]
  | dual a =>
    rcases c with _ | c
    · by_cases h : a < Y <;> simp [slotChildC, PNode.code, h]
    · simp [slotChildC, PNode.code]

/-- **On the code, the check is whether `ch` is the child at the slot `c` of the node `Y`.** -/
theorem slotValC_code (Y c ch : ℕ) :
    slotValC D.code Y c ch = decide (Y < D.nNodes ∧ D.slotChild Y c = some ch) := by
  rw [slotValC, slotChildC_code, length_nodesL_code, Bool.decide_and]

theorem leaf_code_iff (Y : ℕ) : ((nodesL D.code).getD Y (0, 0, 0)).1 = 1 ↔ D.progNode Y = .leaf := by
  have e : (nodesL D.code).getD Y (0, 0, 0) = (D.progNode Y).code := by
    simp only [nodesL, RibbonDiagram.code, RibbonDiagram.progNode, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases D.nodes[Y]? <;> rfl
  rw [e]
  cases D.progNode Y <;> simp [PNode.code]

/-! ## The checks as programs on the code -/

section Prog

variable {Z : Type} {eZ : BitEncoding Z} (cP : Program Z DCode eZ DB)

theorem length_flatMap_test_eq_zero {A : Type} (p : A → Bool) : ∀ l : List A,
    ((l.flatMap fun a => if p a then ([] : List ℕ) else [0]).length = 0) ↔ l.all p = true
  | [] => by simp
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, List.all_cons, Bool.and_eq_true, ← length_flatMap_test_eq_zero p l]
      cases p a <;> simp

/-- Whether every number below the length of a list passes a test, as a program. -/
def allIdxP {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA))
    (t : Program (ℕ × Z) Bool (prodBitEncoding NB eZ) BB) : Program Z Bool eZ BB :=
  isNatProgram (lengthProgram (flatMapWithProgram ((idxsProgram eA).comp l)
    (ifProgram t (constant _ (listBitEncoding NB) []) (singleProgram (natProgram 0))))) 0

theorem allIdxP_run {A : Type} {eA : BitEncoding A} (l : Program Z (List A) eZ (listBitEncoding eA))
    (t : Program (ℕ × Z) Bool (prodBitEncoding NB eZ) BB) (z : Z) :
    (allIdxP l t).run z = (List.range (l.run z).length).all fun i => t.run (i, z) := by
  unfold allIdxP
  simp only [isNatProgram_run, lengthProgram_run, flatMapWithProgram_run, Program.comp_run, idxsProgram_run,
    ifProgram_run, constant_run, singleProgram_run, natProgram_run]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact length_flatMap_test_eq_zero (fun i => t.run (i, z)) _

/-- Whether a key is the key of a piece of the ribbon of a node, as a program. -/
def keyInCP (Y k : Program Z ℕ eZ NB) : Program Z Bool eZ BB :=
  ltP (occIdxCP cP Y k) (lengthProgram (descCP cP Y))

theorem keyInCP_run (Y k : Program Z ℕ eZ NB) (z : Z) :
    (keyInCP cP Y k).run z = keyInC (cP.run z) (Y.run z) (k.run z) := by
  simp [keyInCP, occIdxCP_run, keyInC]

/-- The node reached after the first `i` slots of an address, as a program. -/
def nodeAtCP (Y : Program Z ℕ eZ NB) (s : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB)))
    (i : Program Z ℕ eZ NB) : Program Z ℕ eZ NB :=
  ifProgram (isNatProgram i 0) Y ((projectFirst _ _).comp (getDP (subP i (natProgram 1)) s (0, 0)))

theorem nodeAtCP_run (Y : Program Z ℕ eZ NB) (s : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB)))
    (i : Program Z ℕ eZ NB) (z : Z) : (nodeAtCP Y s i).run z = nodeAtC (Y.run z) (s.run z) (i.run z) := by
  simp [nodeAtCP, nodeAtC]

/-- **Whether an occurrence lies on the ribbon of a node**, as a program on the code and the address. -/
def occValCP (Y : Program Z ℕ eZ NB) (s : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB)))
    (o : Program Z ℕ eZ NB) : Program Z Bool eZ BB :=
  let i : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB := entProgram NB
  let sl : Program (ℕ × Z) (ℕ × ℕ) (prodBitEncoding NB eZ) (prodBitEncoding NB NB) := getDP i (inProgram s) (0, 0)
  let nd : Program (ℕ × Z) ℕ (prodBitEncoding NB eZ) NB := nodeAtCP (inProgram Y) (inProgram s) i
  let step : Program (ℕ × Z) Bool (prodBitEncoding NB eZ) BB :=
    andBP (andBP (keyInCP (inProgram cP) nd (natPairP (natProgram 1) (natPairP ((projectFirst _ _).comp sl)
      ((projectSecond _ _).comp sl)))) (ltP nd ((projectFirst _ _).comp sl)))
      (ltP ((projectFirst _ _).comp sl) (lengthProgram (nodesLP (inProgram cP))))
  andBP (ltP Y (lengthProgram (nodesLP cP)))
    (andBP (allIdxP s step) (keyInCP cP (nodeAtCP Y s (lengthProgram s)) (natPairP (natProgram 0) o)))

theorem occValCP_run (Y : Program Z ℕ eZ NB)
    (s : Program Z (List (ℕ × ℕ)) eZ (listBitEncoding (prodBitEncoding NB NB))) (o : Program Z ℕ eZ NB) (z : Z) :
    (occValCP cP Y s o).run z = occValC (cP.run z) (Y.run z) (s.run z) (o.run z) := by
  simp only [occValCP, andBP_run, ltP_run, lengthProgram_run, nodesLP_run, allIdxP_run, keyInCP_run, nodeAtCP_run,
    natPairP_run, natProgram_run, Program.comp_run, getDP_run, entProgram_run, inProgram_run, projectFirst_run,
    projectSecond_run, occValC]
  rfl

/-- **Whether `ch` is the child at the slot `c` of the node `Y`**, as a program on the code. -/
def slotValCP (Y c ch : Program Z ℕ eZ NB) : Program Z Bool eZ BB :=
  let n : Program Z NodeC eZ NodeB := getDP Y (nodesLP cP) (0, 0, 0)
  let t : Program Z ℕ eZ NB := (projectFirst _ _).comp n
  let a : Program Z ℕ eZ NB := (projectFirst _ _).comp ((projectSecond _ _).comp n)
  let b : Program Z ℕ eZ NB := (projectSecond _ _).comp ((projectSecond _ _).comp n)
  andBP (ltP Y (lengthProgram (nodesLP cP)))
    (ifProgram (isNatProgram t 2)
      (ifProgram (isNatProgram c 0) (andBP (ltP a Y) (Section14Record.eqNP a ch))
        (ifProgram (isNatProgram c 1) (andBP (ltP b Y) (Section14Record.eqNP b ch)) (constant _ _ false)))
      (ifProgram (andBP (isNatProgram t 3) (isNatProgram c 0)) (andBP (ltP a Y) (Section14Record.eqNP a ch)) (constant _ _ false)))

theorem slotValCP_run (Y c ch : Program Z ℕ eZ NB) (z : Z) :
    (slotValCP cP Y c ch).run z = slotValC (cP.run z) (Y.run z) (c.run z) (ch.run z) := by
  simp only [slotValCP, andBP_run, ltP_run, lengthProgram_run, nodesLP_run, ifProgram_run, isNatProgram_run,
    Section14Record.eqNP_run, Program.comp_run, getDP_run, projectFirst_run, projectSecond_run, constant_run,
    slotValC, slotChildC]
  congr 1
  split_ifs <;> simp_all

/-- Whether the node `Y` is a leaf of the program, as a program on the code. -/
def leafNodeCP (Y : Program Z ℕ eZ NB) : Program Z Bool eZ BB :=
  andBP (ltP Y (lengthProgram (nodesLP cP))) (isNatProgram ((projectFirst _ _).comp (getDP Y (nodesLP cP) (0, 0, 0))) 1)

theorem leafNodeCP_run (Y : Program Z ℕ eZ NB) (z : Z) :
    (leafNodeCP cP Y).run z = (decide (Y.run z < (nodesL (cP.run z)).length) &&
      decide (((nodesL (cP.run z)).getD (Y.run z) (0, 0, 0)).1 = 1)) := by
  simp [leafNodeCP]

end Prog

end SymPlGH.Paper.Decorations

/-! ## At the outcome of the run -/

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB ifProgram ifProgram_run notP notP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run andBP andBP_run
  orBP orBP_run)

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

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

/-- **The codes of the nodes of the program of `D⁺` of the outcome**, as a program. -/
def plusNodesP : Program (Input D) (List NodeC) (InputBits D) (listBitEncoding NodeB) :=
  nodesLP (plusRibbonCodeP X S)

theorem plusNodesP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root)) :
    (plusNodesP X S).run x = (Record.ribbonDiagram 𝐂 𝐊 r).nodes.map PNode.code := by
  rw [plusNodesP, nodesLP_run, plusRibbonCodeP_run X S h]
  rfl

/-- The code of the diagram at the input of a query. -/
abbrev plusQCodeP {K : Type} {eK : BitEncoding K} : Program (Input D × K) DCode (prodBitEncoding (InputBits D) eK) DB :=
  (plusRibbonCodeP X S).comp (projectFirst _ _)

/-- **Whether an occurrence lies on the ribbon of a node of the program of `D⁺` of the outcome**, as a program on the
input and the address. -/
def plusOccValP : Program (Input D × (ℕ × List (ℕ × ℕ) × ℕ)) Bool (prodBitEncoding (InputBits D) OccB) BB :=
  occValCP (plusQCodeP X S) ((projectFirst _ _).comp (projectSecond _ _))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

theorem plusOccValP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y : ℕ) (s : List (ℕ × ℕ)) (o : ℕ) :
    (plusOccValP X S).run (x, (Y, s, o)) = decide (Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes ∧
      ((s, o) : Occ) ∈ (Record.ribbonDiagram 𝐂 𝐊 r).path Y) := by
  rw [plusOccValP, occValCP_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, plusRibbonCodeP_run X S h]
  exact occValC_code _ Y s o

/-- **Whether `ch` is the child at the slot `c` of the node `Y` of the program of `D⁺` of the outcome**, as a program. -/
def plusSlotValP : Program (Input D × (ℕ × ℕ × ℕ)) Bool
    (prodBitEncoding (InputBits D) (prodBitEncoding NB (prodBitEncoding NB NB))) BB :=
  slotValCP (plusQCodeP X S) ((projectFirst _ _).comp (projectSecond _ _))
    ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))

theorem plusSlotValP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y c ch : ℕ) :
    (plusSlotValP X S).run (x, (Y, c, ch)) = decide (Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes ∧
      (Record.ribbonDiagram 𝐂 𝐊 r).slotChild Y c = some ch) := by
  rw [plusSlotValP, slotValCP_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, plusRibbonCodeP_run X S h]
  exact slotValC_code _ Y c ch

/-- **Whether the node `Y` is a labelled leaf of the program of `D⁺` of the outcome**, as a program. -/
def plusLeafKeyP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB :=
  let w : Program (Input D × ℕ) (ℕ × ℕ × ℕ) _ CompileProg.CodeB :=
    CompileProg.wordNodeCodeProgram.comp (getDP (projectSecond _ _) ((projectFirst _ _).comp
      ((plusCctxP X S).comp (projectFirst _ _))) .empty)
  let t : Program (Input D × ℕ) ℕ _ NB := (projectFirst _ _).comp w
  let a : Program (Input D × ℕ) ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp w)
  andBP (leafNodeCP (plusQCodeP X S) (projectSecond _ _))
    (andBP (orBP (isNatProgram t 1) (isNatProgram t 2))
      (notP (orBP (eqNP a (CoreProg.natProgram (𝐂.colour false).1)) (eqNP a (CoreProg.natProgram (𝐂.colour true).1)))))

theorem labelCode_iff (w : WordNode ℕ ℕ) (c₀ c₁ : ℕ) :
    ((decide ((Record.Direct.wordNodeCode w).1 = 1) || decide ((Record.Direct.wordNodeCode w).1 = 2)) &&
        !(decide ((Record.Direct.wordNodeCode w).2.1 = c₀) || decide ((Record.Direct.wordNodeCode w).2.1 = c₁))) = true ↔
      ∃ c o, w = .letter c o ∧ ((c, o).1 == c₀ || (c, o).1 == c₁) = false := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨a, b⟩ | a <;> simp only [Record.Direct.wordNodeCode] <;>
    (try by_cases h0 : a = c₀) <;> (try by_cases h1 : a = c₁) <;> simp_all

theorem plusLeafKeyP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (Y : ℕ) :
    (plusLeafKeyP X S).run (x, Y) = true ↔ Y < (Record.ribbonDiagram 𝐂 𝐊 r).nNodes ∧
      (Record.ribbonDiagram 𝐂 𝐊 r).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y := by
  have hc : ((plusCctxP X S).comp (projectFirst _ NB)).run (x, Y) = Record.cctx 𝐂 𝐊 r := by
    rw [Program.comp_run, projectFirst_run, plusCctxP_run X S h]
  simp only [plusLeafKeyP, andBP_run, orBP_run, notP_run, isNatProgram_run, eqNP_run, Program.comp_run,
    CompileProg.wordNodeCodeProgram_run, getDP_run, projectFirst_run, projectSecond_run, leafNodeCP_run,
    CoreProg.natProgram_run, plusQCodeP, plusCctxP_run X S h, plusRibbonCodeP_run X S h, length_nodesL_code]
  simp only [Record.cctx, cctxOf]
  have hl := leaf_code_iff (Record.ribbonDiagram 𝐂 𝐊 r) Y
  unfold Record.LabelLeaf PlusCatalogue.isColour
  have key := labelCode_iff ((Record.tws 𝐂 𝐊 r).getD Y .empty) (𝐂.colour false).1 (𝐂.colour true).1
  simp only [Bool.and_eq_true, decide_eq_true_iff] at key ⊢
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, hl.mp b, key.mp c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, hl.mpr b⟩, key.mpr c⟩⟩

theorem nComps_eq_nComp {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, nComps c = nComp c
  | .comp f g => by simp only [nComps, nComp, nComps_eq_nComp f, nComps_eq_nComp g]; omega
  | .tensor f g => by simp only [nComps, nComp, nComps_eq_nComp f, nComps_eq_nComp g]
  | .occ _ | .read _ | .select _ | .table _ _ _ | .identity _ | .cup _ | .cap _ => rfl

/-- **Whether `i` is a composite of `D⁺` of the outcome**, as a program. -/
def plusBandKeyValP : Program (Input D × ℕ) Bool (prodBitEncoding (InputBits D) NB) BB :=
  ltP (projectSecond _ _) ((ncJP (d := textLabelCount (𝐓𝐃)) 𝐂 (plusTagCP X (Cp := Cp)) (plusWithCP X (Cp := Cp))
    (datumWlP X)).comp (((plusRecP X S).comp (projectFirst _ _)).fanout (constant _ _ [])))

theorem plusBandKeyValP_run {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (i : ℕ) :
    (plusBandKeyValP X S).run (x, i) =
      decide (i < (compPairs (Record.tws 𝐂 𝐊 r) (Record.plusD 𝐂 𝐊 r) 0).length) := by
  obtain ⟨htag, hwith⟩ := plus_outcome_programs X S h
  rw [plusBandKeyValP, ltP_run, Program.comp_run, Program.fanout_run, Program.comp_run, projectFirst_run,
    projectSecond_run, plusRecP_run X S h, constant_run,
    ncJP_run 𝐂 (routeBlocks X).wl 𝐊 _ _ (datumWlP X) r [] (datumWlP_run X) rfl htag hwith, length_compPairs,
    nComps_eq_nComp]

end SymPlGH.Paper.Section14Record
