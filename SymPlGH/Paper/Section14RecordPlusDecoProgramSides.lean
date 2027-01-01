module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramCross
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLinFold

/-!
# The sides of a rotation of a map, read from the nodes of the program (Section 14.10)

A side of a rotation of a map is the transport of a bank current past the ports `D` of the bent letters
(`PlusCatalogue.sideCore`). Where the bent items are nodes of the program, the ports are the flattened nodes of their
references (`PlusCatalogue.flatRef`), the current carried past them is a fold over the references of the transport
past the strings of the single nodes (`PlusCatalogue.trR`), and the tokens of the transport are written entry by
entry, each entry with the references after it (`PlusCatalogue.transFT`). So the segment of a side
(`PlusCatalogue.sideSeg`) is computed from the references alone (`PlusCatalogue.sideSegR`, `sideSegR_eq`), given that
the transport of the catalogue is a fold over the letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run tokOn tokOn_run tokC andP andP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run natMulProgram
  natMulProgram_run revProgram revProgram_run lengthProgram lengthProgram_run flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run isNatProgram isNatProgram_run notP notP_run ltP ltP_run)

attribute [local instance] PlusCatalogue.bank_dec

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-! ## References of items -/

/-- The reference of an item: its node and its reading. -/
def itemRef : Item → ℕ × Bool
  | .node i b => (i, b)
  | .wire a => a

/-- The port of a reference: the flattened node with the same reading. -/
def PlusCatalogue.flatRef (a : ℕ × Bool) : ℕ × Bool := (Cat.flatAddr ws a.1, a.2)

/-- The string of a reference in the letters of the datum: the string of the node, or its dual. -/
def PlusCatalogue.refWord (a : ℕ × Bool) : Word :=
  if a.2 then WordNode.dualWord ((ws.word a.1).flatMap Cat.wl) else (ws.word a.1).flatMap Cat.wl

/-- **The current carried past a list of references**, the last reference first. -/
def PlusCatalogue.trR (us : List (ℕ × Bool)) (M : ℕ) : ℕ :=
  us.foldr (fun a N => Cat.trW (Cat.refWord ws a) N) M

theorem trR_cons (a : ℕ × Bool) (us : List (ℕ × Bool)) (M : ℕ) :
    Cat.trR ws (a :: us) M = Cat.trW (Cat.refWord ws a) (Cat.trR ws us M) := rfl

theorem ports_eq_flatRef : ∀ l : List Item, l.all (itemIsNode ws) = true →
    Cat.ports ws l = (l.map itemRef).map (Cat.flatRef ws)
  | [], _ => rfl
  | .node i b :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      rw [PlusCatalogue.ports, List.flatMap_cons, ← PlusCatalogue.ports, ports_eq_flatRef l h.2]
      rfl
  | .wire _ :: _, h => by simp [itemIsNode] at h

theorem itemRef_lt : ∀ l : List Item, l.all (itemIsNode ws) = true → ∀ a ∈ l.map itemRef, a.1 < ws.length
  | [], _ => by simp
  | .node i b :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true, itemIsNode, decide_eq_true_eq] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h.1
      · exact itemRef_lt l h.2 a ha
  | .wire _ :: _, h => by simp [itemIsNode] at h

theorem dualPorts_involutive (l : List (ℕ × Bool)) : dualPorts (dualPorts l) = l := by
  simp [dualPorts, List.map_reverse, Function.comp_def]

theorem mem_dualPorts {l : List (ℕ × Bool)} {a : ℕ × Bool} (h : a ∈ dualPorts l) : ∃ b ∈ l, b.1 = a.1 := by
  simp only [dualPorts, List.mem_map, List.mem_reverse] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, rfl⟩

theorem dualPorts_flatRef (us : List (ℕ × Bool)) :
    dualPorts (us.map (Cat.flatRef ws)) = (dualPorts us).map (Cat.flatRef ws) := by
  simp [dualPorts, PlusCatalogue.flatRef, List.map_reverse, Function.comp_def]

theorem portWordAt_flatRef (a : ℕ × Bool) (ha : a.1 < ws.length) :
    portWordAt (Cat.plusProgram ws) (Cat.flatRef ws a) = Cat.refWord ws a := by
  obtain ⟨q, b⟩ := a
  cases b <;> simp [portWordAt, PlusCatalogue.flatRef, PlusCatalogue.refWord, Cat.word_flatAddr ws q ha]

/-- **The current carried past the ports of references** is the fold over the references. -/
theorem trF_flatRef : ∀ us : List (ℕ × Bool), (∀ a ∈ us, a.1 < ws.length) → ∀ M,
    Cat.trF ws (us.map (Cat.flatRef ws)) M = Cat.trR ws us M
  | [], _, _ => rfl
  | a :: us, h, M => by
      rw [List.map_cons, PlusCatalogue.trF, trF_flatRef us (fun b hb => h b (List.mem_cons_of_mem a hb)) M,
        portWordAt_flatRef Cat ws a (h a (List.mem_cons_self))]
      rfl

theorem refWord_dual (a : ℕ × Bool) :
    WordNode.dualWord (Cat.refWord ws a) = Cat.refWord ws (a.1, !a.2) := by
  obtain ⟨q, b⟩ := a
  cases b <;> simp [PlusCatalogue.refWord, dualWord_dualWord]

theorem dualWord_flatMap {α : Type} (g : α → Word) : ∀ l : List α,
    WordNode.dualWord (l.flatMap g) = l.reverse.flatMap fun a => WordNode.dualWord (g a)
  | [] => rfl
  | a :: l => by
      rw [List.flatMap_cons, WordNode.dualWord_append, dualWord_flatMap g l, List.reverse_cons,
        List.flatMap_append]
      simp

section Fold

variable (hnil : ∀ M, Cat.trW [] M = M) (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
include hnil happ

theorem trW_flatMap_refWord : ∀ (us : List (ℕ × Bool)) (M : ℕ),
    Cat.trW (us.flatMap (Cat.refWord ws)) M = Cat.trR ws us M
  | [], M => hnil M
  | a :: us, M => by rw [List.flatMap_cons, happ, trW_flatMap_refWord us M]; rfl

/-- **The current carried back past the dual string of the ports of references** is the fold over the dual
references. -/
theorem trW_dual_portsWord (us : List (ℕ × Bool)) (h : ∀ a ∈ us, a.1 < ws.length) (N : ℕ) :
    Cat.trW (WordNode.dualWord (Cat.portsWord ws (us.map (Cat.flatRef ws)))) N = Cat.trR ws (dualPorts us) N := by
  have hw : Cat.portsWord ws (us.map (Cat.flatRef ws)) = us.flatMap (Cat.refWord ws) := by
    unfold PlusCatalogue.portsWord
    rw [List.flatMap_map]
    exact List.flatMap_congr fun a ha => portWordAt_flatRef Cat ws a (h a ha)
  rw [hw, dualWord_flatMap, ← trW_flatMap_refWord Cat ws hnil happ (dualPorts us)]
  congr 1
  simp only [dualPorts, List.flatMap_map]
  exact List.flatMap_congr fun a _ => refWord_dual Cat ws a

end Fold

/-! ## The tokens of the transport past the ports of references -/

/-- The tokens of the transport of the current `M` past one port, `N` the transported current. -/
def PlusCatalogue.transBT (a : ℕ × Bool) (M N : ℕ) : List CToken :=
  [(2, Cat.transLabel, (Cat.transAddr ws a.1 a.2 (M, false) true, false),
      (Cat.transAddr ws a.1 a.2 (N, false) false, false)),
    (1, (P.X.letterOf (N, false)).val, (0, false), (0, false)), idTok a, tensTok, compTok]

theorem tokens_transB (a : ℕ × Bool) (M : ℕ) :
    (Cat.transB ws a M).tokens = Cat.transBT ws a M (Cat.trW (portWordAt (Cat.plusProgram ws) a) M) := by
  simp [PlusCatalogue.transB, PlusCatalogue.transBT, CExpr.tokens]

/-- The front of an entry of the transport: the identity of its port. -/
def PlusCatalogue.transPre (e : (ℕ × Bool) × List (ℕ × Bool)) (_ : List ((ℕ × Bool) × List (ℕ × Bool))) :
    List CToken :=
  [idTok (Cat.flatRef ws e.1)]

/-- The transport past the port of an entry, the current carried past the entries after it. -/
def PlusCatalogue.transCore (M : ℕ) (e : (ℕ × Bool) × List (ℕ × Bool)) : List CToken :=
  Cat.transBT ws (Cat.flatRef ws e.1) (Cat.trR ws e.2 M) (Cat.trR ws (e.1 :: e.2) M)

/-- The back of an entry of the transport: the transport past its port beside the identity of the ports after it. -/
def PlusCatalogue.transPost (M : ℕ) (e : (ℕ × Bool) × List (ℕ × Bool)) : List CToken :=
  tensTok :: (Cat.transCore ws M e ++ idPortsT (Cat.emptyAddr ws) (e.2.map (Cat.flatRef ws)) ++ [tensTok, compTok])

/-- **The tokens of the transport of the current `M` past the ports of references.** -/
def PlusCatalogue.transFT (M : ℕ) (us : List (ℕ × Bool)) : List CToken :=
  if us = [] then [idTok (Cat.leafAddr ws (M, false), false)]
  else nestLastT (Cat.transPre ws) (Cat.transPost ws M) (Cat.transCore ws M) (withRest us)

theorem tokens_transF (M : ℕ) : ∀ us : List (ℕ × Bool), (∀ a ∈ us, a.1 < ws.length) →
    (Cat.transF ws (us.map (Cat.flatRef ws)) M).tokens = Cat.transFT ws M us
  | [], _ => rfl
  | [a], h => by
      rw [List.map_singleton, PlusCatalogue.transF, tokens_transB,
        portWordAt_flatRef Cat ws a (h a (List.mem_singleton_self a))]
      simp [PlusCatalogue.transFT, withRest, nestLastT, PlusCatalogue.transCore, PlusCatalogue.trR]
  | a :: b :: rest, h => by
      have h' : ∀ c ∈ b :: rest, c.1 < ws.length := fun c hc => h c (List.mem_cons_of_mem a hc)
      have ih := tokens_transF M (b :: rest) h'
      rw [List.map_cons, List.map_cons, PlusCatalogue.transF, ← List.map_cons]
      simp only [CExpr.tokens]
      rw [ih, tokens_transB, tokens_idPorts, trF_flatRef Cat ws _ h',
        portWordAt_flatRef Cat ws a (h a List.mem_cons_self)]
      simp only [PlusCatalogue.transFT, reduceCtorEq, if_false, withRest, nestLastT]
      simp [PlusCatalogue.transPre, PlusCatalogue.transPost, PlusCatalogue.transCore, PlusCatalogue.trR]
      all_goals simp

/-! ## The segment of a side from the references -/

/-- The tokens of a composite. -/
def compL (x y : List CToken) : List CToken := x ++ y ++ [compTok]

/-- The tokens of a tensor product. -/
def tens_l (x y : List CToken) : List CToken := x ++ y ++ [tensTok]

/-- The port of the leaf of a letter of the datum. -/
def PlusCatalogue.leafPort (a : Letter) : ℕ × Bool := (Cat.leafAddr ws a, false)

/-- The tokens of a side at the wire of the dual current `N` of a bank, the references `u` of the bent items. -/
def PlusCatalogue.sideDualT (u : List (ℕ × Bool)) (N : ℕ) : List CToken :=
  let M := Cat.trR ws u N
  let D := (dualPorts u).map (Cat.flatRef ws)
  compL (tens_l [idTok (Cat.leafPort ws (N, true))]
      (tens_l (idPortsT (Cat.emptyAddr ws) D) [cupTok (Cat.leafPort ws (M, false))]))
    (compL (tens_l [idTok (Cat.leafPort ws (N, true))]
        (tens_l (Cat.transFT ws M (dualPorts u)) [idTok (Cat.leafPort ws (M, true))]))
      (tens_l [capTok (Cat.leafPort ws (N, false))]
        (tens_l (idPortsT (Cat.emptyAddr ws) D) [idTok (Cat.leafPort ws (M, true))])))

/-- The tokens of a side at the wire of an undualled bank current `M`. -/
def PlusCatalogue.sideFwdT (u : List (ℕ × Bool)) (M : ℕ) : List CToken :=
  let D := (dualPorts u).map (Cat.flatRef ws)
  compL (tens_l (cupPortsT (Cat.emptyAddr ws) D)
      (tens_l [idTok (Cat.leafPort ws (M, false))] (idPortsT (Cat.emptyAddr ws) D)))
    (compL (tens_l (idPortsT (Cat.emptyAddr ws) D) (tens_l (Cat.transFT ws M u) (idPortsT (Cat.emptyAddr ws) D)))
      (tens_l (idPortsT (Cat.emptyAddr ws) D)
        (tens_l [idTok (Cat.leafPort ws (Cat.trR ws u M, false))] (capPortsT (Cat.emptyAddr ws) D))))

/-- **The segment of a side of a rotation from the references `u` of the bent items** (`ok`: they are nodes). -/
def PlusCatalogue.sideSegR (u : List (ℕ × Bool)) (ok : Bool) (wires tgtWires : List Item) (t : ℕ) : Seg :=
  if ok then
    match wires, tgtWires with
    | [], [] => .inl (idPortsT (Cat.emptyAddr ws) ((dualPorts u).map (Cat.flatRef ws)))
    | [.wire a], [.wire b] =>
        match Cat.wl a with
        | [(N, true)] =>
            if (Cat.inclusion (Cat.side a) a).isSome ∧ Cat.bank (Cat.trR ws u N) ∧
                Cat.trR ws (dualPorts u) (Cat.trR ws u N) = N ∧ Cat.wl b = [(Cat.trR ws u N, true)] then
              .inl (Cat.sideDualT ws u N)
            else .inr t
        | [(M, false)] =>
            if Cat.bank M ∧ Cat.wl b = [(Cat.trR ws u M, false)] then .inl (Cat.sideFwdT ws u M) else .inr t
        | _ => .inr t
    | _, _ => .inr t
  else .inr t

/-- **The segment of a side is computed from the references of the bent items.** -/
theorem sideSegR_eq (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (l : List Item) (wires tgtWires : List Item) (t : ℕ) :
    Cat.sideSegR ws (l.map itemRef) (l.all (itemIsNode ws)) wires tgtWires t =
      Cat.sideSeg ws (dualPorts (Cat.ports ws l)) (l.all (itemIsNode ws)) wires tgtWires t := by
  unfold PlusCatalogue.sideSegR PlusCatalogue.sideSeg
  cases hok : l.all (itemIsNode ws)
  · simp
  set u := l.map itemRef with hu
  have hv : ∀ a ∈ u, a.1 < ws.length := itemRef_lt ws l hok
  have hvD : ∀ a ∈ dualPorts u, a.1 < ws.length := fun a ha => by
    obtain ⟨b, hb, he⟩ := mem_dualPorts ha
    rw [← he]; exact hv b hb
  have hD : dualPorts (Cat.ports ws l) = (dualPorts u).map (Cat.flatRef ws) := by
    rw [ports_eq_flatRef Cat ws l hok, dualPorts_flatRef]
  have hDD : dualPorts ((dualPorts u).map (Cat.flatRef ws)) = u.map (Cat.flatRef ws) := by
    rw [dualPorts_flatRef, dualPorts_involutive]
  have hM : ∀ N, Cat.trW (WordNode.dualWord (Cat.portsWord ws ((dualPorts u).map (Cat.flatRef ws)))) N =
      Cat.trR ws u N := fun N => by
    rw [trW_dual_portsWord Cat ws hnil happ _ hvD, dualPorts_involutive]
  rw [hD]
  simp only [Bool.true_and]
  rcases wires with _ | ⟨it, _ | ⟨it', rest⟩⟩ <;> rcases tgtWires with _ | ⟨jt, _ | ⟨jt', rest'⟩⟩ <;>
    (try cases it) <;> (try cases jt) <;>
    simp only [PlusCatalogue.sideIsCore, PlusCatalogue.sideCore, if_true, reduceCtorEq, if_false]
  · rw [tokens_idPorts]
  rename_i a b
  rcases hw : Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp only [hw, Bool.false_eq_true, decide_false,
    if_false]
  · rw [hDD, trF_flatRef Cat ws u hv]
    by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trR ws u N, false)]
    · rw [if_pos hc, decide_eq_true hc, if_pos rfl, if_pos hc]
      simp only [CExpr.tokens, tokens_idPorts, tokens_cupPorts, tokens_capPorts, Sum.inl.injEq]
      rw [tokens_transF Cat ws N u hv]
      simp [PlusCatalogue.sideFwdT, compL, tens_l, PlusCatalogue.leafPort, hDD, trF_flatRef Cat ws u hv]
    · rw [if_neg hc, decide_eq_false hc]; rfl
  · rw [hM, trF_flatRef Cat ws _ hvD]
    by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧ Cat.bank (Cat.trR ws u N) ∧
        Cat.trR ws (dualPorts u) (Cat.trR ws u N) = N ∧ Cat.wl b = [(Cat.trR ws u N, true)]
    · rw [if_pos hc, decide_eq_true hc, if_pos rfl, if_pos hc]
      simp only [CExpr.tokens, tokens_idPorts, Sum.inl.injEq]
      rw [tokens_transF Cat ws _ (dualPorts u) hvD]
      simp [PlusCatalogue.sideDualT, compL, tens_l, PlusCatalogue.leafPort]
    · rw [if_neg hc, decide_eq_false hc]; rfl

/-! ## The programs -/

section Segs

variable {X : Type} {eX : BitEncoding X}

/-- A segment of fixed tokens. -/
def segInlP (t : Program X (List CToken) eX TB) : Program X Seg eX segBits :=
  castP segBits ((constant eX BB false).fanout (t.fanout (constant eX NB 0))) (fun x => Sum.inl (t.run x))
    (fun _ => rfl)

@[simp] theorem segInlP_run (t : Program X (List CToken) eX TB) (x : X) : (segInlP t).run x = Sum.inl (t.run x) := rfl

/-- A segment that refers to a node. -/
def segInrP (a : Program X ℕ eX NB) : Program X Seg eX segBits :=
  castP segBits ((constant eX BB true).fanout ((constant eX TB []).fanout a)) (fun x => Sum.inr (a.run x))
    (fun _ => rfl)

@[simp] theorem segInrP_run (a : Program X ℕ eX NB) (x : X) : (segInrP a).run x = Sum.inr (a.run x) := rfl

end Segs

section Programs

variable {Cat} (CP : Cat.Programs)

/-- The tokens of the reader of a letter of the datum. -/
def readT {Y : Type} {eY : BitEncoding Y} (a : Program Y Letter eY PB) : Program Y (List CToken) eY TB :=
  singleProgram ((constant eY NB 1).fanout ((CP.letterOf.comp a).fanout
    ((constant eY PB (0, false)).fanout (constant eY PB (0, false)))))

@[simp] theorem readT_run {Y : Type} {eY : BitEncoding Y} (a : Program Y Letter eY PB) (y : Y) :
    (readT CP a).run y = [(1, (P.X.letterOf (a.run y)).val, (0, false), (0, false))] := by
  simp [readT, constant_run, CP.letterOf_run]

/-- An entry of the fold of the current: the program with a reference. -/
abbrev RefE := WordProgram × (ℕ × Bool)

/-- The encoding of an entry of the fold of the current. -/
abbrev RefEB : BitEncoding RefE := prodBitEncoding programBits PB

/-- **One step of the current**: the transport past the string of one reference. -/
def trStepP : Program (ℕ × RefE) ℕ (prodBitEncoding NB RefEB) NB :=
  CP.trNode.comp (((projectFirst programBits PB).comp (projectSecond NB RefEB)).fanout
    (((projectFirst NB BB).comp ((projectSecond programBits PB).comp (projectSecond NB RefEB))).fanout
      (((projectSecond NB BB).comp ((projectSecond programBits PB).comp (projectSecond NB RefEB))).fanout
        (projectFirst NB RefEB))))

@[simp] theorem trStepProgram_run (M : ℕ) (w : WordProgram) (a : ℕ × Bool) :
    (trStepP CP).run (M, (w, a)) = Cat.trW (Cat.refWord w a) M := by
  obtain ⟨p, b⟩ := a
  simp [trStepP, CP.trNode_run, PlusCatalogue.refWord]

theorem trStepP_size (s : ℕ) (x : RefE) :
    NB.size ((trStepP CP).run (s, x)) ≤ NB.size s + 0 * RefEB.size x + CP.trB := by
  obtain ⟨w, a⟩ := x
  rw [trStepProgram_run]
  have := CP.trW_size (Cat.refWord w a) s
  omega

/-- The fold of the current past a list of entries. -/
def trFoldP : Program (ℕ × List RefE) ℕ (prodBitEncoding NB (listBitEncoding RefEB)) NB :=
  linFold NB RefEB (trStepP CP) 0 CP.trB (trStepP_size CP)

variable {I : Type} {eI : BitEncoding I} (ws : Program I WordProgram eI programBits)

/-- **The current carried past a list of references.** -/
def trRP (us : Program I (List (ℕ × Bool)) eI RB) (M : Program I ℕ eI NB) : Program I ℕ eI NB :=
  (trFoldP CP).comp (M.fanout (mapWithProgram (revProgram us) ((inProgram ws).fanout (entProgram PB))))

@[simp] theorem trRP_run (us : Program I (List (ℕ × Bool)) eI RB) (M : Program I ℕ eI NB) (i : I) :
    (trRP CP ws us M).run i = Cat.trR (ws.run i) (us.run i) (M.run i) := by
  simp only [trRP, trFoldP, Program.comp_run, Program.fanout_run, linFold_run, mapWithProgram_run, revProgram_run,
    List.foldl_map, PlusCatalogue.trR]
  rw [List.foldl_reverse]
  simp

/-- The references of a list of items. -/
def refsP (l : Program I (List Item) eI ItemsB) : Program I (List (ℕ × Bool)) eI RB :=
  mapWithProgram l ((projectSecond BB PB).comp (itemFieldsP (entProgram itemBits)))

@[simp] theorem refsP_run (l : Program I (List Item) eI ItemsB) (i : I) :
    (refsP l).run i = (l.run i).map itemRef := by
  simp only [refsP, mapWithProgram_run, Program.comp_run, itemFieldsP_run, entProgram_run]
  apply List.map_congr_left
  intro it _
  cases it <;> rfl

/-- Whether an item is no node of the program, as a list: one entry for such an item. -/
def badItemP : Program (Item × I) (List ℕ) (prodBitEncoding itemBits eI) (listBitEncoding NB) :=
  ifProgram (andP (notP ((projectFirst BB _).comp (itemFieldsP (entProgram itemBits))))
      (ltP ((projectFirst NB BB).comp ((projectSecond BB _).comp (itemFieldsP (entProgram itemBits))))
        (lengthProgram (inProgram ws))))
    (constant _ (listBitEncoding NB) []) (singleProgram (natProgram 0))

/-- **Whether all items of a list are nodes of the program.** -/
def allNodesP (l : Program I (List Item) eI ItemsB) : Program I Bool eI BB :=
  isNatProgram (lengthProgram (flatMapWithProgram l (badItemP ws))) 0

@[simp] theorem allNodesP_run (l : Program I (List Item) eI ItemsB) (i : I) :
    (allNodesP ws l).run i = (l.run i).all (itemIsNode (ws.run i)) := by
  simp only [allNodesP, isNatProgram_run, lengthProgram_run, flatMapWithProgram_run]
  induction l.run i with
  | nil => simp
  | cons it l ih =>
      rw [List.flatMap_cons, List.length_append, List.all_cons]
      cases it with
      | node q b =>
          by_cases hq : q < (ws.run i).length
          · simp [badItemP, ifProgram_run, Item.toFields, hq, itemIsNode, constant_run] at ih ⊢; exact ih
          · simp [badItemP, ifProgram_run, Item.toFields, hq, itemIsNode, natProgram_run]
      | wire a => simp [badItemP, ifProgram_run, Item.toFields, itemIsNode, natProgram_run]

/-- The port of a reference computed from the input. -/
def flatRefP {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (a : Program X (ℕ × Bool) eX PB) : Program X (ℕ × Bool) eX PB :=
  (flatAddrP CP wsX ((projectFirst NB BB).comp a)).fanout ((projectSecond NB BB).comp a)

@[simp] theorem flatRefP_run {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (a : Program X (ℕ × Bool) eX PB) (x : X) :
    (flatRefP CP wsX a).run x = Cat.flatRef (wsX.run x) (a.run x) := by
  simp [flatRefP, PlusCatalogue.flatRef]

/-- **The ports of a list of references.** -/
def flatRefsP (us : Program I (List (ℕ × Bool)) eI RB) : Program I (List (ℕ × Bool)) eI RB :=
  mapWithProgram us (flatRefP CP (inProgram ws) (entProgram PB))

@[simp] theorem flatRefsP_run (us : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (flatRefsP CP ws us).run i = (us.run i).map (Cat.flatRef (ws.run i)) := by
  simp [flatRefsP]

/-- The address of the concatenation of a port with a letter, the reading of the port computed. -/
def transAddrBP {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (q : Program X ℕ eX NB) (b : Program X Bool eX BB) (a : Program X Letter eX PB) (after : Bool) :
    Program X ℕ eX NB :=
  addP (addP (addP (natMulProgram (natProgram 18) (addP (addP (emptyAddrP CP wsX) (natProgram 1)) (natProgram Cat.letters.length)))
    (natMulProgram (natProgram (4 * Cat.letters.length)) q)) (natMulProgram (natProgram (2 * Cat.letters.length)) (toNatP b)))
    (addP (natMulProgram (natProgram 2) ((firstIndexFramedList PB).comp (a.fanout (constant eX WB Cat.letters))))
      (natProgram (!after).toNat))

@[simp] theorem transAddrBP_run {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (q : Program X ℕ eX NB) (b : Program X Bool eX BB) (a : Program X Letter eX PB) (after : Bool) (x : X) :
    (transAddrBP CP wsX q b a after).run x = Cat.transAddr (wsX.run x) (q.run x) (b.run x) (a.run x) after := by
  simp [transAddrBP, natProgram_run, PlusCatalogue.transAddr, PlusCatalogue.n1, PlusCatalogue.emptyAddr]
  ring

/-- **The tokens of the transport past one port** (`PlusCatalogue.transBT`). -/
def transBTP {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (a : Program X (ℕ × Bool) eX PB) (M N : Program X ℕ eX NB) : Program X (List CToken) eX TB :=
  let q := (projectFirst NB BB).comp a
  let b := (projectSecond NB BB).comp a
  appP (tableT Cat.transLabel (portP (transAddrBP CP wsX q b (portP M false) true) false)
      (portP (transAddrBP CP wsX q b (portP N false) false) false))
    (appP (readT CP (portP N false)) (consP (tokOn 3 a) (constant _ TB [tensTok, compTok])))

@[simp] theorem transBTP_run {X : Type} {eX : BitEncoding X} (wsX : Program X WordProgram eX programBits)
    (a : Program X (ℕ × Bool) eX PB) (M N : Program X ℕ eX NB) (x : X) :
    (transBTP CP wsX a M N).run x = Cat.transBT (wsX.run x) (a.run x) (M.run x) (N.run x) := by
  simp [transBTP, PlusCatalogue.transBT, constant_run]

/-- An entry of the transport: a reference with the references after it. -/
abbrev TransEB : BitEncoding ((ℕ × Bool) × List (ℕ × Bool)) := prodBitEncoding PB RB

/-- The transport past the port of an entry, as a program on the entry. -/
def transCoreP (M : Program I ℕ eI NB) :
    Program (((ℕ × Bool) × List (ℕ × Bool)) × I) (List CToken) (prodBitEncoding TransEB eI) TB :=
  let a := (projectFirst PB RB).comp (entProgram TransEB)
  let rest := (projectSecond PB RB).comp (entProgram TransEB)
  transBTP CP (inProgram ws) (flatRefP CP (inProgram ws) a) (trRP CP (inProgram ws) rest (inProgram M))
    (trRP CP (inProgram ws) (consP a rest) (inProgram M))

@[simp] theorem transCoreP_run (M : Program I ℕ eI NB) (e : (ℕ × Bool) × List (ℕ × Bool)) (i : I) :
    (transCoreP CP ws M).run (e, i) = Cat.transCore (ws.run i) (M.run i) e := by
  simp [transCoreP, PlusCatalogue.transCore]

/-- **The tokens of the transport past the ports of a list of references** (`PlusCatalogue.transFT`). -/
def transFTP (M : Program I ℕ eI NB) (us : Program I (List (ℕ × Bool)) eI RB) : Program I (List CToken) eI TB :=
  ifProgram (isNatProgram (lengthProgram us) 0) (singleProgram (tokOn 3 (portP (leafAddrP CP ws (portP M false)) false)))
    (nestLastP (singleProgram (tokOn 3 (flatRefP CP (inProgram ws) ((projectFirst PB RB).comp
        ((projectFirst TransEB (listBitEncoding TransEB)).comp (entProgram _))))))
      (consP (constant _ ctokenBits tensTok) (appP (appP (transCoreP CP ws M)
        (idPortsTP (emptyAddrP CP (inProgram ws)) (flatRefsP CP (inProgram ws) ((projectSecond PB RB).comp (entProgram TransEB)))))
        (constant _ TB [tensTok, compTok])))
      (transCoreP CP ws M) ((0, false), []) (withRestP us))

@[simp] theorem transFTP_run (M : Program I ℕ eI NB) (us : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (transFTP CP ws M us).run i = Cat.transFT (ws.run i) (M.run i) (us.run i) := by
  unfold PlusCatalogue.transFT
  cases h : us.run i with
  | nil => simp [transFTP, ifProgram_run, h]
  | cons x xs =>
      simp only [transFTP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero,
        decide_false, Bool.false_eq_true, if_false, reduceCtorEq]
      rw [nestLastP_run _ _ _ _ _ i (x, xs) (withRest xs) (by rw [withRestP_run, h]; rfl), withRestP_run, h]
      congr 1 <;> funext <;> simp [PlusCatalogue.transPre, PlusCatalogue.transPost, constant_run]

/-- **Whether a word is the single letter `(X, fl)`.** -/
def wlIsP (Wb : Program I Word eI WB) (X : Program I ℕ eI NB) (fl : Bool) : Program I Bool eI BB :=
  let c := getDP (natProgram 0) Wb (0, false)
  andP (isNatProgram (lengthProgram Wb) 1) (andP (equal.comp (((projectFirst NB BB).comp c).fanout X))
    (if fl then (projectSecond NB BB).comp c else notP ((projectSecond NB BB).comp c)))

@[simp] theorem wlIsP_run (Wb : Program I Word eI WB) (X : Program I ℕ eI NB) (fl : Bool) (i : I) :
    (wlIsP Wb X fl).run i = decide (Wb.run i = [(X.run i, fl)]) := by
  cases fl <;> simp only [wlIsP, Bool.false_eq_true, ↓reduceIte, andP_run, isNatProgram_run, lengthProgram_run,
    Program.comp_run, Program.fanout_run, getDP_run, natProgram_run, equal_run, notP_run, projectFirst_run,
    projectSecond_run] <;>
    rcases Wb.run i with _ | ⟨⟨m, c⟩, _ | ⟨d, rest⟩⟩ <;> (try simp) <;> (cases c <;> simp [@eq_comm _ m])

/-- **The segment of a side of a rotation** (`PlusCatalogue.sideSeg`), from the bent items `items`, the wires of the
side `wires` and of its target `tgt`, and the node `t` of the given expression. -/
def sideSegP (items wires tgt : Program I (List Item) eI ItemsB) (t : Program I ℕ eI NB) :
    Program I Seg eI segBits :=
  let u := refsP items
  let uD := dualPortsP u
  let D := flatRefsP CP ws uD
  let e0 := emptyAddrP CP ws
  let w0 := getDP (natProgram 0) wires (Item.node 0 false)
  let g0 := getDP (natProgram 0) tgt (Item.node 0 false)
  let a := (projectSecond BB PB).comp (itemFieldsP w0)
  let b := (projectSecond BB PB).comp (itemFieldsP g0)
  let W := CP.wl.comp a
  let Wb := CP.wl.comp b
  let c0 := getDP (natProgram 0) W (0, false)
  let N := (projectFirst NB BB).comp c0
  let sb := (projectSecond NB BB).comp c0
  let lf (x : Program I Letter eI PB) : Program I (ℕ × Bool) eI PB := portP (leafAddrP CP ws x) false
  let Mt := trRP CP ws u N
  let condD := andP ((optionIsSome NB).comp (CP.inclusion.comp ((CP.side.comp a).fanout a)))
    (andP (CP.bank.comp Mt) (andP (equal.comp ((trRP CP ws uD Mt).fanout N)) (wlIsP Wb Mt true)))
  let condF := andP (CP.bank.comp N) (wlIsP Wb Mt false)
  let tokD := compT (tensT (idT (lf (portP N true))) (tensT (idPortsTP e0 D) (cupT (lf (portP Mt false)))))
    (compT (tensT (idT (lf (portP N true))) (tensT (transFTP CP ws Mt uD) (idT (lf (portP Mt true)))))
      (tensT (capT (lf (portP N false))) (tensT (idPortsTP e0 D) (idT (lf (portP Mt true))))))
  let tokF := compT (tensT (cupPortsTP e0 D) (tensT (idT (lf (portP N false))) (idPortsTP e0 D)))
    (compT (tensT (idPortsTP e0 D) (tensT (transFTP CP ws N u) (idPortsTP e0 D)))
      (tensT (idPortsTP e0 D) (tensT (idT (lf (portP Mt false))) (capPortsTP e0 D))))
  let empty := andP (isNatProgram (lengthProgram wires) 0) (isNatProgram (lengthProgram tgt) 0)
  let single := andP (isNatProgram (lengthProgram wires) 1) (andP (isNatProgram (lengthProgram tgt) 1)
    (andP ((projectFirst BB _).comp (itemFieldsP w0)) ((projectFirst BB _).comp (itemFieldsP g0))))
  ifProgram (allNodesP ws items)
    (ifProgram empty (segInlP (idPortsTP e0 D))
      (ifProgram single
        (ifProgram (isNatProgram (lengthProgram W) 1)
          (ifProgram sb (ifProgram condD (segInlP tokD) (segInrP t)) (ifProgram condF (segInlP tokF) (segInrP t)))
          (segInrP t))
        (segInrP t)))
    (segInrP t)

theorem sideSegP_runR (items wires tgt : Program I (List Item) eI ItemsB) (t : Program I ℕ eI NB) (i : I) :
    (sideSegP CP ws items wires tgt t).run i =
      Cat.sideSegR (ws.run i) ((items.run i).map itemRef) ((items.run i).all (itemIsNode (ws.run i)))
        (wires.run i) (tgt.run i) (t.run i) := by
  unfold PlusCatalogue.sideSegR
  simp only [sideSegP]
  cases hok : (items.run i).all (itemIsNode (ws.run i))
  · simp [ifProgram_run, hok]
  simp only [ifProgram_run, allNodesP_run, hok, if_true]
  rcases hw : wires.run i with _ | ⟨it, _ | ⟨it', rest⟩⟩ <;> rcases hg : tgt.run i with _ | ⟨jt, _ | ⟨jt', rest'⟩⟩ <;>
    (try cases it) <;> (try cases jt) <;>
    simp [andP_run, isNatProgram_run, lengthProgram_run, hw, hg, getDP_run, natProgram_run, Item.toFields, idPortsTP_run,
      flatRefsP_run, dualPortsP_run, refsP_run, emptyAddrP_run]
  rename_i a b
  rcases hW : Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;>
    simp [CP.wl_run, hW, getDP_run, natProgram_run, Item.toFields, hw, hg]
  · by_cases hc : Cat.bank N ∧ Cat.wl b = [(Cat.trR (ws.run i) ((items.run i).map itemRef) N, false)]
    · simp [hc, CP.bank_run, CP.wl_run, hw, hg, Item.toFields, getDP_run, natProgram_run, PlusCatalogue.sideFwdT, compL,
        tens_l, PlusCatalogue.leafPort, constant_run]
    · simp only [not_and] at hc
      by_cases hb : Cat.bank N
      · simp [hb, hc hb, CP.bank_run, CP.wl_run, hw, hg, Item.toFields, getDP_run, natProgram_run]
      · simp [hb, CP.bank_run, CP.wl_run, hw, hg, Item.toFields, getDP_run, natProgram_run]
  · set M := Cat.trR (ws.run i) ((items.run i).map itemRef) N
    by_cases hc : (Cat.inclusion (Cat.side a) a).isSome = true ∧ Cat.bank M ∧
        Cat.trR (ws.run i) (dualPorts ((items.run i).map itemRef)) M = N ∧ Cat.wl b = [(M, true)]
    · obtain ⟨h1, h2, h3, h4⟩ := hc
      simp [h1, h2, h3, h4, M, CP.bank_run, CP.wl_run, CP.inclusion_run, CP.side_run, hw, hg, Item.toFields,
        getDP_run, natProgram_run, PlusCatalogue.sideDualT, compL, tens_l, PlusCatalogue.leafPort, constant_run]
    · rw [if_neg hc]
      simp only [not_and] at hc
      simp [CP.bank_run, CP.wl_run, CP.inclusion_run, CP.side_run, hw, hg, Item.toFields, getDP_run, natProgram_run]
      intro h1 h2 h3 h4
      exact hc h1 h2 h3 h4

/-- **The program of the segment of a side of a rotation.** -/
theorem sideSegP_run (items wires tgt : Program I (List Item) eI ItemsB) (t : Program I ℕ eI NB) (i : I) :
    (sideSegP CP ws items wires tgt t).run i =
      Cat.sideSeg (ws.run i) (dualPorts (Cat.ports (ws.run i) (items.run i)))
        ((items.run i).all (itemIsNode (ws.run i))) (wires.run i) (tgt.run i) (t.run i) := by
  rw [sideSegP_runR, sideSegR_eq Cat (ws.run i) CP.trW_nil CP.trW_append]

end Programs

end SymPlGH.Paper.Section14Record
