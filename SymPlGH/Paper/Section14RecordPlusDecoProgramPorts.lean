module

public import SymPlGH.Paper.Section14RecordPlusDecoProgramLegs

/-!
# The identities, cups and caps of ports as programs (Section 14.10)

Nested pieces (`nestT`, `nestLastT`) are written by maps over the entries of a list with the entries after them
(`withRestP`), and the identities, cups and caps of a list of ports (`idPortsT`, `cupPortsT`, `capPortsT`) by these
maps.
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
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run optCase optCase_run tokOn tokOn_run tokC)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run takeP takeP_run
  dropP dropP_run lengthProgram lengthProgram_run enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run
  addP addP_run subP subP_run ltP ltP_run isNatProgram isNatProgram_run notP notP_run)

/-! ## Entries with the entries after them -/

theorem withRest_eq_mapIdx {α : Type} : ∀ l : List α, withRest l = l.mapIdx fun k x => (x, l.drop (k + 1))
  | [] => rfl
  | x :: l => by
      rw [withRest, withRest_eq_mapIdx l, List.mapIdx_cons]
      simp

section Generic

variable {I : Type} {eI : BitEncoding I} {A : Type} {eA : BitEncoding A}

/-- **The entries of a list with the entries after them.** -/
def withRestP (l : Program I (List A) eI (listBitEncoding eA)) :
    Program I (List (A × List A)) eI (listBitEncoding (prodBitEncoding eA (listBitEncoding eA))) :=
  mapWithProgram (enumProgram l) (((projectSecond NB eA).comp (entProgram _)).fanout
    (dropP (addP ((projectFirst NB eA).comp (entProgram _)) (natProgram 1)) (inProgram l)))

@[simp] theorem withRestP_run (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (withRestP l).run i = withRest (l.run i) := by
  rw [withRest_eq_mapIdx]
  simp [withRestP, natProgram_run, List.mapIdx_eq_zipIdx_map]

/-- **A nested piece** (`nestT`) as a program. -/
def nestP (pre : Program ((A × List A) × I) (List CToken) (prodBitEncoding (prodBitEncoding eA (listBitEncoding eA))
      eI) TB) (post : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB) (base : Program I (List CToken) eI TB)
    (l : Program I (List A) eI (listBitEncoding eA)) : Program I (List CToken) eI TB :=
  appP (appP (flatMapWithProgram (withRestP l) pre) base) (flatMapWithProgram (revProgram l) post)

theorem nestP_run (pre : Program ((A × List A) × I) (List CToken) (prodBitEncoding (prodBitEncoding eA
      (listBitEncoding eA)) eI) TB) (post : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB)
    (base : Program I (List CToken) eI TB) (l : Program I (List A) eI (listBitEncoding eA)) (i : I) :
    (nestP pre post base l).run i =
      nestT (fun x xs => pre.run ((x, xs), i)) (fun x => post.run (x, i)) (base.run i) (l.run i) := by
  rw [nestT_eq]
  simp [nestP]

/-- **A nested piece around the last entry** (`nestLastT`) of a nonempty list `x :: xs`, as a program on the list. -/
def nestLastP (pre : Program ((A × List A) × I) (List CToken) (prodBitEncoding (prodBitEncoding eA
      (listBitEncoding eA)) eI) TB) (post : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB)
    (core : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB) (d : A)
    (l : Program I (List A) eI (listBitEncoding eA)) : Program I (List CToken) eI TB :=
  appP (appP (flatMapWithProgram ((dropLastFramedList _).comp (withRestP l)) pre)
      (core.comp ((getDP (subP (lengthProgram l) (natProgram 1)) l d).fanout (Program.identity eI))))
    (flatMapWithProgram (revProgram ((dropLastFramedList _).comp l)) post)

theorem nestLastP_run (pre : Program ((A × List A) × I) (List CToken) (prodBitEncoding (prodBitEncoding eA
      (listBitEncoding eA)) eI) TB) (post : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB)
    (core : Program (A × I) (List CToken) (prodBitEncoding eA eI) TB) (d : A)
    (l : Program I (List A) eI (listBitEncoding eA)) (i : I) (x : A) (xs : List A) (h : l.run i = x :: xs) :
    (nestLastP pre post core d l).run i =
      nestLastT (fun x xs => pre.run ((x, xs), i)) (fun x => post.run (x, i)) (fun x => core.run (x, i))
        (l.run i) := by
  rw [h, nestLastT_eq]
  simp only [nestLastP, appP_run, flatMapWithProgram_run, Program.comp_run, dropLastFramedList_run, withRestP_run, h,
    Program.fanout_run, getDP_run, subP_run, lengthProgram_run, natProgram_run, Program.identity_run, revProgram_run]
  congr 3
  rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
  rfl

end Generic

/-! ## The programs of a catalogue -/

/-- Words of letters. -/
abbrev WB : BitEncoding Word := listBitEncoding cportBits

/-- **The programs of a catalogue** (Section 14.10, 'The expansion of the closed diagram'): the program of the
expansion is computed in polynomial time where it reads the catalogue, in its length, its addresses, the strings of
the letters of the kit, the letters of the datum, and the coupons named by keys and words; the transport of a current
is a fold over the letters (`trW_nil`, `trW_append`) that enlarges the current by at most a fixed size (`trW_size`). -/
structure PlusCatalogue.Programs {P : PlusData} (Cat : PlusCatalogue P) where
  flatLen : Program WordProgram ℕ programBits NB
  flatLen_run : ∀ ws, flatLen.run ws = (Cat.flat ws).length
  flatAddr : Program (WordProgram × ℕ) ℕ (prodBitEncoding programBits NB) NB
  flatAddr_run : ∀ ws i, flatAddr.run (ws, i) = Cat.flatAddr ws i
  wl : Program Letter Word PB WB
  wl_run : ∀ a, wl.run a = Cat.wl a
  fixed : Program (ℕ × (Word × Word)) (Option ℕ) (prodBitEncoding NB (prodBitEncoding WB WB)) (optionBitEncoding NB)
  fixed_run : ∀ t u v, fixed.run (t, (u, v)) = (Cat.fixed t u v).map Fin.val
  readout : Program (Bool × ℕ) (Option ℕ) (prodBitEncoding BB NB) (optionBitEncoding NB)
  readout_run : ∀ s k, readout.run (s, k) = (Cat.readout s k).map Fin.val
  readoutWire : Program (Bool × ℕ) Letter (prodBitEncoding BB NB) PB
  readoutWire_run : ∀ s k, readoutWire.run (s, k) = Cat.readoutWire s k
  inclusion : Program (Bool × Letter) (Option ℕ) (prodBitEncoding BB PB) (optionBitEncoding NB)
  inclusion_run : ∀ s a, inclusion.run (s, a) = (Cat.inclusion s a).map Fin.val
  inclusionAdj : Program (Bool × Letter) (Option ℕ) (prodBitEncoding BB PB) (optionBitEncoding NB)
  inclusionAdj_run : ∀ s a, inclusionAdj.run (s, a) = (Cat.inclusionAdj s a).map Fin.val
  side : Program Letter Bool PB BB
  side_run : ∀ a, side.run a = Cat.side a
  past : Program (Word × (ℕ × (Bool × (Word × Word)))) (Option ℕ)
    (prodBitEncoding WB (prodBitEncoding NB (prodBitEncoding BB (prodBitEncoding WB WB)))) (optionBitEncoding NB)
  past_run : ∀ W w inv u v, past.run (W, (w, (inv, (u, v)))) = (Cat.past W w inv u v).map Fin.val
  trNode : Program (WordProgram × (ℕ × (Bool × ℕ))) ℕ
    (prodBitEncoding programBits (prodBitEncoding NB (prodBitEncoding BB NB))) NB
  trNode_run : ∀ ws p b M, trNode.run (ws, (p, (b, M))) =
    Cat.trW (if b then WordNode.dualWord ((ws.word p).flatMap Cat.wl) else (ws.word p).flatMap Cat.wl) M
  bank : Program ℕ Bool NB BB
  bank_run : ∀ M, bank.run M = @decide (Cat.bank M) (Cat.bank_dec M)
  trW_nil : ∀ M, Cat.trW [] M = M
  trW_append : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M)
  trB : ℕ
  trW_size : ∀ (X : Word) (M : ℕ), NB.size (Cat.trW X M) ≤ NB.size M + trB
  letterOf : Program Letter ℕ PB NB
  letterOf_run : ∀ a, letterOf.run a = (P.X.letterOf a).val

/-! ## Ports -/

section Ports

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
  (ws : Program I WordProgram eI programBits)

/-- The address of the empty node. -/
def emptyAddrP : Program I ℕ eI NB := CP.flatLen.comp ws

@[simp] theorem emptyAddrP_run (i : I) : (emptyAddrP CP ws).run i = Cat.emptyAddr (ws.run i) := by
  simp [emptyAddrP, CP.flatLen_run, PlusCatalogue.emptyAddr, PlusCatalogue.n0]

/-- The address of the leaf of a letter of the datum. -/
def leafAddrP (a : Program I Letter eI PB) : Program I ℕ eI NB :=
  addP (addP (emptyAddrP CP ws) (natProgram 1))
    ((firstIndexFramedList PB).comp (a.fanout (constant eI WB Cat.letters)))

@[simp] theorem leafAddrP_run (a : Program I Letter eI PB) (i : I) :
    (leafAddrP CP ws a).run i = Cat.leafAddr (ws.run i) (a.run i) := by
  simp [leafAddrP, natProgram_run, PlusCatalogue.leafAddr, PlusCatalogue.emptyAddr]

/-- The flattened address of a node of the program. -/
def flatAddrP (p : Program I ℕ eI NB) : Program I ℕ eI NB := CP.flatAddr.comp (ws.fanout p)

@[simp] theorem flatAddrP_run (p : Program I ℕ eI NB) (i : I) :
    (flatAddrP CP ws p).run i = Cat.flatAddr (ws.run i) (p.run i) := by
  simp [flatAddrP, CP.flatAddr_run]

/-- **The ports of an item.** -/
def itemPortsP : Program (Item × I) (List (ℕ × Bool)) (prodBitEncoding itemBits eI) RB :=
  let fl := itemFieldsP (entProgram (eI := eI) itemBits)
  let num := (projectFirst NB BB).comp ((projectSecond BB _).comp fl)
  let flag := (projectSecond NB BB).comp ((projectSecond BB _).comp fl)
  ifProgram ((projectFirst BB _).comp fl)
    (mapWithProgram (CP.wl.comp (num.fanout flag))
      ((leafAddrP CP (inProgram (inProgram ws)) (entProgram PB)).fanout (constant _ BB false)))
    (singleProgram ((flatAddrP CP (inProgram ws) num).fanout flag))

@[simp] theorem itemPortsP_run (it : Item) (i : I) :
    (itemPortsP CP ws).run (it, i) = Cat.itemPorts (ws.run i) it := by
  cases it <;> simp [itemPortsP, ifProgram_run, Item.toFields, PlusCatalogue.itemPorts, CP.wl_run]

/-- **The ports of a list of items.** -/
def portsP (l : Program I (List Item) eI ItemsB) : Program I (List (ℕ × Bool)) eI RB :=
  flatMapWithProgram l (itemPortsP CP ws)

@[simp] theorem portsProgram_run (l : Program I (List Item) eI ItemsB) (i : I) :
    (portsP CP ws l).run i = Cat.ports (ws.run i) (l.run i) := by
  simp [portsP, PlusCatalogue.ports]

end Ports

/-! ## Identities, cups and caps of ports -/

section Pieces

variable {I : Type} {eI : BitEncoding I} (e0 : Program I ℕ eI NB)

/-- A port with the input. -/
abbrev portE {X : Type} {eX : BitEncoding X} : Program ((ℕ × Bool) × X) (ℕ × Bool) (prodBitEncoding PB eX) PB :=
  entProgram PB

/-- The dual port. -/
def dualPortP {X : Type} {eX : BitEncoding X} (p : Program X (ℕ × Bool) eX PB) : Program X (ℕ × Bool) eX PB :=
  ((projectFirst NB BB).comp p).fanout (notP ((projectSecond NB BB).comp p))

@[simp] theorem dualPortP_run {X : Type} {eX : BitEncoding X} (p : Program X (ℕ × Bool) eX PB) (x : X) :
    (dualPortP p).run x = ((p.run x).1, !(p.run x).2) := by
  simp [dualPortP]

/-- **The dual of a list of ports.** -/
def dualPortsP (ps : Program I (List (ℕ × Bool)) eI RB) : Program I (List (ℕ × Bool)) eI RB :=
  mapWithProgram (revProgram ps) (dualPortP portE)

@[simp] theorem dualPortsP_run (ps : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (dualPortsP ps).run i = dualPorts (ps.run i) := by
  simp [dualPortsP, dualPorts]

/-- **The tokens of the identity on a list of ports.** -/
def idPortsTP (ps : Program I (List (ℕ × Bool)) eI RB) : Program I (List CToken) eI TB :=
  ifProgram (isNatProgram (lengthProgram ps) 0)
    (consP (tokOn 3 (e0.fanout (constant eI BB false))) (constant eI TB []))
    (appP (mapWithProgram ps (tokOn 3 portE)) (mapWithProgram (dropP (natProgram 1) ps) (tokC tensTok)))

@[simp] theorem idPortsTP_run (ps : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (idPortsTP e0 ps).run i = idPortsT (e0.run i) (ps.run i) := by
  unfold idPortsT
  by_cases h : ps.run i = []
  · simp [idPortsTP, ifProgram_run, h, constant_run]
  · have hl : ¬ (ps.run i).length = 0 := by simpa using h
    simp [idPortsTP, ifProgram_run, h, hl, natProgram_run, constant_run, List.map_const']

/-- **The tokens of the cup of a list of ports.** -/
def cupPortsTP (ps : Program I (List (ℕ × Bool)) eI RB) : Program I (List CToken) eI TB :=
  ifProgram (isNatProgram (lengthProgram ps) 0)
    (consP (tokOn 3 (e0.fanout (constant eI BB false))) (constant eI TB []))
    (nestLastP (consP (tokOn 4 ((projectFirst PB RB).comp (entProgram _)))
        (consP (tokOn 3 ((projectFirst PB RB).comp (entProgram _))) (constant _ TB [])))
      (consP (tokOn 3 (dualPortP portE)) (constant _ TB [tensTok, tensTok, compTok]))
      (consP (tokOn 4 portE) (constant _ TB [])) (0, false) ps)

@[simp] theorem cupPortsTP_run (ps : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (cupPortsTP e0 ps).run i = cupPortsT (e0.run i) (ps.run i) := by
  unfold cupPortsT
  cases h : ps.run i with
  | nil => simp [cupPortsTP, ifProgram_run, h, constant_run]
  | cons x xs =>
      simp only [cupPortsTP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero,
        decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
      rw [nestLastP_run _ _ _ _ _ i x xs h, h]
      congr 1 <;> funext <;> simp [cupPre, cupPost, constant_run]

/-- **The tokens of the cap of a list of ports.** -/
def capPortsTP (ps : Program I (List (ℕ × Bool)) eI RB) : Program I (List CToken) eI TB :=
  ifProgram (isNatProgram (lengthProgram ps) 0)
    (consP (tokOn 3 (e0.fanout (constant eI BB false))) (constant eI TB []))
    (nestLastP (appP (idPortsTP (inProgram e0) (dualPortsP ((projectSecond PB RB).comp (entProgram _))))
        (consP (tokOn 5 ((projectFirst PB RB).comp (entProgram _)))
          (appP (idPortsTP (inProgram e0) ((projectSecond PB RB).comp (entProgram _))) (constant _ TB [tensTok, tensTok]))))
      (constant _ TB [compTok]) (consP (tokOn 5 portE) (constant _ TB [])) (0, false) ps)

@[simp] theorem capPortsTP_run (ps : Program I (List (ℕ × Bool)) eI RB) (i : I) :
    (capPortsTP e0 ps).run i = capPortsT (e0.run i) (ps.run i) := by
  unfold capPortsT
  cases h : ps.run i with
  | nil => simp [capPortsTP, ifProgram_run, h, constant_run]
  | cons x xs =>
      simp only [capPortsTP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero,
        decide_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
      rw [nestLastP_run _ _ _ _ _ i x xs h, h]
      congr 1 <;> funext <;> simp [capPre, constant_run]

end Pieces

end SymPlGH.Paper.Section14Record
