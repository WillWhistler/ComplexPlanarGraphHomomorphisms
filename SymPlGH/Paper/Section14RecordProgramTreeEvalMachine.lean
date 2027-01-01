module

public import SymPlGH.Paper.Section14RecordProgramTreeEval
public import SymPlGH.Paper.Section14RecordProgramPieces

/-!
# The machine of one step of the evaluation of a tree (proof of Lemma 14.22)

The state of the evaluation of a tree on its tokens (`TreeEval.St`) is written as nested pairs and lists
(`stBits`). One step (`TreeEval.step`) is computed by a machine (`stepProgram`) from the state and the data of the
evaluation that change with the input, the tables of the nodes and the program (`CtxD`), given machines for the fixed
tables of the side: the line of the empty product, the table of an equality tensor and the lines of the readouts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run natProgram natProgram_run takeP takeP_run dropP dropP_run eqP eqP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run appP appP_run singleProgram singleProgram_run
  consP consP_run addP addP_run subP subP_run ltP ltP_run leP leP_run)

namespace TreeEval

/-! ## The encoding of the state -/

/-- A frame of an open node. -/
abbrev frameBits : BitEncoding (ℕ × ℕ × ℕ) := prodBitEncoding NB (prodBitEncoding NB NB)

/-- The fields of a state. -/
abbrev StT := List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × List ℕ × Option ℕ × Option ℕ

/-- The encoding of the fields of a state. -/
abbrev stTBits : BitEncoding StT :=
  prodBitEncoding LNB (prodBitEncoding (listBitEncoding frameBits) (prodBitEncoding NB (prodBitEncoding NB
    (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding LNB (prodBitEncoding (optionBitEncoding NB)
      (optionBitEncoding NB))))))))

/-- The fields of a state. -/
def St.toT (s : St) : StT := (s.rest, s.stack, s.mode, s.p, s.d, s.v, s.xs, s.pend, s.res)

theorem St.toT_injective : Function.Injective St.toT := by
  rintro ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h
  simp only [St.toT, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- **The encoding of a state.** -/
def stBits : BitEncoding St := injBits stTBits St.toT St.toT_injective

/-- The tables of a node. -/
abbrev pairBits : BitEncoding Pair := prodBitEncoding LNB LNB

/-- The data of the evaluation that change with the input: the tables of the nodes and the program. -/
abbrev CtxD := List Pair × WordProgram

/-- The encoding of the data of the evaluation. -/
abbrev ctxBits : BitEncoding CtxD := prodBitEncoding (listBitEncoding pairBits) programBits

/-- The input of a step. -/
abbrev inBits : BitEncoding (St × CtxD) := prodBitEncoding stBits ctxBits

section Fields

variable {J : Type} {eJ : BitEncoding J} (s : Program J St eJ stBits)

/-- The fields of a state. -/
def fieldsS : Program J StT eJ stTBits := (injOutP stTBits St.toT St.toT_injective).comp s

def restS : Program J (List ℕ) eJ LNB := (projectFirst _ _).comp (fieldsS s)
def stackS : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding frameBits) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (fieldsS s))
def modeS : Program J ℕ eJ NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (fieldsS s)))
def pS : Program J ℕ eJ NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (fieldsS s))))
def dS : Program J ℕ eJ NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp (fieldsS s)))))
def vS : Program J ℕ eJ NB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp (fieldsS s))))))
def xsS : Program J (List ℕ) eJ LNB :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp (fieldsS s)))))))
def pendS : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      (fieldsS s))))))))
def resS : Program J (Option ℕ) eJ (optionBitEncoding NB) :=
  (projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
      (fieldsS s))))))))

@[simp] theorem restS_run (j : J) : (restS s).run j = (s.run j).rest := rfl
@[simp] theorem stackS_run (j : J) : (stackS s).run j = (s.run j).stack := rfl
@[simp] theorem modeS_run (j : J) : (modeS s).run j = (s.run j).mode := rfl
@[simp] theorem pS_run (j : J) : (pS s).run j = (s.run j).p := rfl
@[simp] theorem dS_run (j : J) : (dS s).run j = (s.run j).d := rfl
@[simp] theorem vS_run (j : J) : (vS s).run j = (s.run j).v := rfl
@[simp] theorem xsS_run (j : J) : (xsS s).run j = (s.run j).xs := rfl
@[simp] theorem pendS_run (j : J) : (pendS s).run j = (s.run j).pend := rfl
@[simp] theorem resS_run (j : J) : (resS s).run j = (s.run j).res := rfl

/-- **A state from machines of its fields.** -/
def mkS (rest : Program J (List ℕ) eJ LNB) (stack : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding frameBits))
    (mode p d v : Program J ℕ eJ NB) (xs : Program J (List ℕ) eJ LNB)
    (pend res : Program J (Option ℕ) eJ (optionBitEncoding NB)) : Program J St eJ stBits :=
  castP stBits (rest.fanout (stack.fanout (mode.fanout (p.fanout (d.fanout (v.fanout (xs.fanout (pend.fanout
    res))))))))
    (fun j => ⟨rest.run j, stack.run j, mode.run j, p.run j, d.run j, v.run j, xs.run j, pend.run j, res.run j⟩)
    fun _ => rfl

@[simp] theorem mkS_run (rest : Program J (List ℕ) eJ LNB)
    (stack : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding frameBits))
    (mode p d v : Program J ℕ eJ NB) (xs : Program J (List ℕ) eJ LNB)
    (pend res : Program J (Option ℕ) eJ (optionBitEncoding NB)) (j : J) :
    (mkS rest stack mode p d v xs pend res).run j =
      ⟨rest.run j, stack.run j, mode.run j, p.run j, d.run j, v.run j, xs.run j, pend.run j, res.run j⟩ := rfl

end Fields

/-! ## The machine of a step -/

/-- **The fixed tables of a side**, as machines: the tables of the nodes off the program, the line of the empty
product, the table of an equality tensor and the lines of the readouts. -/
structure Fixed where
  idP : Pair
  unitS : ℕ
  copyP : Program (ℕ × ℕ) ℕ (prodBitEncoding NB NB) NB
  decP : Program ℕ ℕ NB NB

variable (F : Fixed)

/-- The data of the evaluation at an input. -/
def Fixed.ctx (cd : CtxD) : Ctx := ⟨cd.1, F.idP, F.unitS, fun a b => F.copyP.run (a, b), F.decP.run, cd.2⟩

/-- The state. -/
abbrev sP : Program (St × CtxD) St inBits stBits := projectFirst stBits ctxBits
/-- The tables of the nodes. -/
abbrev tabsP : Program (St × CtxD) (List Pair) inBits (listBitEncoding pairBits) :=
  (projectFirst _ _).comp (projectSecond stBits ctxBits)
/-- The program. -/
abbrev wsP : Program (St × CtxD) WordProgram inBits programBits := (projectSecond _ _).comp (projectSecond stBits ctxBits)

/-- The table of a node, by a machine. -/
def tabOfP (q : Program (St × CtxD) ℕ inBits NB) (dual : Program (St × CtxD) Bool inBits BB) :
    Program (St × CtxD) (List ℕ) inBits LNB :=
  let pr := getDP q tabsP F.idP
  ifProgram dual ((projectSecond LNB LNB).comp pr) ((projectFirst LNB LNB).comp pr)

theorem tabOfP_run (q : Program (St × CtxD) ℕ inBits NB) (dual : Program (St × CtxD) Bool inBits BB)
    (j : St × CtxD) : (tabOfP F q dual).run j = tabOf (F.ctx j.2) (q.run j) (dual.run j) := by
  simp only [tabOfP, ifProgram_run, Program.comp_run, Function.comp_apply, getDP_run, tabOf, Fixed.ctx]
  rfl

/-- The entry of a table at a line, by a machine. -/
def tabAtProgram (tab : Program (St × CtxD) (List ℕ) inBits LNB) (i : Program (St × CtxD) ℕ inBits NB) :
    Program (St × CtxD) ℕ inBits NB := getDP i tab 0

@[simp] theorem tabAtProgram_run (tab : Program (St × CtxD) (List ℕ) inBits LNB) (i : Program (St × CtxD) ℕ inBits NB)
    (j : St × CtxD) : (tabAtProgram tab i).run j = tabAt ((tab.run j)) (i.run j) := rfl

/-- The node of the program at an address, as its tag and two numbers. -/
def nodeFieldsP (q : Program (St × CtxD) ℕ inBits NB) :
    Program (St × CtxD) (ℕ × ℕ × ℕ) inBits (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  castP (prodBitEncoding NB (prodBitEncoding NB NB)) (getDP q wsP .empty)
    (fun j => SymPlGH.Record.Direct.wordNodeCode (nodeAt j.2.2 (q.run j))) fun j => by
      simp only [getDP_run]; rfl

theorem nodeFieldsP_run (q : Program (St × CtxD) ℕ inBits NB) (j : St × CtxD) :
    (nodeFieldsP q).run j = SymPlGH.Record.Direct.wordNodeCode (nodeAt j.2.2 (q.run j)) := rfl

section Branches

abbrev J := St × CtxD

def rest_ : Program J (List ℕ) inBits LNB := restS sP
def stack_ : Program J (List (ℕ × ℕ × ℕ)) inBits (listBitEncoding frameBits) := stackS sP
def mode_ : Program J ℕ inBits NB := modeS sP
def p_ : Program J ℕ inBits NB := pS sP
def d_ : Program J ℕ inBits NB := dS sP
def v_ : Program J ℕ inBits NB := vS sP
def xs_ : Program J (List ℕ) inBits LNB := xsS sP
def pend_ : Program J (Option ℕ) inBits (optionBitEncoding NB) := pendS sP
def res_ : Program J (Option ℕ) inBits (optionBitEncoding NB) := resS sP

/-- A number as a present value. -/
def someP (x : Program J ℕ inBits NB) : Program J (Option ℕ) inBits (optionBitEncoding NB) := (optionSome NB).comp x
/-- No value. -/
def noneP : Program J (Option ℕ) inBits (optionBitEncoding NB) := constant _ _ none

@[simp] theorem someP_run (x : Program J ℕ inBits NB) (j : J) : (someP x).run j = some (x.run j) := rfl
@[simp] theorem noneP_run (j : J) : noneP.run j = none := rfl

/-- A frame. -/
def frameP (f r a : Program J ℕ inBits NB) : Program J (ℕ × ℕ × ℕ) inBits frameBits := f.fanout (r.fanout a)

/-- The returning line. -/
def u_ : Program J ℕ inBits NB := (optionGetD NB 0).comp pend_
/-- The top frame. -/
def top_ : Program J (ℕ × ℕ × ℕ) inBits frameBits := getDP (natProgram 0) stack_ (0, 0, 0)
def topF : Program J ℕ inBits NB := (projectFirst NB _).comp top_
def topR : Program J ℕ inBits NB := (projectFirst NB NB).comp ((projectSecond NB _).comp top_)
def topA : Program J ℕ inBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp top_)
/-- The frames below the top. -/
def below_ : Program J (List (ℕ × ℕ × ℕ)) inBits (listBitEncoding frameBits) := dropP (natProgram 1) stack_

/-- The machine of the return of a line. -/
def retP : Program J St inBits stBits :=
  let cp := F.copyP.comp (u_.fanout topA)
  ifProgram (isNatProgram (lengthProgram stack_) 0) (mkS rest_ stack_ mode_ p_ d_ v_ xs_ noneP (someP u_))
    (ifProgram (isNatProgram topF 0)
      (ifProgram (leP topR (natProgram 1)) (mkS rest_ below_ mode_ p_ d_ v_ xs_ (someP cp) res_)
        (mkS rest_ (consP (frameP (natProgram 0) (subP topR (natProgram 1)) cp) below_) mode_ p_ d_ v_ xs_ noneP res_))
      (mkS rest_ below_ mode_ p_ d_ v_ xs_
        (someP (tabAtProgram (tabOfP F topR (isNatProgram topA 0)) u_)) res_))

theorem retP_run (s : St) (cd : CtxD) (u : ℕ) (h : s.pend = some u) :
    (retP F).run (s, cd) = retStep (F.ctx cd) s u := by
  rcases s with ⟨rest, stack, mode, p, d, v, xs, pend, res⟩
  simp only at h
  subst h
  rcases stack with _ | ⟨⟨f, r, a⟩, S⟩
  · simp [retP, retStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_, u_]
  · by_cases hf : f = 0
    · subst hf
      by_cases hr : r ≤ 1
      · simp [retP, retStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_, u_, top_, topF, topR, topA, below_,
          hr, Fixed.ctx]
      · simp [retP, retStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_, u_, top_, topF, topR, topA, below_,
          hr, Fixed.ctx, frameP]
    · simp [retP, retStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_, u_, top_, topF, topR, topA, below_,
        hf, tabOfP_run]
      rcases a with _ | a <;> rfl

/-- Both of two tests. -/
def bandP' {K : Type} {eK : BitEncoding K} (x y : Program K Bool eK BB) : Program K Bool eK BB :=
  SymPlGH.Record.Direct.CoreProg.bandProgram x y

@[simp] theorem bandP'_run {K : Type} {eK : BitEncoding K} (x y : Program K Bool eK BB) (k : K) :
    (bandP' x y).run k = (x.run k && y.run k) := SymPlGH.Record.Direct.CoreProg.bandProgram_run x y k

theorem tag_three (w : WordNode ℕ ℕ) (h : (SymPlGH.Record.Direct.wordNodeCode w).1 = 3) :
    ∃ l x, w = .cat l x := by
  rcases w with _ | ⟨a, _ | _⟩ | ⟨l, x⟩ | y <;> simp [SymPlGH.Record.Direct.wordNodeCode] at h ⊢

/-- The fields of the node at the current address. -/
def nf1 : Program J (ℕ × ℕ × ℕ) inBits (prodBitEncoding NB (prodBitEncoding NB NB)) := nodeFieldsP p_
/-- The fields of the node at its left part. -/
def nf2 : Program J (ℕ × ℕ × ℕ) inBits (prodBitEncoding NB (prodBitEncoding NB NB)) :=
  nodeFieldsP ((projectFirst NB NB).comp ((projectSecond NB _).comp nf1))
/-- Both nodes are concatenations. -/
def catCatP : Program J Bool inBits BB :=
  bandP' (isNatProgram ((projectFirst NB _).comp nf1) 3) (isNatProgram ((projectFirst NB _).comp nf2) 3)

/-- Whether the node `w` and its left part are concatenations. -/
def catCat (ws : WordProgram) (w : WordNode ℕ ℕ) : Bool :=
  decide ((SymPlGH.Record.Direct.wordNodeCode w).1 = 3) &&
    decide ((SymPlGH.Record.Direct.wordNodeCode (nodeAt ws (SymPlGH.Record.Direct.wordNodeCode w).2.1)).1 = 3)

theorem catCatP_run (j : J) : catCatP.run j = catCat j.2.2 (nodeAt j.2.2 j.1.p) := rfl

/-- The next address of the peeling. -/
def zP : Program J ℕ inBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp nf2)
/-- The peeled node. -/
def xP : Program J ℕ inBits NB := (projectSecond NB NB).comp ((projectSecond NB _).comp nf1)

theorem zP_run (j : J) : zP.run j = (SymPlGH.Record.Direct.wordNodeCode
    (nodeAt j.2.2 (SymPlGH.Record.Direct.wordNodeCode (nodeAt j.2.2 j.1.p)).2.1)).2.2 := rfl
theorem xProgram_run (j : J) : xP.run j = (SymPlGH.Record.Direct.wordNodeCode (nodeAt j.2.2 j.1.p)).2.2 := rfl

/-- The machine of a step of peeling. -/
def peelP : Program J St inBits stBits :=
  let stop := mkS rest_ stack_ (natProgram 2) p_ d_ v_ xs_ pend_ res_
  ifProgram (isNatProgram d_ 0) stop
    (ifProgram catCatP (mkS rest_ stack_ mode_ zP (subP d_ (natProgram 1)) v_ (consP xP xs_) pend_ res_) stop)

theorem peel_cases (ws : WordProgram) (s : St) : ∀ w : WordNode ℕ ℕ, nodeAt ws s.p = w →
    (if catCat ws w = true then
      (⟨s.rest, s.stack, s.mode, (SymPlGH.Record.Direct.wordNodeCode
          (nodeAt ws (SymPlGH.Record.Direct.wordNodeCode w).2.1)).2.2, s.d - 1, s.v,
        (SymPlGH.Record.Direct.wordNodeCode w).2.2 :: s.xs, s.pend, s.res⟩ : St)
     else ⟨s.rest, s.stack, 2, s.p, s.d, s.v, s.xs, s.pend, s.res⟩) =
    match nodeAt ws s.p with
    | .cat l x =>
      match nodeAt ws l with
      | .cat _ z => ⟨s.rest, s.stack, s.mode, z, s.d - 1, s.v, x :: s.xs, s.pend, s.res⟩
      | _ => ⟨s.rest, s.stack, 2, s.p, s.d, s.v, s.xs, s.pend, s.res⟩
    | _ => ⟨s.rest, s.stack, 2, s.p, s.d, s.v, s.xs, s.pend, s.res⟩ := by
  intro w hw
  rw [hw]
  rcases w with _ | ⟨a, _ | _⟩ | ⟨l, x⟩ | y
  · rfl
  · rfl
  · rfl
  · have : ∀ u : WordNode ℕ ℕ, nodeAt ws l = u →
        (if catCat ws (.cat l x) = true then
          (⟨s.rest, s.stack, s.mode, (SymPlGH.Record.Direct.wordNodeCode (nodeAt ws l)).2.2, s.d - 1, s.v,
            x :: s.xs, s.pend, s.res⟩ : St)
         else ⟨s.rest, s.stack, 2, s.p, s.d, s.v, s.xs, s.pend, s.res⟩) =
        match nodeAt ws l with
        | .cat _ z => ⟨s.rest, s.stack, s.mode, z, s.d - 1, s.v, x :: s.xs, s.pend, s.res⟩
        | _ => ⟨s.rest, s.stack, 2, s.p, s.d, s.v, s.xs, s.pend, s.res⟩ := by
      intro u hu
      have e : (SymPlGH.Record.Direct.wordNodeCode (.cat l x : WordNode ℕ ℕ)).2.1 = l := rfl
      simp only [catCat, e, hu]
      rcases u with _ | ⟨a, _ | _⟩ | ⟨y, z⟩ | y <;> simp [SymPlGH.Record.Direct.wordNodeCode]
    exact this _ rfl
  · rfl

theorem peelP_run (s : St) (cd : CtxD) (hp : s.pend = none) (hm : s.mode = 1) :
    (peelP).run (s, cd) = peelStep (F.ctx cd) s := by
  rcases s with ⟨rest, stack, mode, p, d, v, xs, pend, res⟩
  simp only at hp hm
  subst hp hm
  simp only [peelP, ifProgram_run, isNatProgram_run, catCatP_run, mkS_run, d_, rest_, stack_, mode_, p_, v_, xs_, pend_, res_,
    dS_run, restS_run, stackS_run, modeS_run, pS_run, vS_run, xsS_run, pendS_run, resS_run, natProgram_run, zP_run,
    xProgram_run, subP_run, consP_run, projectFirst_run, peelStep, Fixed.ctx]
  by_cases hd : d = 0
  · simp [hd]
  · simp only [hd, decide_false, Bool.false_eq_true, if_false]
    exact peel_cases cd.2 ⟨rest, stack, 1, p, d, v, xs, none, res⟩ _ rfl

/-- The machine of a step of applying a peeled table. -/
def applyP : Program J St inBits stBits :=
  ifProgram (isNatProgram (lengthProgram xs_) 0) (mkS rest_ stack_ (natProgram 0) p_ d_ v_ xs_ (someP v_) res_)
    (mkS rest_ stack_ mode_ p_ d_ (tabAtProgram (tabOfP F (getDP (natProgram 0) xs_ 0) (constant _ BB true)) v_)
      (dropP (natProgram 1) xs_) pend_ res_)

theorem applyP_run (s : St) (cd : CtxD) : (applyP F).run (s, cd) = applyStep (F.ctx cd) s := by
  rcases s with ⟨rest, stack, mode, p, d, v, xs, pend, res⟩
  rcases xs with _ | ⟨x, xs⟩
  · simp [applyP, applyStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_]
  · simp [applyP, applyStep, rest_, stack_, mode_, p_, d_, v_, xs_, pend_, res_, tabOfP_run]

/-- The machine of a step of reading a token. -/
def tokenP : Program J St inBits stBits :=
  let t := getDP (natProgram 0) rest_ 0
  let R := dropP (natProgram 1) rest_
  let at_ (i : ℕ) := getDP (natProgram i) R 0
  let unit := natProgram F.unitS
  ifProgram (isNatProgram (lengthProgram rest_) 0) sP
    (ifProgram (isNatProgram t 0)
      (ifProgram (isNatProgram (at_ 0) 0) (mkS (dropP (natProgram 1) R) stack_ mode_ p_ d_ v_ xs_ (someP unit) res_)
        (mkS (dropP (natProgram 1) R) (consP (frameP (natProgram 0) (at_ 0) unit) stack_) mode_ p_ d_ v_ xs_ pend_ res_))
      (ifProgram (isNatProgram t 1)
        (mkS (dropP (natProgram 3) R) (consP (frameP (natProgram 1) (at_ 1) (at_ 2)) stack_) mode_ p_ d_ v_ xs_ pend_ res_)
        (ifProgram (isNatProgram t 2)
          (mkS (dropP (natProgram 4) R) stack_ (natProgram 1) (at_ 2) (at_ 3) (F.decP.comp (at_ 1)) (constant _ LNB [])
            pend_ res_)
          (mkS (dropP (natProgram 1) R) stack_ mode_ p_ d_ v_ xs_ (someP unit) res_))))

theorem tokenP_run (s : St) (cd : CtxD) : (tokenP F).run (s, cd) = tokenStep (F.ctx cd) s := by
  rcases s with ⟨rest, stack, mode, p, d, v, xs, pend, res⟩
  rcases rest with _ | ⟨t, R⟩
  · simp [tokenP, tokenStep, rest_]
  · simp only [tokenP, tokenStep, ifProgram_run, isNatProgram_run, lengthProgram_run, rest_, restS_run, List.length_cons,
      Nat.add_one_ne_zero, decide_false, if_false, getDP_run, natProgram_run, dropP_run, List.drop_one, List.tail_cons,
      List.getD_cons_zero]
    by_cases h0 : t = 0
    · subst h0
      by_cases hk : R.getD 0 0 = 0
      · rw [List.getD_eq_getElem?_getD] at hk
        simp [hk, stack_, mode_, p_, d_, v_, xs_, pend_, res_, Fixed.ctx]
      · rw [List.getD_eq_getElem?_getD] at hk
        simp [hk, stack_, mode_, p_, d_, v_, xs_, pend_, res_, Fixed.ctx, frameP]
    · by_cases h1 : t = 1
      · subst h1; simp [stack_, mode_, p_, d_, v_, xs_, pend_, res_, frameP]
      · by_cases h2 : t = 2
        · subst h2; simp [stack_, mode_, p_, d_, v_, xs_, pend_, res_, Fixed.ctx]
        · simp [h0, h1, h2, stack_, mode_, p_, d_, v_, xs_, pend_, res_, Fixed.ctx]

/-- **The machine of one step of the evaluation.** -/
def stepProgram : Program J St inBits stBits :=
  ifProgram ((optionIsSome NB).comp pend_) (retP F)
    (ifProgram (isNatProgram mode_ 1) peelP (ifProgram (isNatProgram mode_ 2) (applyP F) (tokenP F)))

theorem stepProgram_run (s : St) (cd : CtxD) : (stepProgram F).run (s, cd) = step (F.ctx cd) s := by
  rcases hp : s.pend with _ | u
  · have e1 : ((optionIsSome NB).comp pend_).run (s, cd) = false := by simp [pend_, hp]
    simp only [stepProgram, ifProgram_run, e1, Bool.false_eq_true, if_false, isNatProgram_run, mode_, modeS_run, step, hp,
      projectFirst_run]
    by_cases h1 : s.mode = 1
    · simp only [h1, decide_true, if_true]; exact peelP_run F s cd hp h1
    · by_cases h2 : s.mode = 2
      · simp only [h1, h2, decide_true, decide_false, if_true, if_false]; exact applyP_run F s cd
      · simp only [h1, h2, decide_false, if_false]; exact tokenP_run F s cd
  · have e1 : ((optionIsSome NB).comp pend_).run (s, cd) = true := by simp [pend_, hp]
    simp only [stepProgram, ifProgram_run, e1, if_true, step, hp]
    exact retP_run F s cd u hp

end Branches

end TreeEval

end SymPlGH.Paper.Section14Record
