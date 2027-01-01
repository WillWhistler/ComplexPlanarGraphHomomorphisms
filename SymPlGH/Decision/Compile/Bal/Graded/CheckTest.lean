module

public import SymPlGH.Decision.Compile.Bal.Graded.CheckComp

/-!
# The test of a grading part is primitive recursive (continued)

The letter table, the rule checks, the required identities and memberships, the witnesses, the
combinatorial conditions and `gpOK` are primitive recursive (`gpOK_primrec`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal Primrec

section Comp

variable {α : Type} [Primcodable α]

/-- Reading the field `dims` of a shape is primitive recursive. -/
alias Shape.dims_primrec' := SymPlGH.Decision.Compile.Bal.Shape.dims_primrec

/-- The function `ltabOf` is primitive recursive. -/
theorem pr_ltabOf : Primrec₂ ltabOf := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have k := Shape.kdim_primrec.comp s
  have dims := Shape.dims_primrec'.comp s
  have out := GPart.outer_primrec.comp g
  have r := list_range.comp (Primrec.succ.comp (list_length.comp dims))
  have aL : Primrec₂ fun (x : Shape × GPart) (c : ℕ) => x.1.actL.getD c [] :=
    ((list_getD []).comp (Shape.actL_primrec.comp (fst.comp fst)) snd).to₂
  have aR : Primrec₂ fun (x : Shape × GPart) (c : ℕ) => x.1.actR.getD c [] :=
    ((list_getD []).comp (Shape.actR_primrec.comp (fst.comp fst)) snd).to₂
  exact (Primrec.pair k (Primrec.pair (list_cons.comp k (list_append.comp dims (list_map out (fst.comp snd).to₂)))
    (Primrec.pair (list_append.comp (list_map r aL) (list_map out (fst.comp (snd.comp snd)).to₂))
      (Primrec.pair (list_append.comp (list_map r aR) (list_map out (snd.comp (snd.comp snd)).to₂))
        (GPart.basis_primrec.comp g))))).to₂

/-- The function `objCodes` is primitive recursive. -/
theorem pr_objCodes : Primrec objCodes :=
  list_range.comp (Primrec.succ.comp (list_length.comp Shape.dims_primrec'))

/-- The function `validLets` is primitive recursive. -/
theorem pr_validLets : Primrec validLets := by
  have hi : Primrec₂ fun (fac : List ℕ) (i : ℕ) =>
      if ordAt fac i = 0 then [((i, true) : LetC), (i, false)] else [(i, true)] :=
    (Primrec.ite (Primrec.eq.comp ordAt_primrec (const 0))
      (pr_cons (Primrec.pair snd (const true)) (pr_cons (Primrec.pair snd (const false)) pr_nil))
      (pr_cons (Primrec.pair snd (const true)) pr_nil))
  exact (list_flatMap (list_range.comp list_length) hi).of_eq fun _ => rfl

/-- The function `letIdx` is primitive recursive. -/
theorem pr_letIdx : Primrec₂ letIdx :=
  (Primrec.list_findIdx fst (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂).to₂

/-- The function `letOf` is primitive recursive. -/
theorem pr_letOf : Primrec₂ letOf := ((list_getD default).comp fst pr_letIdx).to₂

/-- Argument types of the strand programs. -/
abbrev SArg := (LTab × List GLetC) × LetC × StrandC

/-- `strandStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_strandStep : Primrec fun x : SArg => strandStep x.1.1 x.1.2 x.2.1 x.2.2 := by
  have V : Primrec fun x : SArg => x.1.1 := fst.comp fst
  have ℓ : Primrec fun x : SArg => letOf x.1.2 x.2.1 := pr_letOf.comp (snd.comp fst) (fst.comp snd)
  have st : Primrec fun x : SArg => x.2.2 := snd.comp snd
  have sV : Primrec fun x : SArg => x.2.2.1 := fst.comp st
  have sVb : Primrec fun x : SArg => x.2.2.2.1 := fst.comp (snd.comp st)
  have sc : Primrec fun x : SArg => x.2.2.2.2.1 := fst.comp (snd.comp (snd.comp st))
  have sev : Primrec fun x : SArg => x.2.2.2.2.2 := snd.comp (snd.comp (snd.comp st))
  have S : Primrec fun x : SArg => [lS (letOf x.1.2 x.2.1)] := c_single (pr_lS.comp ℓ)
  have Sb : Primrec fun x : SArg => [lSb (letOf x.1.2 x.2.1)] := c_single (pr_lSb.comp ℓ)
  have hc : Primrec fun x : SArg =>
      tcomp (tcomp (cupRT (letOf x.1.2 x.2.1)) (x.1.1.twl [lS (letOf x.1.2 x.2.1)]
        (tcomp (tadj (x.1.1.tlam [lSb (letOf x.1.2 x.2.1)])) (x.1.1.twr x.2.2.2.2.1 [lSb (letOf x.1.2 x.2.1)]))))
      (x.1.1.tid ([lS (letOf x.1.2 x.2.1)] ++ x.2.2.1 ++ (x.2.2.2.1 ++ [lSb (letOf x.1.2 x.2.1)]))) :=
    (c_tcomp (c_tcomp (c_cupRT V ℓ) (c_twl V S (c_tcomp (c_tadj (c_tlam V Sb)) (c_twr V sc Sb))))
      (c_tid V (list_append.comp (list_append.comp S sV) (list_append.comp sVb Sb))) :)
  have hev : Primrec fun x : SArg =>
      tcomp (tcomp (x.1.1.tid (x.2.2.2.1 ++ [lSb (letOf x.1.2 x.2.1)] ++ ([lS (letOf x.1.2 x.2.1)] ++ x.2.2.1)))
        (x.1.1.twl x.2.2.2.1 (tcomp (tcomp (x.1.1.tid ([lSb (letOf x.1.2 x.2.1)] ++ [lS (letOf x.1.2 x.2.1)] ++
          x.2.2.1)) (x.1.1.twr (tadj (cupT (letOf x.1.2 x.2.1))) x.2.2.1)) (x.1.1.tlam x.2.2.1))))
      x.2.2.2.2.2 :=
    (c_tcomp (c_tcomp (c_tid V (list_append.comp (list_append.comp sVb Sb) (list_append.comp S sV)))
      (c_twl V sVb (c_tcomp (c_tcomp (c_tid V (list_append.comp (list_append.comp Sb S) sV))
        (c_twr V (c_tadj (c_cupT V ℓ)) sV)) (c_tlam V sV)))) sev :)
  exact Primrec.pair (list_append.comp S sV) (Primrec.pair (list_append.comp sVb Sb) (Primrec.pair hc hev))

/-- `strandOf` is primitive recursive in its arguments. -/
theorem c_strandOf {α : Type} [Primcodable α] {V : α → LTab} {lets : α → List GLetC} {u : α → List LetC}
    (hV : Primrec V) (hl : Primrec lets) (hu : Primrec u) :
    Primrec fun a => strandOf (V a) (lets a) (u a) := by
  have hst : Primrec₂ fun (a : α) (p : LetC × StrandC) => strandStep (V a) (lets a) p.1 p.2 :=
    (pr_strandStep.comp (Primrec.pair (Primrec.pair (hV.comp fst) (hl.comp fst)) snd) :).to₂
  have hu0 : Primrec fun a => unitStrand (V a) :=
    Primrec.pair (const [0]) (Primrec.pair (const [0]) (Primrec.pair (c_tadj (c_tlam hV (const [0])))
      (c_tlam hV (const [0]))))
  exact (list_foldr hu hu0 hst :)

/-- The argument of a wrap test. -/
abbrev WArg := (LTab × List GLetC × List WrapC) × LetC × List TM

/-- `wrStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_wrStep : Primrec fun x : WArg => wrStep x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  have V : Primrec fun x : WArg => x.1.1 := fst.comp fst
  have lets : Primrec fun x : WArg => x.1.2.1 := fst.comp (snd.comp fst)
  have W : Primrec fun x : WArg => x.1.2.2 := snd.comp (snd.comp fst)
  have a : Primrec fun x : WArg => x.2.1 := fst.comp snd
  have ℓ : Primrec fun x : WArg => letOf x.1.2.1 x.2.1 := pr_letOf.comp lets a
  have li : Primrec fun x : WArg => letIdx x.1.2.1 x.2.1 := pr_letIdx.comp lets a
  have hC : Primrec fun p : WArg × TM => wpj p.1.1.1 (letOf p.1.1.2.1 p.1.2.1) p.1.1.2.2 (letIdx p.1.1.2.1 p.1.2.1)
      p.2.2.1 :=
    (c_wpj (V.comp fst) (ℓ.comp fst) (W.comp fst) (li.comp fst)
      (fst.comp (snd.comp snd) : Primrec fun p : WArg × TM => p.2.2.1) :)
  have L : Primrec fun z : (WArg × TM) × TM =>
      [lS (letOf z.1.1.1.2.1 z.1.1.2.1)] ++ z.1.2.1 ++ [lSb (letOf z.1.1.1.2.1 z.1.1.2.1)] :=
    list_append.comp (list_append.comp (c_single (pr_lS.comp (ℓ.comp (fst.comp fst)))) (fst.comp (snd.comp fst)))
      (c_single (pr_lSb.comp (ℓ.comp (fst.comp fst))))
  have inner : Primrec₂ fun (x : WArg) (B : TM) =>
      (wpj x.1.1 (letOf x.1.2.1 x.2.1) x.1.2.2 (letIdx x.1.2.1 x.2.1) B.2.1).map fun C =>
        tcomp (x.1.1.tid ([lS (letOf x.1.2.1 x.2.1)] ++ B.1 ++ [lSb (letOf x.1.2.1 x.2.1)]))
          (tcomp (fmT x.1.1 (letOf x.1.2.1 x.2.1) B) C) :=
    (list_map hC (c_tcomp (c_tid (V.comp (fst.comp fst)) L)
      (c_tcomp (c_fmT (V.comp (fst.comp fst)) (ℓ.comp (fst.comp fst)) (snd.comp fst)) snd)).to₂).to₂
  exact (list_flatMap (snd.comp snd) inner).of_eq fun _ => rfl

/-- `wrS` is primitive recursive in its arguments. -/
theorem c_wrS {α : Type} [Primcodable α] {V : α → LTab} {lets : α → List GLetC} {W : α → List WrapC}
    {u : α → List LetC} {As : α → List TM} (hV : Primrec V) (hl : Primrec lets) (hW : Primrec W)
    (hu : Primrec u) (hA : Primrec As) : Primrec fun a => wrS (V a) (lets a) (W a) (u a) (As a) := by
  have hst : Primrec₂ fun (a : α) (p : LetC × List TM) => wrStep (V a) (lets a) (W a) p.1 p.2 :=
    (pr_wrStep.comp (Primrec.pair (Primrec.pair (hV.comp fst) (Primrec.pair (hl.comp fst) (hW.comp fst))) snd) :).to₂
  have h0 : Primrec fun a => (As a).map fun A => tcomp (tcomp ((V a).tlam (A.1 ++ [0])) ((V a).trho A.1)) A :=
    list_map hA (c_tcomp (c_tcomp (c_tlam (hV.comp fst) (list_append.comp (fst.comp snd) (const [0])))
      (c_trho (hV.comp fst) (fst.comp snd))) snd).to₂
  exact (list_foldr hu h0 hst :)

/-- `wrSrc` is primitive recursive in its arguments. -/
theorem c_wrSrc {α : Type} [Primcodable α] {lets : α → List GLetC} {u : α → List LetC} {X : α → List ℕ}
    (hl : Primrec lets) (hu : Primrec u) (hX : Primrec X) : Primrec fun a => wrSrc (lets a) (u a) (X a) := by
  have ℓ : Primrec fun z : α × (LetC × List ℕ) => letOf (lets z.1) z.2.1 := pr_letOf.comp (hl.comp fst) (fst.comp snd)
  have hst : Primrec₂ fun (a : α) (p : LetC × List ℕ) =>
      [lS (letOf (lets a) p.1)] ++ p.2 ++ [lSb (letOf (lets a) p.1)] :=
    (list_append.comp (list_append.comp (c_single (pr_lS.comp ℓ)) (snd.comp snd)) (c_single (pr_lSb.comp ℓ))).to₂
  exact (list_foldr hu (list_cons.comp (const 0) (list_append.comp hX (const [0]))) hst :)

/-- `ruleR` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ruleR : Primrec fun x : LTab × List GLetC × List ℕ × RulC => ruleR x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have V : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.1 := fst
  have lets : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.1 := fst.comp snd
  have fac : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.1 := fst.comp (snd.comp snd)
  have r : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.2 := snd.comp (snd.comp snd)
  have U := c_strandOf V lets (rLhs_primrec.comp fac (fst.comp r))
  have U' := c_strandOf V lets (rRhs_primrec.comp (fst.comp r))
  exact (c_tslot (fst.comp U) (list_append.comp (fst.comp (fst.comp (snd.comp r))) (fst.comp U'))
    (fst.comp (snd.comp (snd.comp r))) :)

/-- The function `presJ` is primitive recursive. -/
theorem pr_presJ : Primrec presJ := c_presJs (fst : Primrec fun p : PresC => p.1) (snd : Primrec fun p : PresC => p.2)

/-- `ruleIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ruleIds : Primrec fun x : LTab × List GLetC × List ℕ × RulC => ruleIds x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have V : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.1 := fst
  have r : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.2 := snd.comp (snd.comp snd)
  have p : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.2.2.1 := fst.comp (snd.comp r)
  have R : Primrec fun x : LTab × List GLetC × List ℕ × RulC => ruleR x.1 x.2.1 x.2.2.1 x.2.2.2 := pr_ruleR
  have κ : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp r)))
  have κI : Primrec fun x : LTab × List GLetC × List ℕ × RulC => x.2.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp r)))
  exact pr_cons (c_sumId V (fst.comp p) (pr_presJ.comp p))
    (pr_cons (c_teq (c_tcomp R (c_tadj R)) (c_tsmul κ (c_tid V (fst.comp R))))
    (pr_cons (c_invId κ κI) pr_nil))

/-- The function `ruleMems` is primitive recursive. -/
theorem pr_ruleMems : Primrec ruleMems := c_blockMems (pr_presJ.comp (fst.comp snd))

/-- `mateT` is primitive recursive in its arguments. -/
theorem c_mateT {α : Type} [Primcodable α] {V : α → LTab} {U U' : α → StrandC} {BX : α → List ℕ} {R : α → TM}
    (hV : Primrec V) (hU : Primrec U) (hU' : Primrec U') (hB : Primrec BX) (hR : Primrec R) :
    Primrec fun a => mateT (V a) (U a) (U' a) (BX a) (R a) := by
  have Ub : Primrec fun a => (U a).2.1 := fst.comp (snd.comp hU)
  have Uev : Primrec fun a => (U a).2.2.2 := snd.comp (snd.comp (snd.comp hU))
  have V' : Primrec fun a => (U' a).1 := fst.comp hU'
  have Vb' : Primrec fun a => (U' a).2.1 := fst.comp (snd.comp hU')
  have c' : Primrec fun a => (U' a).2.2.1 := fst.comp (snd.comp (snd.comp hU'))
  have UB := list_append.comp Ub hB
  exact (c_tcomp (c_tcomp (c_tcomp (c_tcomp (c_tcomp (c_tadj (c_trho hV UB)) (c_twl hV UB c'))
    (c_tid hV (list_append.comp (list_append.comp UB V') Vb')))
    (c_twl hV Ub (c_tcomp (c_tid hV (list_append.comp (list_append.comp hB V') Vb')) (c_twr hV (c_tadj hR) Vb'))))
    (c_twr hV Uev Vb')) (c_tlam hV Vb') :)

/-- `nT` is primitive recursive in its arguments. -/
theorem c_nT {α : Type} [Primcodable α] {V : α → LTab} {U U' : α → StrandC} {BX : α → List ℕ} {R : α → TM}
    {X : α → List ℕ} (hV : Primrec V) (hU : Primrec U) (hU' : Primrec U') (hB : Primrec BX) (hR : Primrec R)
    (hX : Primrec X) : Primrec fun a => nT (V a) (U a) (U' a) (BX a) (R a) (X a) := by
  have Ub : Primrec fun a => (U a).2.1 := fst.comp (snd.comp hU)
  have V' : Primrec fun a => (U' a).1 := fst.comp hU'
  exact (c_tcomp (c_tcomp (c_twr hV (c_twr hV hR (list_append.comp hX Ub)) hB)
    (c_tid hV (list_append.comp (list_append.comp (list_append.comp (list_append.comp hB V') hX) Ub) hB)))
    (c_twl hV hB (c_twl hV V' (c_tcomp (c_tid hV (list_append.comp (list_append.comp hX Ub) hB))
      (c_twl hV hX (c_mateT hV hU hU' hB hR))))) :)

/-- The argument of a number test. -/
abbrev NArg := (LTab × List GLetC × List WrapC) × List ℕ × List ℕ × RulC

/-- `ruleNMems` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ruleNMems : Primrec fun x : NArg => ruleNMems x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2 := by
  have V : Primrec fun x : NArg => x.1.1 := fst.comp fst
  have lets : Primrec fun x : NArg => x.1.2.1 := fst.comp (snd.comp fst)
  have W : Primrec fun x : NArg => x.1.2.2 := snd.comp (snd.comp fst)
  have objs : Primrec fun x : NArg => x.2.1 := fst.comp snd
  have fac : Primrec fun x : NArg => x.2.2.1 := fst.comp (snd.comp snd)
  have r : Primrec fun x : NArg => x.2.2.2 := snd.comp (snd.comp snd)
  have u : Primrec fun x : NArg => rLhs x.2.2.1 x.2.2.2.1 := rLhs_primrec.comp fac (fst.comp r)
  have v : Primrec fun x : NArg => rRhs x.2.2.2.1 := rRhs_primrec.comp (fst.comp r)
  have hm : Primrec₂ fun (x : NArg) (a : ℕ) =>
      memsOf (pairsT x.1.1 (wrS x.1.1 x.1.2.1 x.1.2.2 (rLhs x.2.2.1 x.2.2.2.1) [x.1.1.tid [a]])
          (presJ x.2.2.2.2.1))
        (pairsT x.1.1 (presJ x.2.2.2.2.1) (wrS x.1.1 x.1.2.1 x.1.2.2 (rRhs x.2.2.2.1) [x.1.1.tid [a]]))
        (nT x.1.1 (strandOf x.1.1 x.1.2.1 (rLhs x.2.2.1 x.2.2.2.1)) (strandOf x.1.1 x.1.2.1 (rRhs x.2.2.2.1))
          x.2.2.2.2.1.1 (ruleR x.1.1 x.1.2.1 x.2.2.1 x.2.2.2) [a]) := by
    have V1 : Primrec fun y : NArg × ℕ => y.1.1.1 := V.comp fst
    have A : Primrec fun y : NArg × ℕ => [y.1.1.1.tid [y.2]] := c_single (c_tid V1 (c_single snd))
    have jB : Primrec fun y : NArg × ℕ => presJ y.1.2.2.2.2.1 := pr_presJ.comp (fst.comp (snd.comp (r.comp fst)))
    have wu := c_wrS V1 (lets.comp fst) (W.comp fst) (u.comp fst) A
    have wv := c_wrS V1 (lets.comp fst) (W.comp fst) (v.comp fst) A
    have R : Primrec fun y : NArg × ℕ => ruleR y.1.1.1 y.1.1.2.1 y.1.2.2.1 y.1.2.2.2 :=
      (pr_ruleR.comp (Primrec.pair V1 (Primrec.pair (lets.comp fst) (Primrec.pair (fac.comp fst) (r.comp fst)))) :)
    exact (c_memsOf (c_pairsT V1 wu jB) (c_pairsT V1 jB wv)
      (c_nT V1 (c_strandOf V1 (lets.comp fst) (u.comp fst)) (c_strandOf V1 (lets.comp fst) (v.comp fst))
        (fst.comp (fst.comp (snd.comp (r.comp fst)))) R (c_single snd)) :).to₂
  exact (list_flatMap objs hm :)

/-! ### Overlaps -/

/-- The context of the overlap programs. -/
abbrev Ctx := LTab × List GLetC × List WrapC × List RulC × List ℕ

local instance (priority := high) instPCCtxTail : Primcodable (List WrapC × List RulC × List ℕ) := Primcodable.prod
local instance (priority := high) instPCCtx : Primcodable Ctx :=
  @Primcodable.prod _ _ inferInstance (@Primcodable.prod _ _ inferInstance instPCCtxTail)
local instance (priority := high) instPCStepArg : Primcodable (Ctx × List LetC × ℕ × RuleC) :=
  @Primcodable.prod _ _ instPCCtx inferInstance
local instance (priority := high) instPCPathArg :
    Primcodable (Ctx × ((ℕ × RuleC) × List LetC) × TM × List TM × List ℕ) :=
  @Primcodable.prod _ _ instPCCtx inferInstance

section Ovl

variable {α : Type} [Primcodable α] {X : α → Ctx} (hX : Primrec X)
include hX

/-- Taking the first component of a context is primitive recursive. -/
theorem cx_V : Primrec fun a => (X a).1 := fst.comp hX
/-- Taking the second component of a context is primitive recursive. -/
theorem cx_lets : Primrec fun a => (X a).2.1 := fst.comp (snd.comp hX)
/-- Taking the third component of a context is primitive recursive. -/
theorem cx_W : Primrec fun a => (X a).2.2.1 := fst.comp (snd.comp (snd.comp hX))
/-- Taking the fourth component of a context is primitive recursive. -/
theorem cx_rules : Primrec fun a => (X a).2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp hX)))
/-- Taking the fifth component of a context is primitive recursive. -/
theorem cx_fac : Primrec fun a => (X a).2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp hX)))

end Ovl

/-- The function `ruleOf` is primitive recursive. -/
theorem pr_ruleOf : Primrec₂ ruleOf := by
  have hf : Primrec fun y : List RulC × RuleC => y.1.find? fun x => decide (x.1 = y.2) :=
    Primrec.list_find? fst (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂
  exact (Primrec.option_getD.comp hf (const default)).to₂

/-- `splitE` is primitive recursive in its arguments. -/
theorem c_splitE {α : Type} [Primcodable α] {V : α → LTab} {lets : α → List GLetC} {x y : α → List LetC}
    (hV : Primrec V) (hl : Primrec lets) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => splitE (V a) (lets a) (x a) (y a) := by
  have hst : Primrec₂ fun (a : α) (p : LetC × TM) =>
      tcomp ((V a).twl [lS (letOf (lets a) p.1)] p.2) ((V a).tid ([lS (letOf (lets a) p.1)] ++ p.2.2.1)) := by
    have S : Primrec fun z : α × (LetC × TM) => [lS (letOf (lets z.1) z.2.1)] :=
      c_single (pr_lS.comp (pr_letOf.comp (hl.comp fst) (fst.comp snd)))
    exact (c_tcomp (c_twl (hV.comp fst) S (snd.comp snd))
      (c_tid (hV.comp fst) (list_append.comp S (fst.comp (snd.comp (snd.comp snd))))) :).to₂
  have h0 : Primrec fun a => tadj ((V a).tlam (strandOf (V a) (lets a) (y a)).1) :=
    c_tadj (c_tlam hV (fst.comp (c_strandOf hV hl hy)))
  exact (list_foldr hx h0 hst :)

/-- `slideT` is primitive recursive in its arguments. -/
theorem c_slideT {α : Type} [Primcodable α] {V : α → LTab} {P : α → StrandC} {A : α → List ℕ}
    (hV : Primrec V) (hP : Primrec P) (hA : Primrec A) : Primrec fun a => slideT (V a) (P a) (A a) := by
  have PV : Primrec fun a => (P a).1 := fst.comp hP
  have PVb : Primrec fun a => (P a).2.1 := fst.comp (snd.comp hP)
  have Pev : Primrec fun a => (P a).2.2.2 := snd.comp (snd.comp (snd.comp hP))
  have PA := list_append.comp PV hA
  exact (c_tcomp (c_tcomp (c_tadj (c_trho hV PA)) (c_twl hV PA (c_tadj Pev)))
    (c_tid hV (list_append.comp (list_append.comp PA PVb) PV)) :)

/-- `stepMapT` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_stepMapT : Primrec fun x : Ctx × List LetC × ℕ × RuleC =>
    stepMapT x.1.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2 := by
  have C : Primrec fun x : Ctx × List LetC × ℕ × RuleC => x.1 := fst
  have V := cx_V C
  have lets := cx_lets C
  have rules := cx_rules C
  have fac := cx_fac C
  have w : Primrec fun x : Ctx × List LetC × ℕ × RuleC => x.2.1 := fst.comp snd
  have k : Primrec fun x : Ctx × List LetC × ℕ × RuleC => x.2.2.1 := fst.comp (snd.comp snd)
  have r : Primrec fun x : Ctx × List LetC × ℕ × RuleC => x.2.2.2 := snd.comp (snd.comp snd)
  have u := rLhs_primrec.comp fac r
  have p := list_take.comp k w
  have q := list_drop.comp (nat_add.comp k (list_length.comp u)) w
  have e := pr_ruleOf.comp rules r
  have P := c_strandOf V lets p
  have Q := c_strandOf V lets q
  have vv := rRhs_primrec.comp r
  have U' := c_strandOf V lets vv
  have BX := fst.comp (fst.comp (snd.comp e))
  have R := (pr_ruleR.comp (Primrec.pair V (Primrec.pair lets (Primrec.pair fac e))) :)
  have ι₁ := c_tcomp (c_splitE V lets p (list_append.comp u q)) (c_twl V (fst.comp P) (c_splitE V lets u q))
  have ι₂ := c_tcomp (c_splitE V lets p (list_append.comp vv q)) (c_twl V (fst.comp P) (c_splitE V lets vv q))
  have st := c_tcomp (c_tcomp (c_twl V (fst.comp P) (c_twr V R (fst.comp Q)))
      (c_tid V (list_append.comp (list_append.comp (list_append.comp (fst.comp P) BX) (fst.comp U')) (fst.comp Q))))
    (c_twr V (c_slideT V P BX) (list_append.comp (fst.comp U') (fst.comp Q)))
  have oX := c_wrSrc lets p (fst.comp (fst.comp (snd.comp e)))
  exact (c_tcomp (c_tcomp ι₁ st) (c_twl V oX (c_tadj ι₂)) :)

/-- `annot` is primitive recursive in its arguments. -/
theorem c_annot {α : Type} [Primcodable α] {fac : α → List ℕ} {steps : α → List (ℕ × RuleC)} {w : α → List LetC}
    (hf : Primrec fac) (hs : Primrec steps) (hw : Primrec w) :
    Primrec fun a => annot (fac a) (steps a) (w a) := by
  have hst : Primrec₂ fun (a : α) (p : (List LetC × List ((ℕ × RuleC) × List LetC)) × (ℕ × RuleC)) =>
      (applyAt (fac a) p.1.1 p.2.1 p.2.2, p.1.2 ++ [(p.2, p.1.1)]) :=
    (Primrec.pair (applyAt_primrec.comp (Primrec.pair (hf.comp fst) (Primrec.pair (fst.comp (fst.comp snd))
      (Primrec.pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))))
      (list_append.comp (snd.comp (fst.comp snd)) (c_single (Primrec.pair (snd.comp snd)
        (fst.comp (fst.comp snd)))))).to₂
  exact (list_foldl hs (Primrec.pair hw (const [])) hst :)

/-- `pathStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_pathStep : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) =>
    pathStep x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2 := by
  have C : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) => x.1 := fst
  have V := cx_V C
  have lets := cx_lets C
  have W := cx_W C
  have rules := cx_rules C
  have k : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) => x.2.1.1.1 :=
    fst.comp (fst.comp (fst.comp snd))
  have r : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) => x.2.1.1.2 :=
    snd.comp (fst.comp (fst.comp snd))
  have w : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) => x.2.1.2 :=
    snd.comp (fst.comp snd)
  have pr : Primrec fun x : Ctx × ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ) => x.2.2 := snd.comp snd
  have e := pr_ruleOf.comp rules r
  have o := c_wrS V lets W (list_take.comp k w) (pr_presJ.comp (fst.comp (snd.comp e)))
  have oX := c_wrSrc lets (list_take.comp k w) (fst.comp (fst.comp (snd.comp e)))
  have sm := (pr_stepMapT.comp (Primrec.pair C (Primrec.pair w (Primrec.pair k r))) :)
  exact (Primrec.pair (c_tcomp (c_tcomp sm (c_twl V oX (fst.comp pr)))
      (c_tid V (list_append.comp oX (fst.comp (snd.comp (fst.comp pr))))))
    (Primrec.pair (c_pairsT V o (fst.comp (snd.comp pr)))
      (list_append.comp oX (snd.comp (snd.comp pr)))) :)

/-- `pathT` is primitive recursive in its arguments. -/
theorem c_pathT {α : Type} [Primcodable α] {X : α → Ctx} {steps : α → List (ℕ × RuleC)} {w : α → List LetC}
    (hX : Primrec X) (hs : Primrec steps) (hw : Primrec w) :
    Primrec fun a => pathT (X a).1 (X a).2.1 (X a).2.2.1 (X a).2.2.2.1 (X a).2.2.2.2 (steps a) (w a) := by
  have an := c_annot (cx_fac hX) hs hw
  have hst : Primrec₂ fun (a : α) (p : ((ℕ × RuleC) × List LetC) × (TM × List TM × List ℕ)) =>
      pathStep (X a).1 (X a).2.1 (X a).2.2.1 (X a).2.2.2.1 (X a).2.2.2.2 p.1 p.2 :=
    (pr_pathStep.comp (Primrec.pair (hX.comp fst) snd) :).to₂
  have h0 := Primrec.pair (c_tadj (c_tlam (cx_V hX) (fst.comp (c_strandOf (cx_V hX) (cx_lets hX) (fst.comp an)))))
    (Primrec.pair (c_single (c_tid (cx_V hX) (const [0]))) (const [0]))
  exact (list_foldr (snd.comp an) h0 hst :)

/-- `pvT` is primitive recursive in its arguments. -/
theorem c_pvT {α : Type} [Primcodable α] {V : α → LTab} {lets : α → List GLetC} {W : α → List WrapC}
    {w : α → List LetC} (hV : Primrec V) (hl : Primrec lets) (hW : Primrec W) (hw : Primrec w) :
    Primrec fun a => pvT (V a) (lets a) (W a) (w a) := by
  have S := c_strandOf hV hl hw
  exact (list_map (c_wrS hV hl hW hw (c_single (c_tid hV (const [0]))))
    (c_tcomp (c_twl (hV.comp fst) (fst.comp (S.comp fst)) (c_tadj (c_tlam (hV.comp fst)
      (fst.comp (snd.comp (S.comp fst)))))) snd).to₂ :)

/-- `bendT` is primitive recursive in its arguments. -/
theorem c_bendT {α : Type} [Primcodable α] {V : α → LTab} {S : α → StrandC} {A : α → List ℕ} {f : α → TM}
    (hV : Primrec V) (hS : Primrec S) (hA : Primrec A) (hf : Primrec f) :
    Primrec fun a => bendT (V a) (S a) (A a) (f a) :=
  (c_tcomp (c_tcomp (c_tcomp (c_tadj (c_trho hV hA)) (c_twl hV hA (fst.comp (snd.comp (snd.comp hS)))))
    (c_tid hV (list_append.comp (list_append.comp hA (fst.comp hS)) (fst.comp (snd.comp hS)))))
    (c_twr hV hf (fst.comp (snd.comp hS))) :)

/-- The argument of an outer test. -/
abbrev OArg := Ctx × (List LetC × (ℕ × RuleC) × (ℕ × RuleC))

local instance (priority := high) instPCOArg : Primcodable OArg := @Primcodable.prod _ _ instPCCtx inferInstance

/-- `ovlMem` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ovlMem : Primrec fun x : OArg =>
    ovlMem x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2 := by
  have C : Primrec fun x : OArg => x.1 := fst
  have o : Primrec fun x : OArg => x.2 := snd
  have V := cx_V C
  have ps := (overlapPaths_primrec.comp (cx_fac C) o :)
  have L := c_pathT C (fst.comp (fst.comp ps)) (fst.comp o)
  have M := c_pathT C (fst.comp (snd.comp ps)) (fst.comp o)
  have S := c_strandOf V (cx_lets C) (snd.comp (fst.comp ps))
  exact (c_memsOf (fst.comp (snd.comp M))
    (c_pairsT V (fst.comp (snd.comp L)) (c_pvT V (cx_lets C) (cx_W C) (snd.comp (fst.comp ps))))
    (c_bendT V S (snd.comp (snd.comp M)) (c_tcomp (c_tadj (fst.comp M)) (fst.comp L))) :)

/-- The function `ovlEq` is primitive recursive. -/
theorem pr_ovlEq : Primrec₂ ovlEq :=
  (Primrec.eq.decide.comp (snd.comp (fst.comp overlapPaths_primrec)) (snd.comp (snd.comp overlapPaths_primrec))).to₂

/-- **The required identities are primitive recursive.** -/
theorem pr_reqIds : Primrec₂ reqIds := by
  have V : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have lets := GPart.lets_primrec.comp g
  have hli : Primrec₂ fun (x : Shape × GPart) (li : ℕ) =>
      letIds (ltabOf x.1 x.2) (x.2.lets.getD li default) ++
        x.2.wraps.flatMap fun w => if w.1 = li then wrapIds (ltabOf x.1 x.2) (x.2.lets.getD li default) w else [] := by
    have ℓ : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.lets.getD y.2 default :=
      (list_getD default).comp (lets.comp fst) snd
    have hw0 : Primrec fun z : ((Shape × GPart) × ℕ) × WrapC =>
        wrapIds (ltabOf z.1.1.1 z.1.1.2) (z.1.1.2.lets.getD z.1.2 default) z.2 :=
      (pr_wrapIds.comp (Primrec.pair (V.comp (fst.comp fst)) (Primrec.pair (ℓ.comp fst) snd)) :)
    have hc : PrimrecPred fun z : ((Shape × GPart) × ℕ) × WrapC => z.2.1 = z.1.2 :=
      Primrec.eq.comp (fst.comp snd) (snd.comp fst)
    have hw : Primrec₂ fun (y : (Shape × GPart) × ℕ) (w : WrapC) =>
        if w.1 = y.2 then wrapIds (ltabOf y.1.1 y.1.2) (y.1.2.lets.getD y.2 default) w else [] :=
      (Primrec.ite hc hw0 (const [])).to₂
    exact (list_append.comp (pr_letIds.comp (V.comp fst) ℓ :)
      (list_flatMap (GPart.wraps_primrec.comp (g.comp fst)) hw)).to₂
  have hm : Primrec₂ fun (x : Shape × GPart) (m : ℕ) => outerIds (ltabOf x.1 x.2) (x.1.dims.length + 1 + m) :=
    (pr_outerIds.comp (V.comp fst) (nat_add.comp (Primrec.succ.comp (list_length.comp
      (Shape.dims_primrec'.comp (fst.comp fst)))) snd) :).to₂
  have hr : Primrec₂ fun (x : Shape × GPart) (r : RulC) => ruleIds (ltabOf x.1 x.2) x.2.lets x.2.fac r :=
    (pr_ruleIds.comp (Primrec.pair (V.comp fst) (Primrec.pair (lets.comp fst)
      (Primrec.pair (GPart.fac_primrec.comp (g.comp fst)) snd))) :).to₂
  exact (list_append.comp (list_append.comp (list_flatMap (list_range.comp (list_length.comp lets)) hli)
    (list_flatMap (list_range.comp (list_length.comp (GPart.outer_primrec.comp g))) hm))
    (list_flatMap (GPart.rules_primrec.comp g) hr)).to₂.of_eq fun _ _ => rfl

/-- **The required memberships are primitive recursive.** -/
theorem pr_reqMems : Primrec₂ reqMems := by
  have V : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have lets := GPart.lets_primrec.comp g
  have hli : Primrec₂ fun (x : Shape × GPart) (li : ℕ) =>
      letMems (ltabOf x.1 x.2) (x.2.lets.getD li default) x.2.wraps li (objCodes x.1) x.1.catGens ++
        x.2.wraps.flatMap fun w => if w.1 = li then wrapMems (x.2.lets.getD li default) w else [] := by
    have ℓ : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.lets.getD y.2 default :=
      (list_getD default).comp (lets.comp fst) snd
    have W : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.wraps := GPart.wraps_primrec.comp (g.comp fst)
    have hw : Primrec₂ fun (y : (Shape × GPart) × ℕ) (w : WrapC) =>
        if w.1 = y.2 then wrapMems (y.1.2.lets.getD y.2 default) w else [] :=
      Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst)) (pr_wrapMems.comp (ℓ.comp fst) snd :)
        (const [])
    exact (list_append.comp (pr_letMems.comp (Primrec.pair (Primrec.pair (V.comp fst) (Primrec.pair ℓ
      (Primrec.pair W snd))) (Primrec.pair (pr_objCodes.comp (fst.comp fst))
        (Shape.catGens_primrec.comp (fst.comp fst)))) :) (list_flatMap W hw)).to₂
  have hN : Primrec₂ fun (x : Shape × GPart) (r : RulC) =>
      ruleNMems (ltabOf x.1 x.2) x.2.lets x.2.wraps (objCodes x.1) x.2.fac r := by
    have a1 : Primrec fun z : (Shape × GPart) × RulC => ltabOf z.1.1 z.1.2 := V.comp fst
    have a2 : Primrec fun z : (Shape × GPart) × RulC => z.1.2.lets := lets.comp fst
    have a3 : Primrec fun z : (Shape × GPart) × RulC => z.1.2.wraps := GPart.wraps_primrec.comp (g.comp fst)
    have a4 : Primrec fun z : (Shape × GPart) × RulC => objCodes z.1.1 := pr_objCodes.comp (fst.comp fst)
    have a5 : Primrec fun z : (Shape × GPart) × RulC => z.1.2.fac := GPart.fac_primrec.comp (g.comp fst)
    exact (pr_ruleNMems.comp (Primrec.pair (Primrec.pair a1 (Primrec.pair a2 a3))
      (Primrec.pair a4 (Primrec.pair a5 snd))) :).to₂
  have hO : Primrec₂ fun (x : Shape × GPart) (o : List LetC × (ℕ × RuleC) × (ℕ × RuleC)) =>
      ovlMem (ltabOf x.1 x.2) x.2.lets x.2.wraps x.2.rules x.2.fac o := by
    have cx : Primrec fun z : (Shape × GPart) × (List LetC × (ℕ × RuleC) × (ℕ × RuleC)) =>
        ((ltabOf z.1.1 z.1.2, z.1.2.lets, z.1.2.wraps, z.1.2.rules, z.1.2.fac) : Ctx) :=
      Primrec.pair (V.comp fst) (Primrec.pair (lets.comp fst) (Primrec.pair (GPart.wraps_primrec.comp (g.comp fst))
        (Primrec.pair (GPart.rules_primrec.comp (g.comp fst)) (GPart.fac_primrec.comp (g.comp fst)))))
    exact (pr_ovlMem.comp (Primrec.pair cx snd) :).to₂
  exact (list_append.comp (list_flatMap (list_range.comp (list_length.comp lets)) hli)
    (list_append.comp
      (list_flatMap (GPart.rules_primrec.comp g)
        (pr_ruleMems.comp (snd : Primrec fun z : (Shape × GPart) × RulC => z.2) :).to₂)
      (list_append.comp (list_flatMap (GPart.rules_primrec.comp g) hN)
        (list_flatMap (overlaps_primrec.comp (GPart.fac_primrec.comp g)) hO)))).to₂.of_eq fun _ _ => by
          simp only [reqMems, List.append_assoc]

/-- The function `Shape.rows` is primitive recursive. -/
theorem pr_rows : Primrec₂ Shape.rows :=
  (fst.comp ((list_getD (0, 0, none)).comp (Shape.mats_primrec.comp fst) snd)).to₂
/-- The function `Shape.cols` is primitive recursive. -/
theorem pr_cols : Primrec₂ Shape.cols :=
  (fst.comp (snd.comp ((list_getD (0, 0, none)).comp (Shape.mats_primrec.comp fst) snd))).to₂

/-- The function `goodL` is primitive recursive. -/
theorem pr_goodL : Primrec₂ goodL :=
  (Primrec.and.comp (Primrec.not.comp (Primrec.eq.comp snd (const ([] : List ℕ))).decide)
    (primrec_all snd (Primrec.nat_le.comp snd (fst.comp fst)).decide.to₂)).to₂.of_eq fun _ _ => by
      simp [goodL]

/-- Arguments of one operation. -/
abbrev GArg := (Shape × LTab) × (Option (List TM) × GOp)

/-- `gStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_gStep : Primrec fun x : GArg => gStep x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hst : Primrec fun x : GArg => x.2.1 := fst.comp snd
  -- the inner function on `(x, stack)`
  have sh : Primrec fun y : GArg × List TM => y.1.1.1 := fst.comp (fst.comp fst)
  have V : Primrec fun y : GArg × List TM => y.1.1.2 := snd.comp (fst.comp fst)
  have op : Primrec fun y : GArg × List TM => y.1.2.2 := snd.comp (snd.comp fst)
  have st : Primrec fun y : GArg × List TM => y.2 := snd
  have k := fst.comp (snd.comp op)
  have l := snd.comp (snd.comp op)
  have kind := fst.comp op
  have nT := list_length.comp (Shape.dims_primrec'.comp sh)
  have cg := Shape.catGens_primrec.comp sh
  have e := (list_getD default).comp cg k
  have a := (list_getD default).comp st (const 1)
  have b := (list_getD default).comp st (const 0)
  have len := list_length.comp st
  have d2 := list_drop.comp (const 2) st
  have d1 := list_drop.comp (const 1) st
  have gl := pr_goodL.comp nT l
  have b0 := Primrec.ite (Primrec.nat_lt.comp k (list_length.comp cg))
    (option_some.comp (list_cons.comp (c_tslot (fst.comp e) (fst.comp (snd.comp e)) (snd.comp (snd.comp e))) st))
    (const none)
  have b1 := Primrec.ite (Primrec.eq.comp gl (const true)) (option_some.comp (list_cons.comp (c_tid V l) st)) (const none)
  have b2 := Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (const 2) len)
      (Primrec.eq.comp (fst.comp (snd.comp a)) (fst.comp b)))
    (option_some.comp (list_cons.comp (c_tcomp a b) d2)) (const none)
  have b3 := Primrec.ite (Primrec.nat_le.comp (const 2) len)
    (option_some.comp (list_cons.comp (c_ttens V a b) d2)) (const none)
  have b4 := Primrec.ite (Primrec.nat_le.comp (const 1) len)
    (option_some.comp (list_cons.comp (c_tadj b) d1)) (const none)
  have b5 := Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (const 1) len) (PrimrecPred.and
      (Primrec.eq.comp (pr_rows.comp sh k) (const 1)) (Primrec.eq.comp (pr_cols.comp sh k) (const 1))))
    (option_some.comp (list_cons.comp (c_tsmul k b) d1)) (const none)
  have b6 := Primrec.ite (PrimrecPred.and (Primrec.nat_le.comp (const 2) len) (PrimrecPred.and
      (Primrec.eq.comp (fst.comp a) (fst.comp b)) (Primrec.eq.comp (fst.comp (snd.comp a)) (fst.comp (snd.comp b)))))
    (option_some.comp (list_cons.comp (Primrec.pair (fst.comp a) (Primrec.pair (fst.comp (snd.comp a))
      (list_append.comp (list_append.comp (snd.comp (snd.comp a)) (snd.comp (snd.comp b)))
        (const [((5 : ℕ), (0 : ℕ), (0 : ℕ))])))) d2)) (const none)
  have b7 := Primrec.ite (Primrec.eq.comp gl (const true)) (option_some.comp (list_cons.comp (c_tlam V l) st)) (const none)
  have b8 := Primrec.ite (Primrec.eq.comp gl (const true)) (option_some.comp (list_cons.comp (c_trho V l) st)) (const none)
  have inner := Primrec.ite (Primrec.eq.comp kind (const 0)) b0 (Primrec.ite (Primrec.eq.comp kind (const 1)) b1
    (Primrec.ite (Primrec.eq.comp kind (const 2)) b2 (Primrec.ite (Primrec.eq.comp kind (const 3)) b3
    (Primrec.ite (Primrec.eq.comp kind (const 4)) b4 (Primrec.ite (Primrec.eq.comp kind (const 5)) b5
    (Primrec.ite (Primrec.eq.comp kind (const 6)) b6 (Primrec.ite (Primrec.eq.comp kind (const 7)) b7
    (Primrec.ite (Primrec.eq.comp kind (const 8)) b8 (const none)))))))))
  exact (option_bind hst inner.to₂).of_eq fun x => by
    unfold gStep
    cases x.2.1 <;> simp

/-- `gEval` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_gEval : Primrec fun x : (Shape × LTab) × List GOp => gEval x.1.1 x.1.2 x.2 := by
  have hf : Primrec fun x : (Shape × LTab) × List GOp => x.2.foldl (gStep x.1.1 x.1.2) (some []) :=
    Primrec.list_foldl snd (const (some [])) ((pr_gStep.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (fst.comp snd) (snd.comp snd)))).to₂)
  have hg : Primrec₂ fun (_ : (Shape × LTab) × List GOp) (st : List TM) =>
      if st.length = 1 then st.head? else none :=
    (Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 1)) (list_head?.comp snd) (const none)).to₂
  exact (option_bind hf hg).of_eq fun _ => rfl

/-- `witnessed` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_witnessed : Primrec fun x : (Shape × GPart) × (List ℕ × List ℕ × List MTok) =>
    witnessed x.1.1 x.1.2 x.2 :=
  primrec_memE (packRequest_primrec.comp snd) (GPart.mems_primrec.comp (snd.comp fst))

/-- The function `Shape.cdim` is primitive recursive. -/
theorem pr_cdim : Primrec₂ Shape.cdim :=
  (Primrec.ite (Primrec.eq.comp snd (const 0)) (Shape.kdim_primrec.comp fst)
    ((list_getD 0).comp (Shape.dims_primrec'.comp fst) (Primrec.nat_sub.comp snd (const 1)))).to₂
/-- `actLIdx` is primitive recursive as a function of the tuple of its arguments. -/
alias pr_actLIdx := SymPlGH.Decision.Compile.Bal.Shape.actLIdx_primrec
/-- `actRIdx` is primitive recursive as a function of the tuple of its arguments. -/
alias pr_actRIdx := SymPlGH.Decision.Compile.Bal.Shape.actRIdx_primrec

/-- The function `basisLit` is primitive recursive. -/
theorem pr_basisLit : Primrec₂ basisLit := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have k := Shape.kdim_primrec.comp s
  have bi : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.basis.getD y.2 0 :=
    (list_getD 0).comp (GPart.basis_primrec.comp (snd.comp fst)) snd
  have hi : Primrec₂ fun (x : Shape × GPart) (i : ℕ) =>
      decide (x.1.rows (x.2.basis.getD i 0) = x.1.kdim ∧ x.1.cols (x.2.basis.getD i 0) = 1) &&
      decide (Encodable.encode ((x.1.mats.getD (x.2.basis.getD i 0) (0, 0, none)).2.2) =
        Encodable.encode (some (unitCol x.1.kdim i))) :=
    (Primrec.and.comp (PrimrecPred.and (Primrec.eq.comp (pr_rows.comp (fst.comp fst) bi) (k.comp fst))
        (Primrec.eq.comp (pr_cols.comp (fst.comp fst) bi) (const 1))).decide
      (Primrec.eq.comp (Primrec.encode.comp (snd.comp (snd.comp ((list_getD (0, 0, none)).comp
        (Shape.mats_primrec.comp (fst.comp fst)) bi))))
      (Primrec.encode.comp (option_some.comp (unitCol_primrec.comp (k.comp fst) snd)))).decide).to₂
  exact (Primrec.and.comp (Primrec.eq.comp (list_length.comp (GPart.basis_primrec.comp g)) k).decide
    (primrec_all (list_range.comp k) hi)).to₂

/-- The function `actSizesB` is primitive recursive. -/
theorem pr_actSizesB : Primrec actSizesB := by
  have hi : Primrec₂ fun (x : Shape × ℕ) (i : ℕ) =>
      decide ((x.1.rows (x.1.actLIdx x.2 i) = x.1.cdim x.2 ∧ x.1.cols (x.1.actLIdx x.2 i) = x.1.cdim x.2) ∧
        (x.1.rows (x.1.actRIdx x.2 i) = x.1.cdim x.2 ∧ x.1.cols (x.1.actRIdx x.2 i) = x.1.cdim x.2)) := by
    have sh : Primrec fun y : (Shape × ℕ) × ℕ => y.1.1 := fst.comp fst
    have L := pr_actLIdx.comp (Primrec.pair sh (Primrec.pair (snd.comp fst) snd))
    have R := pr_actRIdx.comp (Primrec.pair sh (Primrec.pair (snd.comp fst) snd))
    have cd := pr_cdim.comp sh (snd.comp fst)
    exact (PrimrecPred.and (PrimrecPred.and (Primrec.eq.comp (pr_rows.comp sh L) cd)
      (Primrec.eq.comp (pr_cols.comp sh L) cd)) (PrimrecPred.and (Primrec.eq.comp (pr_rows.comp sh R) cd)
      (Primrec.eq.comp (pr_cols.comp sh R) cd))).decide.to₂
  have hc : Primrec₂ fun (s : Shape) (c : ℕ) => (List.range s.kdim).all fun i =>
      decide ((s.rows (s.actLIdx c i) = s.cdim c ∧ s.cols (s.actLIdx c i) = s.cdim c) ∧
        (s.rows (s.actRIdx c i) = s.cdim c ∧ s.cols (s.actRIdx c i) = s.cdim c)) :=
    (primrec_all (list_range.comp (Shape.kdim_primrec.comp fst)) hi).to₂
  exact primrec_all (list_range.comp (Primrec.succ.comp (list_length.comp Shape.dims_primrec'))) hc

/-- The function `nO` is primitive recursive. -/
theorem pr_nO : Primrec₂ nO :=
  (Primrec.nat_add.comp (list_length.comp (Shape.dims_primrec'.comp fst))
    (list_length.comp (GPart.outer_primrec.comp snd))).to₂

/-- The function `outerSizesB` is primitive recursive. -/
theorem pr_outerSizesB : Primrec₂ outerSizesB := by
  have om : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.outer.getD y.2 default :=
    (list_getD default).comp (GPart.outer_primrec.comp (snd.comp fst)) snd
  have hi : Primrec₂ fun (y : (Shape × GPart) × ℕ) (i : ℕ) =>
      decide ((y.1.1.rows ((y.1.2.outer.getD y.2 default).2.1.getD i 0) = (y.1.2.outer.getD y.2 default).1 ∧
        y.1.1.cols ((y.1.2.outer.getD y.2 default).2.1.getD i 0) = (y.1.2.outer.getD y.2 default).1) ∧
        (y.1.1.rows ((y.1.2.outer.getD y.2 default).2.2.getD i 0) = (y.1.2.outer.getD y.2 default).1 ∧
        y.1.1.cols ((y.1.2.outer.getD y.2 default).2.2.getD i 0) = (y.1.2.outer.getD y.2 default).1)) := by
    have sh : Primrec fun z : ((Shape × GPart) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
    have o : Primrec fun z : ((Shape × GPart) × ℕ) × ℕ => z.1.1.2.outer.getD z.1.2 default := om.comp fst
    have sz := fst.comp o
    have Ls := (list_getD 0).comp (fst.comp (snd.comp o)) snd
    have Rs := (list_getD 0).comp (snd.comp (snd.comp o)) snd
    exact (PrimrecPred.and (PrimrecPred.and (Primrec.eq.comp (pr_rows.comp sh Ls) sz)
      (Primrec.eq.comp (pr_cols.comp sh Ls) sz)) (PrimrecPred.and (Primrec.eq.comp (pr_rows.comp sh Rs) sz)
      (Primrec.eq.comp (pr_cols.comp sh Rs) sz))).decide.to₂
  have hm := primrec_all (list_range.comp (Shape.kdim_primrec.comp (fst.comp fst))) hi
  exact (primrec_all (list_range.comp (list_length.comp (GPart.outer_primrec.comp snd))) hm.to₂).to₂

/-- The function `outerOK` is primitive recursive. -/
theorem pr_outerOK : Primrec₂ outerOK := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have c0 := Primrec.eq.decide.comp (list_length.comp (GPart.outer_primrec.comp g)) (const 0)
  have c1 := Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_le.comp (Shape.nsym_primrec.comp s) (list_length.comp (Shape.dims_primrec'.comp s))).decide
    pr_basisLit) (pr_actSizesB.comp s)) (Primrec.nat_lt.comp (const 0) (Shape.kdim_primrec.comp s)).decide
  exact (Primrec.and.comp (Primrec.or.comp c0 c1) pr_outerSizesB).to₂.of_eq fun _ _ => rfl

/-- The function `combOK` is primitive recursive. -/
theorem pr_combOK : Primrec₂ combOK := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have nT := list_length.comp (Shape.dims_primrec'.comp s)
  have nO' : Primrec fun x : Shape × GPart => nO x.1 x.2 := pr_nO
  have fac := GPart.fac_primrec.comp g
  have lets := GPart.lets_primrec.comp g
  have W := GPart.wraps_primrec.comp g
  have c1 := primrec_all fac (Primrec.not.comp (Primrec.eq.decide.comp snd (const 1))).to₂
  have c2 := primrec_all (pr_validLets.comp fac) (primrec_any (lets.comp fst)
    (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂).to₂
  have c3 := primrec_all lets (PrimrecPred.and
    (PrimrecPred.and (Primrec.nat_lt.comp (const 0) (pr_lS.comp snd)) (Primrec.nat_le.comp (pr_lS.comp snd) (nO'.comp fst)))
    (PrimrecPred.and (Primrec.nat_lt.comp (const 0) (pr_lSb.comp snd))
      (Primrec.nat_le.comp (pr_lSb.comp snd) (nO'.comp fst)))).decide.to₂
  have c3b : Primrec fun x : Shape × GPart => outerOK x.1 x.2 := pr_outerOK
  have c4 := primrec_all (list_range.comp (list_length.comp lets)) (primrec_all (pr_objCodes.comp (s.comp fst))
    (option_isSome.comp (pr_findWrap.comp (Primrec.pair (W.comp (fst.comp fst))
      (Primrec.pair (snd.comp fst) snd)))).to₂).to₂
  have leT : ∀ {β : Type} [Primcodable β] {f : (Shape × GPart) × β → List ℕ}, Primrec f →
      Primrec₂ fun (x : Shape × GPart) (b : β) => (f (x, b)).all fun c => decide (c ≤ x.1.dims.length) :=
    fun hf => (primrec_all hf (Primrec.nat_le.comp snd (nT.comp (fst.comp fst))).decide.to₂).to₂
  have leL : ∀ {β : Type} [Primcodable β] {f : β → List ℕ} {x : β → Shape × GPart}, Primrec f → Primrec x →
      Primrec fun b => (f b).all fun c => decide (c ≤ (x b).1.dims.length) :=
    fun hf hx => primrec_all hf (Primrec.nat_le.comp snd (nT.comp (hx.comp fst))).decide.to₂
  have c5 := primrec_all W (primrec_all (snd.comp (snd.comp snd)) (leL (fst.comp snd) (fst.comp fst)).to₂).to₂
  have c6 := primrec_all (Shape.catGens_primrec.comp s)
    (leT (list_append.comp (fst.comp snd) (fst.comp (snd.comp snd))))
  have c7 := primrec_all (allRules_primrec.comp fac) (primrec_any (GPart.rules_primrec.comp (g.comp fst))
    (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂).to₂
  have c8 := primrec_all (GPart.rules_primrec.comp g) (primrec_all (snd.comp (fst.comp (snd.comp snd)))
    (leL (fst.comp snd) (fst.comp fst)).to₂).to₂
  have c9 := Primrec.or.comp (Primrec.eq.decide.comp (list_length.comp lets) (const 0))
    (Primrec.and.comp (Primrec.and.comp pr_basisLit (pr_actSizesB.comp s))
      (Primrec.nat_lt.comp (const 0) (Shape.kdim_primrec.comp s)).decide)
  have c85 := primrec_all (overlaps_primrec.comp fac) (pr_ovlEq.comp (fac.comp fst) snd).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) c3) c3b) c4) c5) c6) c7) c8) c85)
      c9).to₂.of_eq
    fun _ _ => rfl

/-- The function `allLets` is primitive recursive. -/
theorem pr_allLets : Primrec allLets := by
  have hi : Primrec₂ fun (_ : List ℕ) (i : ℕ) => [((i, true) : LetC), (i, false)] :=
    pr_cons (Primrec.pair snd (const true)) (pr_cons (Primrec.pair snd (const false)) pr_nil)
  exact (list_flatMap (list_range.comp list_length) hi).of_eq fun _ => rfl

/-- `rdIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_rdIds : Primrec fun x : LTab × List ℕ × List ℕ × ℕ => rdIds x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have V : Primrec fun x : LTab × List ℕ × List ℕ × ℕ => x.1 := fst
  have X : Primrec fun x : LTab × List ℕ × List ℕ × ℕ => x.2.1 := fst.comp snd
  have Y : Primrec fun x : LTab × List ℕ × List ℕ × ℕ => x.2.2.1 := fst.comp (snd.comp snd)
  have k : Primrec fun x : LTab × List ℕ × List ℕ × ℕ => x.2.2.2 := snd.comp (snd.comp snd)
  have sl := c_tslot X Y k
  have h1 := c_teq (c_tcomp sl (c_tid V Y)) sl
  have h2 := c_teq (c_tcomp (c_tid V X) sl) sl
  have hi : Primrec₂ fun (x : LTab × List ℕ × List ℕ × ℕ) (i : ℕ) =>
      [teq (tcomp (x.2.1, x.2.1, x.1.lactT x.2.1 i) (LTab.tslot x.2.1 x.2.2.1 x.2.2.2))
          (tcomp (LTab.tslot x.2.1 x.2.2.1 x.2.2.2) (x.2.2.1, x.2.2.1, x.1.lactT x.2.2.1 i)),
        teq (tcomp (x.2.1, x.2.1, x.1.ractT x.2.1 i) (LTab.tslot x.2.1 x.2.2.1 x.2.2.2))
          (tcomp (LTab.tslot x.2.1 x.2.2.1 x.2.2.2) (x.2.2.1, x.2.2.1, x.1.ractT x.2.2.1 i))] := by
    have V' := V.comp (fst : Primrec fun y : (LTab × List ℕ × List ℕ × ℕ) × ℕ => y.1)
    have X' := X.comp (fst : Primrec fun y : (LTab × List ℕ × List ℕ × ℕ) × ℕ => y.1)
    have Y' := Y.comp (fst : Primrec fun y : (LTab × List ℕ × List ℕ × ℕ) × ℕ => y.1)
    have sl' := sl.comp (fst : Primrec fun y : (LTab × List ℕ × List ℕ × ℕ) × ℕ => y.1)
    have LX := pr_lactT.comp (Primrec.pair V' (Primrec.pair X' snd))
    have LY := pr_lactT.comp (Primrec.pair V' (Primrec.pair Y' snd))
    have RX := pr_ractT.comp (Primrec.pair V' (Primrec.pair X' snd))
    have RY := pr_ractT.comp (Primrec.pair V' (Primrec.pair Y' snd))
    exact (pr_cons (c_teq (c_tcomp (Primrec.pair X' (Primrec.pair X' LX)) sl')
        (c_tcomp sl' (Primrec.pair Y' (Primrec.pair Y' LY))))
      (pr_cons (c_teq (c_tcomp (Primrec.pair X' (Primrec.pair X' RX)) sl')
        (c_tcomp sl' (Primrec.pair Y' (Primrec.pair Y' RY)))) pr_nil) :)
  exact (list_append.comp (pr_cons h1 (pr_cons h2 pr_nil))
    (list_flatMap (list_range.comp (pr_V1.comp V)) hi)).of_eq fun _ => rfl

/-- The function `slotsG` is primitive recursive. -/
theorem pr_slotsG : Primrec₂ slotsG := by
  have V : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have lets := GPart.lets_primrec.comp g
  have hli : Primrec₂ fun (x : Shape × GPart) (li : ℕ) =>
      [([0], [lSb (x.2.lets.getD li default), lS (x.2.lets.getD li default)], (x.2.lets.getD li default).2.2.1.1),
        ([0], [lS (x.2.lets.getD li default), lSb (x.2.lets.getD li default)], (x.2.lets.getD li default).2.2.2)] ++
      x.2.wraps.flatMap fun w =>
        if w.1 = li then w.2.2.map fun z => (wrapL (x.2.lets.getD li default) [w.2.1], z.1, z.2) else [] := by
    have ℓ : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.lets.getD y.2 default :=
      (list_getD default).comp (lets.comp fst) snd
    have W : Primrec fun y : (Shape × GPart) × ℕ => y.1.2.wraps := GPart.wraps_primrec.comp (g.comp fst)
    have e1 : Primrec fun y : (Shape × GPart) × ℕ =>
        (([0], [lSb (y.1.2.lets.getD y.2 default), lS (y.1.2.lets.getD y.2 default)],
          (y.1.2.lets.getD y.2 default).2.2.1.1) : List ℕ × List ℕ × ℕ) :=
      Primrec.pair (const [0]) (Primrec.pair (pr_cons (pr_lSb.comp ℓ) (c_single (pr_lS.comp ℓ)))
        (pr_lcup.comp ℓ))
    have e2 : Primrec fun y : (Shape × GPart) × ℕ =>
        (([0], [lS (y.1.2.lets.getD y.2 default), lSb (y.1.2.lets.getD y.2 default)],
          (y.1.2.lets.getD y.2 default).2.2.2) : List ℕ × List ℕ × ℕ) :=
      Primrec.pair (const [0]) (Primrec.pair (pr_cons (pr_lS.comp ℓ) (c_single (pr_lSb.comp ℓ)))
        (pr_lcupR.comp ℓ))
    have hw : Primrec₂ fun (y : (Shape × GPart) × ℕ) (w : WrapC) =>
        if w.1 = y.2 then w.2.2.map fun z => (wrapL (y.1.2.lets.getD y.2 default) [w.2.1], z.1, z.2) else [] := by
      have ℓ' := ℓ.comp (fst : Primrec fun z : ((Shape × GPart) × ℕ) × WrapC => z.1)
      have w : Primrec fun z : ((Shape × GPart) × ℕ) × WrapC => z.2 := snd
      have hm : Primrec fun z : ((Shape × GPart) × ℕ) × WrapC =>
          z.2.2.2.map fun x => (wrapL (z.1.1.2.lets.getD z.1.2 default) [z.2.2.1], x.1, x.2) :=
        list_map (snd.comp (snd.comp w)) (Primrec.pair (c_wrapL (const (default : LTab)) (ℓ'.comp fst)
          (c_single (fst.comp (snd.comp (w.comp fst))))) (Primrec.pair (fst.comp snd) (snd.comp snd))).to₂
      exact (Primrec.ite (Primrec.eq.comp (fst.comp w) (snd.comp fst)) hm (const [])).to₂
    exact (list_append.comp (pr_cons e1 (pr_cons e2 pr_nil)) (list_flatMap W hw)).to₂
  have hr : Primrec₂ fun (x : Shape × GPart) (r : RulC) =>
      r.2.1.2.map (fun z => (r.2.1.1, z.1, z.2)) ++
        [((strandOf (ltabOf x.1 x.2) x.2.lets (rLhs x.2.fac r.1)).1,
          r.2.1.1 ++ (strandOf (ltabOf x.1 x.2) x.2.lets (rRhs r.1)).1, r.2.2.1)] := by
    have r : Primrec fun z : (Shape × GPart) × RulC => z.2 := snd
    have V' := V.comp (fst : Primrec fun z : (Shape × GPart) × RulC => z.1)
    have lets' := lets.comp (fst : Primrec fun z : (Shape × GPart) × RulC => z.1)
    have fac' := GPart.fac_primrec.comp (g.comp (fst : Primrec fun z : (Shape × GPart) × RulC => z.1))
    have B : Primrec fun z : (Shape × GPart) × RulC => z.2.2.1 := fst.comp (snd.comp r)
    have U := c_strandOf V' lets' (rLhs_primrec.comp fac' (fst.comp r))
    have U' := c_strandOf V' lets' (rRhs_primrec.comp (fst.comp r))
    exact (list_append.comp (list_map (snd.comp B) (Primrec.pair (fst.comp (B.comp fst))
        (Primrec.pair (fst.comp snd) (snd.comp snd))).to₂)
      (pr_cons (Primrec.pair (fst.comp U) (Primrec.pair (list_append.comp (fst.comp B) (fst.comp U'))
        (fst.comp (snd.comp (snd.comp r))))) pr_nil)).to₂
  exact (list_append.comp (list_flatMap (list_range.comp (list_length.comp lets)) hli)
    (list_flatMap (GPart.rules_primrec.comp g) hr)).to₂.of_eq fun _ _ => rfl

/-- The function `wordsOK` is primitive recursive. -/
theorem pr_wordsOK : Primrec₂ wordsOK := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have nT := list_length.comp (Shape.dims_primrec'.comp s)
  have hne : ∀ {β : Type} [Primcodable β] {f : β → List SumC}, Primrec f →
      Primrec fun b => (f b).all fun x => decide (0 < x.1.length) :=
    fun hf => primrec_all hf (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp snd))).decide.to₂
  have c1 := primrec_all (GPart.wraps_primrec.comp g)
    (Primrec.and.comp (Primrec.nat_lt.comp (const 0) (list_length.comp (snd.comp (snd.comp snd)))).decide
      (hne (snd.comp (snd.comp snd)))).to₂
  have hx : Primrec₂ fun (x : Shape × GPart) (y : RulC) =>
      decide (0 < y.2.1.1.length ∧ 0 < y.2.1.2.length) && (y.2.1.2.all fun z => decide (0 < z.1.length)) &&
        y.2.1.1.all fun c => decide (c ≤ nO x.1 x.2) := by
    have y : Primrec fun z : (Shape × GPart) × RulC => z.2 := snd
    have nO' : Primrec fun x : Shape × GPart => nO x.1 x.2 := pr_nO
    exact (Primrec.and.comp (Primrec.and.comp (PrimrecPred.and
      (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp (fst.comp (snd.comp y)))))
      (Primrec.nat_lt.comp (const 0) (list_length.comp (snd.comp (fst.comp (snd.comp y)))))).decide
      (hne (snd.comp (fst.comp (snd.comp y)))))
      (primrec_all (fst.comp (fst.comp (snd.comp y)))
        (Primrec.nat_le.comp snd (nO'.comp (fst.comp fst))).decide.to₂)).to₂
  have c2 := primrec_all (GPart.rules_primrec.comp g) hx
  have c3 := primrec_all (Shape.catGens_primrec.comp s) (PrimrecPred.and
    (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp snd)))
    (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp (snd.comp snd))))).decide.to₂
  have c0 := (Primrec.nat_le.comp (Shape.nsym_primrec.comp s) nT).decide
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c0 c1) c2) c3).to₂.of_eq fun _ _ => rfl

/-- The function `gpExtra` is primitive recursive. -/
theorem pr_gpExtra : Primrec₂ gpExtra := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have lets := GPart.lets_primrec.comp g
  have c0 := Primrec.eq.decide.comp (list_length.comp lets) (const 0)
  have c1 := primrec_all (pr_allLets.comp (GPart.fac_primrec.comp g)) (primrec_any (lets.comp fst)
    (Primrec.eq.decide.comp (fst.comp snd) (snd.comp fst)).to₂).to₂
  have hx : Primrec₂ fun (x : Shape × GPart) (y : List ℕ × List ℕ × ℕ) =>
      (rdIds (ltabOf x.1 x.2) y.1 y.2.1 y.2.2).all fun e => memE e x.1.extra := by
    have y : Primrec fun z : (Shape × GPart) × (List ℕ × List ℕ × ℕ) => z.2 := snd
    exact (primrec_all (pr_rdIds.comp (Primrec.pair (pr_ltabOf.comp (fst.comp fst) (snd.comp fst)) y))
      (primrec_memE snd (Shape.extra_primrec.comp (s.comp (fst.comp fst)))).to₂).to₂
  have c3 := primrec_all pr_slotsG hx
  exact (Primrec.or.comp c0 (Primrec.and.comp (Primrec.and.comp c1 pr_wordsOK) c3)).to₂.of_eq fun _ _ => rfl

section Ans

variable {α : Type} [Primcodable α]

/-- The function `Int.natAbs` is primitive recursive. -/
alias pr_natAbsI := SymPlGH.Decision.intNatAbs_primrec

/-- The function `ansStr` is primitive recursive. -/
theorem pr_ansStr : Primrec₂ ansStr := by
  have hi : Primrec₂ fun (x : List ℕ × List ℤ) (i : ℕ) =>
      List.replicate (x.2.getD i 0).natAbs ((i, decide (0 ≤ x.2.getD i 0)) : LetC) := by
    have e : Primrec fun y : (List ℕ × List ℤ) × ℕ => y.1.2.getD y.2 0 := (list_getD 0).comp (snd.comp fst) snd
    exact (list_replicate.comp (pr_natAbsI.comp e)
      (Primrec.pair snd (SymPlGH.Algorithm.Language.intLe_primrec.comp (const 0) e))).to₂
  exact ((list_flatMap (list_range.comp (list_length.comp fst)) hi).to₂).of_eq fun _ _ => rfl

/-- `ansE` is primitive recursive in its arguments. -/
theorem c_ansE {V : α → LTab} {lets : α → List GLetC} {fac : α → List ℕ} {a : α → AnsC} (hV : Primrec V)
    (hl : Primrec lets) (hf : Primrec fac) (ha : Primrec a) : Primrec fun x => ansE (V x) (lets x) (fac x) (a x) :=
  c_tslot (fst.comp ha) (list_append.comp (fst.comp (fst.comp (snd.comp (snd.comp ha))))
    (fst.comp (c_strandOf hV hl (pr_ansStr.comp hf (fst.comp (snd.comp ha))))))
    (fst.comp (snd.comp (snd.comp (snd.comp ha))))

set_option linter.unusedSimpArgs false in
/-- `ansComb` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ansComb :
    Primrec fun x : Shape × ℕ × List ℕ × AnsC => ansComb x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have sh : Primrec fun x : Shape × ℕ × List ℕ × AnsC => x.1 := fst
  have n : Primrec fun x : Shape × ℕ × List ℕ × AnsC => x.2.1 := fst.comp snd
  have fac : Primrec fun x : Shape × ℕ × List ℕ × AnsC => x.2.2.1 := fst.comp (snd.comp snd)
  have a : Primrec fun x : Shape × ℕ × List ℕ × AnsC => x.2.2.2 := snd.comp (snd.comp snd)
  have nT := list_length.comp (Shape.dims_primrec'.comp sh)
  have P := fst.comp (snd.comp (snd.comp a))
  have c1 := (PrimrecPred.and (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp a)))
    (PrimrecPred.and (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp P)))
      (Primrec.nat_lt.comp (const 0) (list_length.comp (snd.comp P))))).decide
  have c1b := primrec_all (fst.comp a) (Primrec.nat_le.comp snd (n.comp fst)).decide.to₂
  have c2a := primrec_all (fst.comp P) (Primrec.nat_le.comp snd (n.comp fst)).decide.to₂
  have c2b := primrec_all (snd.comp P) (Primrec.and.comp
    (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp snd))).decide
    (primrec_all (fst.comp snd) (Primrec.nat_le.comp snd (nT.comp (fst.comp fst))).decide.to₂)).to₂
  have hi : Primrec₂ fun (x : Shape × ℕ × List ℕ × AnsC) (i : ℕ) =>
      decide (x.2.2.2.2.1.getD i 0 < 0 → ordAt x.2.2.1 i = 0) := by
    have e : Primrec fun y : (Shape × ℕ × List ℕ × AnsC) × ℕ => y.1.2.2.2.2.1.getD y.2 0 :=
      (list_getD 0).comp (fst.comp (snd.comp (a.comp fst))) snd
    have h1 := SymPlGH.Algorithm.Language.intLe_primrec.comp (const 0) e
    have h2 := Primrec.eq.comp (ordAt_primrec.comp (fac.comp fst) snd) (const 0)
    exact (Primrec.or.comp h1 h2.decide).to₂.of_eq fun y i => by
      by_cases h : 0 ≤ y.2.2.2.2.1.getD i 0 <;> by_cases h' : ordAt y.2.2.1 i = 0 <;>
        simp [h, h', not_le.1, le_of_lt]
  have c3 := primrec_all (list_range.comp (list_length.comp fac)) hi
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c1b) c2a) c2b) c3).of_eq
    fun _ => rfl

/-- `ansIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ansIds : Primrec fun x : LTab × List GLetC × List ℕ × AnsC => ansIds x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have V : Primrec fun x : LTab × List GLetC × List ℕ × AnsC => x.1 := fst
  have lets : Primrec fun x : LTab × List GLetC × List ℕ × AnsC => x.2.1 := fst.comp snd
  have fac : Primrec fun x : LTab × List GLetC × List ℕ × AnsC => x.2.2.1 := fst.comp (snd.comp snd)
  have a : Primrec fun x : LTab × List GLetC × List ℕ × AnsC => x.2.2.2 := snd.comp (snd.comp snd)
  have P := fst.comp (snd.comp (snd.comp a))
  have J := pr_presJ.comp P
  have E := c_ansE V lets fac a
  have ks := snd.comp (snd.comp (snd.comp (snd.comp a)))
  have i1 := c_sumId V (fst.comp P) J
  have i3 := c_teq (c_tcomp E (c_tadj E)) (c_tsmul (fst.comp ks) (c_tid V (fst.comp a)))
  have i4 := c_invId (fst.comp ks) (snd.comp ks)
  have r1 := list_flatMap (snd.comp P) (pr_rdIds.comp (Primrec.pair (V.comp fst) (Primrec.pair (fst.comp (P.comp fst))
    (Primrec.pair (fst.comp snd) (snd.comp snd))))).to₂
  have r2 := pr_rdIds.comp (Primrec.pair V (Primrec.pair (fst.comp a) (Primrec.pair
    (list_append.comp (fst.comp P) (fst.comp (c_strandOf V lets (pr_ansStr.comp fac (fst.comp (snd.comp a))))))
    (fst.comp (snd.comp (snd.comp (snd.comp a)))))))
  exact (list_append.comp (list_append.comp (pr_cons i1 (pr_cons i3 (pr_cons i4 pr_nil))) r1) r2 :)

/-- `ansMems` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ansMems : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC =>
    ansMems x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
  have V : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC => x.1.1 := fst.comp fst
  have lets : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC => x.1.2.1 := fst.comp (snd.comp fst)
  have W : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC => x.1.2.2 := snd.comp (snd.comp fst)
  have fac : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC => x.2.1 := fst.comp snd
  have a : Primrec fun x : (LTab × List GLetC × List WrapC) × List ℕ × AnsC => x.2.2 := snd.comp snd
  have P := fst.comp (snd.comp (snd.comp a))
  have J := pr_presJ.comp P
  have E := c_ansE V lets fac a
  have v := pr_ansStr.comp fac (fst.comp (snd.comp a))
  have m1 := c_blockMems J
  have m2 := c_memsOf J (c_pairsT V J (c_pvT V lets W v))
    (c_bendT V (c_strandOf V lets v) (fst.comp P) (c_tcomp (c_tadj E) E))
  exact (list_append.comp m1 m2 :)

/-- `brgA` is primitive recursive in its arguments. -/
theorem c_brgA {b : α → BrgC} (hb : Primrec b) : Primrec fun x => brgA (b x) :=
  c_tslot (const [0]) (pr_cons (fst.comp (fst.comp (snd.comp (snd.comp hb))))
    (c_single (snd.comp (fst.comp (snd.comp (snd.comp hb)))))) (snd.comp (snd.comp (snd.comp hb)))

/-- `brgE` is primitive recursive in its arguments. -/
theorem c_brgE {b : α → BrgC} (hb : Primrec b) : Primrec fun x => brgE (b x) :=
  c_tcomp (c_brgA hb) (c_tadj (c_brgA hb))

/-- `eLeft` is primitive recursive in its arguments. -/
theorem c_eLeft {V : α → LTab} {b : α → BrgC} {l : α → List ℕ} (hV : Primrec V) (hb : Primrec b) (hl : Primrec l) :
    Primrec fun x => eLeft (V x) (b x) (l x) :=
  c_tcomp (c_tcomp (c_tadj (c_tlam hV hl)) (c_twr hV (c_brgE hb) hl)) (c_tlam hV hl)

/-- `eRight` is primitive recursive in its arguments. -/
theorem c_eRight {V : α → LTab} {b : α → BrgC} {l : α → List ℕ} (hV : Primrec V) (hb : Primrec b) (hl : Primrec l) :
    Primrec fun x => eRight (V x) (b x) (l x) :=
  c_tcomp (c_tcomp (c_tadj (c_trho hV hl)) (c_twl hV hl (c_brgE hb))) (c_trho hV hl)

/-- `brgIds` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_brgIds : Primrec fun x : LTab × List BrgC => brgIds x.1 x.2 := by
  have V : Primrec fun x : LTab × List BrgC => x.1 := fst
  have brg : Primrec fun x : LTab × List BrgC => x.2 := snd
  have hb : Primrec₂ fun (x : LTab × List BrgC) (b : BrgC) =>
      rdIds x.1 [0] [b.2.2.1.1, b.2.2.1.2] b.2.2.2 ++
        [teq (eLeft x.1 b [b.2.2.1.1]) (x.1.tid [b.2.2.1.1]),
          teq (eRight x.1 b [b.2.2.1.2]) (x.1.tid [b.2.2.1.2])] := by
    have V' := V.comp (fst : Primrec fun y : (LTab × List BrgC) × BrgC => y.1)
    have b : Primrec fun y : (LTab × List BrgC) × BrgC => y.2 := snd
    have D := fst.comp (fst.comp (snd.comp (snd.comp b)))
    have D' := snd.comp (fst.comp (snd.comp (snd.comp b)))
    have r := pr_rdIds.comp (Primrec.pair V' (Primrec.pair (const [0]) (Primrec.pair (pr_cons D (c_single D'))
      (snd.comp (snd.comp (snd.comp b))))))
    have t1 := c_teq (c_eLeft V' b (c_single D)) (c_tid V' (c_single D))
    have t2 := c_teq (c_eRight V' b (c_single D')) (c_tid V' (c_single D'))
    exact (list_append.comp r (pr_cons t1 (pr_cons t2 pr_nil))).to₂
  have hij : Primrec₂ fun (x : LTab × List BrgC) (i : ℕ) => (List.range x.2.length).flatMap fun j =>
      if i = j then [] else [zeroId (tcomp (brgE (x.2.getD i default)) (brgE (x.2.getD j default)))] := by
    have hj : Primrec₂ fun (y : (LTab × List BrgC) × ℕ) (j : ℕ) =>
        if y.2 = j then [] else [zeroId (tcomp (brgE (y.1.2.getD y.2 default)) (brgE (y.1.2.getD j default)))] := by
      have x' : Primrec fun w : ((LTab × List BrgC) × ℕ) × ℕ => w.1.1 := fst.comp fst
      have bi := (list_getD default).comp (brg.comp x') (snd.comp fst)
      have bj := (list_getD default).comp (brg.comp x') snd
      exact (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const [])
        (c_single (c_zeroId (c_tcomp (c_brgE bi) (c_brgE bj))))).to₂
    exact (list_flatMap (list_range.comp (list_length.comp (brg.comp fst))) hj).to₂
  have hs := pr_sumTerms.comp (list_map brg (snd.comp (snd.comp (c_brgE snd))).to₂)
  exact (list_append.comp (list_append.comp (list_flatMap brg hb)
      (list_flatMap (list_range.comp (list_length.comp brg)) hij))
    (pr_cons (Primrec.pair hs (snd.comp (snd.comp (c_tid V (const [0]))))) pr_nil)).of_eq fun _ => rfl

/-- The function `brgComb` is primitive recursive. -/
theorem pr_brgComb : Primrec₂ brgComb := by
  have hb : Primrec₂ fun (x : ℕ × List BrgC) (b : BrgC) => decide (b.2.1 < x.2.length ∧
      (x.2.getD b.2.1 default).2.1 = b.2.1 ∧ b.2.2.1.1 ≤ x.1 ∧ b.2.2.1.2 ≤ x.1) := by
    have b : Primrec fun y : (ℕ × List BrgC) × BrgC => y.2 := snd
    have nT : Primrec fun y : (ℕ × List BrgC) × BrgC => y.1.1 := fst.comp fst
    have o := fst.comp (snd.comp b)
    have D := fst.comp (fst.comp (snd.comp (snd.comp b)))
    have D' := snd.comp (fst.comp (snd.comp (snd.comp b)))
    exact (PrimrecPred.and (Primrec.nat_lt.comp o (list_length.comp (snd.comp fst))) (PrimrecPred.and
      (Primrec.eq.comp (fst.comp (snd.comp ((list_getD default).comp (snd.comp fst) o))) o)
      (PrimrecPred.and (Primrec.nat_le.comp D nT) (Primrec.nat_le.comp D' nT)))).decide.to₂
  exact (primrec_all snd hb).to₂

/-- The function `gpIn` is primitive recursive. -/
theorem pr_gpIn : Primrec₂ gpIn := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  have g : Primrec fun x : Shape × GPart => x.2 := snd
  have V : Primrec fun x : Shape × GPart => ltabOf x.1 x.2 := pr_ltabOf
  have nO' : Primrec fun x : Shape × GPart => nO x.1 x.2 := pr_nO
  have ha : Primrec₂ fun (x : Shape × GPart) (a : AnsC) => ansComb x.1 (nO x.1 x.2) x.2.fac a &&
      (ansIds (ltabOf x.1 x.2) x.2.lets x.2.fac a).all (fun e => memE e x.1.extra) &&
      (ansMems (ltabOf x.1 x.2) x.2.lets x.2.wraps x.2.fac a).all (witnessed x.1 x.2) := by
    have a : Primrec fun y : (Shape × GPart) × AnsC => y.2 := snd
    have x : Primrec fun y : (Shape × GPart) × AnsC => y.1 := fst
    have fac := GPart.fac_primrec.comp (g.comp x)
    have lets := GPart.lets_primrec.comp (g.comp x)
    have W := GPart.wraps_primrec.comp (g.comp x)
    have c1 := pr_ansComb.comp (Primrec.pair (s.comp x) (Primrec.pair (nO'.comp x) (Primrec.pair fac a)))
    have c2 := primrec_all (pr_ansIds.comp (Primrec.pair (V.comp x) (Primrec.pair lets (Primrec.pair fac a))))
      (primrec_memE snd (Shape.extra_primrec.comp (s.comp (x.comp fst)))).to₂
    have c3 := primrec_all (pr_ansMems.comp (Primrec.pair (Primrec.pair (V.comp x) (Primrec.pair lets W))
      (Primrec.pair fac a))) (pr_witnessed.comp (Primrec.pair (x.comp fst) snd)).to₂
    exact (Primrec.and.comp (Primrec.and.comp c1 c2) c3).to₂
  have brg := GPart.brg_primrec.comp g
  have hA := primrec_all (GPart.ans_primrec.comp g) ha
  have hB := Primrec.or.comp (Primrec.eq.comp brg (const ([] : List BrgC))).decide
    (Primrec.and.comp (pr_brgComb.comp nO' brg)
      (primrec_all (pr_brgIds.comp (Primrec.pair V brg))
        (primrec_memE snd (Shape.extra_primrec.comp (s.comp fst))).to₂))
  have hE : Primrec₂ envOK := by
    have nT := list_length.comp (Shape.dims_primrec'.comp s)
    exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp pr_basisLit (pr_actSizesB.comp s))
      (Primrec.nat_lt.comp (const 0) (Shape.kdim_primrec.comp s)).decide)
      (Primrec.nat_le.comp (Shape.nsym_primrec.comp s) nT).decide)
      (primrec_all (Shape.catGens_primrec.comp s) (PrimrecPred.and
        (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp snd)))
        (Primrec.nat_lt.comp (const 0) (list_length.comp (fst.comp (snd.comp snd))))).decide.to₂)).to₂
  have h0 := Primrec.or.comp (PrimrecPred.and (Primrec.eq.comp (GPart.ans_primrec.comp g) (const ([] : List AnsC)))
    (Primrec.eq.comp brg (const ([] : List BrgC)))).decide hE
  exact (Primrec.and.comp (Primrec.and.comp h0 hA) hB).to₂.of_eq fun _ _ => rfl

end Ans

/-- **The test of a grading part is primitive recursive.** -/
theorem gpOK_primrec : Primrec₂ gpOK := by
  have s : Primrec fun x : Shape × GPart => x.1 := fst
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp pr_combOK
    (primrec_all pr_reqIds (primrec_memE snd (Shape.extra_primrec.comp (s.comp fst))).to₂))
    (primrec_all pr_reqMems (pr_witnessed.comp (Primrec.pair fst snd)).to₂)) pr_gpExtra) pr_gpIn).to₂

/-- The function `gpOK` is computable. -/
theorem gpOK_computable : Computable₂ gpOK := gpOK_primrec.to_comp

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
