module

public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMore
public import SymPlGH.Decision.Compile.Bal.OrdPal.Prog
public import SymPlGH.Util.SharedFacts

/-!
# The further identities of the ordinary branch are computable

Theorem 45.2 (a shape specifies the finite lists used by the selected check): the typing test
`ordTyped` and the identities `ordIds` of the ordinary branch are primitive recursive in the literal size
of a sort, the number of palette slots, the shape and the layout; with the computable palette data of the
code (`Prog`), `ordMore` is computable (`ordMore_computable`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

/-- The function `olc` is primitive recursive. -/
theorem olc_primrec : Primrec olc :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [])) (Primrec.const [0]) Primrec.id).of_eq
    fun _ => rfl

end SymPlGH.Decision.Compile.Bal

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Compile RowsEnc

/-! ### Layouts -/

/-- Taking the component `.1.1` of a tuple is primitive recursive. -/
theorem lay_eta : Primrec fun lay : RowsLayout => lay.1.1 := Primrec.fst.comp Primrec.fst
/-- Taking the component `.1.2.2.2.2` of a tuple is primitive recursive. -/
theorem lay_enc : Primrec fun lay : RowsLayout => lay.1.2.2.2.2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
/-- Taking the component `.2.2.1` of a tuple is primitive recursive. -/
alias lay_tested := SymPlGH.Decision.Compile.Bal.lay_word

/-- The function `codeA` is primitive recursive. -/
theorem codeA_primrec : Primrec codeA :=
  Primrec.fst.comp ((Primrec.list_getD (0, 0)).comp lay_enc (Primrec.const 0))

/-- The function `cupA` is primitive recursive. -/
theorem cupA_primrec : Primrec cupA :=
  (Primrec.list_getD (0, 0, 0)).comp lay_cups (Primrec.const 0)

/-- The function `leafOf` is primitive recursive. -/
theorem leafOf_primrec : Primrec₂ leafOf :=
  (Primrec.list_getD (0, 0, [])).comp (lay_leaves.comp Primrec.fst)
    (Primrec.list_findIdx (lay_leaves.comp Primrec.fst)
      (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)).to₂)

/-- The power `a ^ b` of natural numbers is primitive recursive in `a` and `b`. -/
alias natPow_primrec := SymPlGH.Shared.primrec₂_natPow

/-- The function `qOf` is computable. -/
theorem qOf_computableAt : Computable (qOfAt pf) :=
  natPow_primrec.to_comp.comp Prog.nCls_computable (Prog.ordDeg_computableAt pf)

/-- `qOf_computableAt` at the period of the procedure. -/
theorem qOf_computable : Computable qOf :=
  qOf_computableAt codePeriod

/-! ### The sorts of the palette entries -/

/-- The function `srcB` is primitive recursive. -/
theorem srcB_primrec : Primrec srcB :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4))
    (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 1)) (Primrec.const [])))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 6)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 7)) (Primrec.const _) (Primrec.const _)))

/-- The function `tgtB` is primitive recursive. -/
theorem tgtB_primrec : Primrec tgtB :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.id (Primrec.const 4))
    (Primrec.list_cons.comp (Prog.xor_primrec.comp
        (Primrec.eq.decide.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)))
      (Primrec.const []))
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 4)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 5)) (Primrec.const _)
        (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 6)) (Primrec.const _)
          (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 7)) (Primrec.const _)
            (Primrec.list_cons.comp (Primrec.eq.decide.comp (Primrec.nat_mod.comp
              (Primrec.nat_sub.comp Primrec.id (Primrec.const 8)) (Primrec.const 2)) (Primrec.const 1))
              (Primrec.const []))))))

/-- The function `srcSA` is primitive recursive. -/
theorem srcSA_primrec : Primrec srcSA :=
  (Primrec.cond (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
    (tgtB_primrec.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
    (srcB_primrec.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))).of_eq fun j => by
      unfold srcSA; by_cases h : j % 2 = 1 <;> simp [h]

/-- The function `tgtSA` is primitive recursive. -/
theorem tgtSA_primrec : Primrec tgtSA :=
  (Primrec.cond (Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
    (srcB_primrec.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))
    (tgtB_primrec.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)))).of_eq fun j => by
      unfold tgtSA; by_cases h : j % 2 = 1 <;> simp [h]

/-- The function `palSorts` is primitive recursive. -/
theorem palSorts_primrec : Primrec palSorts :=
  Primrec.list_append.comp (Primrec.list_reverse.comp srcSA_primrec) tgtSA_primrec

/-- The function `encCodes` is primitive recursive. -/
theorem encCodes_primrec : Primrec₂ encCodes := by
  have h : Primrec₂ fun (a : ℕ) (b : Bool) => if b then [a, a] else [a] :=
    (Primrec.cond Primrec.snd (pr_cons Primrec.fst (pr_cons Primrec.fst pr_nil)) (pr_cons Primrec.fst pr_nil)).of_eq
      fun z => by cases z.2 <;> rfl
  exact Primrec.list_flatMap Primrec.snd (h.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-- The function `palCodes` is primitive recursive. -/
theorem palCodes_primrec : Primrec₂ palCodes :=
  encCodes_primrec.comp (codeA_primrec.comp Primrec.fst) (palSorts_primrec.comp Primrec.snd)

/-! ### The leg maps and the identities of the encoding -/

/-- The leg tokens of a sign list are a right fold over the list. -/
theorem legTok_foldr (q j : ℕ) : ∀ ss : List Bool, legTok q j ss =
    ss.foldr (fun b acc => (if b then [((0, j, 0) : MTok)] else [(1, q, 0)]) ++ acc ++ [(3, 0, 0)])
      [(1, 1, 0)]
  | [] => rfl
  | b :: ss => by rw [legTok, List.foldr_cons, legTok_foldr q j ss]

/-- `legTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem legTok_primrec : Primrec fun x : ℕ × ℕ × List Bool => legTok x.1 x.2.1 x.2.2 := by
  have h0 : Primrec₂ fun (x : ℕ × ℕ × List Bool) (b : Bool) =>
      (if b then [((0, x.2.1, 0) : MTok)] else [(1, x.1, 0)]) :=
    (Primrec.cond Primrec.snd
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)) pr_nil)
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp Primrec.fst) (Primrec.const 0)) pr_nil)).of_eq
        fun z => by cases z.2 <;> rfl
  have h : Primrec₂ fun (x : ℕ × ℕ × List Bool) (p : Bool × List MTok) =>
      (if p.1 then [((0, x.2.1, 0) : MTok)] else [(1, x.1, 0)]) ++ p.2 ++ [(3, 0, 0)] :=
    (Primrec.list_append.comp (Primrec.list_append.comp (h0.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const [((3, 0, 0) : MTok)])).to₂
  exact (Primrec.list_foldr (Primrec.snd.comp Primrec.snd) (Primrec.const [((1, 1, 0) : MTok)]) h).of_eq
    fun x => (legTok_foldr x.1 x.2.1 x.2.2).symm

/-- `encId` is primitive recursive as a function of the tuple of its arguments. -/
theorem encId_primrec : Primrec fun x : ℕ × ℕ × ℕ × ℕ => encId x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  Primrec.pair (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.const 0)) pr_nil)
    (Primrec.list_append.comp (Primrec.list_append.comp
      (legTok_primrec.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (palSorts_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
        pr_nil))
      (Primrec.const [((2, 0, 0) : MTok)]))

/-- The function `jIsoId` is primitive recursive. -/
theorem jIsoId_primrec : Primrec₂ jIsoId :=
  Primrec.pair
    (pr_cons (pr_tok (Primrec.const 0) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) Primrec.snd (Primrec.const 0))
        (pr_cons (Primrec.const ((4, 0, 0) : MTok))
          (pr_cons (pr_tok (Primrec.const 0) Primrec.snd (Primrec.const 0))
            (pr_cons (Primrec.const ((2, 0, 0) : MTok)) (pr_cons (Primrec.const ((3, 0, 0) : MTok)) pr_nil))))))
    (pr_cons (pr_tok (Primrec.const 1) Primrec.fst (Primrec.const 0)) pr_nil)

/-- The function `projId` is primitive recursive. -/
theorem projId_primrec : Primrec projId :=
  Primrec.pair
    (pr_cons (pr_tok (Primrec.const 0) (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
      pr_nil)
    (pr_cons (pr_tok (Primrec.const 0) (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) Primrec.id (Primrec.const 0))
        (pr_cons (pr_tok (Primrec.const 0) Primrec.id (Primrec.const 0))
          (pr_cons (Primrec.const ((4, 0, 0) : MTok)) (pr_cons (Primrec.const ((2, 0, 0) : MTok))
            (pr_cons (Primrec.const ((3, 0, 0) : MTok)) pr_nil))))))

/-- `hasImg` is primitive recursive as a function of the tuple of its arguments. -/
theorem hasImg_primrec :
    Primrec fun x : RowsLayout × ℕ × List ℕ × List ℕ => hasImg x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  primrec_any (lay_images.comp Primrec.fst)
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂

/-! ### The typing test -/

/-- `typedTerm` is primitive recursive as a function of the tuple of its arguments. -/
theorem typedTerm_primrec : Primrec fun x : RowsLayout × List ℕ × (ℕ × ℕ) => typedTerm x.1 x.2.1 x.2.2 := by
  have inner : Primrec fun z : (RowsLayout × List ℕ × (ℕ × ℕ)) × (ℕ × ℕ × List ℕ) =>
      z.1.1.2.2.2.2.1.any fun g => decide (g.2.1 = z.1.2.2.1) && decide (g.2.2.1 = z.2.2.2) &&
        decide (g.2.2.2 = z.1.2.1) :=
    primrec_any (lay_images.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
        (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))).to₂
  exact primrec_any (lay_leaves.comp Primrec.fst)
    (Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) inner).to₂

/-- `rowsTyped` is primitive recursive as a function of the tuple of its arguments. -/
theorem rowsTyped_primrec : Primrec fun x : RowsLayout × List MTok × List ℕ => rowsTyped x.1 x.2.1 x.2.2 := by
  have inner : Primrec fun z : (RowsLayout × List MTok × List ℕ) × (List MTok × List (ℕ × ℕ)) =>
      z.2.2.all (typedTerm z.1.1 z.1.2.2) :=
    primrec_all (Primrec.snd.comp Primrec.snd)
      (typedTerm_primrec.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd))).to₂
  exact primrec_all (lay_rows.comp Primrec.fst)
    (Primrec.or.comp (Primrec.not.comp (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))) inner).to₂

/-- `nestTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem nestTok_primrec : Primrec fun x : (ℕ × ℕ) × ℕ => nestTok x.1.1 x.1.2 x.2 := by
  have h := Primrec.nat_rec' (f := fun x : (ℕ × ℕ) × ℕ => x.2) (g := fun _ => ([(1, 1, 0)] : List MTok))
    (h := fun x p => [(1, x.1.1, 0)] ++ p.2 ++ [((3, 0, 0) : MTok), (1, x.1.1, 0), (3, 0, 0), (0, x.1.2, 0),
      (2, 0, 0)]) Primrec.snd (Primrec.const _)
    (Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)) pr_nil)
      (Primrec.snd.comp Primrec.snd))
      (pr_cons (Primrec.const _) (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.const 0)) (pr_cons (Primrec.const _) (pr_cons (pr_tok (Primrec.const 0)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 0)) (pr_cons (Primrec.const _)
            pr_nil)))))).to₂
  refine h.of_eq fun x => ?_
  induction x.2 with
  | zero => rfl
  | succ n ih => simp only [nestTok, ih]

/-- The tokens of the left side of the row of the self-pairing of `X` at the literal size `q`, the slot `e` of the
encoded cup of `X` and the cup slot `k` (`capXLhs`). -/
def capXToks (q e k : ℕ) : List MTok :=
  [(1, q ^ 4, 0), (0, e, 0), (4, 0, 0), (3, 0, 0)] ++ nestTok q k 4 ++ [(2, 0, 0)]

/-- The left side of a crossing cap identity is its token form at the parameters of the code. -/
theorem capXLhs_eqAt (c : SheetCode) (k : ℕ) : capXLhsAt pf c k = capXToks (qOfAt pf c) (2 * (ordLAt pf c + 8) + 14) k := rfl

/-- `capXToks` is primitive recursive as a function of the tuple of its arguments. -/
theorem capXToks_primrec : Primrec fun x : ℕ × ℕ × ℕ => capXToks x.1 x.2.1 x.2.2 :=
  Primrec.list_append.comp (Primrec.list_append.comp
    (pr_cons (pr_tok (Primrec.const 1) (natPow_primrec.comp Primrec.fst (Primrec.const 4)) (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
        (pr_cons (Primrec.const _) (pr_cons (Primrec.const _) pr_nil))))
    (nestTok_primrec.comp (Primrec.pair (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.const 4)))) (Primrec.const [((2, 0, 0) : MTok)])

/-- The typing test as a function of the literal size of a sort, the number of palette slots, the shape and
the layout. -/
def ordTypedAux (x : ℕ × ℕ × Shape × RowsLayout) : Bool :=
  decide (0 < codeA x.2.2.2) && decide (codeA x.2.2.2 ≤ x.2.2.1.dims.length) &&
  decide (x.2.2.2.2.2.1 = [codeA x.2.2.2, codeA x.2.2.2]) &&
  x.2.2.2.2.1.all (fun y => y.2.2.all (fun d => decide (d = codeA x.2.2.2)) && decide (leafOf x.2.2.2 y.1 = y)) &&
  x.2.2.2.2.2.2.2.1.all (fun g => x.2.2.1.catGens.any fun e => decide (e.2.2 = g.1) &&
    decide (olc e.1 = olc g.2.2.1) && decide (olc e.2.1 = olc g.2.2.2)) &&
  decide (x.2.2.2.1.2.2.1.length = 1) && x.2.2.2.1.2.2.1.all (fun y => decide (y.2 = (x.1, x.1))) &&
  hasImg x.2.2.2 (cupA x.2.2.2).1 [] [codeA x.2.2.2, codeA x.2.2.2] &&
  hasImg x.2.2.2 (2 * x.2.1 + 2) [codeA x.2.2.2, codeA x.2.2.2] [codeA x.2.2.2, codeA x.2.2.2] &&
  (hasRow x.2.2.2 (capXToks x.1 (x.2.1 + 14) (cupA x.2.2.2).1) &&
    rowsTyped x.2.2.2 (capXToks x.1 (x.2.1 + 14) (cupA x.2.2.2).1)
      [codeA x.2.2.2, codeA x.2.2.2, codeA x.2.2.2, codeA x.2.2.2]) &&
  rowsTyped x.2.2.2 [(1, 1, 0)] [] &&
  (List.range x.2.1).all (fun k => hasRow x.2.2.2 [(0, x.2.1 + k, 0)] &&
    rowsTyped x.2.2.2 [(0, x.2.1 + k, 0)] (palCodes x.2.2.2 k)) &&
  x.2.2.2.leafSlots.all (fun b => x.2.2.2.leafSlots.all fun d =>
    rowsTyped x.2.2.2 (joinLhs b d) ((leafOf x.2.2.2 b).2.2 ++ (leafOf x.2.2.2 d).2.2)) &&
  x.2.2.2.leafSlots.all (fun d =>
    rowsTyped x.2.2.2 (bendLhs (cupA x.2.2.2).2.1 (cupA x.2.2.2).2.2 (cupA x.2.2.2).1 d)
      ([codeA x.2.2.2] ++ (leafOf x.2.2.2 d).2.2 ++ [codeA x.2.2.2])) &&
  hasRow x.2.2.2 [(1, 1, 0)]
/-- The typing check of an ordinary certificate is its auxiliary form at the parameters of the
    code. -/
theorem ordTyped_eqAt (c : SheetCode) (s : Shape) (lay : RowsLayout) :
    ordTypedAt pf c s lay = ordTypedAux (qOfAt pf c, 2 * (ordLAt pf c + 8), s, lay) := rfl

section TypedAux

local notation "XT" => ℕ × ℕ × Shape × RowsLayout

/-- The test that every leaf entry of the tuple has all its codes equal to `codeA` and matches its
    leaf `leafOf` is primitive recursive. -/
theorem ordTypedAux_leaves : Primrec fun x : XT =>
    x.2.2.2.2.1.all (fun y => y.2.2.all (fun d => decide (d = codeA x.2.2.2)) && decide (leafOf x.2.2.2 y.1 = y)) := by
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have cA := codeA_primrec.comp hl
  exact primrec_all (lay_leaves.comp hl) (Primrec.and.comp
    (primrec_all (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.eq.decide.comp Primrec.snd (cA.comp (Primrec.fst.comp Primrec.fst))).to₂)
    (Primrec.eq.decide.comp (leafOf_primrec.comp (hl.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      Primrec.snd)).to₂

/-- The test that every image of the tuple matches a category generator with the same opened codes
    on both sides is primitive recursive. -/
theorem ordTypedAux_images : Primrec fun x : XT => x.2.2.2.2.2.2.2.1.all (fun g =>
    x.2.2.1.catGens.any fun e => decide (e.2.2 = g.1) && decide (olc e.1 = olc g.2.2.1) &&
      decide (olc e.2.1 = olc g.2.2.2)) := by
  have hs : Primrec fun x : XT => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_all (lay_images.comp hl) (primrec_any (Shape.catGens_primrec.comp (hs.comp Primrec.fst))
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp Primrec.snd))
        (olc_primrec.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))))
      (Primrec.eq.decide.comp (olc_primrec.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (olc_primrec.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).to₂).to₂

/-- `hasRow` is primitive recursive as a function of the tuple of its arguments. -/
theorem ordTypedAux_capX : Primrec fun x : XT =>
    hasRow x.2.2.2 (capXToks x.1 (x.2.1 + 14) (cupA x.2.2.2).1) &&
      rowsTyped x.2.2.2 (capXToks x.1 (x.2.1 + 14) (cupA x.2.2.2).1)
        [codeA x.2.2.2, codeA x.2.2.2, codeA x.2.2.2, codeA x.2.2.2] := by
  have hq : Primrec fun x : XT => x.1 := Primrec.fst
  have hp : Primrec fun x : XT => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have cA := codeA_primrec.comp hl
  have hX : Primrec fun x : XT => capXToks x.1 (x.2.1 + 14) (cupA x.2.2.2).1 :=
    capXToks_primrec.comp (Primrec.pair hq (Primrec.pair (Primrec.nat_add.comp hp (Primrec.const 14))
      (Primrec.fst.comp (cupA_primrec.comp hl))))
  exact Primrec.and.comp (hasRow_primrec.comp hl hX) (rowsTyped_primrec.comp (Primrec.pair hl (Primrec.pair hX
    (pr_cons cA (pr_cons cA (pr_cons cA (pr_cons cA pr_nil)))))))

/-- The test that, for every `k` below the palette count, the palette row is present and typed by
    the palette codes is primitive recursive. -/
theorem ordTypedAux_pal : Primrec fun x : XT =>
    (List.range x.2.1).all (fun k => hasRow x.2.2.2 [(0, x.2.1 + k, 0)] &&
      rowsTyped x.2.2.2 [(0, x.2.1 + k, 0)] (palCodes x.2.2.2 k)) := by
  have hp : Primrec fun x : XT => x.2.1 := Primrec.fst.comp Primrec.snd
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun z : XT × ℕ => ([(0, z.1.2.1 + z.2, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) (Primrec.nat_add.comp (hp.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)) pr_nil
  exact primrec_all (Primrec.list_range.comp hp) (Primrec.and.comp (hasRow_primrec.comp (hl.comp Primrec.fst) hk)
    (rowsTyped_primrec.comp (Primrec.pair (hl.comp Primrec.fst) (Primrec.pair hk
      (palCodes_primrec.comp (hl.comp Primrec.fst) Primrec.snd))))).to₂

/-- `leafSlots.all` is primitive recursive as a function of the tuple of its arguments. -/
theorem ordTypedAux_joins : Primrec fun x : XT => x.2.2.2.leafSlots.all (fun b =>
    x.2.2.2.leafSlots.all fun d =>
      rowsTyped x.2.2.2 (joinLhs b d) ((leafOf x.2.2.2 b).2.2 ++ (leafOf x.2.2.2 d).2.2)) := by
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec fun z : (XT × ℕ) × ℕ => z.1.1.2.2.2 := hl.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec fun z : (XT × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have hd : Primrec fun z : (XT × ℕ) × ℕ => z.2 := Primrec.snd
  exact primrec_all (leafSlots_primrec.comp hl) (primrec_all (leafSlots_primrec.comp (hl.comp Primrec.fst))
    (rowsTyped_primrec.comp (Primrec.pair hL (Primrec.pair
      (pr_cons (pr_tok (Primrec.const 0) hb (Primrec.const 0)) (pr_cons (pr_tok (Primrec.const 0) hd
        (Primrec.const 0)) (pr_cons (Primrec.const _) pr_nil)))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp (leafOf_primrec.comp hL hb)))
        (Primrec.snd.comp (Primrec.snd.comp (leafOf_primrec.comp hL hd))))))).to₂).to₂

/-- `leafSlots.all` is primitive recursive as a function of the tuple of its arguments. -/
theorem ordTypedAux_bends : Primrec fun x : XT => x.2.2.2.leafSlots.all (fun d =>
    rowsTyped x.2.2.2 (bendLhs (cupA x.2.2.2).2.1 (cupA x.2.2.2).2.2 (cupA x.2.2.2).1 d)
      ([codeA x.2.2.2] ++ (leafOf x.2.2.2 d).2.2 ++ [codeA x.2.2.2])) := by
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec fun z : XT × ℕ => z.1.2.2.2 := hl.comp Primrec.fst
  have hd : Primrec fun z : XT × ℕ => z.2 := Primrec.snd
  have hc := cupA_primrec.comp hL
  have hsc := codeA_primrec.comp hL
  exact primrec_all (leafSlots_primrec.comp hl)
    (rowsTyped_primrec.comp (Primrec.pair hL (Primrec.pair
      (pr_cons (pr_tok (Primrec.const 1) (Primrec.fst.comp (Primrec.snd.comp hc)) (Primrec.const 0))
        (pr_cons (pr_tok (Primrec.const 0) hd (Primrec.const 0))
          (pr_cons (Primrec.const _)
            (pr_cons (pr_tok (Primrec.const 1) (Primrec.snd.comp (Primrec.snd.comp hc)) (Primrec.const 0))
              (pr_cons (Primrec.const _)
                (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp hc) (Primrec.const 0))
                  (pr_cons (Primrec.const _) pr_nil)))))))
      (Primrec.list_append.comp (Primrec.list_append.comp (pr_cons hsc pr_nil)
        (Primrec.snd.comp (Primrec.snd.comp (leafOf_primrec.comp hL hd)))) (pr_cons hsc pr_nil))))).to₂

/-- The function `ordTypedAux` is primitive recursive. -/
theorem ordTypedAux_primrec : Primrec ordTypedAux := by
  have hq : Primrec fun x : XT => x.1 := Primrec.fst
  have hp : Primrec fun x : XT => x.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun x : XT => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec fun x : XT => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have cA := codeA_primrec.comp hl
  have hAA := pr_cons cA (pr_cons cA pr_nil)
  have p1 := Primrec.nat_lt.decide.comp (Primrec.const 0) cA
  have p2 := Primrec.nat_le.decide.comp cA (Primrec.list_length.comp (Primrec.fst.comp hs))
  have p3 := Primrec.eq.decide.comp (lay_tested.comp hl) hAA
  have p6 := Primrec.eq.decide.comp (Primrec.list_length.comp (lay_cups.comp hl)) (Primrec.const 1)
  have p7 : Primrec fun x : XT => x.2.2.2.1.2.2.1.all (fun y => decide (y.2 = (x.1, x.1))) :=
    primrec_all (lay_cups.comp hl) (Primrec.eq.decide.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.pair (hq.comp Primrec.fst) (hq.comp Primrec.fst))).to₂
  have p8 := hasImg_primrec.comp (Primrec.pair hl (Primrec.pair (Primrec.fst.comp (cupA_primrec.comp hl))
    (Primrec.pair (Primrec.const ([] : List ℕ)) hAA)))
  have p9 := hasImg_primrec.comp (Primrec.pair hl (Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hp) (Primrec.const 2)) (Primrec.pair hAA hAA)))
  have p11 := rowsTyped_primrec.comp (Primrec.pair hl (Primrec.pair (Primrec.const [((1, 1, 0) : MTok)])
    (Primrec.const ([] : List ℕ))))
  have p15 := hasRow_primrec.comp hl (Primrec.const [((1, 1, 0) : MTok)])
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        p1 p2) p3) ordTypedAux_leaves) ordTypedAux_images) p6) p7) p8) p9) ordTypedAux_capX) p11)
          ordTypedAux_pal) ordTypedAux_joins) ordTypedAux_bends) p15).of_eq fun x => rfl

end TypedAux

/-- `ordTyped` is computable as a function of the tuple of its arguments. -/
theorem ordTyped_computableAt : Computable fun x : SheetCode × Shape × RowsLayout => ordTypedAt pf x.1 x.2.1 x.2.2 :=
  (ordTypedAux_primrec.to_comp.comp (Computable.pair ((qOf_computableAt pf).comp Computable.fst)
    (Computable.pair (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp ((Prog.ordL_computableAt pf).comp Computable.fst) (Computable.const 8)))
      Computable.snd))).of_eq fun _ => rfl

/-! ### The identities -/

/-- `lactTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem lactTok_primrec : Primrec fun x : ShapeView × List ℕ × ℕ => lactTok x.1 x.2.1 x.2.2 := by
  have term : Primrec₂ fun (x : ShapeView × List ℕ × ℕ) (i : ℕ) =>
      ([(0, x.2.1.getD i 0, 0), (4, 0, 0), (0, vActL x.1 x.2.2 i, 0), (3, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd) (Primrec.const 0))
      (pr_cons (Primrec.const _) (pr_cons (pr_tok (Primrec.const 0) (vActL_primrec.comp (Primrec.pair
        (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
        (Primrec.const 0)) (pr_cons (Primrec.const _) pr_nil)))
  exact sumTerms_primrec.comp (Primrec.list_map (Primrec.list_range.comp (vK.comp Primrec.fst)) term)

/-- `ractTok` is primitive recursive as a function of the tuple of its arguments. -/
theorem ractTok_primrec : Primrec fun x : ShapeView × List ℕ × ℕ => ractTok x.1 x.2.1 x.2.2 := by
  have term : Primrec₂ fun (x : ShapeView × List ℕ × ℕ) (i : ℕ) =>
      ([(0, vActR x.1 x.2.2 i, 0), (0, x.2.1.getD i 0, 0), (4, 0, 0), (3, 0, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) (vActR_primrec.comp (Primrec.pair
        (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
        (Primrec.const 0))
      (pr_cons (pr_tok (Primrec.const 0) ((Primrec.list_getD 0).comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd) (Primrec.const 0))
        (pr_cons (Primrec.const _) (pr_cons (Primrec.const _) pr_nil)))
  exact sumTerms_primrec.comp (Primrec.list_map (Primrec.list_range.comp (vK.comp Primrec.fst)) term)

/-- `luId` is primitive recursive as a function of the tuple of its arguments. -/
theorem luId_primrec : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
    luId x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hv : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hb : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have he : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => lactTok x.1 x.2.1 x.2.2.2.1 :=
    (lactTok_primrec.comp (Primrec.pair hv (Primrec.pair hb hc))).of_eq fun _ => rfl
  have hP : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => projTok x.1 0 x.2.2.2.1 :=
    (projTok_primrec.comp (Primrec.pair hv (Primrec.pair (Primrec.const 0) hc))).of_eq fun _ => rfl
  have hM : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
      ([(0, x.2.2.1, 0)] ++ [(0, x.2.2.2.2, 0)] ++ [((3, 0, 0) : MTok)] : List MTok) :=
    Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) he (Primrec.const 0)) pr_nil)
      (pr_cons (pr_tok (Primrec.const 0) hj (Primrec.const 0)) pr_nil))
      (Primrec.const [((3, 0, 0) : MTok)])
  have hl : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
      lactTok x.1 x.2.1 x.2.2.2.1 ++ projTok x.1 0 x.2.2.2.1 ++ [((2, 0, 0) : MTok)] ++
        ([(0, x.2.2.1, 0)] ++ [(0, x.2.2.2.2, 0)] ++ [((3, 0, 0) : MTok)]) ++ [((2, 0, 0) : MTok)] :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp hA hP)
      (Primrec.const [((2, 0, 0) : MTok)])) hM) (Primrec.const [((2, 0, 0) : MTok)])
  have hr : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => ([(0, x.2.2.2.2, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hj (Primrec.const 0)) pr_nil
  exact (Primrec.pair hl hr).of_eq fun _ => rfl

/-- `ruId` is primitive recursive as a function of the tuple of its arguments. -/
theorem ruId_primrec : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
    ruId x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hv : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.1 := Primrec.fst
  have hb : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
  have he : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hc : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hj : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hA : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => ractTok x.1 x.2.1 x.2.2.2.1 :=
    (ractTok_primrec.comp (Primrec.pair hv (Primrec.pair hb hc))).of_eq fun _ => rfl
  have hP : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => projTok x.1 x.2.2.2.1 0 :=
    (projTok_primrec.comp (Primrec.pair hv (Primrec.pair hc (Primrec.const 0)))).of_eq fun _ => rfl
  have hM : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
      ([(0, x.2.2.2.2, 0)] ++ [(0, x.2.2.1, 0)] ++ [((3, 0, 0) : MTok)] : List MTok) :=
    Primrec.list_append.comp (Primrec.list_append.comp
      (pr_cons (pr_tok (Primrec.const 0) hj (Primrec.const 0)) pr_nil)
      (pr_cons (pr_tok (Primrec.const 0) he (Primrec.const 0)) pr_nil))
      (Primrec.const [((3, 0, 0) : MTok)])
  have hl : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ =>
      ractTok x.1 x.2.1 x.2.2.2.1 ++ projTok x.1 x.2.2.2.1 0 ++ [((2, 0, 0) : MTok)] ++
        ([(0, x.2.2.2.2, 0)] ++ [(0, x.2.2.1, 0)] ++ [((3, 0, 0) : MTok)]) ++ [((2, 0, 0) : MTok)] :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp hA hP)
      (Primrec.const [((2, 0, 0) : MTok)])) hM) (Primrec.const [((2, 0, 0) : MTok)])
  have hr : Primrec fun x : ShapeView × List ℕ × ℕ × ℕ × ℕ => ([(0, x.2.2.2.2, 0)] : List MTok) :=
    pr_cons (pr_tok (Primrec.const 0) hj (Primrec.const 0)) pr_nil
  exact (Primrec.pair hl hr).of_eq fun _ => rfl

/-- The identities of the decoding as a function of the literal size of a sort, the number of palette slots,
the shape and the layout. -/
def ordIdsAux (x : ℕ × ℕ × Shape × RowsLayout) : Ids :=
  [luId x.2.2.1.view x.2.2.2.1.2.2.2.1 x.2.2.2.1.1 0 x.2.2.2.1.1,
    ruId x.2.2.1.view x.2.2.2.1.2.2.2.1 x.2.2.2.1.1 0 x.2.2.2.1.1] ++
  [luId x.2.2.1.view x.2.2.2.1.2.2.2.1 x.2.2.2.1.1 (codeA x.2.2.2) (jOf x.2.2.2.1.2.2.2.2 (codeA x.2.2.2)),
    ruId x.2.2.1.view x.2.2.2.1.2.2.2.1 x.2.2.2.1.1 (codeA x.2.2.2) (jOf x.2.2.2.1.2.2.2.2 (codeA x.2.2.2)),
    sizeId (jOf x.2.2.2.1.2.2.2.2 (codeA x.2.2.2)) (x.2.2.1.cdim (codeA x.2.2.2)) x.1,
    ([(0, (cupA x.2.2.2).1, 0)], [(0, 12, 0)])] ++
  [sizeId x.2.2.2.1.1 x.2.2.1.kdim 1] ++
  (List.range x.2.2.1.kdim).map (fun i => sizeId (x.2.2.2.1.2.2.2.1.getD i 0) x.2.2.1.kdim 1) ++
  actIds x.2.2.1 0 ++ actIds x.2.2.1 (codeA x.2.2.2) ++
  x.2.2.2.2.1.map (fun y => colId y.1 1) ++
  [sizeId (2 * x.2.1) (x.1 * x.1) x.1, sizeId (2 * x.2.1 + 1) 1 1, sizeId (2 * x.2.1 + 2) (x.1 * x.1) (x.1 * x.1),
    jIsoId x.1 (2 * x.2.1), projId (2 * x.2.1)] ++
  (List.range x.2.1).flatMap (fun k =>
    [sizeId (x.2.1 + k) (x.1 ^ (encCodes 0 (palSorts k)).length) 1, encId x.1 (2 * x.2.1) (x.2.1 + k) k])

/-- The identities of an ordinary certificate are their auxiliary form at the parameters of the
    code. -/
theorem ordIds_eqAt (c : SheetCode) (s : Shape) (lay : RowsLayout) :
    ordIdsAt pf c s lay = ordIdsAux (qOfAt pf c, 2 * (ordLAt pf c + 8), s, lay) := rfl

/-- The function `ordIdsAux` is primitive recursive. -/
theorem ordIdsAux_primrec : Primrec ordIdsAux := by
  have hq : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => x.1 := Primrec.fst
  have hp : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => x.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hv := view_primrec.comp hs
  have hb := lay_basis.comp hl
  have he := lay_eta.comp hl
  have hL := lay_enc.comp hl
  have hk := Shape.kdim_primrec.comp hs
  have cA := codeA_primrec.comp hl
  have hj := jOf_primrec.comp hL cA
  have hJ := Primrec.nat_mul.comp (Primrec.const 2) hp
  have hqq := Primrec.nat_mul.comp hq hq
  have p1 := luId_primrec.comp (Primrec.pair hv (Primrec.pair hb (Primrec.pair he (Primrec.pair
    (Primrec.const 0) he))))
  have p2 := ruId_primrec.comp (Primrec.pair hv (Primrec.pair hb (Primrec.pair he (Primrec.pair
    (Primrec.const 0) he))))
  have hargs := Primrec.pair hv (Primrec.pair hb (Primrec.pair he (Primrec.pair cA hj)))
  have p3 := luId_primrec.comp hargs
  have p4 := ruId_primrec.comp hargs
  have p5 := sizeId_primrec.comp (Primrec.pair hj (Primrec.pair (Shape.cdim_primrec.comp hs cA) hq))
  have p6 : Primrec fun x : ℕ × ℕ × Shape × RowsLayout =>
      (([(0, (cupA x.2.2.2).1, 0)], [(0, 12, 0)]) : List MTok × List MTok) :=
    Primrec.pair (pr_cons (pr_tok (Primrec.const 0) (Primrec.fst.comp (cupA_primrec.comp hl)) (Primrec.const 0))
      pr_nil) (Primrec.const [((0, 12, 0) : MTok)])
  have p7 := sizeId_primrec.comp (Primrec.pair he (Primrec.pair hk (Primrec.const 1)))
  have p8 : Primrec fun x : ℕ × ℕ × Shape × RowsLayout =>
      (List.range x.2.2.1.kdim).map (fun i => sizeId (x.2.2.2.1.2.2.2.1.getD i 0) x.2.2.1.kdim 1) :=
    Primrec.list_map (Primrec.list_range.comp hk) (sizeId_primrec.comp (Primrec.pair
      ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd)
      (Primrec.pair (hk.comp Primrec.fst) (Primrec.const 1)))).to₂
  have p9 := actIds_primrec.comp hs (Primrec.const 0)
  have p10 := actIds_primrec.comp hs cA
  have p11 : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => x.2.2.2.2.1.map (fun y => colId y.1 1) :=
    Primrec.list_map (lay_leaves.comp hl) (colId_primrec.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.const 1)).to₂
  have p12 := sizeId_primrec.comp (Primrec.pair hJ (Primrec.pair hqq hq))
  have p13 := sizeId_primrec.comp (Primrec.pair (Primrec.nat_add.comp hJ (Primrec.const 1))
    (Primrec.pair (Primrec.const 1) (Primrec.const 1)))
  have p14 := sizeId_primrec.comp (Primrec.pair (Primrec.nat_add.comp hJ (Primrec.const 2))
    (Primrec.pair hqq hqq))
  have p15 := jIsoId_primrec.comp hq hJ
  have p16 := projId_primrec.comp hJ
  have p17 : Primrec fun x : ℕ × ℕ × Shape × RowsLayout => (List.range x.2.1).flatMap (fun k =>
      [sizeId (x.2.1 + k) (x.1 ^ (encCodes 0 (palSorts k)).length) 1, encId x.1 (2 * x.2.1) (x.2.1 + k) k]) :=
    Primrec.list_flatMap (Primrec.list_range.comp hp)
      (pr_cons (sizeId_primrec.comp (Primrec.pair (Primrec.nat_add.comp (hp.comp Primrec.fst) Primrec.snd)
        (Primrec.pair (natPow_primrec.comp (hq.comp Primrec.fst) (Primrec.list_length.comp
          (encCodes_primrec.comp (Primrec.const 0) (palSorts_primrec.comp Primrec.snd)))) (Primrec.const 1))))
        (pr_cons (encId_primrec.comp (Primrec.pair (hq.comp Primrec.fst) (Primrec.pair (hJ.comp Primrec.fst)
          (Primrec.pair (Primrec.nat_add.comp (hp.comp Primrec.fst) Primrec.snd) Primrec.snd)))) pr_nil)).to₂
  have a1 := Primrec.list_append.comp (pr_cons p1 (pr_cons p2 pr_nil))
    (pr_cons p3 (pr_cons p4 (pr_cons p5 (pr_cons p6 pr_nil))))
  have a2 := Primrec.list_append.comp a1 (pr_cons p7 pr_nil)
  have a3 := Primrec.list_append.comp a2 p8
  have a4 := Primrec.list_append.comp a3 p9
  have a5 := Primrec.list_append.comp a4 p10
  have a6 := Primrec.list_append.comp a5 p11
  have a7 := Primrec.list_append.comp a6
    (pr_cons p12 (pr_cons p13 (pr_cons p14 (pr_cons p15 (pr_cons p16 pr_nil)))))
  have a8 := Primrec.list_append.comp a7 p17
  exact a8.of_eq fun _ => rfl

/-- **The further identities of the ordinary branch are computable.** -/
theorem ordMore_computableAt : Computable fun x : SheetCode × Shape × RowsLayout => ordMoreAt pf x.1 x.2.1 x.2.2 := by
  have hI : Computable fun x : SheetCode × Shape × RowsLayout => ordIdsAt pf x.1 x.2.1 x.2.2 :=
    (ordIdsAux_primrec.to_comp.comp (Computable.pair ((qOf_computableAt pf).comp Computable.fst)
      (Computable.pair (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Primrec.nat_add.to_comp.comp ((Prog.ordL_computableAt pf).comp Computable.fst) (Computable.const 8)))
        Computable.snd))).of_eq fun _ => rfl
  refine (Computable.cond (ordTyped_computableAt pf) hI
    (Computable.const ([([(1, 1, 0)], zero1)] : Ids))).of_eq fun x => ?_
  unfold ordMoreAt
  cases (ordTypedAt pf) x.1 x.2.1 x.2.2 <;> rfl

/-- `ordMore_computableAt` at the period of the procedure. -/
theorem ordMore_computable : Computable fun x : SheetCode × Shape × RowsLayout => ordMore x.1 x.2.1 x.2.2 :=
  ordMore_computableAt codePeriod

end SymPlGH.Decision.Compile.Bal.OrdPal
