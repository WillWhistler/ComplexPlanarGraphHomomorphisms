module

public import SymPlGH.Decision.Compile.Bal.Graded.DecSpan
public import SymPlGH.Decision.Compile.Bal.Graded.NormTokComp

/-!
# The decoding entries are computable

Theorem 45.2 with Section 44. The forms
of the maps before and after the tested block (`decPre`, `decPost`) are primitive recursive, and the decoding entries
of a column word and a tested word (`decEntsAt`, `decEnts`) are computable functions of the shape, the grading part,
the basis, the two code lists and the two slots (`decEnts_computable`): they list the blocks of the encodings of the
summands (`encBlocks`, computable) at all pairs of end indices and of paths.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Primrec

section Comp

variable {α : Type} [Primcodable α]

/-- `KT` is primitive recursive in its arguments. -/
theorem c_KT {m n : α → ℕ} {F : α → List MTok} (hm : Primrec m) (hn : Primrec n) (hF : Primrec F) :
    Primrec fun a => KT (m a) (n a) (F a) :=
  list_append.comp (list_append.comp (c_single (pr_tok (const 1) hm (const 0)))
    (list_append.comp (list_append.comp hF (c_single (pr_tok (const 1) hn (const 0))))
      (const [((3 : ℕ), (0 : ℕ), (0 : ℕ))]))) (const [((3 : ℕ), (0 : ℕ), (0 : ℕ))])

variable {V : α → LTab} (hV : Primrec V)
include hV

/-- `ambGT` is primitive recursive in its arguments. -/
theorem c_ambGT {brg : α → List BrgC} {i k : α → ℕ} {lX : α → List ℕ} (hb : Primrec brg) (hi : Primrec i)
    (hk : Primrec k) (hX : Primrec lX) : Primrec fun a => ambGT (V a) (brg a) (i a) (k a) (lX a) := by
  have dCi := c_single (c_dC hb hi)
  have dPi := c_single (c_dPC hb hi)
  have dCk := c_single (c_dC hb hk)
  have dPk := c_single (c_dPC hb hk)
  have ai := c_brgA ((list_getD default).comp hb hi)
  have ak := c_brgA ((list_getD default).comp hb hk)
  unfold ambGT
  exact c_tcomp (c_tadj (c_tlam hV hX)) (c_tcomp (c_twr hV ai hX)
    (c_tcomp (c_twl hV (list_append.comp dCi dPi) (c_tcomp (c_tadj (c_trho hV hX)) (c_twl hV hX ak)))
      (c_tcomp (c_tassoc hV dCi dPi (list_append.comp hX (list_append.comp dCk dPk)))
        (c_tcomp (c_twl hV dCi (c_twl hV dPi (c_tassoc hV hX dCk dPk)))
          (c_twl hV dCi (c_tassoc hV dPi (list_append.comp hX dCk) dPk))))))

/-- `ubT` is primitive recursive in its arguments. -/
theorem c_ubT {h : α → TM} {lB lV lVb : α → List ℕ} {ev : α → TM} (hh : Primrec h) (hB : Primrec lB)
    (hlV : Primrec lV) (hVb : Primrec lVb) (hev : Primrec ev) :
    Primrec fun a => ubT (V a) (h a) (lB a) (lV a) (lVb a) (ev a) := by
  unfold ubT
  exact c_tcomp (c_twr hV hh hlV) (c_tcomp (c_tassoc hV hB (list_append.comp hlV hVb) hlV)
    (c_twl hV hB (c_tcomp (c_tassoc hV hlV hVb hlV) (c_tcomp (c_twl hV hlV hev) (c_trho hV hlV)))))

end Comp

section CompG

variable {α : Type} [Primcodable α] {s : α → Shape} (hs : Primrec s) {g : α → GPart} (hg : Primrec g)
include hs hg

/-- `ltabOf` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_ltab : Primrec fun a => ltabOf (s a) (g a) := pr_ltabOf.comp hs hg

/-- `decPre` is primitive recursive in its arguments. -/
theorem c_decPre {la : α → List ℕ} {i k : α → ℕ} {p eX : α → List ℕ} {Mt : α → TM × List TM × List ℕ}
    {Sv : α → StrandC} {tu : α → TM} (hla : Primrec la) (hi : Primrec i) (hk : Primrec k) (hp : Primrec p)
    (heX : Primrec eX) (hM : Primrec Mt) (hS : Primrec Sv) (htu : Primrec tu) :
    Primrec fun a => decPre (s a) (g a) (la a) (i a) (k a) (p a) (eX a) (Mt a) (Sv a) (tu a) := by
  have V := c_ltab hs hg
  have lets := GPart.lets_primrec.comp hg
  have fac := GPart.fac_primrec.comp hg
  have ans := GPart.ans_primrec.comp hg
  have brg := GPart.brg_primrec.comp hg
  have lA := c_noL V lets fac ans heX
  have dCi := c_single (c_dC brg hi)
  have dPk := c_single (c_dPC brg hk)
  unfold decPre
  exact c_tcomp (c_phiWC V hla) (c_tcomp (c_ambGT V brg hi hk (c_rlC (c_fltC hla)))
    (c_tcomp (c_twl V dCi (c_twr V (c_tcomp (c_JT V brg (c_fltC hla) hi hk hp)
      (c_tcomp (c_nmapT V lets fac ans heX) (c_tcomp (c_twl V lA (fst.comp hM))
        (c_tcomp (c_tassoc V lA (snd.comp (snd.comp hM)) (fst.comp hS)) (c_twr V htu (fst.comp hS)))))) dPk))
      (c_twl V dCi (c_tassoc V (fst.comp (snd.comp htu)) (fst.comp hS) dPk))))

/-- `decPost` is primitive recursive in its arguments. -/
theorem c_decPost {lY : α → List ℕ} {i k : α → ℕ} {q eY : α → List ℕ} {Lt : α → TM × List TM × List ℕ}
    {Sv : α → StrandC} {tv : α → TM} (hlY : Primrec lY) (hi : Primrec i) (hk : Primrec k) (hq : Primrec q)
    (heY : Primrec eY) (hL : Primrec Lt) (hS : Primrec Sv) (htv : Primrec tv) :
    Primrec fun a => decPost (s a) (g a) (lY a) (i a) (k a) (q a) (eY a) (Lt a) (Sv a) (tv a) := by
  have V := c_ltab hs hg
  have lets := GPart.lets_primrec.comp hg
  have fac := GPart.fac_primrec.comp hg
  have ans := GPart.ans_primrec.comp hg
  have brg := GPart.brg_primrec.comp hg
  have lB := c_noL V lets fac ans heY
  have dCi := c_single (c_dC brg hi)
  have dPk := c_single (c_dPC brg hk)
  unfold decPost
  exact c_tcomp (c_twl V dCi (c_tassoc V (fst.comp (snd.comp htv)) (fst.comp hS) dPk))
    (c_tcomp (c_twl V dCi (c_twr V (c_tcomp (c_ubT V (c_tadj htv) (list_append.comp lB (snd.comp (snd.comp hL)))
        (fst.comp hS) (fst.comp (snd.comp hS)) (snd.comp (snd.comp (snd.comp hS))))
      (c_tcomp (c_tassoc V lB (snd.comp (snd.comp hL)) (fst.comp hS)) (c_tcomp (c_twl V lB (c_tadj (fst.comp hL)))
        (c_tcomp (c_tadj (c_nmapT V lets fac ans heY)) (c_tadj (c_JT V brg (c_fltC hlY) hi hk hq)))))) dPk))
      (c_tcomp (c_tadj (c_ambGT V brg hi hk (c_rlC (c_fltC hlY)))) (c_tadj (c_phiWC V hlY))))

end CompG

/-! ### The entries -/

/-- The arguments of the entries at two paths: the shape and the grading part, the basis and the two code lists,
the two slots, the two end indices and the two paths. -/
abbrev DecArg := (Shape × GPart) × (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (List ℕ × List ℕ)

namespace DecArg

variable (x : DecArg)

/-- The entries of the input letters along the first path. -/
def eX : List ℕ := pathEnts x.1.2.ans x.1.2.brg (fltC x.2.1.2.1) x.2.2.2.1.1 x.2.2.2.1.2 x.2.2.2.2.1
/-- The entries of the input letters along the second path. -/
def eY : List ℕ := pathEnts x.1.2.ans x.1.2.brg (fltC x.2.1.2.2) x.2.2.2.1.1 x.2.2.2.1.2 x.2.2.2.2.2
/-- The reduction of the first string. -/
def rX : List (ℕ × RuleC) × List LetC := reducePath x.1.2.fac (nsL x.1.2.fac x.1.2.ans x.eX)
/-- The reduction of the second string. -/
def rY : List (ℕ × RuleC) × List LetC := reducePath x.1.2.fac (nsL x.1.2.fac x.1.2.ans x.eY)
/-- The letter table. -/
def V : LTab := ltabOf x.1.1 x.1.2
/-- The complete reduction of the first string. -/
def Mt : TM × List TM × List ℕ :=
  pathT x.V x.1.2.lets x.1.2.wraps x.1.2.rules x.1.2.fac x.rX.1 (nsL x.1.2.fac x.1.2.ans x.eX)
/-- The complete reduction of the second string. -/
def Lt : TM × List TM × List ℕ :=
  pathT x.V x.1.2.lets x.1.2.wraps x.1.2.rules x.1.2.fac x.rY.1 (nsL x.1.2.fac x.1.2.ans x.eY)
/-- The strand of the irreducible string. -/
def Sv : StrandC := strandOf x.V x.1.2.lets x.rX.2
/-- The size of the identity on the left. -/
def m : ℕ := szL x.V.dimC [dC x.1.2.brg x.2.2.2.1.1]
/-- The size of the identity on the right. -/
def n : ℕ := szL x.V.dimC (x.Sv.1 ++ [dPC x.1.2.brg x.2.2.2.1.2])
/-- The summand forms of the source. -/
def TU : List TM := pairsT x.V (noJ x.V x.1.2.lets x.1.2.wraps x.1.2.fac x.1.2.ans x.eX) x.Mt.2.1
/-- The summand forms of the target. -/
def TV : List TM :=
  pairsT x.V (pairsT x.V (noJ x.V x.1.2.lets x.1.2.wraps x.1.2.fac x.1.2.ans x.eY) x.Lt.2.1)
    (pvT x.V x.1.2.lets x.1.2.wraps x.rX.2)

/-- **An entry** at two summand forms and two blocks. -/
def entry (tu tv : TM) (pb qb : BlkD) : DecE :=
  (((pb.1, pb.2.1), (qb.1, qb.2.1)), (x.m, x.n),
    ([(0, x.2.2.1.1, 0)] ++ (decPost x.1.1 x.1.2 x.2.1.2.2 x.2.2.2.1.1 x.2.2.2.1.2 x.2.2.2.2.2 x.eY x.Lt x.Sv tv).2.2 ++
        [(2, 0, 0)] ++ KT x.m x.n (qb.2.2 ++ [(4, 0, 0)]) ++ [(2, 0, 0)],
      KT x.m x.n pb.2.2 ++ ((decPre x.1.1 x.1.2 x.2.1.2.1 x.2.2.2.1.1 x.2.2.2.1.2 x.2.2.2.2.1 x.eX x.Mt x.Sv tu).2.2 ++
        [(0, x.2.2.1.2, 0)] ++ [(2, 0, 0)]) ++ [(2, 0, 0)]))

/-- The decoding entries are the entries at all pairs of tested maps and blocks when the remainder
    codes agree, and none otherwise. -/
theorem decEntsAt_eq : decEntsAt x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2
    x.2.2.2.2.1 x.2.2.2.2.2 =
      if x.rX.2 = x.rY.2 then x.TU.flatMap fun tu => x.TV.flatMap fun tv =>
        (encBlocks x.1.1 x.2.1.1 tu.2.1).flatMap fun pb => (encBlocks x.1.1 x.2.1.1 tv.2.1).map fun qb =>
          x.entry tu tv pb qb
      else [] := rfl

section Comp

variable {α : Type} [Primcodable α] {x : α → DecArg} (hx : Primrec x)
include hx

/-- Taking the component `(x a).1.2` is primitive recursive in `a`. -/
theorem c_sg : Primrec fun a => (x a).1.2 := snd.comp (fst.comp hx)
/-- `V` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_V : Primrec fun a => (x a).V := c_ltab (fst.comp (fst.comp hx)) (c_sg hx)
/-- `eX` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_eX : Primrec fun a => (x a).eX :=
  c_pathEnts (c_V hx) (GPart.lets_primrec.comp (c_sg hx)) (GPart.wraps_primrec.comp (c_sg hx))
    (GPart.rules_primrec.comp (c_sg hx)) (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx))
    (GPart.brg_primrec.comp (c_sg hx)) (c_fltC (fst.comp (snd.comp (fst.comp (snd.comp hx)))))
    (fst.comp (fst.comp (snd.comp (snd.comp (snd.comp hx))))) (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp hx)))))
    (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hx)))))
/-- `eY` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_eY : Primrec fun a => (x a).eY :=
  c_pathEnts (c_V hx) (GPart.lets_primrec.comp (c_sg hx)) (GPart.wraps_primrec.comp (c_sg hx))
    (GPart.rules_primrec.comp (c_sg hx)) (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx))
    (GPart.brg_primrec.comp (c_sg hx)) (c_fltC (snd.comp (snd.comp (fst.comp (snd.comp hx)))))
    (fst.comp (fst.comp (snd.comp (snd.comp (snd.comp hx))))) (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp hx)))))
    (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hx)))))
/-- `rX` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_rX : Primrec fun a => (x a).rX :=
  reducePath_primrec.comp (GPart.fac_primrec.comp (c_sg hx))
    (c_nsL (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx)) (c_eX hx))
/-- `rY` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_rY : Primrec fun a => (x a).rY :=
  reducePath_primrec.comp (GPart.fac_primrec.comp (c_sg hx))
    (c_nsL (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx)) (c_eY hx))

/-- The context tuple of `x a`, made of its table, letters, wraps, rules and factors, is primitive
    recursive in `a`. -/
theorem c_ctx : Primrec fun a => ((x a).V, (x a).1.2.lets, (x a).1.2.wraps, (x a).1.2.rules, (x a).1.2.fac) :=
  Primrec.pair (c_V hx) (Primrec.pair (GPart.lets_primrec.comp (c_sg hx)) (Primrec.pair
    (GPart.wraps_primrec.comp (c_sg hx)) (Primrec.pair (GPart.rules_primrec.comp (c_sg hx))
      (GPart.fac_primrec.comp (c_sg hx)))))

/-- `Mt` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_Mt : Primrec fun a => (x a).Mt := by
  have h := c_pathT (c_ctx hx) (fst.comp (c_rX hx))
    (c_nsL (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx)) (c_eX hx))
  exact h
/-- `Lt` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_Lt : Primrec fun a => (x a).Lt := by
  have h := c_pathT (c_ctx hx) (fst.comp (c_rY hx))
    (c_nsL (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx)) (c_eY hx))
  exact h
/-- `Sv` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_Sv : Primrec fun a => (x a).Sv :=
  c_strandOf (c_V hx) (GPart.lets_primrec.comp (c_sg hx)) (snd.comp (c_rX hx))
/-- `m` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_m : Primrec fun a => (x a).m :=
  pr_sz.comp (c_V hx) (c_single (c_dC (GPart.brg_primrec.comp (c_sg hx))
    (fst.comp (fst.comp (snd.comp (snd.comp (snd.comp hx)))))))
/-- `n` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_n : Primrec fun a => (x a).n :=
  pr_sz.comp (c_V hx) (list_append.comp (fst.comp (c_Sv hx)) (c_single (c_dPC (GPart.brg_primrec.comp (c_sg hx))
    (snd.comp (fst.comp (snd.comp (snd.comp (snd.comp hx))))))))
/-- `TU` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_TU : Primrec fun a => (x a).TU := by
  have h := c_pairsT (c_V hx) (c_noJ (c_V hx) (GPart.lets_primrec.comp (c_sg hx))
    (GPart.wraps_primrec.comp (c_sg hx)) (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx))
      (c_eX hx)) (fst.comp (snd.comp (c_Mt hx)))
  exact h
/-- `TV` is primitive recursive as a function of the tuple of its arguments. -/
theorem c_TV : Primrec fun a => (x a).TV := by
  have h := c_pairsT (c_V hx) (c_pairsT (c_V hx) (c_noJ (c_V hx) (GPart.lets_primrec.comp (c_sg hx))
    (GPart.wraps_primrec.comp (c_sg hx)) (GPart.fac_primrec.comp (c_sg hx)) (GPart.ans_primrec.comp (c_sg hx))
      (c_eY hx)) (fst.comp (snd.comp (c_Lt hx))))
    (c_pvT (c_V hx) (GPart.lets_primrec.comp (c_sg hx)) (GPart.wraps_primrec.comp (c_sg hx)) (snd.comp (c_rX hx)))
  exact h

/-- `entry` is primitive recursive in its arguments. -/
theorem c_entry {tu tv : α → TM} {pb qb : α → BlkD} (htu : Primrec tu) (htv : Primrec tv) (hpb : Primrec pb)
    (hqb : Primrec qb) : Primrec fun a => (x a).entry (tu a) (tv a) (pb a) (qb a) := by
  have hs := fst.comp (fst.comp hx)
  have hg := c_sg hx
  have hla := fst.comp (snd.comp (fst.comp (snd.comp hx)))
  have hlY := snd.comp (snd.comp (fst.comp (snd.comp hx)))
  have hℓ := fst.comp (fst.comp (snd.comp (snd.comp hx)))
  have hr := snd.comp (fst.comp (snd.comp (snd.comp hx)))
  have hi := fst.comp (fst.comp (snd.comp (snd.comp (snd.comp hx))))
  have hk := snd.comp (fst.comp (snd.comp (snd.comp (snd.comp hx))))
  have hp := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hx))))
  have hq := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hx))))
  have post := c_decPost hs hg hlY hi hk hq (c_eY hx) (c_Lt hx) (c_Sv hx) htv
  have pre := c_decPre hs hg hla hi hk hp (c_eX hx) (c_Mt hx) (c_Sv hx) htu
  have hm := c_m hx
  have hn := c_n hx
  have h := Primrec.pair (Primrec.pair (Primrec.pair (fst.comp hpb) (fst.comp (snd.comp hpb)))
      (Primrec.pair (fst.comp hqb) (fst.comp (snd.comp hqb))))
    (Primrec.pair (Primrec.pair hm hn)
      (Primrec.pair
        (list_append.comp (list_append.comp (list_append.comp (list_append.comp
          (c_single (pr_tok (const 0) hℓ (const 0))) (snd.comp (snd.comp post)))
          (const [((2 : ℕ), (0 : ℕ), (0 : ℕ))])) (c_KT hm hn (list_append.comp (snd.comp (snd.comp hqb))
            (const [((4 : ℕ), (0 : ℕ), (0 : ℕ))])))) (const [((2 : ℕ), (0 : ℕ), (0 : ℕ))]))
        (list_append.comp (list_append.comp (c_KT hm hn (snd.comp (snd.comp hpb)))
          (list_append.comp (list_append.comp (snd.comp (snd.comp pre)) (c_single (pr_tok (const 0) hr (const 0))))
            (const [((2 : ℕ), (0 : ℕ), (0 : ℕ))]))) (const [((2 : ℕ), (0 : ℕ), (0 : ℕ))]))))
  exact h

end Comp

end DecArg

namespace DecArg

/-- The entries at two summand forms and a source block, over the target blocks. -/
def entsPB (y : (DecArg × TM) × TM) (pb : BlkD) : List DecE :=
  (encBlocks y.1.1.1.1 y.1.1.2.1.1 y.2.2.1).map fun qb => y.1.1.entry y.1.2 y.2 pb qb

/-- The entries at two summand forms, over the source and the target blocks. -/
def entsTV (y : DecArg × TM) (tv : TM) : List DecE :=
  (encBlocks y.1.1.1 y.1.2.1.1 y.2.2.1).flatMap fun pb => entsPB (y, tv) pb

/-- The entries at a source summand form. -/
def entsTU (x : DecArg) (tu : TM) : List DecE := x.TV.flatMap fun tv => entsTV (x, tu) tv

/-- The decoding entries are the flat map of `entsTU` over the tested maps when the remainder codes
    agree, and none otherwise. -/
theorem decEntsAt_eq' (x : DecArg) : decEntsAt x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2
    x.2.2.2.1.1 x.2.2.2.1.2 x.2.2.2.2.1 x.2.2.2.2.2 = if x.rX.2 = x.rY.2 then x.TU.flatMap (entsTU x) else [] :=
  decEntsAt_eq x

/-- The function `entsPB` is computable. -/
theorem entsPB_computable : Computable₂ entsPB := by
  have hs : Computable fun z : ((DecArg × TM) × TM) × BlkD => z.1.1.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
  have hbas : Computable fun z : ((DecArg × TM) × TM) × BlkD => z.1.1.1.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp
      Computable.fst))))
  have hcs : Computable fun z : ((DecArg × TM) × TM) × BlkD => z.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have heb : Computable fun z : ((DecArg × TM) × TM) × BlkD => encBlocks z.1.1.1.1.1 z.1.1.1.2.1.1 z.1.2.2.1 :=
    (encBlocks_computable.comp (Computable.pair (Computable.pair hs hbas) hcs)).of_eq fun _ => rfl
  have hy : Primrec fun w : (((DecArg × TM) × TM) × BlkD) × BlkD => w.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have htu : Primrec fun w : (((DecArg × TM) × TM) × BlkD) × BlkD => w.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have htv : Primrec fun w : (((DecArg × TM) × TM) × BlkD) × BlkD => w.1.1.2 := snd.comp (fst.comp fst)
  have hpb : Primrec fun w : (((DecArg × TM) × TM) × BlkD) × BlkD => w.1.2 := snd.comp fst
  have hqb : Primrec fun w : (((DecArg × TM) × TM) × BlkD) × BlkD => w.2 := snd
  have hent : Computable fun w : (((DecArg × TM) × TM) × BlkD) × BlkD =>
      w.1.1.1.1.entry w.1.1.1.2 w.1.1.2 w.1.2 w.2 := (c_entry hy htu htv hpb hqb).to_comp
  have h := comp_map (g := fun (z : ((DecArg × TM) × TM) × BlkD) (qb : BlkD) => z.1.1.1.entry z.1.1.2 z.1.2 z.2 qb)
    heb hent
  exact (show Computable fun p : ((DecArg × TM) × TM) × BlkD => entsPB p.1 p.2 from h.of_eq fun _ => rfl)

/-- The function `entsTV` is computable. -/
theorem entsTV_computable : Computable₂ entsTV := by
  have hs : Computable fun z : (DecArg × TM) × TM => z.1.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
  have hbas : Computable fun z : (DecArg × TM) × TM => z.1.1.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  have hcs : Computable fun z : (DecArg × TM) × TM => z.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have heb : Computable fun z : (DecArg × TM) × TM => encBlocks z.1.1.1.1 z.1.1.2.1.1 z.1.2.2.1 :=
    (encBlocks_computable.comp (Computable.pair (Computable.pair hs hbas) hcs)).of_eq fun _ => rfl
  have h := comp_flatMap heb entsPB_computable
  exact (show Computable fun p : (DecArg × TM) × TM => entsTV p.1 p.2 from h.of_eq fun _ => rfl)

/-- The function `entsTU` is computable. -/
theorem entsTU_computable : Computable₂ entsTU := by
  have hTV : Computable fun z : DecArg × TM => z.1.TV := (c_TV (fst : Primrec fun z : DecArg × TM => z.1)).to_comp
  have h := comp_flatMap hTV entsTV_computable
  exact (show Computable fun p : DecArg × TM => entsTU p.1 p.2 from h.of_eq fun _ => rfl)

end DecArg

/-- **The decoding entries at two paths are computable.** -/
theorem decEntsAt_computable : Computable fun x : DecArg =>
    decEntsAt x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1.1 x.2.2.2.1.2
      x.2.2.2.2.1 x.2.2.2.2.2 := by
  have hx : Primrec fun x : DecArg => x := Primrec.id
  have hTU : Computable fun x : DecArg => x.TU := (DecArg.c_TU hx).to_comp
  have hall : Computable fun x : DecArg => x.TU.flatMap (DecArg.entsTU x) :=
    (comp_flatMap hTU DecArg.entsTU_computable).of_eq fun _ => rfl
  have hrX : Primrec fun x : DecArg => x.rX.2 := snd.comp (DecArg.c_rX hx)
  have hrY : Primrec fun x : DecArg => x.rY.2 := snd.comp (DecArg.c_rY hx)
  have hc : Computable fun x : DecArg => decide (x.rX.2 = x.rY.2) :=
    (Primrec.eq.decide.comp hrX hrY).to_comp.of_eq fun _ => rfl
  have h := Computable.cond hc hall (Computable.const ([] : List DecE))
  exact h.of_eq fun x => (Bool.cond_decide _ _ _).trans (DecArg.decEntsAt_eq' x).symm

/-- The arguments of the entries: the shape and the grading part, the basis and the two code lists, and the two
slots. -/
abbrev DecArgs := (Shape × GPart) × (List ℕ × List ℕ × List ℕ) × (ℕ × ℕ)

namespace DecArgs

/-- The entries at two end indices and two paths. -/
def atQ (y : ((DecArgs × ℕ) × ℕ) × List ℕ) (q : List ℕ) : List DecE :=
  decEntsAt y.1.1.1.1.1 y.1.1.1.1.2 y.1.1.1.2.1.1 y.1.1.1.2.1.2.1 y.1.1.1.2.1.2.2 y.1.1.1.2.2.1 y.1.1.1.2.2.2
    y.1.1.2 y.1.2 y.2 q

/-- The entries at two end indices and a first path, over the second paths. -/
def atP (y : (DecArgs × ℕ) × ℕ) (p : List ℕ) : List DecE :=
  (allPaths y.1.1.1.2.brg.length (fltC y.1.1.2.1.2.2).length).flatMap (atQ (y, p))

/-- The entries at two end indices, over the paths. -/
def atK (y : DecArgs × ℕ) (k : ℕ) : List DecE :=
  (allPaths y.1.1.2.brg.length (fltC y.1.2.1.2.1).length).flatMap (atP (y, k))

/-- The entries at a first end index. -/
def atI (x : DecArgs) (i : ℕ) : List DecE := (List.range x.1.2.brg.length).flatMap (atK (x, i))

/-- The function `atQ` is computable. -/
theorem atQ_computable : Computable₂ atQ := by
  have hA : Primrec fun w : (((DecArgs × ℕ) × ℕ) × List ℕ) × List ℕ =>
      ((w.1.1.1.1.1, w.1.1.1.1.2.1, w.1.1.1.1.2.2, (w.1.1.1.2, w.1.1.2), (w.1.2, w.2)) : DecArg) :=
    Primrec.pair (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (Primrec.pair
      (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) (Primrec.pair
        (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) (Primrec.pair
          (Primrec.pair (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)))
          (Primrec.pair (snd.comp fst) snd))))
  have h := decEntsAt_computable.comp hA.to_comp
  exact (show Computable fun w : (((DecArgs × ℕ) × ℕ) × List ℕ) × List ℕ => atQ w.1 w.2 from
    h.of_eq fun _ => rfl)

/-- The function `atP` is computable. -/
theorem atP_computable : Computable₂ atP := by
  have hl : Computable fun z : ((DecArgs × ℕ) × ℕ) × List ℕ =>
      allPaths z.1.1.1.1.2.brg.length (fltC z.1.1.1.2.1.2.2).length :=
    (c_allPaths (list_length.comp (GPart.brg_primrec.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))))
      (list_length.comp (c_fltC (snd.comp (snd.comp (fst.comp (snd.comp (fst.comp (fst.comp fst))))))))).to_comp
  have h := comp_flatMap hl atQ_computable
  exact (show Computable fun z : ((DecArgs × ℕ) × ℕ) × List ℕ => atP z.1 z.2 from h.of_eq fun _ => rfl)

/-- The function `atK` is computable. -/
theorem atK_computable : Computable₂ atK := by
  have hl : Computable fun z : (DecArgs × ℕ) × ℕ =>
      allPaths z.1.1.1.2.brg.length (fltC z.1.1.2.1.2.1).length :=
    (c_allPaths (list_length.comp (GPart.brg_primrec.comp (snd.comp (fst.comp (fst.comp fst)))))
      (list_length.comp (c_fltC (fst.comp (snd.comp (fst.comp (snd.comp (fst.comp fst)))))))).to_comp
  have h := comp_flatMap hl atP_computable
  exact (show Computable fun z : (DecArgs × ℕ) × ℕ => atK z.1 z.2 from h.of_eq fun _ => rfl)

/-- The function `atI` is computable. -/
theorem atI_computable : Computable₂ atI := by
  have hl : Computable fun z : DecArgs × ℕ => List.range z.1.1.2.brg.length :=
    (list_range.comp (list_length.comp (GPart.brg_primrec.comp (snd.comp (fst.comp fst))))).to_comp
  have h := comp_flatMap hl atK_computable
  exact (show Computable fun z : DecArgs × ℕ => atI z.1 z.2 from h.of_eq fun _ => rfl)

end DecArgs

/-- **The decoding entries are computable.** -/
theorem decEnts_computable : Computable fun x : DecArgs =>
    decEnts x.1.1 x.1.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2 := by
  have hl : Computable fun x : DecArgs => List.range x.1.2.brg.length :=
    (list_range.comp (list_length.comp (GPart.brg_primrec.comp (snd.comp fst)))).to_comp
  have h := comp_flatMap hl DecArgs.atI_computable
  exact h.of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal.Graded
