module

public import SymPlGH.Decision.Compile.Bal.RowsSpec

@[expose] public section

attribute [local simp] Function.swap

/-!
# Matrix forms of word maps in a flat reading

Section 43 with the
conventions of a flat reading (`FlatCat`): an object is a list of letter codes (the unit is the code `0`
of the reference), composition `f ≫ g` reads as the product `read g · read f`, adjoints as conjugate
transposes, identities and associators as the balancing projection `fP` of the letter list, tensor
products as Kronecker products cut down by `fP` of the target, and the unitors as the actions of the
basis of the reference on the first and last letter, cut down by `fP`.

A *letter table* (`LTab`) lists the size of the reference, the sizes of the letter codes (code `0` the
reference), the slots of the left and right actions of the basis elements on every code, and the slots of
the literal unit columns `e_i` of the reference. A *typed form* (`TM`) is a source list, a target list and
the matrix expression (`MTok` tokens) of the reading. The constructors below (`tid`, `tcomp`, `ttens`,
`tadj`, `tsmul`, `tlam`, `trho`, `tassoc`) follow the laws of `FlatCat` one by one, so a categorical
expression built from listed maps by them has as tokens its reading in every flat reading whose letter
sizes, actions and listed maps are those of the table.
-/

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal

/-- **A letter table**: the size `k` of the reference, the sizes of the codes, the slots of the left and
right actions of the basis elements on every code, and the slots of the unit columns `e_i`. -/
abbrev LTab := ℕ × List ℕ × List (List ℕ) × List (List ℕ) × List ℕ

/-- A typed form: source letters, target letters, tokens of the reading. -/
abbrev TM := List ℕ × List ℕ × List MTok

namespace LTab

variable (V : LTab)

/-- The dimension component of a flat reading. -/
def kd : ℕ := V.1
/-- The size of a code. -/
def dimC (c : ℕ) : ℕ := V.2.1.getD c 0
/-- The slot of the left action of the basis element `i` on the code `c`. -/
def aL (c i : ℕ) : ℕ := (V.2.2.1.getD c []).getD i 0
/-- The slot of the right action. -/
def aR (c i : ℕ) : ℕ := (V.2.2.2.1.getD c []).getD i 0
/-- The slot of the unit column `e_i`. -/
def eCol (i : ℕ) : ℕ := V.2.2.2.2.getD i 0

/-- The size of a letter list. -/
def sz (l : List ℕ) : ℕ := (l.map V.dimC).prod

/-- The balancing projection at the join of two codes `P_{c,d} = Σ_i R_c(b_i) ⊗ L_d(b_i)`. -/
def projJ (c d : ℕ) : List MTok :=
  sumTerms ((List.range V.kd).map fun i => [(0, V.aR c i, 0), (0, V.aL d i, 0), (3, 0, 0)])

/-- The projection state of one letter: (tokens of `fP`, first letter, size, size after the first letter). -/
def fPNew (c : ℕ) : List MTok × ℕ × ℕ × ℕ := ([(1, V.dimC c, 0)], c, V.dimC c, 1)

/-- One letter in front of a nonempty list, for the projection. -/
def fPCons (c : ℕ) (st : List MTok × ℕ × ℕ × ℕ) : List MTok × ℕ × ℕ × ℕ :=
  (V.projJ c st.2.1 ++ [(1, st.2.2.2, 0), (3, 0, 0), (1, V.dimC c, 0)] ++ st.1 ++ [(3, 0, 0), (2, 0, 0)],
    c, V.dimC c * st.2.2.1, st.2.2.1)

/-- One letter in front of a list, for the projection. -/
def fPStep (c : ℕ) (st : Option (List MTok × ℕ × ℕ × ℕ)) : Option (List MTok × ℕ × ℕ × ℕ) :=
  some (st.elim (V.fPNew c) (V.fPCons c))

/-- **The balancing projection `fP` of a letter list**: `fP_{c d w} = (P_{c,d} ⊗ 1)(1_c ⊗ fP_{d w})`, the
identity on one letter. -/
def fPT (l : List ℕ) : List MTok :=
  (l.foldr V.fPStep none).elim [(1, 1, 0)] fun st => st.1

/-- The identity of a letter list. -/
def tid (X : List ℕ) : TM := (X, X, V.fPT X)

/-- A listed map. -/
def tslot (X Y : List ℕ) (k : ℕ) : TM := (X, Y, [(0, k, 0)])

/-- The tensor product: the Kronecker product cut down by the projection of the target. -/
def ttens (f g : TM) : TM :=
  (f.1 ++ g.1, f.2.1 ++ g.2.1, V.fPT (f.2.1 ++ g.2.1) ++ (f.2.2 ++ g.2.2 ++ [(3, 0, 0)]) ++ [(2, 0, 0)])

/-- The associator (both directions): the projection. -/
def tassoc (X Y Z : List ℕ) : TM := (X ++ Y ++ Z, X ++ Y ++ Z, V.fPT (X ++ Y ++ Z))

/-- The left action of the basis element `i` on the first letter of a list. -/
def lactT (X : List ℕ) (i : ℕ) : List MTok :=
  [(0, V.aL X.headI i, 0), (1, V.sz X.tail, 0), (3, 0, 0)]

/-- The right action of the basis element `i` on the last letter of a list. -/
def ractT (X : List ℕ) (i : ℕ) : List MTok :=
  [(1, V.sz X.reverse.tail.reverse, 0), (0, V.aR X.reverse.headI i, 0), (3, 0, 0)]

/-- **The left unitor** `1 X → X`: `fActL` of the actions on the first letter, cut down by `fP`. -/
def tlam (X : List ℕ) : TM :=
  (0 :: X, X, sumTerms ((List.range V.kd).map fun i =>
      [(0, V.eCol i, 0), (4, 0, 0)] ++ V.lactT X i ++ V.fPT X ++ [(2, 0, 0), (3, 0, 0)]) ++
    V.fPT (0 :: X) ++ [(2, 0, 0)])

/-- **The right unitor** `X 1 → X`: `fActR` of the actions on the last letter, cut down by `fP`. -/
def trho (X : List ℕ) : TM :=
  (X ++ [0], X, sumTerms ((List.range V.kd).map fun i =>
      V.ractT X i ++ V.fPT X ++ [(2, 0, 0), (0, V.eCol i, 0), (4, 0, 0), (3, 0, 0)]) ++
    V.fPT (X ++ [0]) ++ [(2, 0, 0)])

end LTab

/-- Composition `f ≫ g`: the product `read g · read f`. -/
def tcomp (f g : TM) : TM := (f.1, g.2.1, g.2.2 ++ f.2.2 ++ [(2, 0, 0)])

/-- The adjoint. -/
def tadj (f : TM) : TM := (f.2.1, f.1, f.2.2 ++ [(4, 0, 0)])

/-- A scalar slot (a `1 × 1` matrix) times a map. -/
def tsmul (k : ℕ) (f : TM) : TM := (f.1, f.2.1, [(0, k, 0)] ++ f.2.2 ++ [(3, 0, 0)])

/-- The identity (pair of token lists) saying two forms have equal readings. -/
def teq (f g : TM) : List MTok × List MTok := (f.2.2, g.2.2)

namespace LTab

variable (V : LTab)

/-- Whiskering on the left `X ◁ g`. -/
def twl (X : List ℕ) (g : TM) : TM := V.ttens (V.tid X) g
/-- Whiskering on the right `f ▷ Y`. -/
def twr (f : TM) (Y : List ℕ) : TM := V.ttens f (V.tid Y)

end LTab

/-! ### Primitive recursion -/

section Comp

open Primrec

variable {α : Type} [Primcodable α]

/-- Taking the component `.1` of a tuple is primitive recursive. -/
theorem pr_V1 : Primrec fun V : LTab => V.1 := fst
/-- The function `LTab.dimC` is primitive recursive. -/
theorem pr_dimC : Primrec₂ LTab.dimC := (list_getD 0).comp (fst.comp (snd.comp fst)) snd
/-- `aL` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_aL : Primrec fun x : LTab × ℕ × ℕ => x.1.aL x.2.1 x.2.2 :=
  (list_getD 0).comp ((list_getD []).comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp snd)) (snd.comp snd)
/-- `aR` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_aR : Primrec fun x : LTab × ℕ × ℕ => x.1.aR x.2.1 x.2.2 :=
  (list_getD 0).comp ((list_getD []).comp (fst.comp (snd.comp (snd.comp (snd.comp fst)))) (fst.comp snd))
    (snd.comp snd)
/-- The function `LTab.eCol` is primitive recursive. -/
theorem pr_eCol : Primrec₂ LTab.eCol :=
  (list_getD 0).comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))) snd

/-- The product `List.prod` of a list of naturals is primitive recursive. -/
theorem pr_listProd : Primrec (List.prod : List ℕ → ℕ) :=
  (list_foldr Primrec.id (const 1) (nat_mul.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun _ =>
    List.prod_eq_foldr.symm

/-- The function `LTab.sz` is primitive recursive. -/
theorem pr_sz : Primrec₂ LTab.sz :=
  (pr_listProd.comp (list_map snd (pr_dimC.comp (fst.comp fst) snd).to₂)).to₂

/-- `projJ` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_projJ : Primrec fun x : LTab × ℕ × ℕ => x.1.projJ x.2.1 x.2.2 := by
  unfold LTab.projJ
  refine sumTerms_primrec.comp (list_map (list_range.comp (pr_V1.comp fst)) ?_)
  exact (pr_cons (pr_tok (const 0) (pr_aR.comp (Primrec.pair (fst.comp fst) (Primrec.pair
      (fst.comp (snd.comp fst)) snd))) (const 0))
    (pr_cons (pr_tok (const 0) (pr_aL.comp (Primrec.pair (fst.comp fst) (Primrec.pair
      (snd.comp (snd.comp fst)) snd))) (const 0)) (pr_cons (const _) pr_nil))).to₂

/-- The function `LTab.fPNew` is primitive recursive. -/
theorem pr_fPNew : Primrec₂ LTab.fPNew := by
  have dc := pr_dimC
  exact (Primrec.pair (pr_cons (pr_tok (const 1) dc (const 0)) pr_nil)
    (Primrec.pair snd (Primrec.pair dc (const 1)))).to₂

/-- `fPCons` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_fPCons : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.1.fPCons x.2.1 x.2.2 := by
  have V : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.1 := fst
  have c : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.2.1 := fst.comp snd
  have P : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.2.2.1 := fst.comp (snd.comp snd)
  have d : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have n : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have m : Primrec fun x : LTab × ℕ × (List MTok × ℕ × ℕ × ℕ) => x.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have dc := pr_dimC.comp V c
  exact Primrec.pair
      (list_append.comp (list_append.comp (list_append.comp (pr_projJ.comp (Primrec.pair V (Primrec.pair c d)))
        (pr_cons (pr_tok (const 1) m (const 0)) (pr_cons (const _) (pr_cons (pr_tok (const 1) dc (const 0))
          pr_nil)))) P) (const _))
      (Primrec.pair c (Primrec.pair (nat_mul.comp dc n) n))

/-- `fPStep` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_fPStep : Primrec fun x : LTab × ℕ × Option (List MTok × ℕ × ℕ × ℕ) =>
    x.1.fPStep x.2.1 x.2.2 :=
  (option_some.comp (option_casesOn (snd.comp snd) (pr_fPNew.comp fst (fst.comp snd))
    (pr_fPCons.comp (Primrec.pair (fst.comp fst) (Primrec.pair (fst.comp (snd.comp fst)) snd))).to₂)).of_eq
    fun x => by rcases x with ⟨V, c, _ | st⟩ <;> rfl

/-- The function `LTab.fPT` is primitive recursive. -/
theorem pr_fPT : Primrec₂ LTab.fPT := by
  have hf : Primrec fun x : LTab × List ℕ => x.2.foldr x.1.fPStep none :=
    list_foldr snd (const none) (pr_fPStep.comp (Primrec.pair (fst.comp fst) snd)).to₂
  exact (option_casesOn hf (const _) (fst.comp snd).to₂).to₂.of_eq fun V l => by
    simp only [LTab.fPT]; cases l.foldr V.fPStep none <;> rfl

/-- The function `LTab.tid` is primitive recursive. -/
theorem pr_tid : Primrec₂ LTab.tid := (Primrec.pair snd (Primrec.pair snd pr_fPT)).to₂

/-- The function `tcomp` is primitive recursive. -/
theorem pr_tcomp : Primrec₂ tcomp :=
  (Primrec.pair (fst.comp fst) (Primrec.pair (fst.comp (snd.comp snd))
    (list_append.comp (list_append.comp (snd.comp (snd.comp snd)) (snd.comp (snd.comp fst)))
      (const [((2 : ℕ), (0 : ℕ), (0 : ℕ))])))).to₂

/-- The function `tadj` is primitive recursive. -/
theorem pr_tadj : Primrec tadj :=
  Primrec.pair (fst.comp snd) (Primrec.pair fst (list_append.comp (snd.comp snd) (const _)))

/-- The function `tsmul` is primitive recursive. -/
theorem pr_tsmul : Primrec₂ tsmul :=
  (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp snd))
    (list_append.comp (list_append.comp (pr_cons (pr_tok (const 0) fst (const 0)) pr_nil)
      (snd.comp (snd.comp snd))) (const _)))).to₂

/-- The function `teq` is primitive recursive. -/
theorem pr_teq : Primrec₂ teq := (Primrec.pair (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))).to₂

/-- `ttens` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ttens : Primrec fun x : LTab × TM × TM => x.1.ttens x.2.1 x.2.2 := by
  have f : Primrec fun x : LTab × TM × TM => x.2.1 := fst.comp snd
  have g : Primrec fun x : LTab × TM × TM => x.2.2 := snd.comp snd
  have tY := list_append.comp (fst.comp (snd.comp f)) (fst.comp (snd.comp g))
  exact Primrec.pair (list_append.comp (fst.comp f) (fst.comp g)) (Primrec.pair tY
    (list_append.comp (list_append.comp (pr_fPT.comp fst tY)
      (list_append.comp (list_append.comp (snd.comp (snd.comp f)) (snd.comp (snd.comp g))) (const _)))
      (const _)))

/-- `tassoc` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_tassoc : Primrec fun x : LTab × List ℕ × List ℕ × List ℕ => x.1.tassoc x.2.1 x.2.2.1 x.2.2.2 := by
  have l : Primrec fun x : LTab × List ℕ × List ℕ × List ℕ => x.2.1 ++ x.2.2.1 ++ x.2.2.2 :=
    list_append.comp (list_append.comp (fst.comp snd) (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))
  exact Primrec.pair l (Primrec.pair l (pr_fPT.comp fst l))

/-- `twl` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_twl : Primrec fun x : LTab × List ℕ × TM => x.1.twl x.2.1 x.2.2 :=
  pr_ttens.comp (Primrec.pair fst (Primrec.pair (pr_tid.comp fst (fst.comp snd)) (snd.comp snd)))

/-- `twr` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_twr : Primrec fun x : LTab × TM × List ℕ => x.1.twr x.2.1 x.2.2 :=
  pr_ttens.comp (Primrec.pair fst (Primrec.pair (fst.comp snd) (pr_tid.comp fst (snd.comp snd))))

/-- `LTab.tslot` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_tslot : Primrec fun x : List ℕ × List ℕ × ℕ => LTab.tslot x.1 x.2.1 x.2.2 :=
  Primrec.pair fst (Primrec.pair (fst.comp snd) (pr_cons (pr_tok (const 0) (snd.comp snd) (const 0)) pr_nil))

/-- `lactT` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_lactT : Primrec fun x : LTab × List ℕ × ℕ => x.1.lactT x.2.1 x.2.2 :=
  pr_cons (pr_tok (const 0) (pr_aL.comp (Primrec.pair fst (Primrec.pair
      ((list_headI (α := ℕ)).comp (fst.comp snd)) (snd.comp snd)))) (const 0))
    (pr_cons (pr_tok (const 1) (pr_sz.comp fst (list_tail.comp (fst.comp snd))) (const 0))
      (pr_cons (const _) pr_nil))

/-- The last entry of a list is primitive recursive. -/
theorem pr_lastI : Primrec fun l : List ℕ => l.reverse.headI := (list_headI (α := ℕ)).comp list_reverse

/-- Dropping the last entry of a list is primitive recursive. -/
theorem pr_dropLast : Primrec fun l : List ℕ => l.reverse.tail.reverse :=
  list_reverse.comp (list_tail.comp list_reverse)

/-- `ractT` is primitive recursive as a function of the tuple of its arguments. -/
theorem pr_ractT : Primrec fun x : LTab × List ℕ × ℕ => x.1.ractT x.2.1 x.2.2 :=
  pr_cons (pr_tok (const 1) (pr_sz.comp fst (pr_dropLast.comp (fst.comp snd))) (const 0))
    (pr_cons (pr_tok (const 0) (pr_aR.comp (Primrec.pair fst (Primrec.pair
      (pr_lastI.comp (fst.comp snd)) (snd.comp snd)))) (const 0))
      (pr_cons (const _) pr_nil))

/-- The function `LTab.tlam` is primitive recursive. -/
theorem pr_tlam : Primrec₂ LTab.tlam := by
  have V : Primrec fun x : LTab × List ℕ => x.1 := fst
  have X : Primrec fun x : LTab × List ℕ => x.2 := snd
  have term : Primrec₂ fun (x : LTab × List ℕ) (i : ℕ) =>
      [((0 : ℕ), x.1.eCol i, (0 : ℕ)), (4, 0, 0)] ++ x.1.lactT x.2 i ++ x.1.fPT x.2 ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ)), (3, 0, 0)] :=
    (list_append.comp (list_append.comp (list_append.comp
      (pr_cons (pr_tok (const 0) (pr_eCol.comp (fst.comp fst) snd) (const 0)) (pr_cons (const _) pr_nil))
      (pr_lactT.comp (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) snd))))
      (pr_fPT.comp (fst.comp fst) (snd.comp fst))) (const _)).to₂
  exact (Primrec.pair (list_cons.comp (const 0) X) (Primrec.pair X
    (list_append.comp (list_append.comp (sumTerms_primrec.comp (list_map (list_range.comp (pr_V1.comp V)) term))
      (pr_fPT.comp V (list_cons.comp (const 0) X))) (const _)))).to₂

/-- The function `LTab.trho` is primitive recursive. -/
theorem pr_trho : Primrec₂ LTab.trho := by
  have V : Primrec fun x : LTab × List ℕ => x.1 := fst
  have X : Primrec fun x : LTab × List ℕ => x.2 := snd
  have X0 : Primrec fun x : LTab × List ℕ => x.2 ++ [0] := list_append.comp X (const [0])
  have term : Primrec₂ fun (x : LTab × List ℕ) (i : ℕ) =>
      x.1.ractT x.2 i ++ x.1.fPT x.2 ++ [((2 : ℕ), (0 : ℕ), (0 : ℕ)), (0, x.1.eCol i, 0), (4, 0, 0), (3, 0, 0)] :=
    (list_append.comp (list_append.comp
      (pr_ractT.comp (Primrec.pair (fst.comp fst) (Primrec.pair (snd.comp fst) snd)))
      (pr_fPT.comp (fst.comp fst) (snd.comp fst)))
      (pr_cons (const _) (pr_cons (pr_tok (const 0) (pr_eCol.comp (fst.comp fst) snd) (const 0))
        (pr_cons (const _) (pr_cons (const _) pr_nil))))).to₂
  exact (Primrec.pair X0 (Primrec.pair X
    (list_append.comp (list_append.comp (sumTerms_primrec.comp (list_map (list_range.comp (pr_V1.comp V)) term))
      (pr_fPT.comp V X0)) (const _)))).to₂

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
