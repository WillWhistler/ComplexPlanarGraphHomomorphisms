module

public import SymPlGH.Decision.Compile.Bal.Graded.MemFormulas
public import SymPlGH.Decision.Compile.Bal.ProgFam2

/-!
# The codes of the formulas of the memberships are computable

The formulas of a membership (`Shape.memOneF`) restated on data, through the encoding blocks on data
(`Prog.sencTT`, `Prog.senc_canonG_tok`), as for the context tests (`Shape.ctxT`): `Shape.memT`, `Shape.memT_eq`.
A program computes their codes from the shape and the membership (`Prog.memFC_computable`), and so the codes of
the formulas of the requests of a grading part are computable (`tableF_code_computable`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Compile SymPlGH.Decision.Run SymPlGH.Decision.RealTest
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Spaces CategoryTheory

namespace Shape

variable (s : Shape)

/-- The test of a membership at two encoding blocks on data. -/
def memOneT (l₁ l₂ : List ℕ) (S : SM) (p p' : Prog.TB) : RFormula :=
  s.lmemT s.mvar p.1 p.2.1 p'.1 p'.2.1
    (s.scomp (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁))
      (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1))
      (s.scomp ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁)) ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₂))
        (s.rl (s.odec p'.1) ++ s.sl (s.canonS p'.2.1)) p'.2.2
        (s.swl s.mvar (s.rl (s.odec 0) ++ [0]) (s.gl' (s.canonG l₁)) (s.gl' (s.canonG l₂)) S))
      (s.sadj ((s.rl (s.odec 0) ++ [0]) ++ s.gl' (s.canonG l₁)) (s.rl (s.odec p.1) ++ s.sl (s.canonS p.2.1)) p.2.2))

/-- The formulas of a membership on data. -/
def memT (m : TM) : List RFormula :=
  match mres (sOps s.mvar) s.rows s.cols m.2.2 with
  | some S => (Prog.sencTT s m.1 [(0, [0], [])]).flatMap fun p =>
      (Prog.sencTT s m.2.1 [(0, [0], [])]).map fun p' => s.memOneT m.1 m.2.1 S.2.2 p p'
  | none => [.ff]

theorem memT_eq (m : TM) : s.memT m = s.memOneF s.mvar m := by
  unfold memT memOneF
  rcases mres (sOps s.mvar) s.rows s.cols m.2.2 with _ | S
  · rfl
  · dsimp only
    have e₁ : s.senc s.mvar (s.canonG m.1) none .empty = (Prog.sencTT s m.1 [(0, [0], [])]).map (Prog.decB s) :=
      Prog.senc_canonG_tok s m.1 0
    have e₂ : s.senc s.mvar (s.canonG m.2.1) none .empty =
        (Prog.sencTT s m.2.1 [(0, [0], [])]).map (Prog.decB s) :=
      Prog.senc_canonG_tok s m.2.1 0
    rw [e₁, e₂, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun p' _ => ?_
    rw [Function.comp_apply, memOneT, lmemT_eq]
    try rfl

end Shape

namespace Prog

open SymPlGH.Algorithm.Language Expr SymPlGH.Decision.RealTest.Prog
open SymPlGH.Decision.Run.Prog SymPlGH.Decision.Compile.Prog

/-- The arguments of one test of a membership: the shape, the two letter lists, the reading and two blocks. -/
abbrev memArgT : Ty := .prod shapeT (.prod (.list .nat) (.prod (.list .nat) (.prod smT (.prod tbT tbT))))

/-- The code of `Shape.memOneT`. -/
def memOneP : Expr [memArgT] (.list tokenT) :=
  let S := fst v0
  let l₁ := fst (snd v0)
  let l₂ := fst (snd (snd v0))
  let Sm := fst (snd (snd (snd v0)))
  let p := fst (snd (snd (snd (snd v0))))
  let p' := snd (snd (snd (snd (snd v0))))
  let lN := append (rlNE S (.const 0)) (ln1 (.const 0))
  let lX := glCE S l₁
  let lY := glCE S l₂
  lmemE S (fst p) (fst (snd p)) (fst p') (fst (snd p'))
    (scompE S (blkLE S (fst p) (fst (snd p))) (append lN lX) (blkLE S (fst p') (fst (snd p')))
      (scompE S (append lN lX) (append lN lY) (blkLE S (fst p') (fst (snd p'))) (snd (snd p'))
        (swlE S lN lX lY Sm))
      (sadjE S (append lN lX) (blkLE S (fst p) (fst (snd p))) (snd (snd p))))

set_option maxHeartbeats 2000000 in
theorem memOneC_computable : TComputable memArgT (.list tokenT)
    fun x => (Shape.memOneT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2).code :=
  tcomp_of memOneP rfl _ fun x => by simp [memOneP, Shape.memOneT]

/-- Memberships as a type of the language. -/
abbrev tmT : Ty := .prod (.list .nat) (.prod (.list .nat) (.list mtokT))

/-- The codes of `Shape.memT`. -/
def memFP : Expr [.prod shapeT tmT] famT :=
  .optCase (mresE (fst v0) (snd (snd (snd v0)))) (cons (.const RFormula.ff.code) nil)
    (flatMap (sencE (fst v1) (fst (snd v1)) (cons (.pair (.const 0) (.pair (ln1 (.const 0)) nil)) nil))
      (map (sencE (fst v2) (fst (snd (snd v2))) (cons (.pair (.const 0) (.pair (ln1 (.const 0)) nil)) nil))
        (.comp (σ := memArgT) (τ := .list tokenT) _ memOneC_computable
          (.pair (fst v3) (.pair (fst (snd v3)) (.pair (fst (snd (snd v3))) (.pair (snd (snd v2))
            (.pair v1 v0))))))))

set_option maxHeartbeats 2000000 in
theorem eval_memFP (x : (Ty.prod shapeT tmT).denote) :
    memFP.eval (x, ()) = (Shape.memOneF x.1 (Shape.mvar x.1) x.2).map RFormula.code := by
  rw [← Shape.memT_eq]
  unfold Shape.memT
  rcases h : mres (sOps (Shape.mvar x.1)) (Shape.rows x.1) (Shape.cols x.1) x.2.2.2 with _ | S
  · simp [memFP, h]
  · simp [memFP, h, List.map_flatMap, Function.comp_def]

set_option maxHeartbeats 2000000 in
/-- **The codes of the formulas of a membership are computable.** -/
theorem memFC_computable : TComputable (.prod shapeT tmT) famT
    fun x => (Shape.memOneF x.1 (Shape.mvar x.1) x.2).map RFormula.code :=
  tcomp_of memFP rfl _ eval_memFP

/-! ### The generators of the plain calculus -/

/-- The items of `Shape.sharpItems` as a type of the language. -/
abbrev itemT : Ty := .prod (.list .nat) (.prod (.list .nat) .nat)

/-- **Whether an item is listed** among generators with further identities (`Shape.covered`). -/
def coveredB (x : (List (List ℕ × List ℕ × ℕ) × List (List MTok × List MTok)) × (List ℕ × List ℕ × ℕ)) : Bool :=
  x.1.1.any fun e => decide (e.1 = x.2.1) && decide (e.2.1 = x.2.2.1) &&
    (decide (e.2.2 = x.2.2.2) || memE ([(0, e.2.2, 0)], [(0, x.2.2.2, 0)]) x.1.2)

theorem coveredB_primrec : Primrec coveredB := by
  open Primrec in
  have hq : Primrec₂ fun (x : (List (List ℕ × List ℕ × ℕ) × List (List MTok × List MTok)) × (List ℕ × List ℕ × ℕ))
      (e : List ℕ × List ℕ × ℕ) => decide (e.1 = x.2.1) && decide (e.2.1 = x.2.2.1) &&
        (decide (e.2.2 = x.2.2.2) || memE ([(0, e.2.2, 0)], [(0, x.2.2.2, 0)]) x.1.2) := by
    have x : Primrec fun z : ((List (List ℕ × List ℕ × ℕ) × List (List MTok × List MTok)) × (List ℕ × List ℕ × ℕ)) ×
        (List ℕ × List ℕ × ℕ) => z.1 := fst
    have e : Primrec fun z : ((List (List ℕ × List ℕ × ℕ) × List (List MTok × List MTok)) × (List ℕ × List ℕ × ℕ)) ×
        (List ℕ × List ℕ × ℕ) => z.2 := snd
    have tok : ∀ {f : ((List (List ℕ × List ℕ × ℕ) × List (List MTok × List MTok)) × (List ℕ × List ℕ × ℕ)) ×
        (List ℕ × List ℕ × ℕ) → ℕ}, Primrec f →
        Primrec fun z => ([(0, f z, 0)] : List MTok) := fun hf =>
      list_cons.comp (Primrec.pair (const 0) (Primrec.pair hf (const 0))) (const [])
    have h1 := (Primrec.eq.comp (fst.comp e) (fst.comp (snd.comp x))).decide
    have h2 := (Primrec.eq.comp (fst.comp (snd.comp e)) (fst.comp (snd.comp (snd.comp x)))).decide
    have h3 := (Primrec.eq.comp (snd.comp (snd.comp e)) (snd.comp (snd.comp (snd.comp x)))).decide
    have h4 := primrec_memE (Primrec.pair (tok (snd.comp (snd.comp e))) (tok (snd.comp (snd.comp (snd.comp x)))))
      (snd.comp (fst.comp x))
    exact (Primrec.and.comp (Primrec.and.comp h1 h2) (Primrec.or.comp h3 h4)).to₂
  exact primrec_any (Primrec.fst.comp Primrec.fst) hq

/-- The program of `Shape.sharpItems`. -/
def sharpItemsP : Expr [shapeT] (.list itemT) :=
  append (append (append (append
    (flatMap (range (nsymE v0)) (map (range (nsymE v1))
      (.pair (cons (natAdd v1 (.const 1)) (cons (natAdd v0 (.const 1)) nil))
        (.pair (cons (natAdd v0 (.const 1)) (cons (natAdd v1 (.const 1)) nil)) (swapIdxE v2 v1 v0)))))
    (flatMap (range (nsymE v0)) (map (range (nremE v1))
      (.pair (cons (natAdd v1 (.const 1)) (cons (natAdd (natAdd (nsymE v2) v0) (.const 1)) nil))
        (.pair (cons (natAdd (natAdd (nsymE v2) v0) (.const 1)) (cons (natAdd v1 (.const 1)) nil))
          (passIdxE v2 v1 v0))))))
    (flatMap (range (succE (nremE v0))) (flatMap (range (nremE v1)) (map (eblkE v2 v1 v0)
      (.pair (append (rlNE v3 v2) (cons (natAdd (natAdd (nsymE v3) v1) (.const 1)) nil))
        (.pair (blkLE v3 (fst v0) (fst (snd v0))) (snd (snd v0))))))))
    (flatMap (bmapsE v0) (.cond (bokE v1 v0)
      (cons (.pair (blkLE v1 (fst v0) (fst (snd (snd v0)))) (.pair (rlNE v1 (fst (snd v0))) (snd (snd (snd v0)))))
        nil) nil)))
    (map (symGensE v0) (.pair (slTE v1 (fst v0)) (.pair (slTE v1 (fst (snd v0))) (snd (snd v0)))))

set_option maxHeartbeats 2000000 in
theorem eval_sharpItemsP (s : Shape) : sharpItemsP.eval (s, ()) = s.sharpItems := by
  simp [sharpItemsP, Shape.sharpItems, Shape.rl, apply_ite]

theorem sharpItems_computable : TComputable shapeT (.list itemT) Shape.sharpItems :=
  tcomp_of sharpItemsP rfl _ eval_sharpItemsP

/-- The program of `Shape.plainGensListed`. -/
def plainGensP : Expr [shapeT] .bool :=
  all (.comp (σ := shapeT) (τ := .list itemT) _ sharpItems_computable v0)
    (.prim (σ := .prod (.prod (.list genT) (.list extraT)) itemT) (τ := .bool) coveredB coveredB_primrec
      (.pair (.pair (catGensE v1) (extraE v1)) v0))

theorem eval_plainGensP (s : Shape) : plainGensP.eval (s, ()) = s.plainGensListed := by
  simp [plainGensP, Shape.plainGensListed, Shape.covered, coveredB]
  try rfl

/-- **Whether the generators of the plain calculus are listed is computable.** -/
theorem plainGensListed_computable : TComputable shapeT .bool Shape.plainGensListed :=
  tcomp_of plainGensP rfl _ eval_plainGensP

end Prog

/-- **The codes of the formulas of the requests of a grading part are computable.** -/
theorem tableF_code_computable : Computable fun x : Shape × GPart => (x.1.tableF x.1.mvar x.2).map RFormula.code := by
  have hm : Computable fun x : Shape × TM => (x.1.memOneF x.1.mvar x.2).map RFormula.code := Prog.memFC_computable
  have hu : Computable fun y : (Shape × GPart) × MemC => (y.1.1, unpackRequest y.2) :=
    Computable.pair (Computable.fst.comp Computable.fst) (unpackRequest_primrec.to_comp.comp Computable.snd)
  have hf : Computable fun x : Shape × GPart => x.2.mems.flatMap fun p =>
      (x.1.memOneF x.1.mvar (unpackRequest p)).map RFormula.code :=
    comp_flatMap (GPart.mems_primrec.to_comp.comp Computable.snd) (hm.comp hu).to₂
  refine hf.of_eq fun x => ?_
  simp only [Shape.tableF, List.map_flatMap]

end SymPlGH.Decision.Compile.Bal
