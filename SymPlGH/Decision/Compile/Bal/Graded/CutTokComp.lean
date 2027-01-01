module

public import SymPlGH.Decision.Compile.Bal.Graded.CutTok
public import SymPlGH.Decision.Compile.Bal.Graded.CheckTest

/-!
# The forms of the cuts are primitive recursive

See Section 44. The forms of the cuts
and blocks of the bridges are primitive recursive functions of the letter table, the bridges, the code lists, the
indices and the paths:

* the joinings (`appLT`) and the readings through the letters (`phiWC`) are recursions on the code list
  (`appLT_rec`, `phiWC_rec`);
* the insertions along a path (`JT`) are a fold over the positions of the path, the index at the position `j`
  being `(i :: p).getD j 0` (`JT_closed`);
* hence the blocks (`tildeT`) are primitive recursive (`c_tildeT`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal Primrec

/-! ### Recursions in closed form -/

/-- The append form unfolds as a recursion on the first list. -/
theorem appLT_rec (V : LTab) (w' : List ℕ) : ∀ w : List ℕ, appLT V w w' =
    List.recOn w (V.tlam (rlC w')) fun c l IH => tcomp (V.tassoc [c] (rlC l) (rlC w')) (V.twl [c] IH)
  | [] => rfl
  | c :: l => by rw [appLT, appLT_rec V w' l]

/-- The word form unfolds as a recursion on the code list. -/
theorem phiWC_rec (V : LTab) : ∀ l : List ℕ, phiWC V l =
    List.recOn l (V.tid [0]) fun c rest IH =>
      List.casesOn rest (phiLeaf V c) fun _ _ => tcomp (V.ttens (phiLeaf V c) IH) (appLT V (fltC [c]) (fltC rest))
  | [] => rfl
  | [_] => rfl
  | c :: c' :: l => by rw [phiWC, phiWC_rec V (c' :: l)]

/-- The index at the position `j` of a path with first index `i` and inner indices `p`. -/
def pathIx (i : ℕ) (p : List ℕ) (j : ℕ) : ℕ := (i :: p).getD j 0

/-- The `0`-th index along a path from `i` is `i`. -/
theorem pathIx_zero (i : ℕ) (p : List ℕ) : pathIx i p 0 = i := rfl

/-- The `(j + 1)`-th index along a path from `i` is the `j`-th index along the rest of the path
    from its first entry. -/
theorem pathIx_succ (i : ℕ) (p : List ℕ) (j : ℕ) : pathIx i p (j + 1) = pathIx (p.headD 0) p.tail j := by
  unfold pathIx
  rw [List.getD_cons_succ]
  cases p with
  | nil => cases j <;> rfl
  | cons x p => rfl

/-- A right fold over `range (n + 1)` applies the function at `0` to the fold over the shifted
    range. -/
theorem foldr_range_succ {β : Type} (f : ℕ → β → β) (n : ℕ) (init : β) :
    (List.range (n + 1)).foldr f init = f 0 ((List.range n).foldr (fun j => f (j + 1)) init) := by
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

/-- **The step of the insertions along a path** at its position `j`. -/
def jtStep (V : LTab) (brg : List BrgC) (w : List ℕ) (i k : ℕ) (p : List ℕ) (j : ℕ) (acc : TM) : TM :=
  tcomp (insT V brg [w.getD j 0] (w.drop (j + 1)) (pathIx i p j) (pathIx i p (j + 1)) k)
    (V.twl (loC brg [w.getD j 0] (pathIx i p j) (pathIx i p (j + 1))) acc)

/-- One more cut step on a word of length at least two continues with the tail of the word and of
    the index list. -/
theorem jtStep_succ (V : LTab) (brg : List BrgC) (c c' : ℕ) (w : List ℕ) (i k : ℕ) (p : List ℕ) (j : ℕ) :
    jtStep V brg (c :: c' :: w) i k p (j + 1) = jtStep V brg (c' :: w) (p.headD 0) k p.tail j := by
  funext acc
  unfold jtStep
  rw [List.getD_cons_succ, List.drop_succ_cons, pathIx_succ i p (j + 1), pathIx_succ i p j]

/-- **All inner insertions along a path in closed form**: a fold over the positions of the path. -/
theorem JT_closed (V : LTab) (brg : List BrgC) (k : ℕ) : ∀ (w : List ℕ) (i : ℕ) (p : List ℕ), w ≠ [] →
    JT V brg w i k p = (List.range (w.length - 1)).foldr (jtStep V brg w i k p)
      (V.tid (loC brg [w.getD (w.length - 1) 0] (pathIx i p (w.length - 1)) k))
  | [], _, _, h => (h rfl).elim
  | [_], _, _, _ => rfl
  | c :: c' :: w, i, p, _ => by
    rw [JT, JT_closed V brg k (c' :: w) (p.headD 0) p.tail (List.cons_ne_nil _ _)]
    have hl : (c :: c' :: w).length - 1 = (c' :: w).length - 1 + 1 := by simp
    have hs : (fun j => jtStep V brg (c :: c' :: w) i k p (j + 1)) =
        jtStep V brg (c' :: w) (p.headD 0) k p.tail := funext fun j => jtStep_succ V brg c c' w i k p j
    rw [hl, foldr_range_succ, hs, List.getD_cons_succ, pathIx_succ i p]
    unfold jtStep
    rw [pathIx_zero, pathIx_succ i p 0, pathIx_zero, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]

/-! ### Primitive recursive forms -/

section Comp

variable {α : Type} [Primcodable α]

/-- `dPC` is primitive recursive in its arguments. -/
theorem c_dPC {brg : α → List BrgC} {i : α → ℕ} (hb : Primrec brg) (hi : Primrec i) :
    Primrec fun a => dPC (brg a) (i a) :=
  snd.comp (fst.comp (snd.comp (snd.comp ((list_getD default).comp hb hi))))

/-- `dC` is primitive recursive in its arguments. -/
theorem c_dC {brg : α → List BrgC} {k : α → ℕ} (hb : Primrec brg) (hk : Primrec k) :
    Primrec fun a => dC (brg a) (k a) :=
  fst.comp (fst.comp (snd.comp (snd.comp ((list_getD default).comp hb hk))))

/-- `rlC` is primitive recursive in its arguments. -/
theorem c_rlC {w : α → List ℕ} (hw : Primrec w) : Primrec fun a => rlC (w a) :=
  list_append.comp hw (const [0])

/-- `loC` is primitive recursive in its arguments. -/
theorem c_loC {brg : α → List BrgC} {w : α → List ℕ} {i k : α → ℕ} (hb : Primrec brg) (hw : Primrec w)
    (hi : Primrec i) (hk : Primrec k) : Primrec fun a => loC (brg a) (w a) (i a) (k a) :=
  list_append.comp (c_single (c_dPC hb hi)) (list_append.comp (c_rlC hw) (c_single (c_dC hb hk)))

/-- `fltC` is primitive recursive in its arguments. -/
theorem c_fltC {l : α → List ℕ} (hl : Primrec l) : Primrec fun a => fltC (l a) := by
  have h : Primrec₂ fun (_ : α) (c : ℕ) => if c = 0 then ([] : List ℕ) else [c] :=
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (const []) (c_single snd)).to₂
  refine (list_flatMap hl h).of_eq fun a => ?_
  unfold fltC
  induction l a with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases hc : c = 0 <;> simp [hc]

/-- `pathIx` is primitive recursive in its arguments. -/
theorem c_pathIx {i : α → ℕ} {p : α → List ℕ} {j : α → ℕ} (hi : Primrec i) (hp : Primrec p) (hj : Primrec j) :
    Primrec fun a => pathIx (i a) (p a) (j a) :=
  (list_getD 0).comp (list_cons.comp hi hp) hj

variable {V : α → LTab} (hV : Primrec V)
include hV

/-- `appLT` is primitive recursive in its arguments. -/
theorem c_appLT {w w' : α → List ℕ} (hw : Primrec w) (hw' : Primrec w') :
    Primrec fun a => appLT (V a) (w a) (w' a) := by
  have hst : Primrec₂ fun (a : α) (x : ℕ × List ℕ × TM) =>
      tcomp ((V a).tassoc [x.1] (rlC x.2.1) (rlC (w' a))) ((V a).twl [x.1] x.2.2) :=
    (c_tcomp (c_tassoc (hV.comp fst) (c_single (fst.comp snd)) (c_rlC (fst.comp (snd.comp snd)))
      (c_rlC (hw'.comp fst))) (c_twl (hV.comp fst) (c_single (fst.comp snd)) (snd.comp (snd.comp snd)))).to₂
  exact (list_rec hw (c_tlam hV (c_rlC hw')) hst).of_eq fun a => (appLT_rec (V a) (w' a) (w a)).symm

/-- `phiLeaf` is primitive recursive in its arguments. -/
theorem c_phiLeaf {c : α → ℕ} (hc : Primrec c) : Primrec fun a => phiLeaf (V a) (c a) := by
  refine (Primrec.ite (Primrec.eq.comp hc (const 0)) (c_tid hV (const [0]))
    (c_tadj (c_trho hV (c_single hc)))).of_eq fun a => ?_
  unfold phiLeaf
  rfl

/-- `phiWC` is primitive recursive in its arguments. -/
theorem c_phiWC {l : α → List ℕ} (hl : Primrec l) : Primrec fun a => phiWC (V a) (l a) := by
  have hnode : Primrec₂ fun (a : α) (x : ℕ × List ℕ × TM) =>
      tcomp ((V a).ttens (phiLeaf (V a) x.1) x.2.2) (appLT (V a) (fltC [x.1]) (fltC x.2.1)) :=
    (c_tcomp (c_ttens (hV.comp fst) (c_phiLeaf (hV.comp fst) (fst.comp snd)) (snd.comp (snd.comp snd)))
      (c_appLT (hV.comp fst) (c_fltC (c_single (fst.comp snd))) (c_fltC (fst.comp (snd.comp snd))))).to₂
  have hst : Primrec₂ fun (a : α) (x : ℕ × List ℕ × TM) =>
      List.casesOn (motive := fun _ => TM) x.2.1 (phiLeaf (V a) x.1) fun _ _ =>
        tcomp ((V a).ttens (phiLeaf (V a) x.1) x.2.2) (appLT (V a) (fltC [x.1]) (fltC x.2.1)) :=
    (list_casesOn (fst.comp (snd.comp snd)) (c_phiLeaf (hV.comp fst) (fst.comp snd))
      (hnode.comp (fst.comp fst) (snd.comp fst)).to₂).to₂
  exact (list_rec hl (c_tid hV (const [0])) hst).of_eq fun a => (phiWC_rec (V a) (l a)).symm

/-- `listcT` is primitive recursive in its arguments. -/
theorem c_listcT {lX lY : α → List ℕ} {f : α → TM} (hX : Primrec lX) (hY : Primrec lY) (hf : Primrec f) :
    Primrec fun a => listcT (V a) (lX a) (lY a) (f a) :=
  c_tcomp (c_tadj (c_phiWC hV hX)) (c_tcomp hf (c_phiWC hV hY))

variable {brg : α → List BrgC} (hb : Primrec brg)
include hb

/-- `insT` is primitive recursive in its arguments. -/
theorem c_insT {w w' : α → List ℕ} {i j k : α → ℕ} (hw : Primrec w) (hw' : Primrec w') (hi : Primrec i)
    (hj : Primrec j) (hk : Primrec k) : Primrec fun a => insT (V a) (brg a) (w a) (w' a) (i a) (j a) (k a) := by
  have dPi := c_single (c_dPC hb hi)
  have dCk := c_single (c_dC hb hk)
  have dCj := c_single (c_dC hb hj)
  have dPj := c_single (c_dPC hb hj)
  have rw1 := c_rlC hw
  have rw2 := c_rlC hw'
  have aj := c_brgA ((list_getD default).comp hb hj)
  unfold insT
  exact c_tcomp (c_twl hV dPi (c_twr hV (c_tadj (c_appLT hV hw hw')) dCk))
    (c_tcomp (c_twl hV dPi (c_tassoc hV rw1 rw2 dCk))
      (c_tcomp (c_tassoc hV dPi rw1 (list_append.comp rw2 dCk))
        (c_tcomp (c_twl hV (list_append.comp dPi rw1)
            (c_tcomp (c_tadj (c_tlam hV (list_append.comp rw2 dCk)))
              (c_tcomp (c_twr hV aj (list_append.comp rw2 dCk))
                (c_tassoc hV dCj dPj (list_append.comp rw2 dCk)))))
          (c_tcomp (c_tassoc hV (list_append.comp dPi rw1) dCj (list_append.comp dPj (list_append.comp rw2 dCk)))
            (c_twr hV (c_tassoc hV dPi rw1 dCj) (list_append.comp dPj (list_append.comp rw2 dCk)))))))

/-- `JT` is primitive recursive in its arguments. -/
theorem c_JT {w : α → List ℕ} {i k : α → ℕ} {p : α → List ℕ} (hw : Primrec w) (hi : Primrec i) (hk : Primrec k)
    (hp : Primrec p) : Primrec fun a => JT (V a) (brg a) (w a) (i a) (k a) (p a) := by
  have hn : Primrec fun a => (w a).length - 1 := nat_sub.comp (list_length.comp hw) (const 1)
  have hst : Primrec₂ fun (a : α) (x : ℕ × TM) => jtStep (V a) (brg a) (w a) (i a) (k a) (p a) x.1 x.2 := by
    have hj : Primrec fun x : α × (ℕ × TM) => x.2.1 := fst.comp snd
    have hwj : Primrec fun x : α × (ℕ × TM) => [(w x.1).getD x.2.1 0] :=
      c_single ((list_getD 0).comp (hw.comp fst) hj)
    have ix0 := c_pathIx (hi.comp fst) (hp.comp fst) hj
    have ix1 := c_pathIx (hi.comp fst) (hp.comp fst) (succ.comp hj)
    exact (c_tcomp (c_insT (hV.comp fst) (hb.comp fst) hwj (list_drop.comp (succ.comp hj) (hw.comp fst)) ix0 ix1
      (hk.comp fst)) (c_twl (hV.comp fst) (c_loC (hb.comp fst) hwj ix0 ix1) (snd.comp snd))).to₂
  have hfold := list_foldr (list_range.comp hn) (c_tid hV (c_loC hb (c_single ((list_getD 0).comp hw hn))
    (c_pathIx hi hp hn) hk)) hst
  refine (Primrec.ite (Primrec.eq.comp hw (const [])) (c_tid hV (c_loC hb (const []) hi hk)) hfold).of_eq
    fun a => ?_
  by_cases h : w a = []
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, JT_closed (V a) (brg a) (k a) (w a) (i a) (p a) h]

/-- `tildeLT` is primitive recursive in its arguments. -/
theorem c_tildeLT {wX wY : α → List ℕ} {i k : α → ℕ} {p q : α → List ℕ} {F : α → TM} (hX : Primrec wX)
    (hY : Primrec wY) (hi : Primrec i) (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hF : Primrec F) :
    Primrec fun a => tildeLT (V a) (brg a) (wX a) (wY a) (i a) (k a) (p a) (q a) (F a) :=
  c_tcomp (c_tadj (c_JT hV hb hX hi hk hp))
    (c_tcomp (c_twl hV (c_single (c_dPC hb hi)) (c_twr hV hF (c_single (c_dC hb hk)))) (c_JT hV hb hY hi hk hq))

/-- `tildeT` is primitive recursive in its arguments. -/
theorem c_tildeT {lX lY : α → List ℕ} {i k : α → ℕ} {p q : α → List ℕ} {f : α → TM} (hX : Primrec lX)
    (hY : Primrec lY) (hi : Primrec i) (hk : Primrec k) (hp : Primrec p) (hq : Primrec q) (hf : Primrec f) :
    Primrec fun a => tildeT (V a) (brg a) (lX a) (lY a) (i a) (k a) (p a) (q a) (f a) :=
  c_tildeLT hV hb (c_fltC hX) (c_fltC hY) hi hk hp hq (c_listcT hV hX hY hf)

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
