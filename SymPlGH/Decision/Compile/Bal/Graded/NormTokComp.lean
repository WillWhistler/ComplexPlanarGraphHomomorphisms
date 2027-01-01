module

public import SymPlGH.Decision.Compile.Bal.Graded.NormTok
public import SymPlGH.Decision.Compile.Bal.Graded.CutTokComp
public import SymPlGH.Decision.Compile.Bal.Graded.StringComp

/-!
# The answer tests of the blocks are primitive recursive

See Section 44. The
forms of the normal shapes of words of input letters (`noL`, `noJ`, `nmapT`, recursions on the word: `noL_rec`,
`noJ_rec`, `nmapT_rec`), the entries of the cut letters along a path (`pathEnts`, a map over the positions:
`pathEnts_closed`), the inner indices of all paths (`allPaths`, a recursion on the length: `allPaths_rec`), the
answer test of a map (`ansTestOf`), the answer tests of the blocks and comparisons (`blockTestsT`, `compTestsT`) and
the coverage of the cut letters (`cutsCovered`) are primitive recursive.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile.Bal Primrec

/-! ### Recursions in closed form -/

section Closed

variable (V : LTab) (lets : List GLetC) (W : List WrapC) (fac : List ℕ) (ans : List AnsC)

/-- The normal letter list of the answer entries unfolds as a recursion on the entry list. -/
theorem noL_rec : ∀ l : List ℕ, noL V lets fac ans l =
    List.recOn l [0] fun e rest IH => List.casesOn rest (entOf ans e).2.2.1.1 fun _ _ =>
      (entOf ans e).2.2.1.1 ++ ((strandOf V lets (entStr fac ans e)).1 ++ (IH ++
        (strandOf V lets (entStr fac ans e)).2.1))
  | [] => rfl
  | [_] => rfl
  | e :: e' :: l => by rw [noL, noL_rec (e' :: l)]

/-- The normal presentation forms of the answer entries unfold as a recursion on the entry list. -/
theorem noJ_rec : ∀ l : List ℕ, noJ V lets W fac ans l =
    List.recOn l [V.tid [0]] fun e rest IH => List.casesOn rest (presJ (entOf ans e).2.2.1) fun _ _ =>
      pairsT V (presJ (entOf ans e).2.2.1) (wrS V lets W (entStr fac ans e) IH)
  | [] => rfl
  | [_] => rfl
  | e :: e' :: l => by first | rw [noJ, noJ_rec (e' :: l)] | (rw [noJ]; dsimp only; rw [noJ_rec (e' :: l)])

/-- The normal map form of the answer entries unfolds as a recursion on the entry list. -/
theorem nmapT_rec : ∀ l : List ℕ, nmapT V lets fac ans l =
    List.recOn l (V.tid [0]) fun e rest IH => List.casesOn rest (ansE V lets fac (entOf ans e)) fun _ _ =>
      tcomp (V.ttens (ansE V lets fac (entOf ans e)) IH)
        (sigmaNT V lets (entOf ans e).2.2.1.1 (noL V lets fac ans rest) (entStr fac ans e) (nsL fac ans rest))
  | [] => rfl
  | [_] => rfl
  | e :: e' :: l => by rw [nmapT, nmapT_rec (e' :: l)]

/-- Mapping over `range (n + 1)` gives the value at `0` followed by the map of the shifted function
    over `range n`. -/
theorem map_range_succ {β : Type} (f : ℕ → β) (n : ℕ) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map fun j => f (j + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  try rfl

/-- The entry of the cut letter at the position `j` of a path of `n` letters. -/
def pathEntAt (brg : List BrgC) (w : List ℕ) (i k : ℕ) (p : List ℕ) (j : ℕ) : ℕ :=
  cutEnt ans (loC brg [w.getD j 0] (pathIx i p j) (if j + 1 = w.length then k else pathIx i p (j + 1)))

/-- **The entries along a path in closed form**: a map over the positions of the path. -/
theorem pathEnts_closed (brg : List BrgC) (k : ℕ) : ∀ (w : List ℕ) (i : ℕ) (p : List ℕ), w ≠ [] →
    pathEnts ans brg w i k p = (List.range w.length).map (pathEntAt ans brg w i k p)
  | [], _, _, h => (h rfl).elim
  | [_], _, _, _ => rfl
  | c :: c' :: w, i, p, _ => by
    rw [pathEnts, pathEnts_closed brg k (c' :: w) (p.headD 0) p.tail (List.cons_ne_nil _ _)]
    have hl : (c :: c' :: w).length = (c' :: w).length + 1 := rfl
    rw [hl, map_range_succ]
    congr 1
    · unfold pathEntAt
      rw [pathIx_zero, ite_eq_right (by simp : ¬(0 + 1 = (c :: c' :: w).length)), pathIx_succ i p 0, pathIx_zero,
        List.getD_cons_zero]
    · refine List.map_congr_left fun j _ => ?_
      unfold pathEntAt
      have hc : (j + 1 + 1 = (c :: c' :: w).length) ↔ (j + 1 = (c' :: w).length) := by simp
      rw [List.getD_cons_succ, pathIx_succ i p (j + 1), pathIx_succ i p j]
      simp only [hc]

/-- The step of the inner indices of all paths: one more letter adds one more inner index. -/
def allPathsStep (nb : ℕ) (m : ℕ) (acc : List (List ℕ)) : List (List ℕ) :=
  if m = 0 then [[]] else (List.range nb).flatMap fun j => acc.map (j :: ·)

/-- The list of all paths of length `n` is the iteration of the path step starting from the empty
    path. -/
theorem allPaths_rec (nb : ℕ) : ∀ n : ℕ,
    allPaths nb n = Nat.rec (motive := fun _ => List (List ℕ)) [[]] (fun m acc => allPathsStep nb m acc) n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [allPaths, allPaths_rec nb (n + 1)]
    rfl

end Closed

/-! ### Primitive recursive forms -/

section Comp

variable {α : Type} [Primcodable α]

/-- `entOf` is primitive recursive in its arguments. -/
theorem c_entOf {ans : α → List AnsC} {e : α → ℕ} (ha : Primrec ans) (he : Primrec e) :
    Primrec fun a => entOf (ans a) (e a) :=
  (list_getD default).comp ha he

/-- `entStr` is primitive recursive in its arguments. -/
theorem c_entStr {fac : α → List ℕ} {ans : α → List AnsC} {e : α → ℕ} (hf : Primrec fac) (ha : Primrec ans)
    (he : Primrec e) : Primrec fun a => entStr (fac a) (ans a) (e a) :=
  pr_ansStr.comp hf (fst.comp (snd.comp (c_entOf ha he)))

/-- `nsL` is primitive recursive in its arguments. -/
theorem c_nsL {fac : α → List ℕ} {ans : α → List AnsC} {es : α → List ℕ} (hf : Primrec fac) (ha : Primrec ans)
    (hes : Primrec es) : Primrec fun a => nsL (fac a) (ans a) (es a) :=
  list_flatMap hes (c_entStr (hf.comp fst) (ha.comp fst) snd).to₂

/-- `cutEnt` is primitive recursive in its arguments. -/
theorem c_cutEnt {ans : α → List AnsC} {l : α → List ℕ} (ha : Primrec ans) (hl : Primrec l) :
    Primrec fun a => cutEnt (ans a) (l a) :=
  list_findIdx ha (Primrec.eq.decide.comp (fst.comp snd) (hl.comp fst)).to₂

/-- `allPaths` is primitive recursive in its arguments. -/
theorem c_allPaths {nb n : α → ℕ} (hnb : Primrec nb) (hn : Primrec n) : Primrec fun a => allPaths (nb a) (n a) := by
  have hst : Primrec₂ fun (b : ℕ) (x : ℕ × List (List ℕ)) => allPathsStep b x.1 x.2 := by
    have h1 : Primrec₂ fun (b : ℕ) (x : ℕ × List (List ℕ)) =>
        (List.range b).flatMap fun j => x.2.map (j :: ·) :=
      (list_flatMap (list_range.comp fst) (list_map (snd.comp (snd.comp fst))
        (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
    exact (Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) (const [[]]) h1).to₂
  have hr := nat_rec (const ([[]] : List (List ℕ))) hst
  exact (hr.comp hnb hn).of_eq fun a => (allPaths_rec (nb a) (n a)).symm

variable {V : α → LTab} (hV : Primrec V) {lets : α → List GLetC} (hl : Primrec lets)
include hV hl

/-- `noL` is primitive recursive in its arguments. -/
theorem c_noL {fac : α → List ℕ} {ans : α → List AnsC} {es : α → List ℕ} (hf : Primrec fac) (ha : Primrec ans)
    (hes : Primrec es) : Primrec fun a => noL (V a) (lets a) (fac a) (ans a) (es a) := by
  have hA : Primrec fun x : α × (ℕ × List ℕ × List ℕ) => (entOf (ans x.1) x.2.1).2.2.1.1 :=
    fst.comp (fst.comp (snd.comp (snd.comp (c_entOf (ha.comp fst) (fst.comp snd)))))
  have hS : Primrec fun x : α × (ℕ × List ℕ × List ℕ) =>
      strandOf (V x.1) (lets x.1) (entStr (fac x.1) (ans x.1) x.2.1) :=
    c_strandOf (hV.comp fst) (hl.comp fst) (c_entStr (hf.comp fst) (ha.comp fst) (fst.comp snd))
  have hnode : Primrec fun x : α × (ℕ × List ℕ × List ℕ) => (entOf (ans x.1) x.2.1).2.2.1.1 ++
      ((strandOf (V x.1) (lets x.1) (entStr (fac x.1) (ans x.1) x.2.1)).1 ++ (x.2.2.2 ++
        (strandOf (V x.1) (lets x.1) (entStr (fac x.1) (ans x.1) x.2.1)).2.1)) :=
    list_append.comp hA (list_append.comp (fst.comp hS) (list_append.comp (snd.comp (snd.comp snd))
      (fst.comp (snd.comp hS))))
  have hst : Primrec₂ fun (a : α) (x : ℕ × List ℕ × List ℕ) =>
      List.casesOn (motive := fun _ => List ℕ) x.2.1 (entOf (ans a) x.1).2.2.1.1 fun _ _ =>
        (entOf (ans a) x.1).2.2.1.1 ++ ((strandOf (V a) (lets a) (entStr (fac a) (ans a) x.1)).1 ++ (x.2.2 ++
          (strandOf (V a) (lets a) (entStr (fac a) (ans a) x.1)).2.1)) :=
    (list_casesOn (fst.comp (snd.comp snd)) hA (hnode.comp fst).to₂).to₂
  exact (list_rec hes (const [0]) hst).of_eq fun a => (noL_rec (V a) (lets a) (fac a) (ans a) (es a)).symm

/-- `noJ` is primitive recursive in its arguments. -/
theorem c_noJ {W : α → List WrapC} {fac : α → List ℕ} {ans : α → List AnsC} {es : α → List ℕ} (hW : Primrec W)
    (hf : Primrec fac) (ha : Primrec ans) (hes : Primrec es) :
    Primrec fun a => noJ (V a) (lets a) (W a) (fac a) (ans a) (es a) := by
  have hP : Primrec fun x : α × (ℕ × List ℕ × List TM) => presJ (entOf (ans x.1) x.2.1).2.2.1 :=
    pr_presJ.comp (fst.comp (snd.comp (snd.comp (c_entOf (ha.comp fst) (fst.comp snd)))))
  have hnode : Primrec fun x : α × (ℕ × List ℕ × List TM) =>
      pairsT (V x.1) (presJ (entOf (ans x.1) x.2.1).2.2.1)
        (wrS (V x.1) (lets x.1) (W x.1) (entStr (fac x.1) (ans x.1) x.2.1) x.2.2.2) :=
    c_pairsT (hV.comp fst) hP (c_wrS (hV.comp fst) (hl.comp fst) (hW.comp fst)
      (c_entStr (hf.comp fst) (ha.comp fst) (fst.comp snd)) (snd.comp (snd.comp snd)))
  have hst : Primrec₂ fun (a : α) (x : ℕ × List ℕ × List TM) =>
      List.casesOn (motive := fun _ => List TM) x.2.1 (presJ (entOf (ans a) x.1).2.2.1) fun _ _ =>
        pairsT (V a) (presJ (entOf (ans a) x.1).2.2.1) (wrS (V a) (lets a) (W a) (entStr (fac a) (ans a) x.1) x.2.2) :=
    (list_casesOn (fst.comp (snd.comp snd)) hP (hnode.comp fst).to₂).to₂
  exact (list_rec hes (c_single (c_tid hV (const [0]))) hst).of_eq
    fun a => (noJ_rec (V a) (lets a) (W a) (fac a) (ans a) (es a)).symm

/-- `wrapOT` is primitive recursive in its arguments. -/
theorem c_wrapOT {x : α → List LetC} {lA lY : α → List ℕ} (hx : Primrec x) (hA : Primrec lA) (hY : Primrec lY) :
    Primrec fun a => wrapOT (V a) (lets a) (x a) (lA a) (lY a) := by
  have S := c_strandOf hV hl hx
  unfold wrapOT
  exact c_tcomp (c_twl hV (fst.comp S) (c_tid hV (list_append.comp hA hY)))
    (c_tcomp (c_tassoc hV (fst.comp S) hA hY) (c_tcomp (c_twr hV (c_slideT hV S hA) hY)
      (c_tassoc hV (list_append.comp (fst.comp S) (list_append.comp hA (fst.comp (snd.comp S)))) (fst.comp S) hY)))

/-- `sigmaNT` is primitive recursive in its arguments. -/
theorem c_sigmaNT {lA lA' : α → List ℕ} {x x' : α → List LetC} (hA : Primrec lA) (hA' : Primrec lA')
    (hx : Primrec x) (hx' : Primrec x') : Primrec fun a => sigmaNT (V a) (lets a) (lA a) (lA' a) (x a) (x' a) := by
  have S := c_strandOf hV hl hx
  have S' := c_strandOf hV hl hx'
  unfold sigmaNT
  exact c_tcomp (c_tassoc hV hA (fst.comp S) (list_append.comp hA' (fst.comp S')))
    (c_tcomp (c_twl hV hA (c_wrapOT hV hl hx hA' (fst.comp S')))
      (c_tcomp (c_tassoc hV hA (list_append.comp (fst.comp S) (list_append.comp hA' (fst.comp (snd.comp S))))
          (list_append.comp (fst.comp S) (fst.comp S')))
        (c_twl hV (list_append.comp hA (list_append.comp (fst.comp S) (list_append.comp hA' (fst.comp (snd.comp S)))))
          (c_tadj (c_splitE hV hl hx hx')))))

/-- `nmapT` is primitive recursive in its arguments. -/
theorem c_nmapT {fac : α → List ℕ} {ans : α → List AnsC} {es : α → List ℕ} (hf : Primrec fac) (ha : Primrec ans)
    (hes : Primrec es) : Primrec fun a => nmapT (V a) (lets a) (fac a) (ans a) (es a) := by
  have hE : Primrec fun x : α × (ℕ × List ℕ × TM) => ansE (V x.1) (lets x.1) (fac x.1) (entOf (ans x.1) x.2.1) :=
    c_ansE (hV.comp fst) (hl.comp fst) (hf.comp fst) (c_entOf (ha.comp fst) (fst.comp snd))
  have hnode : Primrec fun x : α × (ℕ × List ℕ × TM) =>
      tcomp ((V x.1).ttens (ansE (V x.1) (lets x.1) (fac x.1) (entOf (ans x.1) x.2.1)) x.2.2.2)
        (sigmaNT (V x.1) (lets x.1) (entOf (ans x.1) x.2.1).2.2.1.1 (noL (V x.1) (lets x.1) (fac x.1) (ans x.1) x.2.2.1)
          (entStr (fac x.1) (ans x.1) x.2.1) (nsL (fac x.1) (ans x.1) x.2.2.1)) :=
    c_tcomp (c_ttens (hV.comp fst) hE (snd.comp (snd.comp snd)))
      (c_sigmaNT (hV.comp fst) (hl.comp fst)
        (fst.comp (fst.comp (snd.comp (snd.comp (c_entOf (ha.comp fst) (fst.comp snd))))))
        (c_noL (hV.comp fst) (hl.comp fst) (hf.comp fst) (ha.comp fst) (fst.comp (snd.comp snd)))
        (c_entStr (hf.comp fst) (ha.comp fst) (fst.comp snd))
        (c_nsL (hf.comp fst) (ha.comp fst) (fst.comp (snd.comp snd))))
  have hst : Primrec₂ fun (a : α) (x : ℕ × List ℕ × TM) =>
      List.casesOn (motive := fun _ => TM) x.2.1 (ansE (V a) (lets a) (fac a) (entOf (ans a) x.1)) fun _ _ =>
        tcomp ((V a).ttens (ansE (V a) (lets a) (fac a) (entOf (ans a) x.1)) x.2.2)
          (sigmaNT (V a) (lets a) (entOf (ans a) x.1).2.2.1.1 (noL (V a) (lets a) (fac a) (ans a) x.2.1)
            (entStr (fac a) (ans a) x.1) (nsL (fac a) (ans a) x.2.1)) :=
    (list_casesOn (fst.comp (snd.comp snd)) hE (hnode.comp fst).to₂).to₂
  exact (list_rec hes (c_tid hV (const [0])) hst).of_eq
    fun a => (nmapT_rec (V a) (lets a) (fac a) (ans a) (es a)).symm

/-- `conjT` is primitive recursive in its arguments. -/
theorem c_conjT {lA lB : α → List ℕ} {Mt Lt : α → TM × List TM × List ℕ} {vw : α → List ℕ} {F : α → TM}
    (hA : Primrec lA) (hB : Primrec lB) (hM : Primrec Mt) (hL : Primrec Lt) (hvw : Primrec vw) (hF : Primrec F) :
    Primrec fun a => conjT (V a) (lA a) (lB a) (Mt a) (Lt a) (vw a) (F a) := by
  unfold conjT
  exact c_tcomp (c_tassoc hV hA (snd.comp (snd.comp hM)) hvw)
    (c_tcomp (c_twl hV hA (c_tadj (fst.comp hM))) (c_tcomp hF (c_tcomp (c_twl hV hB (fst.comp hL))
      (c_tassoc hV hB (snd.comp (snd.comp hL)) hvw))))

variable {W : α → List WrapC} (hW : Primrec W) {rules : α → List RulC} (hr : Primrec rules)
  {fac : α → List ℕ} (hf : Primrec fac) {ans : α → List AnsC} (ha : Primrec ans)
include hW hr hf ha

/-- `ansTestOf` is primitive recursive in its arguments. -/
theorem c_ansTestOf {eX eY : α → List ℕ} {g : α → TM} (heX : Primrec eX) (heY : Primrec eY) (hg : Primrec g) :
    Primrec fun a => ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) (eX a) (eY a) (g a) := by
  have hX : Primrec fun a => (V a, lets a, W a, rules a, fac a) :=
    Primrec.pair hV (Primrec.pair hl (Primrec.pair hW (Primrec.pair hr hf)))
  have x := c_nsL hf ha heX
  have y := c_nsL hf ha heY
  have rx := reducePath_primrec.comp hf x
  have ry := reducePath_primrec.comp hf y
  have Mt := c_pathT hX (fst.comp rx) x
  have Lt := c_pathT hX (fst.comp ry) y
  have S := c_strandOf hV hl (snd.comp rx)
  have nf := c_tcomp (c_tadj (c_nmapT hV hl hf ha heX)) (c_tcomp hg (c_nmapT hV hl hf ha heY))
  have hmem := c_memsOf (c_pairsT hV (c_noJ hV hl hW hf ha heX) (fst.comp (snd.comp Mt)))
    (c_pairsT hV (c_pairsT hV (c_noJ hV hl hW hf ha heY) (fst.comp (snd.comp Lt))) (c_pvT hV hl hW (snd.comp rx)))
    (c_bendT hV S (list_append.comp (c_noL hV hl hf ha heX) (snd.comp (snd.comp Mt)))
      (c_conjT hV hl (c_noL hV hl hf ha heX) (c_noL hV hl hf ha heY) Mt Lt (fst.comp S) nf))
  refine (Primrec.ite (Primrec.eq.comp (snd.comp rx) (snd.comp ry)) (Primrec.pair hmem (const []))
    (Primrec.pair (const []) (c_single (c_zeroId hg)))).of_eq fun a => ?_
  unfold ansTestOf
  rfl

variable {brg : α → List BrgC} (hb : Primrec brg)
include hb

/-- `pathEnts` is primitive recursive in its arguments. -/
theorem c_pathEnts {w : α → List ℕ} {i k : α → ℕ} {p : α → List ℕ} (hw : Primrec w) (hi : Primrec i)
    (hk : Primrec k) (hp : Primrec p) : Primrec fun a => pathEnts (ans a) (brg a) (w a) (i a) (k a) (p a) := by
  have hat : Primrec₂ fun (a : α) (j : ℕ) => pathEntAt (ans a) (brg a) (w a) (i a) (k a) (p a) j := by
    have hj : Primrec fun x : α × ℕ => x.2 := snd
    have hR : Primrec fun x : α × ℕ =>
        if x.2 + 1 = (w x.1).length then k x.1 else pathIx (i x.1) (p x.1) (x.2 + 1) :=
      Primrec.ite (Primrec.eq.comp (succ.comp hj) (list_length.comp (hw.comp fst))) (hk.comp fst)
        (c_pathIx (hi.comp fst) (hp.comp fst) (succ.comp hj))
    exact (c_cutEnt (ha.comp fst) (c_loC (hb.comp fst) (c_single ((list_getD 0).comp (hw.comp fst) hj))
      (c_pathIx (hi.comp fst) (hp.comp fst) hj) hR)).to₂
  refine (Primrec.ite (Primrec.eq.comp hw (const [])) (c_single (c_cutEnt ha (c_loC hb (const []) hi hk)))
    (list_map (list_range.comp (list_length.comp hw)) hat)).of_eq fun a => ?_
  by_cases h : w a = []
  · rw [ite_eq_left h, h]; rfl
  · exact (ite_eq_right h).trans (pathEnts_closed (ans a) (brg a) (k a) (w a) (i a) (p a) h).symm

/-- `blockTestsT` is primitive recursive in its arguments. -/
theorem c_blockTestsT {lX lY : α → List ℕ} {g : α → TM} (hX : Primrec lX) (hY : Primrec lY) (hg : Primrec g) :
    Primrec fun a => blockTestsT (V a) (lets a) (W a) (rules a) (fac a) (ans a) (brg a) (lX a) (lY a) (g a) := by
  -- the innermost map over the paths `q`, then the flat maps over `p`, `k` and `i`
  have hnb : Primrec fun a => (brg a).length := list_length.comp hb
  have h4 : Primrec₂ fun (x : ((α × ℕ) × ℕ) × List ℕ) (q : List ℕ) =>
      ansTestOf (V x.1.1.1) (lets x.1.1.1) (W x.1.1.1) (rules x.1.1.1) (fac x.1.1.1) (ans x.1.1.1)
        (pathEnts (ans x.1.1.1) (brg x.1.1.1) (fltC (lX x.1.1.1)) x.1.1.2 x.1.2 x.2)
        (pathEnts (ans x.1.1.1) (brg x.1.1.1) (fltC (lY x.1.1.1)) x.1.1.2 x.1.2 q)
        (tildeT (V x.1.1.1) (brg x.1.1.1) (lX x.1.1.1) (lY x.1.1.1) x.1.1.2 x.1.2 x.2 q (g x.1.1.1)) := by
    have a0 : Primrec fun z : (((α × ℕ) × ℕ) × List ℕ) × List ℕ => z.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
    have zi : Primrec fun z : (((α × ℕ) × ℕ) × List ℕ) × List ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
    have zk : Primrec fun z : (((α × ℕ) × ℕ) × List ℕ) × List ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have zp : Primrec fun z : (((α × ℕ) × ℕ) × List ℕ) × List ℕ => z.1.2 := snd.comp fst
    have zq : Primrec fun z : (((α × ℕ) × ℕ) × List ℕ) × List ℕ => z.2 := snd
    exact (c_ansTestOf (hV.comp a0) (hl.comp a0) (hW.comp a0) (hr.comp a0) (hf.comp a0) (ha.comp a0)
      (c_pathEnts (hV.comp a0) (hl.comp a0) (hW.comp a0) (hr.comp a0) (hf.comp a0) (ha.comp a0) (hb.comp a0)
        (c_fltC (hX.comp a0)) zi zk zp)
      (c_pathEnts (hV.comp a0) (hl.comp a0) (hW.comp a0) (hr.comp a0) (hf.comp a0) (ha.comp a0) (hb.comp a0)
        (c_fltC (hY.comp a0)) zi zk zq)
      (c_tildeT (hV.comp a0) (hb.comp a0) (hX.comp a0) (hY.comp a0) zi zk zp zq (hg.comp a0))).to₂
  have h3 : Primrec₂ fun (x : (α × ℕ) × ℕ) (p : List ℕ) =>
      (allPaths (brg x.1.1).length (fltC (lY x.1.1)).length).map fun q =>
        ansTestOf (V x.1.1) (lets x.1.1) (W x.1.1) (rules x.1.1) (fac x.1.1) (ans x.1.1)
          (pathEnts (ans x.1.1) (brg x.1.1) (fltC (lX x.1.1)) x.1.2 x.2 p)
          (pathEnts (ans x.1.1) (brg x.1.1) (fltC (lY x.1.1)) x.1.2 x.2 q)
          (tildeT (V x.1.1) (brg x.1.1) (lX x.1.1) (lY x.1.1) x.1.2 x.2 p q (g x.1.1)) :=
    (list_map (c_allPaths (hnb.comp (fst.comp (fst.comp fst)))
      (list_length.comp (c_fltC (hY.comp (fst.comp (fst.comp fst)))))) h4).to₂
  have h2 : Primrec₂ fun (x : α × ℕ) (k : ℕ) =>
      (allPaths (brg x.1).length (fltC (lX x.1)).length).flatMap fun p =>
        (allPaths (brg x.1).length (fltC (lY x.1)).length).map fun q =>
          ansTestOf (V x.1) (lets x.1) (W x.1) (rules x.1) (fac x.1) (ans x.1)
            (pathEnts (ans x.1) (brg x.1) (fltC (lX x.1)) x.2 k p)
            (pathEnts (ans x.1) (brg x.1) (fltC (lY x.1)) x.2 k q)
            (tildeT (V x.1) (brg x.1) (lX x.1) (lY x.1) x.2 k p q (g x.1)) :=
    (list_flatMap (c_allPaths (hnb.comp (fst.comp fst)) (list_length.comp (c_fltC (hX.comp (fst.comp fst))))) h3).to₂
  have h1 : Primrec₂ fun (a : α) (i : ℕ) =>
      (List.range (brg a).length).flatMap fun k =>
        (allPaths (brg a).length (fltC (lX a)).length).flatMap fun p =>
          (allPaths (brg a).length (fltC (lY a)).length).map fun q =>
            ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a)
              (pathEnts (ans a) (brg a) (fltC (lX a)) i k p) (pathEnts (ans a) (brg a) (fltC (lY a)) i k q)
              (tildeT (V a) (brg a) (lX a) (lY a) i k p q (g a)) :=
    (list_flatMap (list_range.comp (hnb.comp fst)) h2).to₂
  exact (list_flatMap (list_range.comp hnb) h1).of_eq fun _ => rfl

/-- `compTestsT` is primitive recursive in its arguments. -/
theorem c_compTestsT {cs : α → List ℕ} (hcs : Primrec cs) :
    Primrec fun a => compTestsT (V a) (lets a) (W a) (rules a) (fac a) (ans a) (brg a) (cs a) := by
  have hI : Primrec fun a => List.range (brg a).length := list_range.comp (list_length.comp hb)
  -- a context of indices: the codes `c`, `c'` and the indices `i`, `j`, `k`
  have ent : ∀ {β : Type} [Primcodable β] (f : β → α) (hf' : Primrec f) {w : β → List ℕ} {i k : β → ℕ},
      Primrec w → Primrec i → Primrec k → Primrec fun z => cutEnt (ans (f z)) (loC (brg (f z)) (w z) (i z) (k z)) :=
    fun f hf' _ _ _ hw' hi' hk' => c_cutEnt (ha.comp hf') (c_loC (hb.comp hf') hw' hi' hk')
  have test : ∀ {β : Type} [Primcodable β] (f : β → α) (hf' : Primrec f) {eX eY : β → List ℕ} {t : β → TM},
      Primrec eX → Primrec eY → Primrec t →
        Primrec fun z => ansTestOf (V (f z)) (lets (f z)) (W (f z)) (rules (f z)) (fac (f z)) (ans (f z))
          (eX z) (eY z) (t z) :=
    fun f hf' _ _ _ hX' hY' ht' => c_ansTestOf (hV.comp hf') (hl.comp hf') (hW.comp hf') (hr.comp hf') (hf.comp hf')
      (ha.comp hf') hX' hY' ht'
  -- the first part: adjacent letters
  have p1 : Primrec fun a => (cs a).flatMap fun c => (cs a).flatMap fun c' =>
      (List.range (brg a).length).flatMap fun i => (List.range (brg a).length).flatMap fun j =>
        (List.range (brg a).length).map fun k =>
          ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a)
            [cutEnt (ans a) (loC (brg a) [c] i j), cutEnt (ans a) (loC (brg a) [c'] j k)]
            [cutEnt (ans a) (loC (brg a) [c] i j), cutEnt (ans a) (loC (brg a) [c'] j k)]
            (tcomp (tadj (insT (V a) (brg a) [c] [c'] i j k)) (insT (V a) (brg a) [c] [c'] i j k)) := by
    -- the context `((((a, c), c'), i), j)` and the index `k`
    have a5 : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1 :=
      fst.comp (fst.comp (fst.comp (fst.comp fst)))
    have zc : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2 :=
      snd.comp (fst.comp (fst.comp (fst.comp fst)))
    have zc' : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
    have zi : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have zj : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
    have zk : Primrec fun z : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => z.2 := snd
    have e1 := ent _ a5 (c_single zc) zi zj
    have e2 := ent _ a5 (c_single zc') zj zk
    have ins := c_insT (hV.comp a5) (hb.comp a5) (c_single zc) (c_single zc') zi zj zk
    have q5 : Primrec₂ fun (x : (((α × ℕ) × ℕ) × ℕ) × ℕ) (k : ℕ) =>
        ansTestOf (V x.1.1.1.1) (lets x.1.1.1.1) (W x.1.1.1.1) (rules x.1.1.1.1) (fac x.1.1.1.1) (ans x.1.1.1.1)
          [cutEnt (ans x.1.1.1.1) (loC (brg x.1.1.1.1) [x.1.1.1.2] x.1.2 x.2),
            cutEnt (ans x.1.1.1.1) (loC (brg x.1.1.1.1) [x.1.1.2] x.2 k)]
          [cutEnt (ans x.1.1.1.1) (loC (brg x.1.1.1.1) [x.1.1.1.2] x.1.2 x.2),
            cutEnt (ans x.1.1.1.1) (loC (brg x.1.1.1.1) [x.1.1.2] x.2 k)]
          (tcomp (tadj (insT (V x.1.1.1.1) (brg x.1.1.1.1) [x.1.1.1.2] [x.1.1.2] x.1.2 x.2 k))
            (insT (V x.1.1.1.1) (brg x.1.1.1.1) [x.1.1.1.2] [x.1.1.2] x.1.2 x.2 k)) :=
      (test _ a5 (pr_cons e1 (c_single e2)) (pr_cons e1 (c_single e2)) (c_tcomp (c_tadj ins) ins)).to₂
    have q4 : Primrec₂ fun (x : ((α × ℕ) × ℕ) × ℕ) (j : ℕ) => (List.range (brg x.1.1.1).length).map fun k =>
        ansTestOf (V x.1.1.1) (lets x.1.1.1) (W x.1.1.1) (rules x.1.1.1) (fac x.1.1.1) (ans x.1.1.1)
          [cutEnt (ans x.1.1.1) (loC (brg x.1.1.1) [x.1.1.2] x.2 j),
            cutEnt (ans x.1.1.1) (loC (brg x.1.1.1) [x.1.2] j k)]
          [cutEnt (ans x.1.1.1) (loC (brg x.1.1.1) [x.1.1.2] x.2 j),
            cutEnt (ans x.1.1.1) (loC (brg x.1.1.1) [x.1.2] j k)]
          (tcomp (tadj (insT (V x.1.1.1) (brg x.1.1.1) [x.1.1.2] [x.1.2] x.2 j k))
            (insT (V x.1.1.1) (brg x.1.1.1) [x.1.1.2] [x.1.2] x.2 j k)) :=
      (list_map (hI.comp (fst.comp (fst.comp (fst.comp fst)))) q5).to₂
    have q3 : Primrec₂ fun (x : (α × ℕ) × ℕ) (i : ℕ) => (List.range (brg x.1.1).length).flatMap fun j =>
        (List.range (brg x.1.1).length).map fun k =>
          ansTestOf (V x.1.1) (lets x.1.1) (W x.1.1) (rules x.1.1) (fac x.1.1) (ans x.1.1)
            [cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] i j), cutEnt (ans x.1.1) (loC (brg x.1.1) [x.2] j k)]
            [cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] i j), cutEnt (ans x.1.1) (loC (brg x.1.1) [x.2] j k)]
            (tcomp (tadj (insT (V x.1.1) (brg x.1.1) [x.1.2] [x.2] i j k))
              (insT (V x.1.1) (brg x.1.1) [x.1.2] [x.2] i j k)) :=
      (list_flatMap (hI.comp (fst.comp (fst.comp fst))) q4).to₂
    have q2 : Primrec₂ fun (x : α × ℕ) (c' : ℕ) => (List.range (brg x.1).length).flatMap fun i =>
        (List.range (brg x.1).length).flatMap fun j => (List.range (brg x.1).length).map fun k =>
          ansTestOf (V x.1) (lets x.1) (W x.1) (rules x.1) (fac x.1) (ans x.1)
            [cutEnt (ans x.1) (loC (brg x.1) [x.2] i j), cutEnt (ans x.1) (loC (brg x.1) [c'] j k)]
            [cutEnt (ans x.1) (loC (brg x.1) [x.2] i j), cutEnt (ans x.1) (loC (brg x.1) [c'] j k)]
            (tcomp (tadj (insT (V x.1) (brg x.1) [x.2] [c'] i j k)) (insT (V x.1) (brg x.1) [x.2] [c'] i j k)) :=
      (list_flatMap (hI.comp (fst.comp fst)) q3).to₂
    have q1 : Primrec₂ fun (a : α) (c : ℕ) => (cs a).flatMap fun c' => (List.range (brg a).length).flatMap fun i =>
        (List.range (brg a).length).flatMap fun j => (List.range (brg a).length).map fun k =>
          ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a)
            [cutEnt (ans a) (loC (brg a) [c] i j), cutEnt (ans a) (loC (brg a) [c'] j k)]
            [cutEnt (ans a) (loC (brg a) [c] i j), cutEnt (ans a) (loC (brg a) [c'] j k)]
            (tcomp (tadj (insT (V a) (brg a) [c] [c'] i j k)) (insT (V a) (brg a) [c] [c'] i j k)) :=
      (list_flatMap (hcs.comp fst) q2).to₂
    exact list_flatMap hcs q1
  -- the second part: a letter beside an empty path
  have p2 : Primrec fun a => (cs a).flatMap fun c => (List.range (brg a).length).flatMap fun i =>
      (List.range (brg a).length).flatMap fun k =>
        [ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) [cutEnt (ans a) (loC (brg a) [c] i k)]
          [cutEnt (ans a) (loC (brg a) [] i i), cutEnt (ans a) (loC (brg a) [c] i k)]
          (insT (V a) (brg a) [] [c] i i k),
        ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) [cutEnt (ans a) (loC (brg a) [c] i k)]
          [cutEnt (ans a) (loC (brg a) [c] i k), cutEnt (ans a) (loC (brg a) [] k k)]
          (insT (V a) (brg a) [c] [] i k k)] := by
    have a3 : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.1 := fst.comp (fst.comp fst)
    have zc : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.1.2 := snd.comp (fst.comp fst)
    have zi : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.1.2 := snd.comp fst
    have zk : Primrec fun z : ((α × ℕ) × ℕ) × ℕ => z.2 := snd
    have eck := ent _ a3 (c_single zc) zi zk
    have t1 := test _ a3 (c_single eck) (pr_cons (ent _ a3 (const []) zi zi) (c_single eck))
      (c_insT (hV.comp a3) (hb.comp a3) (const []) (c_single zc) zi zi zk)
    have t2 := test _ a3 (c_single eck) (pr_cons eck (c_single (ent _ a3 (const []) zk zk)))
      (c_insT (hV.comp a3) (hb.comp a3) (c_single zc) (const []) zi zk zk)
    have r3 : Primrec₂ fun (x : (α × ℕ) × ℕ) (k : ℕ) =>
        [ansTestOf (V x.1.1) (lets x.1.1) (W x.1.1) (rules x.1.1) (fac x.1.1) (ans x.1.1)
          [cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] x.2 k)]
          [cutEnt (ans x.1.1) (loC (brg x.1.1) [] x.2 x.2), cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] x.2 k)]
          (insT (V x.1.1) (brg x.1.1) [] [x.1.2] x.2 x.2 k),
        ansTestOf (V x.1.1) (lets x.1.1) (W x.1.1) (rules x.1.1) (fac x.1.1) (ans x.1.1)
          [cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] x.2 k)]
          [cutEnt (ans x.1.1) (loC (brg x.1.1) [x.1.2] x.2 k), cutEnt (ans x.1.1) (loC (brg x.1.1) [] k k)]
          (insT (V x.1.1) (brg x.1.1) [x.1.2] [] x.2 k k)] :=
      (pr_cons t1 (c_single t2)).to₂
    have r2 : Primrec₂ fun (x : α × ℕ) (i : ℕ) => (List.range (brg x.1).length).flatMap fun k =>
        [ansTestOf (V x.1) (lets x.1) (W x.1) (rules x.1) (fac x.1) (ans x.1)
          [cutEnt (ans x.1) (loC (brg x.1) [x.2] i k)]
          [cutEnt (ans x.1) (loC (brg x.1) [] i i), cutEnt (ans x.1) (loC (brg x.1) [x.2] i k)]
          (insT (V x.1) (brg x.1) [] [x.2] i i k),
        ansTestOf (V x.1) (lets x.1) (W x.1) (rules x.1) (fac x.1) (ans x.1)
          [cutEnt (ans x.1) (loC (brg x.1) [x.2] i k)]
          [cutEnt (ans x.1) (loC (brg x.1) [x.2] i k), cutEnt (ans x.1) (loC (brg x.1) [] k k)]
          (insT (V x.1) (brg x.1) [x.2] [] i k k)] :=
      (list_flatMap (hI.comp (fst.comp fst)) r3).to₂
    have r1 : Primrec₂ fun (a : α) (c : ℕ) => (List.range (brg a).length).flatMap fun i =>
        (List.range (brg a).length).flatMap fun k =>
          [ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) [cutEnt (ans a) (loC (brg a) [c] i k)]
            [cutEnt (ans a) (loC (brg a) [] i i), cutEnt (ans a) (loC (brg a) [c] i k)]
            (insT (V a) (brg a) [] [c] i i k),
          ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) [cutEnt (ans a) (loC (brg a) [c] i k)]
            [cutEnt (ans a) (loC (brg a) [c] i k), cutEnt (ans a) (loC (brg a) [] k k)]
            (insT (V a) (brg a) [c] [] i k k)] :=
      (list_flatMap (hI.comp fst) r2).to₂
    exact list_flatMap hcs r1
  -- the third part: two empty paths
  have p3 : Primrec fun a => (List.range (brg a).length).map fun i =>
      ansTestOf (V a) (lets a) (W a) (rules a) (fac a) (ans a) [cutEnt (ans a) (loC (brg a) [] i i)]
        [cutEnt (ans a) (loC (brg a) [] i i), cutEnt (ans a) (loC (brg a) [] i i)]
        (insT (V a) (brg a) [] [] i i i) := by
    have a1 : Primrec fun z : α × ℕ => z.1 := fst
    have zi : Primrec fun z : α × ℕ => z.2 := snd
    have e := ent _ a1 (const []) zi zi
    exact list_map hI (test _ a1 (c_single e) (pr_cons e (c_single e))
      (c_insT (hV.comp a1) (hb.comp a1) (const []) (const []) zi zi zi)).to₂
  exact (list_append.comp (list_append.comp p1 p2) p3).of_eq fun _ => rfl

/-- `cutsCovered` is primitive recursive in its arguments. -/
theorem c_cutsCovered {cs : α → List ℕ} (hcs : Primrec cs) :
    Primrec fun a => cutsCovered (ans a) (brg a) (cs a) := by
  have hI : Primrec fun a => List.range (brg a).length := list_range.comp (list_length.comp hb)
  have hnA : Primrec fun a => (ans a).length := list_length.comp ha
  have q1 : Primrec fun a => (cs a).all fun c => (List.range (brg a).length).all fun i =>
      (List.range (brg a).length).all fun k => decide (cutEnt (ans a) (loC (brg a) [c] i k) < (ans a).length) := by
    have inner : Primrec fun z : ((α × ℕ) × ℕ) × ℕ =>
        decide (cutEnt (ans z.1.1.1) (loC (brg z.1.1.1) [z.1.1.2] z.1.2 z.2) < (ans z.1.1.1).length) :=
      Primrec.nat_lt.decide.comp (c_cutEnt (ha.comp (fst.comp (fst.comp fst)))
        (c_loC (hb.comp (fst.comp (fst.comp fst))) (c_single (snd.comp (fst.comp fst))) (snd.comp fst) snd))
        (hnA.comp (fst.comp (fst.comp fst)))
    exact primrec_all hcs (primrec_all (hI.comp fst)
      (primrec_all (hI.comp (fst.comp fst)) inner.to₂).to₂).to₂
  have q2 : Primrec fun a => (List.range (brg a).length).all fun i =>
      (List.range (brg a).length).all fun k => decide (cutEnt (ans a) (loC (brg a) [] i k) < (ans a).length) := by
    have inner : Primrec fun z : (α × ℕ) × ℕ =>
        decide (cutEnt (ans z.1.1) (loC (brg z.1.1) [] z.1.2 z.2) < (ans z.1.1).length) :=
      Primrec.nat_lt.decide.comp (c_cutEnt (ha.comp (fst.comp fst))
        (c_loC (hb.comp (fst.comp fst)) (const []) (snd.comp fst) snd)) (hnA.comp (fst.comp fst))
    exact primrec_all hI (primrec_all (hI.comp fst) inner.to₂).to₂
  exact (Primrec.and.comp q1 q2).of_eq fun _ => rfl

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
