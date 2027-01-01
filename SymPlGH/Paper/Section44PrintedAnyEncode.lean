module

public import SymPlGH.Decision.Branch.PrimMatch
public import SymPlGH.Util.SharedFacts
public import Mathlib.Computability.Primrec.List

/-!
# Candidate data in any encoding, re-gauged to the colours `0`

Candidate data (Section 42.1) are given by finitely many numbers: the classes of the colours of each shore, the
split of the classes into odd and two-power labels, the odd period, the index `t`, the period, the two-power table as
exponents of `ζ = exp(2πi/2^t)` and the two-power parts of the moments as exponents of `ζ`. Any numbering of the
classes and any exponents (not only those below `2^t`) describe candidate data. From such numbers we compute, by
arithmetic on naturals, the numbers of the candidate data re-gauged to the classes of the colours `0`
(`regCert c w`): the classes renumbered by the transposition of the class of the colour `0` and the class `0`, each
class represented by its first colour, the two-power table dephased at the labels of the classes of the colours `0`,
the exponents of the moments shifted accordingly, and every exponent reduced below `2^t`. The computation is
primitive recursive (`regCert_primrec`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run

/-- The transposition of `a` and `0` on the naturals. -/
def swapZ (a k : ℕ) : ℕ := if k = a then 0 else if k = 0 then a else k

/-- The listed exponent of the two-power table at the labels `u`, `v`. -/
def expAt (w : PrimCert) (u v : ℕ) : ℕ := (w.cExp.getD u []).getD v 0

/-- The class of the colour `0` of a shore (`false` rows, `true` columns). -/
def encCol0 (w : PrimCert) (side : Bool) : ℕ := if side then w.rightClass.getD 0 0 else w.leftClass.getD 0 0

/-- The two-power label of the class of the row colour `0`. -/
def encU0 (w : PrimCert) : ℕ := (w.rowSplit.getD (w.leftClass.getD 0 0) (0, 0)).2

/-- The two-power label of the class of the column colour `0`. -/
def encV0 (w : PrimCert) : ℕ := (w.colSplit.getD (w.rightClass.getD 0 0) (0, 0)).2

/-- The exponent of the factor of a moment at the two-power label `x`: on the rows `C(x, v₀)`, on the columns
`C(u₀, x)`. -/
def encFac (w : PrimCert) (side : Bool) (x : ℕ) : ℕ := if side then expAt w (encU0 w) x else expAt w x (encV0 w)

/-- The two-power label of a class `i` of a shore. -/
def encRef (w : PrimCert) (side : Bool) (i : ℕ) : ℕ :=
  if side then (w.colSplit.getD i (0, 0)).2 else (w.rowSplit.getD i (0, 0)).2

/-- The renumbered classes of the row colours. -/
def encLc (c : SheetCode) (w : PrimCert) : List ℕ :=
  (List.range c.rows).map fun x => swapZ (w.leftClass.getD 0 0) (w.leftClass.getD x 0)

/-- The renumbered classes of the column colours. -/
def encRc (c : SheetCode) (w : PrimCert) : List ℕ :=
  (List.range c.cols).map fun y => swapZ (w.rightClass.getD 0 0) (w.rightClass.getD y 0)

/-- The first colour of each renumbered row class. -/
def encLr (c : SheetCode) (w : PrimCert) : List ℕ := (List.range w.q).map fun i => (encLc c w).idxOf i

/-- The first colour of each renumbered column class. -/
def encRr (c : SheetCode) (w : PrimCert) : List ℕ := (List.range w.q).map fun j => (encRc c w).idxOf j

/-- The labels of the renumbered row classes. -/
def encRs (w : PrimCert) : List (ℕ × ℕ) :=
  (List.range w.q).map fun i => w.rowSplit.getD (swapZ (w.leftClass.getD 0 0) i) (0, 0)

/-- The labels of the renumbered column classes. -/
def encCs (w : PrimCert) : List (ℕ × ℕ) :=
  (List.range w.q).map fun j => w.colSplit.getD (swapZ (w.rightClass.getD 0 0) j) (0, 0)

/-- The exponent of the dephased two-power table at `u`, `v`:
`C(u,v) C(u₀,v₀) / (C(u,v₀) C(u₀,v))`, reduced below `2^t`. -/
def encCxAt (w : PrimCert) (u v : ℕ) : ℕ :=
  (expAt w u v + expAt w (encU0 w) (encV0 w) + (2 ^ w.t - 1) * (expAt w u (encV0 w) + expAt w (encU0 w) v)) %
    2 ^ w.t

/-- The dephased two-power table. -/
def encCx (w : PrimCert) : List (List ℕ) :=
  (List.range w.n).map fun u => (List.range w.n).map fun v => encCxAt w u v

/-- The shifted exponent of a moment at the degree `j`, the label `x` and the class `i₀` of `b_j`. -/
def encShift (w : PrimCert) (side : Bool) (j i₀ x e : ℕ) : ℕ :=
  (e + j * encFac w side x + (2 ^ w.t - 1) * (j * encFac w side (encRef w side i₀))) % 2 ^ w.t

/-- The two-power parts of the re-gauged moments at a shore and a degree. -/
def encMom (w : PrimCert) (side : Bool) (j : ℕ) : Option (List (Option ℕ)) :=
  (momEntry w side j).map fun f => (List.range w.n).map fun x =>
    (f.getD x none).map (encShift w side j ((bLocEntry w side j).getD 0) x)

/-- The renumbered class of `b_j`. -/
def encBl (w : PrimCert) (side : Bool) (j : ℕ) : Option ℕ := (bLocEntry w side j).map (swapZ (encCol0 w side))

/-- **The candidate data re-gauged to the classes of the colours `0`**, computed from the code and any numbers
describing candidate data. -/
def regCert (c : SheetCode) (w : PrimCert) : PrimCert :=
  ((w.q, encLc c w, encRc c w, encLr c w, encRr c w), (w.m, w.n, encRs w, encCs w),
    (w.oddPeriod, w.t, w.period, w.period, encCx w,
      [(List.range w.period).map (encMom w false), (List.range w.period).map (encMom w true)],
      [(List.range w.period).map (encBl w false), (List.range w.period).map (encBl w true)]))

/-! ### The computation is primitive recursive -/

section Primrec

open Primrec

theorem primrec_q : Primrec PrimCert.q := (fst.comp fst).of_eq fun _ => rfl
theorem primrec_leftClass : Primrec PrimCert.leftClass := (fst.comp (snd.comp fst)).of_eq fun _ => rfl
theorem primrec_rightClass : Primrec PrimCert.rightClass :=
  (fst.comp (snd.comp (snd.comp fst))).of_eq fun _ => rfl
theorem primrec_m : Primrec PrimCert.m := (fst.comp (fst.comp snd)).of_eq fun _ => rfl
theorem primrec_n : Primrec PrimCert.n := (fst.comp (snd.comp (fst.comp snd))).of_eq fun _ => rfl
theorem primrec_rowSplit : Primrec PrimCert.rowSplit :=
  (fst.comp (snd.comp (snd.comp (fst.comp snd)))).of_eq fun _ => rfl
theorem primrec_colSplit : Primrec PrimCert.colSplit :=
  (snd.comp (snd.comp (snd.comp (fst.comp snd)))).of_eq fun _ => rfl
theorem primrec_oddPeriod : Primrec PrimCert.oddPeriod := (fst.comp (snd.comp snd)).of_eq fun _ => rfl
theorem primrec_t : Primrec PrimCert.t := (fst.comp (snd.comp (snd.comp snd))).of_eq fun _ => rfl
theorem primrec_period : Primrec PrimCert.period :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).of_eq fun _ => rfl
theorem primrec_cExp : Primrec PrimCert.cExp :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl
theorem primrec_moments : Primrec PrimCert.moments :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))).of_eq fun _ => rfl
theorem primrec_bLoc : Primrec PrimCert.bLoc :=
  (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))).of_eq fun _ => rfl

theorem swapZ_primrec : Primrec₂ swapZ := by
  have h1 : PrimrecPred fun p : ℕ × ℕ => p.2 = p.1 := Primrec.eq.comp snd fst
  have h2 : PrimrecPred fun p : ℕ × ℕ => p.2 = 0 := Primrec.eq.comp snd (const 0)
  exact (Primrec.ite h1 (const 0) (Primrec.ite h2 fst snd)).of_eq fun p => rfl

theorem pow_t_primrec : Primrec fun w : PrimCert => 2 ^ w.t :=
  SymPlGH.Shared.primrec₂_natPow.comp (const 2) primrec_t

theorem expAt_primrec {α : Type*} [Primcodable α] {f : α → PrimCert} {g h : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => expAt (f a) (g a) (h a) :=
  (list_getD 0).comp ((list_getD []).comp (primrec_cExp.comp hf) hg) hh

theorem encU0_primrec : Primrec encU0 :=
  snd.comp ((list_getD (0, 0)).comp primrec_rowSplit ((list_getD 0).comp primrec_leftClass (const 0)))

theorem encV0_primrec : Primrec encV0 :=
  snd.comp ((list_getD (0, 0)).comp primrec_colSplit ((list_getD 0).comp primrec_rightClass (const 0)))

theorem encFac_primrec (side : Bool) : Primrec₂ fun w x => encFac w side x := by
  cases side
  · exact (expAt_primrec fst snd (encV0_primrec.comp fst)).of_eq fun _ => rfl
  · exact (expAt_primrec fst (encU0_primrec.comp fst) snd).of_eq fun _ => rfl

theorem encRef_primrec (side : Bool) : Primrec₂ fun w i => encRef w side i := by
  cases side
  · exact (snd.comp ((list_getD (0, 0)).comp (primrec_rowSplit.comp fst) snd)).of_eq fun _ => rfl
  · exact (snd.comp ((list_getD (0, 0)).comp (primrec_colSplit.comp fst) snd)).of_eq fun _ => rfl

theorem encCol0_primrec (side : Bool) : Primrec fun w => encCol0 w side := by
  cases side
  · exact ((list_getD 0).comp primrec_leftClass (const 0)).of_eq fun _ => rfl
  · exact ((list_getD 0).comp primrec_rightClass (const 0)).of_eq fun _ => rfl

theorem momEntry_primrec (side : Bool) : Primrec₂ fun w j => momEntry w side j :=
  (list_getD none).comp ((list_getD []).comp (primrec_moments.comp fst) (const (shoreK side))) snd

theorem bLocEntry_primrec (side : Bool) : Primrec₂ fun w j => bLocEntry w side j :=
  (list_getD none).comp ((list_getD []).comp (primrec_bLoc.comp fst) (const (shoreK side))) snd

theorem encCxAt_primrec : Primrec fun p : PrimCert × ℕ × ℕ => encCxAt p.1 p.2.1 p.2.2 := by
  have hw : Primrec fun p : PrimCert × ℕ × ℕ => p.1 := fst
  have hu : Primrec fun p : PrimCert × ℕ × ℕ => p.2.1 := fst.comp snd
  have hv : Primrec fun p : PrimCert × ℕ × ℕ => p.2.2 := snd.comp snd
  have hu0 := encU0_primrec.comp hw
  have hv0 := encV0_primrec.comp hw
  have hT := pow_t_primrec.comp hw
  exact (nat_mod.comp (nat_add.comp (nat_add.comp (expAt_primrec hw hu hv) (expAt_primrec hw hu0 hv0))
    (nat_mul.comp (nat_sub.comp hT (const 1)) (nat_add.comp (expAt_primrec hw hu hv0)
      (expAt_primrec hw hu0 hv)))) hT).of_eq fun _ => rfl

theorem encCx_primrec : Primrec encCx := by
  have hin : Primrec₂ fun (p : PrimCert × ℕ) (v : ℕ) => encCxAt p.1 p.2 v :=
    (encCxAt_primrec.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))).of_eq fun _ => rfl
  have hrow : Primrec₂ fun (w : PrimCert) (u : ℕ) => (List.range w.n).map fun v => encCxAt w u v :=
    list_map (list_range.comp (primrec_n.comp fst)) hin
  exact (list_map (list_range.comp primrec_n) hrow).of_eq fun _ => rfl

theorem encShift_primrec (side : Bool) :
    Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => encShift p.1.1 side p.1.2.1 p.1.2.2 p.2.1 p.2.2 := by
  have hw : Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => p.1.1 := fst.comp fst
  have hj : Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => p.1.2.1 := fst.comp (snd.comp fst)
  have hi : Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => p.1.2.2 := snd.comp (snd.comp fst)
  have hx : Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => p.2.1 := fst.comp snd
  have he : Primrec fun p : (PrimCert × ℕ × ℕ) × ℕ × ℕ => p.2.2 := snd.comp snd
  have hT := pow_t_primrec.comp hw
  have hfx := (encFac_primrec side).comp hw hx
  have hfr := (encFac_primrec side).comp hw ((encRef_primrec side).comp hw hi)
  exact (nat_mod.comp (nat_add.comp (nat_add.comp he (nat_mul.comp hj hfx))
    (nat_mul.comp (nat_sub.comp hT (const 1)) (nat_mul.comp hj hfr))) hT).of_eq fun _ => rfl

theorem encMom_primrec (side : Bool) : Primrec₂ fun w j => encMom w side j := by
  have hi : Primrec fun p : PrimCert × ℕ => (bLocEntry p.1 side p.2).getD 0 :=
    option_getD.comp (bLocEntry_primrec side) (const 0)
  -- the entry at a label `x` of a listed function `f`
  have hent : Primrec₂ fun (q : (PrimCert × ℕ) × List (Option ℕ)) (x : ℕ) =>
      (q.2.getD x none).map (encShift q.1.1 side q.1.2 ((bLocEntry q.1.1 side q.1.2).getD 0) x) := by
    refine option_map ((list_getD none).comp (snd.comp fst) snd) ?_
    exact ((encShift_primrec side).comp (pair (pair (fst.comp (fst.comp (fst.comp fst)))
      (pair (snd.comp (fst.comp (fst.comp fst))) (hi.comp (fst.comp (fst.comp fst)))))
      (pair (snd.comp fst) snd))).of_eq fun _ => rfl
  have hf : Primrec₂ fun (p : PrimCert × ℕ) (f : List (Option ℕ)) => (List.range p.1.n).map fun x =>
      (f.getD x none).map (encShift p.1 side p.2 ((bLocEntry p.1 side p.2).getD 0) x) :=
    list_map (list_range.comp (primrec_n.comp (fst.comp fst))) hent
  exact (option_map (momEntry_primrec side) hf).of_eq fun _ => rfl

theorem encBl_primrec (side : Bool) : Primrec₂ fun w j => encBl w side j := by
  have hs : Primrec₂ fun (p : PrimCert × ℕ) (i : ℕ) => swapZ (encCol0 p.1 side) i :=
    (swapZ_primrec.comp ((encCol0_primrec side).comp (fst.comp fst)) snd).to₂
  have h := option_map (bLocEntry_primrec side) hs
  exact h

theorem rows_primrec : Primrec fun c : SheetCode => c.rows := fst.comp (fst.comp snd)
theorem cols_primrec : Primrec fun c : SheetCode => c.cols := snd.comp (fst.comp snd)

theorem encLc_primrec : Primrec₂ encLc := by
  have h : Primrec₂ fun (p : SheetCode × PrimCert) (x : ℕ) =>
      swapZ (p.2.leftClass.getD 0 0) (p.2.leftClass.getD x 0) :=
    swapZ_primrec.comp ((list_getD 0).comp (primrec_leftClass.comp (snd.comp fst)) (const 0))
      ((list_getD 0).comp (primrec_leftClass.comp (snd.comp fst)) snd)
  exact (list_map (list_range.comp (rows_primrec.comp fst)) h).of_eq fun _ => rfl

theorem encRc_primrec : Primrec₂ encRc := by
  have h : Primrec₂ fun (p : SheetCode × PrimCert) (y : ℕ) =>
      swapZ (p.2.rightClass.getD 0 0) (p.2.rightClass.getD y 0) :=
    swapZ_primrec.comp ((list_getD 0).comp (primrec_rightClass.comp (snd.comp fst)) (const 0))
      ((list_getD 0).comp (primrec_rightClass.comp (snd.comp fst)) snd)
  exact (list_map (list_range.comp (cols_primrec.comp fst)) h).of_eq fun _ => rfl

theorem encLr_primrec : Primrec₂ encLr :=
  (list_map (list_range.comp (primrec_q.comp snd))
    (list_idxOf.comp snd (encLc_primrec.comp (fst.comp fst) (snd.comp fst))).to₂).of_eq fun _ => rfl

theorem encRr_primrec : Primrec₂ encRr :=
  (list_map (list_range.comp (primrec_q.comp snd))
    (list_idxOf.comp snd (encRc_primrec.comp (fst.comp fst) (snd.comp fst))).to₂).of_eq fun _ => rfl

theorem encRs_primrec : Primrec encRs :=
  (list_map (list_range.comp primrec_q) ((list_getD (0, 0)).comp (primrec_rowSplit.comp fst)
    (swapZ_primrec.comp ((list_getD 0).comp (primrec_leftClass.comp fst) (const 0)) snd)).to₂).of_eq fun _ => rfl

theorem encCs_primrec : Primrec encCs :=
  (list_map (list_range.comp primrec_q) ((list_getD (0, 0)).comp (primrec_colSplit.comp fst)
    (swapZ_primrec.comp ((list_getD 0).comp (primrec_rightClass.comp fst) (const 0)) snd)).to₂).of_eq fun _ => rfl

/-- **The re-gauge of candidate data is primitive recursive.** -/
theorem regCert_primrec : Primrec₂ regCert := by
  have hw : Primrec fun p : SheetCode × PrimCert => p.2 := snd
  have hc : Primrec fun p : SheetCode × PrimCert => p.1 := fst
  have hper := primrec_period.comp hw
  have hmo (side : Bool) : Primrec fun p : SheetCode × PrimCert => (List.range p.2.period).map (encMom p.2 side) :=
    list_map (list_range.comp hper) ((encMom_primrec side).comp (snd.comp fst) snd)
  have hbl (side : Bool) : Primrec fun p : SheetCode × PrimCert => (List.range p.2.period).map (encBl p.2 side) :=
    list_map (list_range.comp hper) ((encBl_primrec side).comp (snd.comp fst) snd)
  have h1 := pair (primrec_q.comp hw) (pair (encLc_primrec.comp hc hw) (pair (encRc_primrec.comp hc hw)
    (pair (encLr_primrec.comp hc hw) (encRr_primrec.comp hc hw))))
  have h2 := pair (primrec_m.comp hw) (pair (primrec_n.comp hw) (pair (encRs_primrec.comp hw)
    (encCs_primrec.comp hw)))
  have h3 := pair (primrec_oddPeriod.comp hw) (pair (primrec_t.comp hw) (pair hper (pair hper
    (pair (encCx_primrec.comp hw) (pair (list_cons.comp (hmo false) (list_cons.comp (hmo true) (const [])))
      (list_cons.comp (hbl false) (list_cons.comp (hbl true) (const []))))))))
  exact (pair h1 (pair h2 h3)).of_eq fun _ => rfl

end Primrec

end SymPlGH.Decision.Branch
