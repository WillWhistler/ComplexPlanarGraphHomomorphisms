module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireTermSpine
public import SymPlGH.Evaluation.Odd.Record.Wire.WireMapLaws
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The window operators of the images of record expressions in the datum with the wire

Lemmas 15.17 and 15.23 (the wire letters adjoined to the datum, the reference unchanged).

In `R⁺ = R.adjoinWire W` the words of old letters carry the coordinates of the words of `R` (`wq`, from
`WireLetters.wordEquiv`), and the nested caps and cups, the bent coordinates, the caps around a cap layer, the sandwich
by the passage of a word and the bent prefix of a cap layer at a cut are those of `R`, renumbered (`capMat_wemb`,
`cupMat_wemb`, `bentEquiv_wq`, `capsAround_wemb`, `sandwich_wemb`, `kernYAt_wemb`). So the window operator of the image
of a node is that of the node, renumbered (`layerWin_wembExpr`): off the cap layers both vanish
(`layerWin_eq_zero_of_capShape`, read on the skeleton), and on a cap layer it is the bent prefix times its adjoint.
Along the spine of the image of a record expression, a state followed by a cap system, the prefixes, their labels and
the nodes are the images of those of the expression (`spineData_wemb`), so the window operators are those of the
expression, renumbered, and so are the traces of their products (`trace_spineWin_wembExpr`).

* `trace_spineWin_cut_eq_wemb`: at the domain of the tests of `R⁺`, the trace equation of the window operators at the
  cut `h c` and at the root, from the scalar assertion at the root of `R` (`trace_spineWin_cut_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open Bend (castExpr)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (W : R.WireLetters)

/-- The coordinates of a word of `R⁺` equal to the image of a word of `R` are those of the word. -/
def wq {x : List (Fin (R.letters + 2))} {w : List (Fin R.letters)} (h : x = w.map wemb) :
    WordIdx (R.adjoinWire W).letterDim x ≃ WordIdx R.letterDim w :=
  (Equiv.cast (congrArg (WordIdx (R.adjoinWire W).letterDim) h)).trans (W.wordEquiv w).symm

/-- Transporting a cast index is transporting the index. -/
theorem wq_cast {x x' : List (Fin (R.letters + 2))} {w w' : List (Fin R.letters)} (h : x = w.map wemb)
    (h' : x' = w'.map wemb) (hx : x = x') (hw : w = w') (z : WordIdx (R.adjoinWire W).letterDim x) :
    cast (congrArg (WordIdx R.letterDim) hw) (wq W h z) =
      wq W h' (cast (congrArg (WordIdx (R.adjoinWire W).letterDim) hx) z) := by
  subst hx hw
  rfl

/-- The word index transport of a concatenation transports the two parts. -/
theorem wq_append {x y : List (Fin (R.letters + 2))} {a b : List (Fin R.letters)} (h : x ++ y = (a ++ b).map wemb)
    (ha : x = a.map wemb) (hb : y = b.map wemb) (z : WordIdx (R.adjoinWire W).letterDim (x ++ y)) :
    appendEquiv R.letterDim a b (wq W h z) =
      (wq W ha (appendEquiv (R.adjoinWire W).letterDim x y z).1,
        wq W hb (appendEquiv (R.adjoinWire W).letterDim x y z).2) := by
  subst ha hb
  exact wordEquiv_symm_append a b z

/-- The reversed dual of an embedded word is the embedded reversed dual. -/
theorem revDual_map_wemb (l : List (Fin R.letters)) :
    (R.adjoinWire W).revDual (l.map wemb) = (R.revDual l).map wemb := by
  simp only [revDual, List.map_map, List.map_reverse]
  rfl

/-- Splitting a transported index along the reversed dual is transporting the split. -/
theorem revSplit_wq (a : Fin R.letters) (l : List (Fin R.letters))
    (y : WordIdx (R.adjoinWire W).letterDim ((R.adjoinWire W).revDual ((a :: l).map wemb))) :
    R.revSplit a l (wq W (revDual_map_wemb W (a :: l)) y) =
      (wq W (revDual_map_wemb W l) ((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).1,
        ((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).2) := by
  have hC : (R.adjoinWire W).revDual ((a :: l).map wemb) =
      (R.adjoinWire W).revDual (l.map wemb) ++ [(R.adjoinWire W).dual (wemb a)] := revDual_cons _ _
  have H' : (R.adjoinWire W).revDual (l.map wemb) ++ [(R.adjoinWire W).dual (wemb a)] =
      (R.revDual l ++ [R.dual a]).map wemb := by
    rw [List.map_append, revDual_map_wemb]; rfl
  have e := wq_cast W (revDual_map_wemb W (a :: l)) H' hC (revDual_cons a l) y
  change (Equiv.prodCongr (Equiv.refl _) (Equiv.prodPUnit _))
      (appendEquiv R.letterDim (R.revDual l) [R.dual a]
        (cast (congrArg (WordIdx R.letterDim) (revDual_cons a l)) (wq W (revDual_map_wemb W (a :: l)) y))) = _
  rw [e, wq_append W H' (revDual_map_wemb W l) rfl]
  rfl

/-- The cap matrix of an embedded word reads the original cap matrix. -/
theorem capMat_wemb : ∀ (l : List (Fin R.letters))
    (y : WordIdx (R.adjoinWire W).letterDim ((R.adjoinWire W).revDual (l.map wemb)))
    (x : WordIdx (R.adjoinWire W).letterDim (l.map wemb)),
    (R.adjoinWire W).capMat (l.map wemb) y x = R.capMat l (wq W (revDual_map_wemb W l) y) ((W.wordEquiv l).symm x)
  | [], _, _ => rfl
  | a :: l, y, x => by
    obtain ⟨i, x⟩ := x
    change (R.adjoinWire W).capMat (l.map wemb) ((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).1 x *
        (R.adjoinWire W).cap (wemb a) () (((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).2, (i, ())) =
      R.capMat l (R.revSplit a l (wq W (revDual_map_wemb W (a :: l)) y)).1 ((W.wordEquiv l).symm x) *
        R.cap a () ((R.revSplit a l (wq W (revDual_map_wemb W (a :: l)) y)).2, (i, ()))
    rw [revSplit_wq, capMat_wemb l]
    rfl

/-- The cup matrix of an embedded word reads the original cup matrix. -/
theorem cupMat_wemb : ∀ (l : List (Fin R.letters)) (x : WordIdx (R.adjoinWire W).letterDim (l.map wemb))
    (y : WordIdx (R.adjoinWire W).letterDim ((R.adjoinWire W).revDual (l.map wemb))),
    (R.adjoinWire W).cupMat (l.map wemb) x y = R.cupMat l ((W.wordEquiv l).symm x) (wq W (revDual_map_wemb W l) y)
  | [], _, _ => rfl
  | a :: l, x, y => by
    obtain ⟨i, x⟩ := x
    change (R.adjoinWire W).cup (wemb a) (i, (((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).2, ())) () *
        (R.adjoinWire W).cupMat (l.map wemb) x ((R.adjoinWire W).revSplit (wemb a) (l.map wemb) y).1 =
      R.cup a (i, ((R.revSplit a l (wq W (revDual_map_wemb W (a :: l)) y)).2, ())) () *
        R.cupMat l ((W.wordEquiv l).symm x) (R.revSplit a l (wq W (revDual_map_wemb W (a :: l)) y)).1
    rw [revSplit_wq, cupMat_wemb l]
    rfl


variable (laws : R.Laws) (hW : W.Laws)

omit W in
/-- The bent equivalence applied to an index. -/
theorem bentEquiv_apply' {R' : RecordDatum L} (l u r : List (Fin R'.letters))
    (z : WordIdx R'.letterDim (R'.revDual l ++ (((l ++ u) ++ r) ++ R'.revDual r))) :
    R'.bentEquiv l u r z =
      ((appendEquiv R'.letterDim (R'.revDual l) (((l ++ u) ++ r) ++ R'.revDual r) z).1,
        (((appendEquiv R'.letterDim l u (appendEquiv R'.letterDim (l ++ u) r
          (appendEquiv R'.letterDim ((l ++ u) ++ r) (R'.revDual r)
            (appendEquiv R'.letterDim (R'.revDual l) (((l ++ u) ++ r) ++ R'.revDual r) z).2).1).1),
          (appendEquiv R'.letterDim (l ++ u) r
            (appendEquiv R'.letterDim ((l ++ u) ++ r) (R'.revDual r)
              (appendEquiv R'.letterDim (R'.revDual l) (((l ++ u) ++ r) ++ R'.revDual r) z).2).1).2),
          (appendEquiv R'.letterDim ((l ++ u) ++ r) (R'.revDual r)
            (appendEquiv R'.letterDim (R'.revDual l) (((l ++ u) ++ r) ++ R'.revDual r) z).2).2)) :=
  rfl

/-- The bent equivalence of transported indices is the transported bent equivalence. -/
theorem bentEquiv_wq (l u r : List (Fin R.letters))
    (hK : (R.adjoinWire W).revDual (l.map wemb) ++ (((l.map wemb ++ u.map wemb) ++ r.map wemb) ++
      (R.adjoinWire W).revDual (r.map wemb)) = (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)).map wemb)
    (z : WordIdx (R.adjoinWire W).letterDim ((R.adjoinWire W).revDual (l.map wemb) ++
      (((l.map wemb ++ u.map wemb) ++ r.map wemb) ++ (R.adjoinWire W).revDual (r.map wemb)))) :
    R.bentEquiv l u r (wq W hK z) =
      (wq W (revDual_map_wemb W l) ((R.adjoinWire W).bentEquiv (l.map wemb) (u.map wemb) (r.map wemb) z).1,
        ((((W.wordEquiv l).symm ((R.adjoinWire W).bentEquiv (l.map wemb) (u.map wemb) (r.map wemb) z).2.1.1.1,
          (W.wordEquiv u).symm ((R.adjoinWire W).bentEquiv (l.map wemb) (u.map wemb) (r.map wemb) z).2.1.1.2),
          (W.wordEquiv r).symm ((R.adjoinWire W).bentEquiv (l.map wemb) (u.map wemb) (r.map wemb) z).2.1.2),
          wq W (revDual_map_wemb W r) ((R.adjoinWire W).bentEquiv (l.map wemb) (u.map wemb) (r.map wemb) z).2.2)) := by
  have h3 : l.map wemb ++ u.map wemb = (l ++ u).map wemb := (List.map_append ..).symm
  have h2 : (l.map wemb ++ u.map wemb) ++ r.map wemb = ((l ++ u) ++ r).map wemb := by
    simp only [List.map_append]
  have h1 : ((l.map wemb ++ u.map wemb) ++ r.map wemb) ++ (R.adjoinWire W).revDual (r.map wemb) =
      (((l ++ u) ++ r) ++ R.revDual r).map wemb := by
    rw [revDual_map_wemb]; simp only [List.map_append]
  rw [bentEquiv_apply', bentEquiv_apply', wq_append W hK (revDual_map_wemb W l) h1,
    wq_append W h1 h2 (revDual_map_wemb W r), wq_append W h2 h3 rfl, wq_append W h3 rfl rfl]
  rfl

/-- The caps around an embedded word read the original caps around the word. -/
theorem capsAround_wemb (l u r : List (Fin R.letters))
    (hK : (R.adjoinWire W).revDual (l.map wemb) ++ (((l.map wemb ++ u.map wemb) ++ r.map wemb) ++
      (R.adjoinWire W).revDual (r.map wemb)) = (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)).map wemb) :
    (R.adjoinWire W).capsAround (l.map wemb) (u.map wemb) (r.map wemb) =
      (R.capsAround l u r).submatrix (Prod.map id (W.wordEquiv u).symm) (Prod.map id (wq W hK)) := by
  ext p q
  simp only [capsAround, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_fst, Prod.map_snd, id_eq]
  simp only [bentEquiv_wq W l u r hK, (W.wordEquiv u).symm.injective.eq_iff]
  rw [capMat_wemb W l, cupMat_wemb W r]

/-- The sandwich of an embedded map reads the original sandwich. -/
theorem sandwich_wemb {a b v u : List (Fin R.letters)} {a' b' v' u' : List (Fin (R.letters + 2))}
    (ha : a' = a.map wemb) (hb : b' = b.map wemb) (hv : v' = v.map wemb) (hu : u' = u.map wemb)
    (X' : Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim v')
      ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim u') L.K)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (hX : ∀ p q, X' p q = X (p.1, wq W hv p.2) (q.1, wq W hu q.2))
    (h₁ : a' ++ (v' ++ b') = (a ++ (v ++ b)).map wemb)
    (h₂ : a' ++ (u' ++ b') = (a ++ (u ++ b)).map wemb) (p q) :
    (R.adjoinWire W).sandwich (adjoinWire_laws laws hW) a' b' X' p q =
      R.sandwich laws a b X (p.1, wq W h₁ p.2) (q.1, wq W h₂ q.2) := by
  subst ha hb
  have hv' : v' ++ b.map wemb = (v ++ b).map wemb := by rw [hv, List.map_append]
  have hu' : u' ++ b.map wemb = (u ++ b).map wemb := by rw [hu, List.map_append]
  simp only [sandwich, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  rw [wq_append W h₁ rfl hv', wq_append W h₂ rfl hu', loopMap_apply, loopMap_apply, wordPassage_wemb laws hW]
  refine Fintype.sum_equiv (W.wordEquiv a).symm _ _ fun y₁ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun s' _ => ?_
  simp only [RefPassage.reindex, Matrix.submatrix_apply, Prod.map_apply, id_eq, extendRight, Matrix.of_apply]
  rw [hX, wq_append W hv' hv rfl, wq_append W hu' hu rfl]
  simp only [Equiv.apply_eq_iff_eq, Prod.map_fst, Prod.map_snd, id_eq]
  rfl

/-- The kernel at an embedded word reads the original kernel. -/
theorem kernYAt_wemb (z : R.Reg → L.K) (l u r : List (Fin R.letters))
    (A' : Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim ((l.map wemb ++ u.map wemb) ++ r.map wemb))
      ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim []) L.K)
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K)
    (h2 : (l.map wemb ++ u.map wemb) ++ r.map wemb = ((l ++ u) ++ r).map wemb)
    (hA : ∀ p q, A' p q = A (p.1, wq W h2 p.2) q)
    (hT : (R.adjoinWire W).revDual (l.map wemb) ++ ([] ++ (R.adjoinWire W).revDual (r.map wemb)) =
      (R.revDual l ++ ([] ++ R.revDual r)).map wemb)
    (p : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim (u.map wemb))
    (q : (R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim
      ((R.adjoinWire W).revDual (l.map wemb) ++ ([] ++ (R.adjoinWire W).revDual (r.map wemb)))) :
    (R.adjoinWire W).kernYAt (adjoinWire_laws laws hW) z (l.map wemb) (u.map wemb) (r.map wemb) A' p q =
      R.kernYAt laws z l u r A (Prod.map id (W.wordEquiv u).symm p) (Prod.map id (wq W hT) q) := by
  have hK : (R.adjoinWire W).revDual (l.map wemb) ++ (((l.map wemb ++ u.map wemb) ++ r.map wemb) ++
      (R.adjoinWire W).revDual (r.map wemb)) = (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)).map wemb := by
    rw [revDual_map_wemb W l, revDual_map_wemb W r]; simp only [List.map_append]
  unfold kernYAt
  rw [capsAround_wemb W l u r hK]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (wq W hK)) _ _ fun k => ?_
  rw [sandwich_wemb W laws hW (u := []) (revDual_map_wemb W l) (revDual_map_wemb W r) h2 rfl
    (A' * (R.adjoinWire W).cutMat z)
    (A * R.cutMat z) (fun p q => by
      simp only [Matrix.mul_apply]
      exact Fintype.sum_congr _ _ fun t => by rw [hA]; rfl) hK hT]
  rfl

omit W in
/-- The layer windows of heterogeneously equal data agree heterogeneously. -/
theorem layerWin_heq {R' : RecordDatum L} (laws' : R'.Laws) (z : R'.Reg → L.K) {u v u' v' : List (Fin R'.letters)}
    {m : Expr R'.signature u v} {m' : Expr R'.signature u' v'} (hu : u = u') (hv : v = v') (hm : HEq m m')
    {A : Matrix (R'.Reg × WordIdx R'.letterDim u) (R'.Reg × WordIdx R'.letterDim []) L.K}
    {A' : Matrix (R'.Reg × WordIdx R'.letterDim u') (R'.Reg × WordIdx R'.letterDim []) L.K} (hA : HEq A A') :
    HEq (R'.layerWin laws' z m A) (R'.layerWin laws' z m' A') := by
  subst hu hv
  cases hm
  cases hA
  rfl

omit W in
/-- The layer window words of heterogeneously equal expressions agree. -/
theorem layerWinW_heq {R' : RecordDatum L} {u v u' v' : List (Fin R'.letters)}
    {m : Expr R'.signature u v} {m' : Expr R'.signature u' v'} (hu : u = u') (hv : v = v') (hm : HEq m m') :
    layerWinW m = layerWinW m' := by
  subst hu hv
  cases hm
  rfl

omit W in
/-- The tensor product of expressions respects heterogeneous equality. -/
theorem tensor_heq {n : ℕ} {S : CouponSignature n} {a b c d a' b' c' d' : List (Fin n)}
    {f : Expr S a b} {f' : Expr S a' b'} {g : Expr S c d} {g' : Expr S c' d'} (ha : a = a') (hb : b = b')
    (hc : c = c') (hd : d = d') (hf : HEq f f') (hg : HEq g g') : HEq (Expr.tensor f g) (Expr.tensor f' g') := by
  subst ha hb hc hd
  cases hf
  cases hg
  rfl

/-- A transported matrix is heterogeneously the reindexed matrix. -/
theorem heq_submatrix_wq {x : List (Fin (R.letters + 2))} {w : List (Fin R.letters)} (h : x = w.map wemb)
    {Y : Type} (A : Matrix (R.Reg × WordIdx R.letterDim w) Y L.K) :
    HEq (A.submatrix (Prod.map id (wq W h)) id) (A.submatrix (Prod.map id (W.wordEquiv w).symm) id) := by
  subst h
  rfl

/-- The renumbering of the coordinates of a state on a word of `R` as a state of `R⁺`. -/
abbrev stR {w : List (Fin R.letters)}
    (A : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) :
    Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim (w.map wemb))
      ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim []) L.K :=
  A.submatrix (Prod.map id (W.wordEquiv w).symm) id

/-- The renumbering of the coordinates of an operator on a word of `R` as an operator of `R⁺`. -/
abbrev opR {w : List (Fin R.letters)} (B : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim (w.map wemb))
      ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim (w.map wemb)) L.K :=
  B.submatrix (Prod.map id (W.wordEquiv w).symm) (Prod.map id (W.wordEquiv w).symm)

/-- The layer window of an embedded cap layer reads the original layer window. -/
theorem layerWin_capLayer_wemb (z : R.Reg → L.K) (l r : List (Fin R.letters)) {u₀ v₀ : List (Fin R.letters)}
    {u' : List (Fin (R.letters + 2))} (hu : u' = u₀.map wemb)
    (κ' : Expr (R.adjoinWire W).signature u' (v₀.map wemb))
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K)
    (h2 : (l.map wemb ++ u') ++ r.map wemb = ((l ++ u₀) ++ r).map wemb) :
    (R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z
        (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) κ') (Expr.id (r.map wemb)))
        (A.submatrix (Prod.map id (wq W h2)) id) =
      (R.kernYAt laws z l u₀ r A * R.adj (R.kernYAt laws z l u₀ r A)).submatrix (Prod.map id (wq W hu))
        (Prod.map id (wq W hu)) := by
  subst hu
  have hT : (R.adjoinWire W).revDual (l.map wemb) ++ ([] ++ (R.adjoinWire W).revDual (r.map wemb)) =
      (R.revDual l ++ ([] ++ R.revDual r)).map wemb := by
    rw [revDual_map_wemb W l, revDual_map_wemb W r]; simp only [List.map_append, List.nil_append]
  have e := kernYAt_wemb W laws hW z l u₀ r (A.submatrix (Prod.map id (wq W h2)) id) A h2 (fun _ _ => rfl) hT
  have eY : (R.adjoinWire W).kernYAt (adjoinWire_laws laws hW) z (l.map wemb) (u₀.map wemb) (r.map wemb)
      (A.submatrix (Prod.map id (wq W h2)) id) = (R.kernYAt laws z l u₀ r A).submatrix
        (Equiv.prodCongr (Equiv.refl _) (wq W (rfl : u₀.map wemb = u₀.map wemb)))
        (Equiv.prodCongr (Equiv.refl _) (wq W hT)) := by
    ext p q
    exact e p q
  have hadj : ∀ {m n m' n' : Type} (M : Matrix m n L.K) (f : m' → m) (g : n' → n),
      (R.adjoinWire W).adj (M.submatrix f g) = (R.adj M).submatrix g f := fun _ _ _ => rfl
  change (R.adjoinWire W).kernYAt (adjoinWire_laws laws hW) z (l.map wemb) (u₀.map wemb) (r.map wemb)
      (A.submatrix (Prod.map id (wq W h2)) id) * (R.adjoinWire W).adj ((R.adjoinWire W).kernYAt
        (adjoinWire_laws laws hW) z (l.map wemb) (u₀.map wemb) (r.map wemb)
          (A.submatrix (Prod.map id (wq W h2)) id)) = _
  rw [eY, hadj, Matrix.submatrix_mul_equiv]
  rfl

omit W in
/-- The skeleton of a cap layer `(1_l ⊗ κ) ⊗ 1_r`. -/
def capShape {n : ℕ} : ExprSkel n → Bool
  | .tensor (.tensor (.id _) _) (.id _) => true
  | _ => false

omit W in
/-- The cap shape of a mapped skeleton is the cap shape. -/
theorem capShape_map {n n' : ℕ} (κ : ℕ → ℕ) (σ : Fin n → Fin n') (s : ExprSkel n) :
    capShape (s.map κ σ) = capShape s := by
  rcases s with _ | _ | _ | _ | ⟨f, g⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rcases f with _ | _ | _ | _ | ⟨f₁, _⟩ <;> try rfl
    rcases f₁ <;> rcases g <;> rfl

omit W in
/-- **Off the cap layers the window is empty and its operator zero.** -/
theorem layerWin_eq_zero_of_capShape {R' : RecordDatum L} (laws' : R'.Laws) (z : R'.Reg → L.K)
    {u v : List (Fin R'.letters)} (m : Expr R'.signature u v) (hm : capShape m.skel = false)
    (A : Matrix (R'.Reg × WordIdx R'.letterDim u) (R'.Reg × WordIdx R'.letterDim []) L.K) :
    layerWinW m = [] ∧ HEq (R'.layerWin laws' z m A)
      (0 : Matrix (R'.Reg × WordIdx R'.letterDim []) (R'.Reg × WordIdx R'.letterDim []) L.K) := by
  cases m
  case tensor a₁ b₁ a₂ b₂ f g =>
    cases f
    case tensor c₁ d₁ c₂ d₂ f₁ κ =>
      cases f₁
      case id =>
        cases g
        case id => exact absurd hm (by simp [Expr.skel, capShape])
        all_goals exact ⟨rfl, HEq.rfl⟩
      all_goals exact ⟨rfl, HEq.rfl⟩
    all_goals exact ⟨rfl, HEq.rfl⟩
  all_goals exact ⟨rfl, HEq.rfl⟩

/-- On the empty word, the operator of a matrix heterogeneously equal to zero is heterogeneously
    zero. -/
theorem opR_heq_zero {w : List (Fin R.letters)} (hw : w = [])
    (B : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
    (hB : HEq B (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)) :
    HEq (opR W B) (0 : Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim [])
      ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim []) L.K) := by
  subst hw
  obtain rfl := eq_of_heq hB
  exact heq_of_eq (by ext; rfl)

/-- The layer window of an embedded expression of cap shape is the operator of the original layer
window. -/
theorem layerWin_wembExpr_of_capShape (z : R.Reg → L.K) {w v : List (Fin R.letters)} (m : Expr R.signature w v)
    (hm : capShape m.skel = false)
    (A : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) :
    HEq ((R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z (wembExpr W m) (stR W A))
      (opR W (R.layerWin laws z m A)) := by
  have hm' : capShape (wembExpr W m).skel = false := by rw [skel_wembExpr, capShape_map]; exact hm
  obtain ⟨h1, e1⟩ := layerWin_eq_zero_of_capShape (adjoinWire_laws laws hW) z (wembExpr W m) hm' (stR W A)
  obtain ⟨h2, e2⟩ := layerWin_eq_zero_of_capShape laws z m hm A
  exact e1.trans (opR_heq_zero W h2 _ e2).symm

/-- The layer window of an embedded cap step is the operator of the original layer window. -/
theorem layerWin_wembExpr_cap (z : R.Reg → L.K) (l r : List (Fin R.letters)) {u₀ v₀ : List (Fin R.letters)}
    (κ : Expr R.signature u₀ v₀)
    (A : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u₀) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    HEq ((R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z
        (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r))) (stR W A))
      (opR W (R.layerWin laws z (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)) A)) := by
  have h2 : (l.map wemb ++ u₀.map wemb) ++ r.map wemb = ((l ++ u₀) ++ r).map wemb := by
    simp only [List.map_append]
  have hM : HEq (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r)))
      (Expr.tensor (Expr.tensor (Expr.id (l.map wemb)) (wembExpr W κ)) (Expr.id (r.map wemb))) :=
    (Legs.castExpr_heq _ _ _).trans (tensor_heq (List.map_append ..) (List.map_append ..) rfl rfl
      (Legs.castExpr_heq _ _ _) HEq.rfl)
  exact (layerWin_heq (adjoinWire_laws laws hW) z h2.symm (by simp only [List.map_append]) hM
    (heq_submatrix_wq W h2 A).symm).trans
    (heq_of_eq (layerWin_capLayer_wemb W laws hW z l r rfl (wembExpr W κ) A h2))

/-- The layer window word of an embedded cap step is the embedded word. -/
theorem layerWinW_wembExpr_cap (l r : List (Fin R.letters)) {u₀ v₀ : List (Fin R.letters)}
    (κ : Expr R.signature u₀ v₀) :
    layerWinW (wembExpr W (Expr.tensor (Expr.tensor (Expr.id l) κ) (Expr.id r))) = u₀.map wemb :=
  layerWinW_heq (by simp only [List.map_append]) (by simp only [List.map_append])
    ((Legs.castExpr_heq _ _ _).trans (tensor_heq (List.map_append ..) (List.map_append ..) rfl rfl
      (Legs.castExpr_heq _ _ _) (HEq.rfl : HEq (Expr.id (r.map wemb) : Expr (R.adjoinWire W).signature _ _)
        (Expr.id (r.map wemb)))))

/-- **The window of an image is the window of the expression, renumbered.** -/
theorem layerWin_wembExpr (z : R.Reg → L.K) {w v : List (Fin R.letters)} (m : Expr R.signature w v)
    (A : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K) :
    HEq ((R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z (wembExpr W m) (stR W A))
      (opR W (R.layerWin laws z m A)) := by
  by_cases hm : capShape m.skel = false
  · exact layerWin_wembExpr_of_capShape W laws hW z m hm A
  cases m
  case tensor a₁ b₁ a₂ b₂ f g =>
    cases f
    case tensor c₁ d₁ c₂ d₂ f₁ κ =>
      cases f₁
      case id =>
        cases g
        case id => exact layerWin_wembExpr_cap W laws hW z c₁ a₂ κ A
        all_goals exact absurd rfl hm
      all_goals exact absurd rfl hm
    all_goals exact absurd rfl hm
  all_goals exact absurd rfl hm

include laws hW in
/-- The layer window word of an embedded expression is the embedded word. -/
theorem layerWinW_wembExpr {w v : List (Fin R.letters)} (m : Expr R.signature w v) :
    layerWinW (wembExpr W m) = (layerWinW m).map wemb := by
  by_cases hm : capShape m.skel = false
  · have hm' : capShape (wembExpr W m).skel = false := by rw [skel_wembExpr, capShape_map]; exact hm
    rw [(layerWin_eq_zero_of_capShape (adjoinWire_laws laws hW) 0 (wembExpr W m) hm' 0).1,
      (layerWin_eq_zero_of_capShape laws 0 m hm 0).1]
    rfl
  cases m
  case tensor a₁ b₁ a₂ b₂ f g =>
    cases f
    case tensor c₁ d₁ c₂ d₂ f₁ κ =>
      cases f₁
      case id =>
        cases g
        case id => exact layerWinW_wembExpr_cap W c₁ a₂ κ
        all_goals exact absurd rfl hm
      all_goals exact absurd rfl hm
    all_goals exact absurd rfl hm
  all_goals exact absurd rfl hm

omit W in
/-- The prefix, its labels and the node of a spine at a depth. -/
def spineData {R' : RecordDatum L} {u v : List (Fin R'.letters)} (c : Expr R'.signature u v)
    (ℓ : Expr.Labels R'.Perms R'.readerCount c) (j : ℕ) :
    Σ w : List (Fin R'.letters), (Σ P : Expr R'.signature u w, Expr.Labels R'.Perms R'.readerCount P) ×
      (Σ v' : List (Fin R'.letters), Expr R'.signature w v') :=
  ⟨(R'.spinePrefix c j).1, ⟨(R'.spinePrefix c j).2, R'.spinePrefixLabels c ℓ j⟩, R'.spineNode c j⟩

/-- **The spine of the image of a cap system** is the image of its spine. -/
theorem spineData_wemb {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c) :
    ∀ (ℓ : Expr.Labels R.Perms R.readerCount c) (j : ℕ),
      spineData (wembExpr W c) (wembLabels W c ℓ) j =
        ⟨(R.spinePrefix c j).1.map wemb, ⟨wembExpr W (R.spinePrefix c j).2,
          wembLabels W (R.spinePrefix c j).2 (R.spinePrefixLabels c ℓ j)⟩, ⟨_, wembExpr W (R.spineNode c j).2⟩⟩ := by
  induction hc with
  | done => intro ℓ j; cases j <;> rfl
  | @cap l r k hk rest _ ih =>
    intro ℓ j
    cases j with
    | zero => rfl
    | succ j =>
      let m := Expr.tensor (Expr.tensor (Expr.id l) (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) []))
        (Expr.id r)
      let G : (Σ w : List (Fin (R.letters + 2)),
          (Σ P : Expr (R.adjoinWire W).signature ((l ++ [] ++ r).map wemb) w,
            Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount P) ×
          (Σ v' : List (Fin (R.letters + 2)), Expr (R.adjoinWire W).signature w v')) →
          (Σ w : List (Fin (R.letters + 2)),
          (Σ P : Expr (R.adjoinWire W).signature (((l ++ R.signature.input k) ++ r).map wemb) w,
            Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount P) ×
          (Σ v' : List (Fin (R.letters + 2)), Expr (R.adjoinWire W).signature w v')) := fun D =>
        ⟨D.1, ⟨Expr.comp (wembExpr W m) D.2.1.1, (ℓ.1, wembLabels W m ℓ.2.1, D.2.1.2)⟩, D.2.2⟩
      exact congrArg G (ih ℓ.2.2 j)

/-- The term of an embedded expression with embedded labels is the state of the original term. -/
theorem termX_wembExpr_stR {u : List (Fin R.letters)} (e : Expr R.signature [] u)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) (wembLabels W e ℓ) = stR W (R.termX laws e ℓ) :=
  termX_wembExpr W laws hW e ℓ

/-- **The window operators along the spine of the image of a record expression** are those of the expression,
renumbered. -/
theorem spineWin_wemb_heq (z : R.Reg → L.K) {w₀ : List (Fin R.letters)} (T : Expr R.signature [] w₀)
    {c : Expr R.signature w₀ []} (hc : IsCapSystem c) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp T c))
    (n : ℕ) :
    layerWinW ((R.adjoinWire W).spineNode (wembExpr W (Expr.comp T c)) n).2 =
        (layerWinW (R.spineNode (Expr.comp T c) n).2).map wemb ∧
      HEq ((R.adjoinWire W).spineWin (adjoinWire_laws laws hW) z (wembExpr W (Expr.comp T c))
        (wembLabels W (Expr.comp T c) ℓ) n) (opR W (R.spineWin laws z (Expr.comp T c) ℓ n)) := by
  cases n with
  | zero =>
    refine ⟨layerWinW_wembExpr W laws hW T, ?_⟩
    have e : (R.adjoinWire W).termX (adjoinWire_laws laws hW) (Expr.id []) ℓ.1 =
        stR W (R.termX laws (Expr.id []) ℓ.1) :=
      termX_wembExpr_stR W laws hW (Expr.id []) ℓ.1
    change HEq ((R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z (wembExpr W T)
      ((R.adjoinWire W).termX (adjoinWire_laws laws hW) (Expr.id []) ℓ.1)) _
    rw [e]
    exact layerWin_wembExpr W laws hW z T _
  | succ j =>
    let Ψ : (Σ w : List (Fin (R.letters + 2)),
        (Σ P : Expr (R.adjoinWire W).signature (w₀.map wemb) w,
          Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount P) ×
        (Σ v' : List (Fin (R.letters + 2)), Expr (R.adjoinWire W).signature w v')) →
        Σ x : List (Fin (R.letters + 2)), Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim x)
          ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim x) L.K := fun D =>
      ⟨layerWinW D.2.2.2, (R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z D.2.2.2
        ((R.adjoinWire W).termX (adjoinWire_laws laws hW) (Expr.comp (wembExpr W T) D.2.1.1)
          (ℓ.1, wembLabels W T ℓ.2.1, D.2.1.2))⟩
    have e := termX_wembExpr_stR W laws hW (Expr.comp T (R.spinePrefix c j).2)
      (ℓ.1, ℓ.2.1, R.spinePrefixLabels c ℓ.2.2 j)
    have hΨ : (⟨layerWinW ((R.adjoinWire W).spineNode (wembExpr W c) j).2,
        (R.adjoinWire W).spineWin (adjoinWire_laws laws hW) z (wembExpr W (Expr.comp T c))
          (wembLabels W (Expr.comp T c) ℓ) (j + 1)⟩ : Σ x : List (Fin (R.letters + 2)),
          Matrix ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim x)
            ((R.adjoinWire W).Reg × WordIdx (R.adjoinWire W).letterDim x) L.K) =
        ⟨layerWinW (wembExpr W (R.spineNode c j).2), (R.adjoinWire W).layerWin (adjoinWire_laws laws hW) z
          (wembExpr W (R.spineNode c j).2)
          (stR W (R.termX laws (Expr.comp T (R.spinePrefix c j).2) (ℓ.1, ℓ.2.1, R.spinePrefixLabels c ℓ.2.2 j)))⟩ := by
      rw [← e]
      exact congrArg Ψ (spineData_wemb W hc ℓ.2.2 j)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hΨ
    exact ⟨h1.trans (layerWinW_wembExpr W laws hW _), h2.trans (layerWin_wembExpr W laws hW z _ _)⟩

omit W in
/-- Traces of heterogeneously equal products agree. -/
theorem trace_mul_heq {R' : RecordDatum L} {x y : List (Fin R'.letters)} (h : x = y)
    {A A' : Matrix (R'.Reg × WordIdx R'.letterDim x) (R'.Reg × WordIdx R'.letterDim x) L.K}
    {B B' : Matrix (R'.Reg × WordIdx R'.letterDim y) (R'.Reg × WordIdx R'.letterDim y) L.K}
    (hA : HEq A B) (hA' : HEq A' B') : Matrix.trace (A * A') = Matrix.trace (B * B') := by
  subst h
  cases hA
  cases hA'
  rfl

/-- The trace of a product of operators is the trace of the product. -/
theorem trace_opR_mul {w : List (Fin R.letters)}
    (B B' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K) :
    Matrix.trace (opR W B * opR W B') = Matrix.trace (B * B') := by
  have h : opR W B * opR W B' = (B * B').submatrix (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm)
      (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm) :=
    Matrix.submatrix_mul_equiv B B' (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm)
      (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm) (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm)
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (W.wordEquiv w).symm) _ _ fun _ => rfl

/-- **The traces of the window operators along the spine of an image** are those of the expression. -/
theorem trace_spineWin_wembExpr (z : R.Reg → L.K) {w₀ : List (Fin R.letters)} (T : Expr R.signature [] w₀)
    {c : Expr R.signature w₀ []} (hc : IsCapSystem c) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount (Expr.comp T c))
    (n : ℕ) :
    Matrix.trace ((R.adjoinWire W).spineWin (adjoinWire_laws laws hW) z (wembExpr W (Expr.comp T c))
        (wembLabels W (Expr.comp T c) ℓ) n *
      (R.adjoinWire W).spineWin (adjoinWire_laws laws hW) z (wembExpr W (Expr.comp T c))
        (wembLabels W (Expr.comp T c) ℓ') n) =
      Matrix.trace (R.spineWin laws z (Expr.comp T c) ℓ n * R.spineWin laws z (Expr.comp T c) ℓ' n) := by
  obtain ⟨hx, e⟩ := spineWin_wemb_heq W laws hW z T hc ℓ n
  obtain ⟨-, e'⟩ := spineWin_wemb_heq W laws hW z T hc ℓ' n
  rw [trace_mul_heq hx e e', trace_opR_mul]

/-- **The trace ratio of the cut at the domain of the tests of `R⁺`** (for Lemma 15.23): at
the image in `R⁺ = R.adjoinWire W` of a tree state followed by a cap system, for a central idempotent `c` passing
every letter of `R`, the scalar assertion at the root of `R` gives the trace equation of the window operators at the
cut `h c` and at the root, as at `R` (`trace_spineWin_cut_eq`): the window operators of the image are those of the
expression, renumbered (`trace_spineWin_wembExpr`). -/
theorem trace_spineWin_cut_eq_wemb (hs : R.Snake) (hb : R.StandardBends) (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) {c : R.Reg → L.K} (hc : R.LetterCentral laws c) (hcc : R.prod c c = c)
    {P : Fin R.signature.coupons → Prop} {w : List (Fin (R.letters + 2))}
    (t : Expr (R.adjoinWire W).signature [] w) (c' : Expr (R.adjoinWire W).signature w [])
    (hd : WembDom W laws P t c')
    (ℓ ℓ' : Expr.Labels (R.adjoinWire W).Perms (R.adjoinWire W).readerCount (Expr.comp (Bend.readAll t) c'))
    (n : ℕ) (htop : (R.adjoinWire W).topLabel _ ℓ = 1) (htop' : (R.adjoinWire W).topLabel _ ℓ' = 1) :
    (R.adjoinWire W).rootMat.trace *
        Matrix.trace ((R.adjoinWire W).spineWin (adjoinWire_laws laws hW) (R.prod R.root c)
            (Expr.comp (Bend.readAll t) c') ℓ n *
          (R.adjoinWire W).spineWin (adjoinWire_laws laws hW) (R.prod R.root c) (Expr.comp (Bend.readAll t) c') ℓ' n) =
      ((R.adjoinWire W).cutMat (R.prod R.root c)).trace *
        Matrix.trace ((R.adjoinWire W).spineWin (adjoinWire_laws laws hW) R.root (Expr.comp (Bend.readAll t) c') ℓ n *
          (R.adjoinWire W).spineWin (adjoinWire_laws laws hW) R.root (Expr.comp (Bend.readAll t) c') ℓ' n) := by
  obtain ⟨w₀, t₀, c₀, hw, rfl, rfl, -, hcs, -⟩ := hd
  subst hw
  have he : Expr.comp (Bend.readAll (castExpr rfl rfl (wembExpr W t₀))) (castExpr rfl rfl (wembExpr W c₀)) =
      wembExpr W (Expr.comp (Bend.readAll t₀) c₀) := by
    show Expr.comp (Bend.readAll (wembExpr W t₀)) (wembExpr W c₀) = Expr.comp (wembExpr W (Bend.readAll t₀)) _
    rw [wembExpr_readAll]
  revert ℓ ℓ' htop htop'
  rw [he]
  intro ℓ ℓ' htop htop'
  obtain ⟨ℓ₀, rfl⟩ := (wembLabels W (Expr.comp (Bend.readAll t₀) c₀)).surjective ℓ
  obtain ⟨ℓ₀', rfl⟩ := (wembLabels W (Expr.comp (Bend.readAll t₀) c₀)).surjective ℓ'
  rw [topLabel_wembExpr] at htop htop'
  rw [trace_spineWin_wembExpr W laws hW _ _ hcs, trace_spineWin_wembExpr W laws hW _ _ hcs]
  exact trace_spineWin_cut_eq laws hs hb hRS hself hc hcc _ ℓ₀ ℓ₀' n (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) htop htop'

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
