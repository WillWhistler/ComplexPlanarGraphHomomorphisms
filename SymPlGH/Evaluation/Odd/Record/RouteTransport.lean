module

public import SymPlGH.Evaluation.Odd.Record.SiteTransport
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Overlap.SignSquare
public import SymPlGH.Evaluation.Odd.Record.DiagWordAlgebra
public import SymPlGH.Evaluation.Odd.Phase.CheckEntries

/-!
# Graded routings act on the tensors of states by graded reindexing

Lemma 15.24 (the graded place permutations of `H_T`; the sign rule
of the free graded-commutative algebra on the matrix units).

For a bijection `e` of the positions of a word `E` onto those of a word `U` carrying letters to equal
letters, the conjugation of operator coordinates by the graded routing `gradedRoute E U (eFun e)` is,
on the tensors of the coordinates, the graded reindexing `permVecE sitePar e` with the Koszul sign of
the parities `p(s) + p(s')` of the matrix units (`tvec_conj`). The sign identity behind it
(`conj_sign_identity`): the exponent `τ` of the coordinates and the routing exponents of the rows and
the columns add up to the Koszul exponent of the matrix units and the exponent `τ` after reindexing.

The routing map of a letter-preserving bijection of positions exists at every member of the phase calculation over
an abstract action and acts by the graded routing of the bijection (`PhaseComp.exists_routeMor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx siteParity wordParity sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

/-! ## The sign identity -/

/-- A sign identity for conjugating a routed diagonal: the exponents of rows and columns combine as
a double sum over the order of `g`. -/
theorem conj_sign_identity {n : ℕ} {β : Type} [LinearOrder β] (g : Fin n → β)
    (hg : Function.Injective g)
    (r c : Fin n → ZMod 2) :
    (∑ i, ∑ j, if i < j then c i * (r j + c j) else 0) +
        (∑ i, ∑ j, if i < j ∧ g j < g i then r i * r j else 0) +
        (∑ i, ∑ j, if i < j ∧ g j < g i then c i * c j else 0) =
      (∑ i, ∑ j, if g i < g j ∧ j < i then (r i + c i) * (r j + c j) else 0) +
        (∑ i, ∑ j, if g i < g j then c i * (r j + c j) else 0) := by
  set H : Fin n → Fin n → ZMod 2 := fun i j =>
    (if i < j then c i * (r j + c j) else 0) + (if i < j ∧ g j < g i then r i * r j else 0) +
      (if i < j ∧ g j < g i then c i * c j else 0) +
      (if g i < g j ∧ j < i then (r i + c i) * (r j + c j) else 0) +
      (if g i < g j then c i * (r j + c j) else 0) with hH
  have key := sum_pairs_eq_zero' H (fun _ _ => 1) (fun _ _ => rfl) (fun i => by simp [hH])
    (fun i j hij => by
      have hgij : g i ≠ g j := hg.ne hij
      have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases lt_or_gt_of_ne hij with h | h <;> rcases lt_or_gt_of_ne hgij with h' | h' <;>
        simp only [hH, h, h', not_lt.mpr h.le, not_lt.mpr h'.le, and_true,
          and_false, ite_true, ite_false, add_zero, zero_add] <;>
        rcases hcases (r i) with hr | hr <;> rcases hcases (c i) with hc | hc <;>
        rcases hcases (r j) with hr' | hr' <;> rcases hcases (c j) with hc' | hc' <;>
        simp only [hr, hc, hr', hc'] <;> decide)
  simp only [mul_one, hH, Finset.sum_add_distrib] at key
  refine (eq_neg_of_add_eq_zero_left ?_).trans (ZMod.neg_eq_self_mod_two _)
  linear_combination key

/-! ## Positions of coordinates -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
open VerificationData (iteFalse iteTrue)

/-- The positional routing of a bijection of positions: the position `p` of the target reads the
position `e⁻¹ p` of the source. -/
def eFun {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length) (p : ℕ) : ℕ :=
  if h : p < U.length then (e.symm ⟨p, h⟩).val else p

/-- The routing function of an equivalence reads the inverse at each position. -/
theorem eFun_val {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length) (i : Fin U.length) :
    eFun e i.val = (e.symm i).val := by
  simp [eFun, i.isLt]

/-- The routing function of an equivalence matching the letters is a valid route. -/
theorem routeValid_eFun {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) : RouteValid E U (eFun e) where
  len := eq_of_finEquiv e
  lt p hp := by
    rw [eFun_val e ⟨p, hp⟩]
    exact (e.symm _).isLt
  inj p hp p' hp' h := by
    rw [eFun_val e ⟨p, hp⟩, eFun_val e ⟨p', hp'⟩] at h
    exact congrArg Fin.val (e.symm.injective (Fin.ext h))
  letter p hp := by
    rw [eFun_val e ⟨p, hp⟩, List.getElem?_eq_getElem (e.symm _).isLt, List.getElem?_eq_getElem hp]
    have := hlet (e.symm ⟨p, hp⟩)
    rw [Equiv.apply_symm_apply] at this
    simpa using this

/-- The row index at position `i` of a site index is the row index of its site there. -/
theorem idxAt_rowOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U) (i : ℕ) (hi : i < U.length),
    idxAt (V := V) (spinorDensity.rowOf z) i = (vOf z ⟨i, hi⟩).2.1.val
  | [], _, _, hi => absurd hi (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: U, z, i + 1, hi => idxAt_rowOf (U := U) z.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The column index at position `i` of a site index is the column index of its site there. -/
theorem idxAt_colOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U) (i : ℕ) (hi : i < U.length),
    idxAt (V := V) (spinorDensity.colOf z) i = (vOf z ⟨i, hi⟩).2.2.val
  | [], _, _, hi => absurd hi (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: U, z, i + 1, hi => idxAt_colOf (U := U) z.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The row degree at position `i` of a site index is the row parity of its site there. -/
theorem degAt_rowOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U) (i : ℕ) (hi : i < U.length),
    degAt (V := V) (spinorDensity.rowOf z) i = rowPar (vOf z ⟨i, hi⟩)
  | [], _, _, hi => absurd hi (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: U, z, i + 1, hi => degAt_rowOf (U := U) z.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The column degree at position `i` of a site index is the column parity of its site there. -/
theorem degAt_colOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U) (i : ℕ) (hi : i < U.length),
    degAt (V := V) (spinorDensity.colOf z) i = colPar (vOf z ⟨i, hi⟩)
  | [], _, _, hi => absurd hi (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: U, z, i + 1, hi => degAt_colOf (U := U) z.2 i (Nat.lt_of_succ_lt_succ hi)

/-- The site at position zero of an index of `a :: U` is its head. -/
theorem vOf_zero' (a : Fin V.pieces) (U : List (Fin V.pieces)) (z : WordSiteIdx S (a :: U)) :
    vOf z (0 : Fin (U.length + 1)) = ⟨a, z.1⟩ := rfl

/-- The site at position `i + 1` of an index of `a :: U` is the site of its tail at `i`. -/
theorem vOf_succ' (a : Fin V.pieces) (U : List (Fin V.pieces)) (z : WordSiteIdx S (a :: U))
    (i : Fin U.length) : vOf z i.succ = vOf z.2 i := rfl

/-- The exponent `τ` of a coordinate as a sum over pairs of positions. -/
theorem signExp_eq : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U),
    spinorDensity.signExp z =
      ∑ i : Fin U.length, ∑ j : Fin U.length, if i < j then colPar (vOf z i) * sitePar (vOf z j) else 0
  | [], _ => by simp [spinorDensity.signExp]
  | a :: U, z => by
    have ih := signExp_eq (U := U) z.2
    change V.parity a z.1.2.val * wordParity S z.2 + spinorDensity.signExp z.2 =
      ∑ i : Fin (U.length + 1), ∑ j : Fin (U.length + 1),
        if i < j then colPar (vOf z i) * sitePar (vOf z j) else 0
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, lt_self_iff_false, ite_false, zero_add, Fin.succ_pos, ite_true,
      Fin.not_lt_zero, Fin.succ_lt_succ_iff, vOf_succ', vOf_zero']
    rw [ih, ← sum_sitePar_vOf z.2, Finset.mul_sum]
    rfl

/-- The routing exponent of the rows of a coordinate as a sum over pairs of positions. -/
theorem routeExp_rowOf {U : List (Fin V.pieces)} (f : ℕ → ℕ) (z : WordSiteIdx S U) :
    routeExp U f (spinorDensity.rowOf z) =
      ∑ i : Fin U.length, ∑ j : Fin U.length,
        if i < j ∧ f j.val < f i.val then rowPar (vOf z i) * rowPar (vOf z j) else 0 := by
  unfold routeExp
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [degAt_rowOf z i.val i.isLt, degAt_rowOf z j.val j.isLt]
  simp only [Fin.lt_def]

/-- The route exponent of the column of a site index is the sum of column parities over inverted
pairs. -/
theorem routeExp_colOf {U : List (Fin V.pieces)} (f : ℕ → ℕ) (z : WordSiteIdx S U) :
    routeExp U f (spinorDensity.colOf z) =
      ∑ i : Fin U.length, ∑ j : Fin U.length,
        if i < j ∧ f j.val < f i.val then colPar (vOf z i) * colPar (vOf z j) else 0 := by
  unfold routeExp
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [degAt_colOf z i.val i.isLt, degAt_colOf z j.val j.isLt]
  simp only [Fin.lt_def]

/-! ## Entries of conjugated operators -/

/-- For a surjective route, the graded route is a signed indicator. -/
theorem gradedRoute_eq_ite {E U : List (Fin V.pieces)} {f : ℕ → ℕ}
    (hsurj : ∀ q < E.length, ∃ p < U.length, f p = q) {r : WordIdx V.spin U} {x₀ : WordIdx V.spin E}
    (h₀ : ∀ p < U.length, idxAt r p = idxAt x₀ (f p)) (x : WordIdx V.spin E) :
    gradedRoute E U f r x = if x = x₀ then sgn ℂ (routeExp U f r) else 0 := by
  rw [gradedRoute_apply]
  by_cases hx : x = x₀
  · subst hx
    rw [iteTrue _ _ h₀, iteTrue _ _ rfl]
  · rw [iteFalse _ _ hx, iteFalse]
    intro hc
    apply hx
    refine idx_ext fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := hsurj q hq
    rw [← hc p hp, h₀ p hp]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- Complex signs are real. -/
alias star_sgn := SymPlGH.Evaluation.Odd.Record.star_sgn_eq_sgn

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
open VerificationData (bitSign_eq_sgn conj_sign_identity star_sgn)

/-- For a surjective route, conjugating `X` by the graded route gives signed entries of `X`. -/
theorem conj_apply_eq {E U : List (Fin V.pieces)} {f : ℕ → ℕ}
    (hsurj : ∀ q < E.length, ∃ p < U.length, f p = q) (X : Matrix (WordIdx V.spin E) (WordIdx V.spin E) ℂ)
    {r c : WordIdx V.spin U} {r₀ c₀ : WordIdx V.spin E} (hr : ∀ p < U.length, idxAt r p = idxAt r₀ (f p))
    (hc : ∀ p < U.length, idxAt c p = idxAt c₀ (f p)) :
    (gradedRoute E U f * X * (gradedRoute E U f)ᴴ) r c =
      sgn ℂ (routeExp U f r) * sgn ℂ (routeExp U f c) * X r₀ c₀ := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gradedRoute_eq_ite hsurj hr,
    gradedRoute_eq_ite hsurj hc, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    apply_ite star, star_zero, mul_ite, mul_zero, star_sgn]
  ring

/-! ## The conjugation of coordinates as a graded reindexing -/

/-- **Graded routings act on tensors of coordinates by graded reindexing.** -/
theorem tvec_conj {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) (X : Matrix (WordIdx V.spin E) (WordIdx V.spin E) ℂ) :
    V.tvec U (fun z => opCoords U (gradedRoute E U (eFun e) * X * (gradedRoute E U (eFun e))ᴴ) z ()) =
      permVecE sitePar e (V.tvec E fun z => opCoords E X z ()) := by
  have hsurj : ∀ q < E.length, ∃ p < U.length, eFun e p = q := fun q hq =>
    ⟨(e ⟨q, hq⟩).val, (e _).isLt, by rw [eFun_val e (e ⟨q, hq⟩)]; simp⟩
  funext v
  rw [permVecE_apply]
  by_cases hv : ∃ z : WordSiteIdx S U, vOf z = v
  · obtain ⟨z, rfl⟩ := hv
    obtain ⟨z', hz'⟩ := exists_vOf (U := E) (fun a => vOf z (e a)) (fun a => (hlet a).symm)
    have hz'i : ∀ i : Fin U.length, vOf z' (e.symm i) = vOf z i := fun i => by
      simp only [hz', Equiv.apply_symm_apply]
    rw [← hz', tvec_vOf, tvec_vOf]
    have hr : ∀ p < U.length, idxAt (V := V) (spinorDensity.rowOf z) p =
        idxAt (V := V) (spinorDensity.rowOf z') (eFun e p) := fun p hp => by
      rw [idxAt_rowOf z p hp, eFun_val e ⟨p, hp⟩, idxAt_rowOf z' _ (e.symm _).isLt]
      simp only [Fin.eta]
      exact (congrArg (fun w : V.SiteVar => (w.2.1 : ℕ)) (hz'i ⟨p, hp⟩)).symm
    have hc : ∀ p < U.length, idxAt (V := V) (spinorDensity.colOf z) p =
        idxAt (V := V) (spinorDensity.colOf z') (eFun e p) := fun p hp => by
      rw [idxAt_colOf z p hp, eFun_val e ⟨p, hp⟩, idxAt_colOf z' _ (e.symm _).isLt]
      simp only [Fin.eta]
      exact (congrArg (fun w : V.SiteVar => (w.2.2 : ℕ)) (hz'i ⟨p, hp⟩)).symm
    simp only [opCoords, Matrix.of_apply]
    rw [conj_apply_eq hsurj X hr hc]
    have key : spinorDensity.signExp z + routeExp U (eFun e) (spinorDensity.rowOf z) +
        routeExp U (eFun e) (spinorDensity.colOf z) =
        invSumE e (fun a => sitePar (vOf z (e a))) + spinorDensity.signExp z' := by
      rw [signExp_eq, signExp_eq, routeExp_rowOf, routeExp_colOf]
      have hD : invSumE e (fun a => sitePar (vOf z (e a))) =
          ∑ i : Fin U.length, ∑ j : Fin U.length, if e.symm i < e.symm j ∧ j < i then
            (rowPar (vOf z i) + colPar (vOf z i)) * (rowPar (vOf z j) + colPar (vOf z j)) else 0 := by
        unfold invSumE
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Equiv.apply_symm_apply, sitePar_eq]
      have hF : (∑ a : Fin E.length, ∑ b : Fin E.length,
          if a < b then colPar (vOf z' a) * sitePar (vOf z' b) else 0) =
          ∑ i : Fin U.length, ∑ j : Fin U.length, if e.symm i < e.symm j then
            colPar (vOf z i) * (rowPar (vOf z j) + colPar (vOf z j)) else 0 := by
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hz'i, sitePar_eq]
      rw [hD, hF]
      have hcond : ∀ i j : Fin U.length, (eFun e j.val < eFun e i.val) ↔ e.symm j < e.symm i := by
        intro i j
        rw [eFun_val, eFun_val, Fin.lt_def]
      simp only [hcond, sitePar_eq]
      exact conj_sign_identity (fun i => e.symm i) e.symm.injective (fun i => rowPar (vOf z i))
        (fun i => colPar (vOf z i))
    rw [bitSign_eq_sgn]
    calc sgn ℂ (spinorDensity.signExp z) * (sgn ℂ (routeExp U (eFun e) (spinorDensity.rowOf z)) *
          sgn ℂ (routeExp U (eFun e) (spinorDensity.colOf z)) *
            X (spinorDensity.rowOf z') (spinorDensity.colOf z'))
        = sgn ℂ (spinorDensity.signExp z + routeExp U (eFun e) (spinorDensity.rowOf z) +
            routeExp U (eFun e) (spinorDensity.colOf z)) *
            X (spinorDensity.rowOf z') (spinorDensity.colOf z') := by
          rw [sgn_add, sgn_add]; ring
      _ = _ := by rw [key, sgn_add]; ring
  · rw [tvec_eq_zero _ hv, tvec_eq_zero, mul_zero]
    rintro ⟨z', hz'⟩
    apply hv
    refine exists_vOf v fun i => ?_
    have h1 := congrFun hz' (e.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1, vOf_fst, hlet, Equiv.apply_symm_apply]

/-! ## Operator coordinates are a bijection -/

/-- The coordinate with prescribed rows and columns. -/
def ofRowCol : ∀ {U : List (Fin V.pieces)}, WordIdx V.spin U → WordIdx V.spin U → WordSiteIdx S U
  | [], _, _ => ()
  | _ :: _, r, c => ((r.1, c.1), ofRowCol r.2 c.2)

/-- The row of the site index built from a row and a column is the row. -/
theorem rowOf_ofRowCol : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.rowOf (ofRowCol (V := V) r c) = r
  | [], _, _ => rfl
  | _ :: U, r, c => by
    show (r.1, spinorDensity.rowOf (ofRowCol (V := V) (U := U) r.2 c.2)) = r
    rw [rowOf_ofRowCol]

/-- The column of the site index built from a row and a column is the column. -/
theorem colOf_ofRowCol : ∀ {U : List (Fin V.pieces)} (r c : WordIdx V.spin U),
    spinorDensity.colOf (ofRowCol (V := V) r c) = c
  | [], _, _ => rfl
  | _ :: U, r, c => by
    show (c.1, spinorDensity.colOf (ofRowCol (V := V) (U := U) r.2 c.2)) = c
    rw [colOf_ofRowCol]

/-- The site index built from the row and column of a site index is the index. -/
theorem ofRowCol_rowOf_colOf : ∀ {U : List (Fin V.pieces)} (z : WordSiteIdx S U),
    ofRowCol (V := V) (spinorDensity.rowOf z) (spinorDensity.colOf z) = z
  | [], _ => rfl
  | _ :: U, z => by
    show ((z.1.1, z.1.2), ofRowCol (V := V) (U := U) (spinorDensity.rowOf z.2)
      (spinorDensity.colOf z.2)) = z
    rw [ofRowCol_rowOf_colOf]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The square of a sign is one. -/
alias sgn_mul_self := SymPlGH.Evaluation.Odd.Record.sgn_mul_self

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity
open VerificationData (sgn_mul_self)

/-- The operator with prescribed coordinates. -/
def opMat (U : List (Fin V.pieces)) (y : WordSiteIdx S U → ℂ) :
    Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ :=
  Matrix.of fun r c => sgn ℂ (spinorDensity.signExp (ofRowCol (V := V) r c)) * y (ofRowCol r c)

/-- The coordinates of the operator of `y` are `y`. -/
theorem opCoords_opMat (U : List (Fin V.pieces)) (y : WordSiteIdx S U → ℂ) (z : WordSiteIdx S U) :
    opCoords U (opMat U y) z () = y z := by
  simp only [opCoords, opMat, Matrix.of_apply, ofRowCol_rowOf_colOf, ← mul_assoc, sgn_mul_self,
    one_mul]

/-- The operator of the coordinates of `X` is `X`. -/
theorem opMat_opCoords (U : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    opMat U (fun z => opCoords U X z ()) = X := by
  ext r c
  simp only [opCoords, opMat, Matrix.of_apply, rowOf_ofRowCol, colOf_ofRowCol, ← mul_assoc,
    sgn_mul_self, one_mul]

/-- Operators are determined by their coordinates. -/
theorem opCoords_injective (U : List (Fin V.pieces)) {X Y : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ}
    (h : opCoords U X = opCoords U Y) : X = Y := by
  rw [← opMat_opCoords U X, ← opMat_opCoords U Y, h]

/-- Every site matrix from the empty word is the coordinates of an operator. -/
theorem exists_opCoords {U : List (Fin V.pieces)} (y : SiteMatrix ℂ S [] U) :
    ∃ X, y = opCoords U X := by
  refine ⟨opMat U fun z => y z (), ?_⟩
  ext z u
  rw [opCoords_opMat]

/-! ## Routing maps of bijections of positions -/

/-- The list of positions of the routing of a bijection of positions. -/
def ordOf {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length) : List ℕ :=
  List.ofFn fun i : Fin U.length => (e.symm i).val

/-- The order of an equivalence read at `p` is its routing function at `p`. -/
theorem getD_ordOf {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length) (p : ℕ)
    (hp : p < U.length) : (ordOf e).getD p 0 = eFun e p := by
  rw [ordOf, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_ofFn, eFun_val e ⟨p, hp⟩]

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

end VerificationData

/-! ## Routing maps of bijections of positions at a member -/

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (RouteValid eFun ordOf routeValid_eFun getD_ordOf)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The routing map of a letter-preserving bijection of positions** exists at the member and acts by the graded
routing of the bijection. -/
theorem exists_routeMor {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) :
    ∃ φ : C.NMor E U, routeMor C E U (ordOf e) = some φ ∧ ConjBy φ (eFun e) := by
  have hnd : (ordOf e).Nodup := by
    refine List.nodup_ofFn.mpr fun i j h => e.symm.injective (Fin.ext h)
  have hlen : (ordOf e).length = U.length := by simp [ordOf]
  have hv : RouteValid E U (fun p => (ordOf e).getD p 0) :=
    (routeValid_eFun e hlet).congr fun p hp => (getD_ordOf e p hp).symm
  obtain ⟨φ, hφ⟩ := routeMor_exists (C := C) U E (ordOf e) hnd hlen hv
  obtain ⟨-, -, hc, -⟩ := routeMor_spec U E (ordOf e) φ hnd hφ
  exact ⟨φ, hφ, hc.congr fun p hp => getD_ordOf e p hp⟩

end PhaseComp

namespace VerificationData
open VerShared (eFun exists_opCoords gradedRoute opCoords ordOf sitePar tvec_conj)

variable {V : VerificationData R laws}

/-- **The routing map of a letter-preserving bijection of positions** exists and acts by the graded
routing of the bijection (`PhaseComp.exists_routeMor` at the verification data). -/
theorem exists_routeMor {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) :
    ∃ φ : V.NMor E U, routeMor V E U (ordOf e) = some φ ∧ ConjBy φ (eFun e) := by
  obtain ⟨φ, hφ, hc⟩ := PhaseComp.exists_routeMor (C := V.phaseComp) e hlet
  exact ⟨φ, (routeMor_eq E U (ordOf e)).symm.trans hφ, hc⟩

/-- **A map acting by the graded routing of a bijection reindexes the tensors of states.** -/
theorem stVec_comp_of_conjBy {E U : List (Fin V.pieces)} (e : Fin E.length ≃ Fin U.length)
    (hlet : ∀ a, E.get a = U.get (e a)) {φ : V.NMor E U} (hφ : ConjBy φ (eFun e)) (f : V.NMor [] E) :
    stVec (φ.comp f) = permVecE sitePar e (stVec f) := by
  by_cases hE : V.LiveWord E
  swap
  · have hU : ¬ V.LiveWord U := fun h => hE fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have e1 : E[i] = U.get (e ⟨i, hi⟩) := hlet ⟨i, hi⟩
      rw [e1]
      exact h _ (by simp)
    rw [stVec_eq_zero_of_not_liveWord _ hU, stVec_eq_zero_of_not_liveWord f hE, map_zero]
  obtain ⟨X, hX⟩ := exists_opCoords f.ω
  have h1 : (φ.comp f).ω = opCoords U (gradedRoute E U (eFun e) * X * (gradedRoute E U (eFun e))ᴴ) := by
    rw [NMor.ω_comp, hX, hφ hE X]
  unfold stVec
  rw [h1, hX]
  exact tvec_conj e hlet X

end VerificationData

end SymPlGH.Evaluation.Odd.Record
