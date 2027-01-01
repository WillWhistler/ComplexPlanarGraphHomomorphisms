module

public import SymPlGH.Paper.Section44PrintedAnyEncode
public import SymPlGH.Paper.Section44PrintedAnyMatch
public import SymPlGH.Paper.Section44AnyPeriodRegauge

/-!
# The re-gauge of candidate data in any encoding passes the check

Candidate data (Section 42.1) of a sorted sheet, given by any numbers that describe them (`Encodes w P`: the
classes in any numbering, the split, the periods, and the two-power table and the two-power parts of the moments as
any exponents of `ζ = exp(2πi/2^t)`), are re-gauged by the computation `regCert c w` to the classes of the colours
`0`. The result is a certificate of Lemma 45.1(b) that passes the full check, with its exponents in normal form and
the laws of a choice (candidate data of the bounded list at any period, `CandidateDataAny`), and it describes a
re-gauge `P'` of the given candidate data `P`, at the order, the index and the period of `P`
(`regCert_candidateData`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record (CandidateDataAny)
open SymPlGH.Decision.Compile.Bal.OddCol (NormMoments NormCExp)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-! ### Numbers describing candidate data -/

/-- The certificate `w` with the coupon exponent `k`. -/
def withCoupon (w : PrimCert) (k : ℕ) : PrimCert :=
  (w.1, w.2.1, (w.oddPeriod, w.t, w.period, k, w.cExp, w.moments, w.bLoc))

/-- **The numbers `w` describe the candidate data `P`**, in any numbering of the classes and with any exponents:
the description `CertMatches` of Lemma 45.1(b), the coupon exponent (which is no part of the printed candidate data)
being left free. -/
def Encodes (w : PrimCert) (P : PrimaryData F B) : Prop := CertMatches (withCoupon w P.D.couponExponent) P

/-- A certificate describing candidate data describes them in the sense of `Encodes`. -/
theorem CertMatches.encodes {w : PrimCert} {P : PrimaryData F B} (h : CertMatches w P) : Encodes w P := by
  have e : withCoupon w P.D.couponExponent = w := by
    rw [h.2.2.2.2.2.2.1]
    rfl
  unfold Encodes
  rw [e]
  exact h

/-! ### Lists -/

theorem encGetD_range_map {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

theorem encIdxOf_map_inj {s : ℕ → ℕ} (hs : Function.Injective s) (M : List ℕ) (a : ℕ) :
    (M.map s).idxOf (s a) = M.idxOf a := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    by_cases h : b = a
    · subst h; simp
    · have h' : s b ≠ s a := fun e => h (hs e)
      simp [h, h']

theorem swapZ_swapZ (a k : ℕ) : swapZ a (swapZ a k) = k := by
  unfold swapZ
  by_cases h1 : k = a
  · subst h1
    by_cases h0 : k = 0
    · subst h0; simp
    · simp
  · by_cases h2 : k = 0
    · subst h2; simp
    · simp [h1, h2]

theorem swapZ_injective (a : ℕ) : Function.Injective (swapZ a) := fun x y h => by
  rw [← swapZ_swapZ a x, h, swapZ_swapZ]

theorem idxOf_map_swapZ (a : ℕ) (M : List ℕ) (i : ℕ) : (M.map (swapZ a)).idxOf i = M.idxOf (swapZ a i) := by
  conv_lhs => rw [← swapZ_swapZ a i]
  exact encIdxOf_map_inj (swapZ_injective a) M _

theorem swap_val_eq_swapZ {q : ℕ} (a b : Fin q) (hb : b.val = 0) (k : Fin q) :
    (Equiv.swap a b k).val = swapZ a.val k.val := by
  rw [Equiv.swap_apply_def]
  unfold swapZ
  by_cases h1 : k = a
  · subst h1; simp [hb]
  · have h1' : k.val ≠ a.val := fun e => h1 (Fin.ext e)
    by_cases h2 : k = b
    · subst h2
      simp [h1, hb, eq_comm]
    · have h2' : k.val ≠ 0 := fun e => h2 (Fin.ext (e.trans hb.symm))
      simp [h1, h2, h1', h2']

/-- A class map with classes of equal positive size has, in every class, its first colour in the list of the
classes. -/
theorem exists_first_rep {p q : ℕ} (cl : Fin p → Fin q)
    (hs : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // cl x = i} = s) (g : ℕ → ℕ) (hg : ∀ x : Fin p, (cl x).val = g x) :
    ∃ rep : Fin q → Fin p, (∀ i, cl (rep i) = i) ∧ ∀ i, (rep i).val = ((List.range p).map g).idxOf i.val := by
  obtain ⟨s, hpos, hcard⟩ := hs
  have hmem : ∀ i : Fin q, i.val ∈ (List.range p).map g := by
    intro i
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x // cl x = i} by rw [hcard]; exact hpos)
    exact List.mem_map.2 ⟨x.val.val, List.mem_range.2 x.val.isLt, by rw [← hg, x.property]⟩
  have hlt : ∀ i : Fin q, ((List.range p).map g).idxOf i.val < p := fun i => by
    have := List.idxOf_lt_length_iff.2 (hmem i)
    simpa using this
  refine ⟨fun i => ⟨_, hlt i⟩, fun i => ?_, fun i => rfl⟩
  apply Fin.ext
  rw [hg]
  have e := List.getElem_idxOf (List.idxOf_lt_length_iff.2 (hmem i))
  rw [List.getElem_map, List.getElem_range] at e
  exact e

theorem idxOf_range_map_zero {p : ℕ} (hp : 0 < p) (g : ℕ → ℕ) : ((List.range p).map g).idxOf (g 0) = 0 := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  rw [List.range_succ_eq_map, List.map_cons, List.idxOf_cons_self]

/-! ### Powers of `ζ` -/

theorem zetaTwo_pow_two_pow (t : ℕ) : zetaTwo t ^ (2 ^ t) = 1 := by
  have hp : IsPrimitiveRoot (zetaTwo t) (2 ^ t) := by
    unfold zetaTwo
    exact Complex.isPrimitiveRoot_exp (2 ^ t) (by positivity)
  exact hp.pow_eq_one

theorem zetaTwo_ne (t : ℕ) : zetaTwo t ≠ 0 := by
  intro h
  have := zetaTwo_pow_two_pow t
  rw [h, zero_pow (by positivity)] at this
  exact zero_ne_one this

theorem zeta_pow_neg (t k : ℕ) : zetaTwo t ^ ((2 ^ t - 1) * k) = (zetaTwo t ^ k)⁻¹ := by
  rw [mul_comm, pow_mul]
  refine pow_pred_eq_inv (by positivity) ?_
  rw [← pow_mul, mul_comm, pow_mul, zetaTwo_pow_two_pow, one_pow]

theorem zeta_pow_mod (t k : ℕ) : zetaTwo t ^ (k % 2 ^ t) = zetaTwo t ^ k :=
  pow_eq_pow_of_modEq (zetaTwo_pow_two_pow t) (Nat.mod_modEq _ _)

theorem zeta_dephase (t a b c d : ℕ) :
    zetaTwo t ^ ((a + b + (2 ^ t - 1) * (c + d)) % 2 ^ t) =
      zetaTwo t ^ a * zetaTwo t ^ b / (zetaTwo t ^ c * zetaTwo t ^ d) := by
  rw [zeta_pow_mod, pow_add, pow_add, zeta_pow_neg, pow_add, div_eq_mul_inv]

theorem zeta_shift (t e j a b : ℕ) :
    zetaTwo t ^ ((e + j * a + (2 ^ t - 1) * (j * b)) % 2 ^ t) =
      (zetaTwo t ^ a / zetaTwo t ^ b) ^ j * zetaTwo t ^ e := by
  rw [zeta_pow_mod, pow_add, pow_add, zeta_pow_neg, div_pow, mul_comm j a, mul_comm j b, pow_mul, pow_mul]
  rw [div_eq_mul_inv]
  ring

/-- `(a b)^p = b` for an odd root `a`, a two-power root `b`, and `p ≡ 0` modulo the odd order, `p ≡ 1`
modulo `2^t`. -/
theorem pow_split {K : Type*} [Field K] {a b : K} {o t p : ℕ} (ha : a ^ o = 1) (hb : b ^ (2 ^ t) = 1)
    (hpo : o ∣ p) (hp2 : p ≡ 1 [MOD 2 ^ t]) : (a * b) ^ p = b := by
  rw [mul_pow, pow_eq_one_of_dvd' ha hpo, one_mul, pow_eq_pow_of_modEq hb hp2, pow_one]

/-! ### The re-gauged certificate -/

/-- The certificate with the same shape data: a passing reading of the shape carries over. -/
theorem shapeOK_congr {w w' : PrimCert} (e1 : w.1 = w'.1) (e2 : w.2.1 = w'.2.1)
    (e3 : w.oddPeriod = w'.oddPeriod) (e4 : w.t = w'.t) (e5 : w.period = w'.period)
    (e6 : w.couponExponent = w'.couponExponent) (h : ShapeOK w l r) :
    ∃ h' : ShapeOK w' l r, toIn h' = toIn h := by
  obtain ⟨w1, w2, o, t, p, k, rest⟩ := w
  obtain ⟨w1', w2', o', t', p', k', rest'⟩ := w'
  obtain rfl : w1 = w1' := e1
  obtain rfl : w2 = w2' := e2
  obtain rfl : o = o' := e3
  obtain rfl : t = t' := e4
  obtain rfl : p = p' := e5
  obtain rfl : k = k' := e6
  exact ⟨⟨h.hq, h.hl, h.hr, h.lcLt, h.rcLt, h.lrLt, h.rrLt, h.lrCls, h.rrCls, h.l0, h.r0, h.lr0, h.rr0,
    h.rsLen, h.csLen, h.rsLt, h.csLt, h.rsInj, h.csInj, h.qmn, h.oddm, h.oddP, h.wide, h.perPos, h.perDvd⟩, rfl⟩

theorem regCert_momEntry (c : SheetCode) (w : PrimCert) (side : Bool) {j : ℕ} (hj : j < w.period) :
    momEntry (regCert c w) side j = encMom w side j := by
  cases side
  · exact encGetD_range_map _ _ _ hj
  · exact encGetD_range_map _ _ _ hj

theorem regCert_bLocEntry (c : SheetCode) (w : PrimCert) (side : Bool) {j : ℕ} (hj : j < w.period) :
    bLocEntry (regCert c w) side j = encBl w side j := by
  cases side
  · exact encGetD_range_map _ _ _ hj
  · exact encGetD_range_map _ _ _ hj

theorem regCert_normCExp (c : SheetCode) (w : PrimCert) : NormCExp (regCert c w) := by
  refine ⟨by simp [regCert, encCx, PrimCert.cExp, PrimCert.n], fun u hu => ?_⟩
  change u ∈ encCx w at hu
  obtain ⟨u', -, rfl⟩ := List.mem_map.1 hu
  refine ⟨by simp [PrimCert.n, regCert], fun v hv => ?_⟩
  obtain ⟨v', -, rfl⟩ := List.mem_map.1 hv
  exact Nat.mod_lt _ (by positivity)

theorem regCert_normMoments (c : SheetCode) (w : PrimCert) : NormMoments (regCert c w) := by
  intro k j f hf
  have key : ∀ side, some f ∈ (List.range w.period).map (encMom w side) →
      f.length ≤ w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t := by
    intro side h
    obtain ⟨j', -, hj'⟩ := List.mem_map.1 h
    unfold encMom at hj'
    cases hm : momEntry w side j' with
    | none => rw [hm] at hj'; exact absurd hj' (by simp)
    | some f₀ =>
      rw [hm, Option.map_some] at hj'
      cases hj'
      refine ⟨by simp, fun v hv => ?_⟩
      obtain ⟨x, -, hx⟩ := List.mem_map.1 hv
      cases hfx : f₀.getD x none with
      | none => rw [hfx] at hx; exact absurd hx (by simp)
      | some e =>
        rw [hfx, Option.map_some] at hx
        cases hx
        exact Nat.mod_lt _ (by positivity)
  rcases k with _ | _ | k
  · exact key false (mem_of_getD_eq_some hf)
  · exact key true (mem_of_getD_eq_some hf)
  · exact absurd hf (by simp [regCert, PrimCert.moments])

section Spec

variable {c : SheetCode}

/-- **The re-gauge of candidate data in any encoding**: at a code of a sorted sheet, for candidate data `P` with the
printed laws and any numbers `w` describing them, the computed certificate `regCert c w` is candidate data of the
bounded list at any period (it passes the full check of Lemma 45.1(b), its exponents are in normal form, and it has
the laws of a choice), and it describes a re-gauge `P'` of `P` with the printed laws, at the order, the index and the
period of `P`. -/
theorem regCert_candidateData (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (P : PrimaryData F B) (H : P.PrintedLaws) {w : PrimCert} (hw : Encodes w P) :
    ∃ P' : PrimaryData F B, P.Regauge P' ∧ P'.PrintedLaws ∧ CandidateDataAny c (.sorted F B) (regCert c w) ∧
      CertMatches (regCert c w) P' ∧ (regCert c w).t = P.t ∧ (regCert c w).n = P.n ∧
      (regCert c w).period = P.D.period := by
  -- the description of `P` by `w`
  have eq : P.q = w.q := hw.1
  have em : P.m = w.m := hw.2.1
  have en : P.n = w.n := hw.2.2.1
  have et : P.t = w.t := hw.2.2.2.1
  have eo : P.oddPeriod = w.oddPeriod := hw.2.2.2.2.1
  have ep : P.D.period = w.period := hw.2.2.2.2.2.1
  have elc : ∀ x : Fin l, (P.D.leftClass x).val = w.leftClass.getD x 0 := hw.2.2.2.2.2.2.2.1
  have erc : ∀ y : Fin r, (P.D.rightClass y).val = w.rightClass.getD y 0 := hw.2.2.2.2.2.2.2.2.1
  have ers : ∀ i : Fin P.q, ((P.row i).1.val, (P.row i).2.val) = w.rowSplit.getD i (0, 0) :=
    hw.2.2.2.2.2.2.2.2.2.1
  have ecs : ∀ j : Fin P.q, ((P.column j).1.val, (P.column j).2.val) = w.colSplit.getD j (0, 0) :=
    hw.2.2.2.2.2.2.2.2.2.2.1
  have eC : ∀ x y : Fin P.n, F.complexEmbedding (P.C x y) = zetaTwo P.t ^ expAt w x y :=
    hw.2.2.2.2.2.2.2.2.2.2.2.1
  have eM : ∀ (side : Bool) (j : ℕ), j < w.period →
      ((momEntry w side j = none) ↔ ∀ i, classMom P.D side j i = 0) ∧
      ∀ f, momEntry w side j = some f →
        ∃ i₀ : Fin P.q, bLocEntry w side j = some i₀.val ∧ classMom P.D side j i₀ ≠ 0 ∧
          ∀ x : Fin P.n,
            ((f.getD x none = none) ↔
              ∀ a, classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) = 0) ∧
            ∀ e, f.getD x none = some e →
              ∀ a, classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) ≠ 0 →
              ∀ p, P.oddPeriod ∣ p → p ≡ 1 [MOD 2 ^ P.t] →
                F.complexEmbedding ((classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) /
                  classMom P.D side j i₀) ^ p) = zetaTwo P.t ^ e :=
    hw.2.2.2.2.2.2.2.2.2.2.2.2
  -- representatives: the first colour of each class
  obtain ⟨L, hL, hLv⟩ := exists_first_rep P.D.leftClass H.leftSize (fun x => w.leftClass.getD x 0) elc
  obtain ⟨R, hR, hRv⟩ := exists_first_rep P.D.rightClass H.rightSize (fun y => w.rightClass.getD y 0) erc
  have hl := H.hl
  have hr := H.hr
  have hL0 : L (P.D.leftClass ⟨0, hl⟩) = ⟨0, hl⟩ := by
    apply Fin.ext
    rw [hLv, elc]
    exact idxOf_range_map_zero hl (fun x => w.leftClass.getD x 0)
  have hR0 : R (P.D.rightClass ⟨0, hr⟩) = ⟨0, hr⟩ := by
    apply Fin.ext
    rw [hRv, erc]
    exact idxOf_range_map_zero hr (fun y => w.rightClass.getD y 0)
  obtain ⟨_, _, E⟩ := entryVals_of_denotes hd hs
  have nz : ∀ x y, B x y ≠ 0 := fun x y h0 => E.nz x y (by rw [h0, map_zero])
  have hf := PrimaryData.regauge_buildFacts H L R hL hR nz
  have laws := PrimaryData.regauge_witLaws H L R hL hR
  set I := PrimaryData.regaugeIn H L R with hIdef
  have ha : I.Anchored := ⟨rfl, rfl,
    by show L (PrimaryData.regSwapL H ⟨0, P.positive⟩) = _; rw [Equiv.swap_apply_right]; exact hL0,
    by show R (PrimaryData.regSwapR H ⟨0, P.positive⟩) = _; rw [Equiv.swap_apply_right]; exact hR0⟩
  obtain ⟨-, hm0⟩ := normalCert_complete hd hs hf laws ha H.index H.divides
  obtain ⟨h0, he0⟩ := normalCert_shape c hf ha
  have hrows : c.rows = l := hd.2.1
  have hcols : c.cols = r := hd.2.2.1
  -- the classes of the colours `0`
  have i0v : (P.D.leftClass ⟨0, hl⟩).val = w.leftClass.getD 0 0 := elc ⟨0, hl⟩
  have j0v : (P.D.rightClass ⟨0, hr⟩).val = w.rightClass.getD 0 0 := erc ⟨0, hr⟩
  have swL : ∀ k : Fin P.q, (PrimaryData.regSwapL H k).val = swapZ (w.leftClass.getD 0 0) k.val := fun k => by
    rw [swap_val_eq_swapZ _ _ rfl, i0v]
  have swR : ∀ k : Fin P.q, (PrimaryData.regSwapR H k).val = swapZ (w.rightClass.getD 0 0) k.val := fun k => by
    rw [swap_val_eq_swapZ _ _ rfl, j0v]
  -- the shape data agree with the normal certificate of the re-gauged choices
  have lcEq : encLc c w = (List.range l).map (swapZ (w.leftClass.getD 0 0) ∘ fun x => w.leftClass.getD x 0) := by
    unfold encLc; rw [hrows]; rfl
  have rcEq : encRc c w = (List.range r).map (swapZ (w.rightClass.getD 0 0) ∘ fun y => w.rightClass.getD y 0) := by
    unfold encRc; rw [hcols]; rfl
  have e1 : (regCert c w).1 = (I.normalCert B).1 := by
    refine Prod.ext eq.symm (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · show encLc c w = List.ofFn fun x => (I.lcl x).val
      refine List.ext_getElem (by simp [encLc, hrows]) fun i h1 h2 => ?_
      simp only [encLc, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [swL, elc]
    · show encRc c w = List.ofFn fun y => (I.rcl y).val
      refine List.ext_getElem (by simp [encRc, hcols]) fun i h1 h2 => ?_
      simp only [encRc, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [swR, erc]
    · show encLr c w = List.ofFn fun i => (I.lrep i).val
      refine List.ext_getElem (by simp [encLr]; exact eq.symm) fun i h1 h2 => ?_
      simp only [encLr, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      show _ = (L (PrimaryData.regSwapL H ⟨i, _⟩)).val
      rw [hLv, swL, lcEq, ← List.map_map, idxOf_map_swapZ]
    · show encRr c w = List.ofFn fun j => (I.rrep j).val
      refine List.ext_getElem (by simp [encRr]; exact eq.symm) fun i h1 h2 => ?_
      simp only [encRr, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      show _ = (R (PrimaryData.regSwapR H ⟨i, _⟩)).val
      rw [hRv, swR, rcEq, ← List.map_map, idxOf_map_swapZ]
  have e2 : (regCert c w).2.1 = (I.normalCert B).2.1 := by
    refine Prod.ext em.symm (Prod.ext en.symm (Prod.ext ?_ ?_))
    · show encRs w = List.ofFn fun i => ((I.row i).1.val, (I.row i).2.val)
      refine List.ext_getElem (by simp [encRs]; exact eq.symm) fun i h1 h2 => ?_
      simp only [encRs, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      show _ = ((P.row (PrimaryData.regSwapL H ⟨i, _⟩)).1.val, (P.row (PrimaryData.regSwapL H ⟨i, _⟩)).2.val)
      rw [ers, swL]
    · show encCs w = List.ofFn fun j => ((I.col j).1.val, (I.col j).2.val)
      refine List.ext_getElem (by simp [encCs]; exact eq.symm) fun i h1 h2 => ?_
      simp only [encCs, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      show _ = ((P.column (PrimaryData.regSwapR H ⟨i, _⟩)).1.val,
        (P.column (PrimaryData.regSwapR H ⟨i, _⟩)).2.val)
      rw [ecs, swR]
  obtain ⟨h, hI⟩ := shapeOK_congr (w := I.normalCert B) (w' := regCert c w) e1.symm e2.symm eo et ep ep h0
  rw [he0] at hI
  -- the description of the re-gauged data
  set P' := buildData hf with hP'
  have swInv : ∀ (side : Bool) (i : Fin P.q), (if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H)
      ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i) = i := by
    intro side i; cases side <;> exact Equiv.swap_apply_self _ _ _
  have swV : ∀ (side : Bool) (i : Fin P.q),
      ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i).val = swapZ (encCol0 w side) i.val := by
    intro side i; cases side
    · exact swL i
    · exact swR i
  have lamNe : ∀ (side : Bool) (i : Fin P.q), (if side then P.D.core (P.D.leftClass ⟨0, hl⟩) (PrimaryData.regSwapR H i)
      else P.D.core (PrimaryData.regSwapL H i) (P.D.rightClass ⟨0, hr⟩)) ≠ 0 := by
    intro side i; cases side
    · exact PrimaryData.core_ne H _ _
    · exact PrimaryData.core_ne H _ _
  have momS : ∀ (side : Bool) (j : ℕ), ∃ K : F.K, K ≠ 0 ∧ ∀ i, I.mom B side j i =
      K * (if side then P.D.core (P.D.leftClass ⟨0, hl⟩) (PrimaryData.regSwapR H i)
        else P.D.core (PrimaryData.regSwapL H i) (P.D.rightClass ⟨0, hr⟩)) ^ j *
        classMom P.D side j ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i) := by
    intro side j
    cases side
    · have h0' : P.D.leftPhase ⟨0, hl⟩ * P.D.core (P.D.leftClass ⟨0, hl⟩) (P.D.rightClass ⟨0, hr⟩) ≠ 0 :=
        mul_ne_zero (leftPhase_ne P.D _) (PrimaryData.core_ne H _ _)
      exact ⟨_, inv_ne_zero (pow_ne_zero j h0'), fun i => PrimaryData.regauge_momL H L R j i⟩
    · have h0' : P.D.rightPhase ⟨0, hr⟩ * P.D.core (P.D.leftClass ⟨0, hl⟩) (P.D.rightClass ⟨0, hr⟩) ≠ 0 :=
        mul_ne_zero (rightPhase_ne P.D _) (PrimaryData.core_ne H _ _)
      exact ⟨_, inv_ne_zero (pow_ne_zero j h0'), fun i => PrimaryData.regauge_momR H L R j i⟩
  -- the factors at a class: `A(a, b₀) C(u, v₀)` on the rows, `A(a₀, a) C(u₀, u)` on the columns
  have lamI : ∀ (side : Bool) (i₀ : Fin P.q),
      (if side then P.D.core (P.D.leftClass ⟨0, hl⟩) (PrimaryData.regSwapR H
          ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i₀))
        else P.D.core (PrimaryData.regSwapL H
          ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i₀)) (P.D.rightClass ⟨0, hr⟩)) =
      if side then P.A (PrimaryData.a₀ H) (P.column i₀).1 * P.C (PrimaryData.u₀ H) (P.column i₀).2
        else P.A (P.row i₀).1 (PrimaryData.b₀ H) * P.C (P.row i₀).2 (PrimaryData.v₀ H) := by
    intro side i₀; cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, Equiv.swap_apply_self, P.tensor]
    · simp only [↓reduceIte, Equiv.swap_apply_self, P.tensor]
  have u0v : (PrimaryData.u₀ H).val = encU0 w := by
    unfold encU0; rw [← i0v, ← ers]
  have v0v : (PrimaryData.v₀ H).val = encV0 w := by
    unfold encV0; rw [← j0v, ← ecs]
  have facZ : ∀ (side : Bool) (u : Fin P.n), F.complexEmbedding
      (if side then P.C (PrimaryData.u₀ H) u else P.C u (PrimaryData.v₀ H)) = zetaTwo P.t ^ encFac w side u := by
    intro side u; cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, encFac]; rw [eC, v0v]
    · simp only [↓reduceIte, encFac]; rw [eC, u0v]
  have refV : ∀ (side : Bool) (i₀ : Fin P.q), encRef w side i₀.val = (if side then (P.column i₀).2 else (P.row i₀).2).val := by
    intro side i₀; cases side
    · simp only [encRef, Bool.false_eq_true, ↓reduceIte]; rw [← ers]
    · simp only [encRef, ↓reduceIte]; rw [← ecs]
  have Aroot : ∀ (side : Bool) (a a' : Fin P.m), (if side then P.A a a' else P.A a a') ^ P.oddPeriod = 1 := by
    intro side a a'; cases side <;> exact P.outerRoots a a'
  have hMom : ∀ (side : Bool) (j : ℕ), j < w.period →
      ((momEntry (regCert c w) side j = none) ↔ ∀ i : Fin P.q, classMom P'.D side j i = 0) ∧
      ∀ f, momEntry (regCert c w) side j = some f →
        ∃ i₀ : Fin P.q, bLocEntry (regCert c w) side j = some i₀.val ∧ classMom P'.D side j i₀ ≠ 0 ∧
          ∀ x : Fin P.n,
            ((f.getD x none = none) ↔
              ∀ a : Fin P.m, classMom P'.D side j (I.sp side (a, x)) = 0) ∧
            ∀ e, f.getD x none = some e →
              ∀ a : Fin P.m, classMom P'.D side j (I.sp side (a, x)) ≠ 0 →
              ∀ p, P'.oddPeriod ∣ p → p ≡ 1 [MOD 2 ^ P'.t] →
                F.complexEmbedding ((classMom P'.D side j (I.sp side (a, x)) /
                  classMom P'.D side j i₀) ^ p) = zetaTwo P'.t ^ e := by
    intro side j hj
    have hcm : ∀ i : Fin P.q, classMom P'.D side j i = I.mom B side j i := classMom_buildD hf side j
    have hsp : ∀ z : Fin P.m × Fin P.n, (if side then P'.column.symm else P'.row.symm) z = I.sp side z := by
      intro z; cases side <;> rfl
    simp only [hcm]
    rw [regCert_momEntry c w side hj, regCert_bLocEntry c w side hj]
    obtain ⟨K, hK, hmom⟩ := momS side j
    obtain ⟨hnone, hsome⟩ := eM side j hj
    have spS : ∀ z, (if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) (I.sp side z) =
        (if side then P.column.symm else P.row.symm) z := fun z => by
      have := PrimaryData.regSwap_sp H L R side z
      cases side <;> exact this
    unfold encMom
    rcases hme : momEntry w side j with _ | f
    · refine ⟨⟨fun _ i => ?_, fun _ => rfl⟩, fun f hf => absurd hf (by simp)⟩
      rw [hmom, hnone.1 hme, mul_zero]
    obtain ⟨i₀, hb, hne, hcol⟩ := hsome f hme
    refine ⟨⟨fun hh => absurd hh (by simp), fun hall => ?_⟩, ?_⟩
    · have := hall ((if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i₀)
      rw [hmom, swInv] at this
      exact absurd this (mul_ne_zero (mul_ne_zero hK (pow_ne_zero _ (lamNe side _))) hne)
    intro f' hf'
    rw [Option.map_some] at hf'
    cases hf'
    have hb0 : (bLocEntry w side j).getD 0 = i₀.val := by rw [hb]; rfl
    refine ⟨(if side then PrimaryData.regSwapR H else PrimaryData.regSwapL H) i₀, ?_, ?_, fun x => ?_⟩
    · unfold encBl; rw [hb, Option.map_some, swV]
    · rw [hmom, swInv]
      exact mul_ne_zero (mul_ne_zero hK (pow_ne_zero _ (lamNe side _))) hne
    have hxn : x.val < w.n := en ▸ x.isLt
    rw [encGetD_range_map _ _ _ hxn, hb0]
    obtain ⟨hxnone, hxsome⟩ := hcol x
    have hmx : ∀ a, I.mom B side j (I.sp side (a, x)) =
        K * (if side then P.A (PrimaryData.a₀ H) a * P.C (PrimaryData.u₀ H) x
          else P.A a (PrimaryData.b₀ H) * P.C x (PrimaryData.v₀ H)) ^ j *
          classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) := by
      intro a
      rw [hmom, spS, PrimaryData.regauge_lam H L R side a x]
    have hlx : ∀ a : Fin P.m, (if side then P.A (PrimaryData.a₀ H) a * P.C (PrimaryData.u₀ H) x
        else P.A a (PrimaryData.b₀ H) * P.C x (PrimaryData.v₀ H)) ≠ 0 := by
      intro a; cases side
      · exact mul_ne_zero (PrimaryData.A_ne (P := P) _ _) (PrimaryData.C_ne (P := P) _ _)
      · exact mul_ne_zero (PrimaryData.A_ne (P := P) _ _) (PrimaryData.C_ne (P := P) _ _)
    refine ⟨?_, ?_⟩
    · rw [Option.map_eq_none_iff, hxnone]
      refine forall_congr' fun a => ?_
      rw [hmx, mul_eq_zero, or_iff_right (mul_ne_zero hK (pow_ne_zero _ (hlx a)))]
    intro e' he' a ha p hpo hp2
    cases hfx : f.getD x none with
    | none => rw [hfx] at he'; exact absurd he' (by simp)
    | some e =>
      rw [hfx, Option.map_some] at he'
      cases he'
      have haP : classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) ≠ 0 := by
        intro h0; rw [hmx, h0, mul_zero] at ha; exact ha rfl
      have key := hxsome e hfx a haP p hpo hp2
      rw [hmx, hmom, swInv, lamI]
      -- the two-power parts of the factors
      set X := (if side then P.A (PrimaryData.a₀ H) a * P.C (PrimaryData.u₀ H) x
          else P.A a (PrimaryData.b₀ H) * P.C x (PrimaryData.v₀ H)) with hX
      set Y := (if side then P.A (PrimaryData.a₀ H) (P.column i₀).1 * P.C (PrimaryData.u₀ H) (P.column i₀).2
          else P.A (P.row i₀).1 (PrimaryData.b₀ H) * P.C (P.row i₀).2 (PrimaryData.v₀ H)) with hY
      have hYne : Y ≠ 0 := by
        rw [hY, ← lamI]; exact lamNe side _
      have hXp : X ^ p = (if side then P.C (PrimaryData.u₀ H) x else P.C x (PrimaryData.v₀ H)) := by
        rw [hX]; cases side
        · exact pow_split (P.outerRoots _ _) (P.innerRoots _ _) hpo hp2
        · exact pow_split (P.outerRoots _ _) (P.innerRoots _ _) hpo hp2
      have hYp : Y ^ p = (if side then P.C (PrimaryData.u₀ H) (if side then (P.column i₀).2 else (P.row i₀).2)
          else P.C (if side then (P.column i₀).2 else (P.row i₀).2) (PrimaryData.v₀ H)) := by
        rw [hY]; cases side
        · exact pow_split (P.outerRoots _ _) (P.innerRoots _ _) hpo hp2
        · exact pow_split (P.outerRoots _ _) (P.innerRoots _ _) hpo hp2
      have alg : (K * X ^ j * classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) /
          (K * Y ^ j * classMom P.D side j i₀)) ^ p =
          (X ^ p / Y ^ p) ^ j * (classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) /
            classMom P.D side j i₀) ^ p := by
        rw [show K * X ^ j * classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) /
            (K * Y ^ j * classMom P.D side j i₀) = (X / Y) ^ j *
              (classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) / classMom P.D side j i₀) by
            rw [div_pow]; field_simp]
        rw [mul_pow, ← pow_mul, mul_comm j p, pow_mul, div_pow]
      rw [alg, map_mul, key, map_pow, map_div₀, hXp, hYp, facZ, facZ]
      show _ = zetaTwo P.t ^ encShift w side j i₀.val x e
      unfold encShift
      rw [refV, ← et, zeta_shift]
  have hCx : ∀ x y : Fin P.n, F.complexEmbedding (P'.C x y) =
      zetaTwo P'.t ^ (((regCert c w).cExp.getD x []).getD y 0) := by
    intro x y
    have hxn : x.val < w.n := en ▸ x.isLt
    have hyn : y.val < w.n := en ▸ y.isLt
    change F.complexEmbedding (I.twoTab B x y) = zetaTwo P.t ^ (((encCx w).getD x []).getD y 0)
    rw [PrimaryData.regauge_twoTab H L R hL hR x y]
    unfold encCx
    rw [encGetD_range_map _ _ _ hxn, encGetD_range_map _ _ _ hyn]
    unfold encCxAt PrimaryData.regC
    rw [map_div₀, map_mul, map_mul, eC, eC, eC, eC, u0v, v0v, ← et, zeta_dephase]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -, -⟩ := hm0
  have f1 : (regCert c w).1 = (I.normalCert B).1 := e1
  have f2 : (regCert c w).2.1 = (I.normalCert B).2.1 := e2
  have hm : CertMatches (regCert c w) P' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hCx, fun side j hj => by cases side <;> exact hMom _ j hj⟩
    · show P'.q = (regCert c w).1.1; rw [f1]; exact c1
    · show P'.m = (regCert c w).2.1.1; rw [f2]; exact c2
    · show P'.n = (regCert c w).2.1.2.1; rw [f2]; exact c3
    · exact c4.trans et
    · exact c5.trans eo
    · exact c6.trans ep
    · exact c7.trans ep
    · intro x; show _ = (regCert c w).1.2.1.getD x 0; rw [f1]; exact c8 x
    · intro y; show _ = (regCert c w).1.2.2.1.getD y 0; rw [f1]; exact c9 y
    · intro i; show _ = (regCert c w).2.1.2.2.1.getD i (0, 0); rw [f2]; exact c10 i
    · intro j; show _ = (regCert c w).2.1.2.2.2.getD j (0, 0); rw [f2]; exact c11 j
  -- the full check
  have htw : 1 ≤ (regCert c w).t ∧ 2 ^ (regCert c w).t ∣ (regCert c w).couponExponent ∧
      2 ^ (regCert c w).t ∣ (regCert c w).period := by
    have h1 : 1 ≤ w.t := et ▸ H.index
    have h2 : 2 ^ w.t ∣ w.period := et ▸ ep ▸ H.divides
    exact ⟨h1, h2, h2⟩
  have aux : ∀ J : PrimIn l r, toIn h = J → ∀ hfJ : BuildFacts B J, CertMatches (regCert c w) (buildData hfJ) →
      primaryCertFull c (regCert c w) = true := by
    rintro _ rfl hfJ hmJ
    exact primaryCertFull_of_certMatches hd hs h htw hfJ hmJ
  have hpass := aux I hI hf hm
  refine ⟨P', PrimaryData.regauge_rel H L R hL hR hf, (PrimaryData.regauge_printed H L R hL hR hf).1,
    ⟨hpass, regCert_normMoments c w, regCert_normCExp c w, fun h' => ?_⟩, hm, et.symm, en.symm, ep.symm⟩
  have : toIn h' = I := (rfl : toIn h' = toIn h).trans hI
  rw [this]
  exact laws

end Spec

end SymPlGH.Decision.Branch
