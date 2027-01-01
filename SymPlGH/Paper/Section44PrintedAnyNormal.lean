module

public import SymPlGH.Paper.Section44PrintedAnyRegauge

/-!
# Every candidate datum has an encoding, and the re-gauge ignores the representatives of the exponents

Section 42.1: candidate data are finitely many numbers. Every outcome `P` of Lemma 45.1 at a sorted edge is described
by numbers (`encodeOf P`, `encodeOf_encodes`): its classes, its split, its periods, the exponents of its two-power
table, and the exponents of the two-power parts of its moments, read at a class of a nonzero moment (Theorem 10.1,
`MomentLaws`: the two-power part depends only on the two-power label).

An exponent of `ζ = exp(2πi/2^t)` matters only modulo `2^t`: reducing every listed exponent below `2^t`
(`normEnc w`, the normal form) does not change the re-gauged data (`regCert_normEnc`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-! ### An encoding of every outcome -/

/-- The exponents of the two-power parts of the moments of `P` at a shore and a degree, read at a class of a nonzero
moment. -/
def encMomP (P : PrimaryData F B) (side : Bool) (j : ℕ) : Option (List (Option ℕ)) :=
  if hz : ∀ i, classMom P.D side j i = 0 then none
  else some (List.ofFn fun x : Fin P.n =>
    if hc : ∀ a, classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) = 0 then none
    else some (zexp P.t (F.complexEmbedding
      ((classMom P.D side j ((if side then P.column.symm else P.row.symm) (Classical.choose (not_forall.1 hc), x)) /
        classMom P.D side j (Classical.choose (not_forall.1 hz))) ^ (P.oddPeriod ^ Nat.totient (2 ^ P.t))))))

/-- The class of a nonzero moment of `P` at a shore and a degree. -/
def encBlP (P : PrimaryData F B) (side : Bool) (j : ℕ) : Option ℕ :=
  if hz : ∀ i, classMom P.D side j i = 0 then none else some (Classical.choose (not_forall.1 hz)).val

/-- **Numbers describing an outcome of Lemma 45.1.** -/
def encodeOf (P : PrimaryData F B) : PrimCert :=
  ((P.q, List.ofFn (fun x => (P.D.leftClass x).val), List.ofFn (fun y => (P.D.rightClass y).val), [], []),
   (P.m, P.n, List.ofFn (fun i => ((P.row i).1.val, (P.row i).2.val)),
    List.ofFn (fun j => ((P.column j).1.val, (P.column j).2.val))),
   (P.oddPeriod, P.t, P.D.period, P.D.couponExponent,
    List.ofFn (fun u : Fin P.n => List.ofFn fun v : Fin P.n => zexp P.t (F.complexEmbedding (P.C u v))),
    [List.ofFn (fun j : Fin P.D.period => encMomP P false j), List.ofFn (fun j : Fin P.D.period => encMomP P true j)],
    [List.ofFn (fun j : Fin P.D.period => encBlP P false j), List.ofFn (fun j : Fin P.D.period => encBlP P true j)]))

/-- **Every outcome of Lemma 45.1 is described by its numbers.** -/
theorem encodeOf_certMatches (P : PrimaryData F B) : CertMatches (encodeOf P) P := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun x => (getD_ofFn'' (fun x : Fin l => (P.D.leftClass x).val) 0 x x.isLt).symm,
    fun y => (getD_ofFn'' (fun y : Fin r => (P.D.rightClass y).val) 0 y y.isLt).symm,
    fun i => (getD_ofFn'' (fun i : Fin P.q => ((P.row i).1.val, (P.row i).2.val)) (0, 0) i i.isLt).symm,
    fun j => (getD_ofFn'' (fun j : Fin P.q => ((P.column j).1.val, (P.column j).2.val)) (0, 0) j j.isLt).symm,
    fun x y => ?_, fun side j hj => ?_⟩
  · change _ = zetaTwo P.t ^ (((List.ofFn fun u : Fin P.n => List.ofFn fun v : Fin P.n =>
      zexp P.t (F.complexEmbedding (P.C u v))).getD x []).getD y 0)
    rw [getD_ofFn'' _ _ x x.isLt, getD_ofFn'' _ _ y y.isLt]
    have hz : (F.complexEmbedding (P.C x y)) ^ (2 ^ P.t) = 1 := by
      rw [← map_pow, P.innerRoots, map_one]
    exact (zexp_spec hz).2.symm
  have hj' : j < P.D.period := hj
  have hme : ((encodeOf P).moments.getD (if side then 1 else 0) []).getD j none = encMomP P side j := by
    cases side
    · exact getD_ofFn'' _ _ j hj'
    · exact getD_ofFn'' _ _ j hj'
  have hbe : ((encodeOf P).bLoc.getD (if side then 1 else 0) []).getD j none = encBlP P side j := by
    cases side
    · exact getD_ofFn'' _ _ j hj'
    · exact getD_ofFn'' _ _ j hj'
  simp only [hme, hbe]
  -- the moments against the normalized moments
  obtain ⟨ρ, hρ, hnm, -⟩ := normalizedMomentAt_eq_div P.D side j
  rw [Nat.mod_eq_of_lt hj'] at hnm
  have hW : ∀ i, classMom P.D side j i = P.D.normalizedMomentAt side j i * ρ := fun i => by
    rw [hnm, div_mul_cancel₀ _ hρ]
  have hodd := P.oddPeriodOdd
  unfold encMomP encBlP
  by_cases hz : ∀ i, classMom P.D side j i = 0
  · simp only [hz, implies_true, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · trivial
    · exact fun f hf => absurd hf (by simp)
  simp only [hz, ↓reduceDIte]
  refine ⟨?_, fun f hf => ?_⟩
  · simp
  cases hf
  set i₀ := Classical.choose (not_forall.1 hz)
  have h₀ : classMom P.D side j i₀ ≠ 0 := Classical.choose_spec (not_forall.1 hz)
  refine ⟨i₀, rfl, h₀, fun x => ?_⟩
  rw [getD_ofFn'' _ _ x x.isLt]
  by_cases hc : ∀ a, classMom P.D side j ((if side then P.column.symm else P.row.symm) (a, x)) = 0
  · simp only [hc, implies_true, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · trivial
    · exact fun e he => absurd he (by simp)
  simp only [hc, ↓reduceDIte]
  refine ⟨?_, fun e he a ha p hpo hp2 => ?_⟩
  · simp
  cases he
  set a₁ := Classical.choose (not_forall.1 hc)
  have h₁ : classMom P.D side j ((if side then P.column.symm else P.row.symm) (a₁, x)) ≠ 0 :=
    Classical.choose_spec (not_forall.1 hc)
  set sp := (if side then P.column.symm else P.row.symm) with hsp
  -- the quotients are roots of unity of order dividing `oddPeriod · 2^t`
  have nmne : ∀ i, classMom P.D side j i ≠ 0 → P.D.normalizedMomentAt side j i ≠ 0 := fun i h e => by
    rw [hW, e, zero_mul] at h; exact h rfl
  have root : ∀ i, classMom P.D side j i ≠ 0 →
      (classMom P.D side j i / classMom P.D side j i₀) ^ (P.oddPeriod * 2 ^ P.t) = 1 := by
    intro i hi
    have r1 := (P.roots side j i).resolve_left (nmne i hi)
    have r0 := (P.roots side j i₀).resolve_left (nmne i₀ h₀)
    rw [hW, hW, mul_div_mul_right _ _ hρ, div_pow, r1, r0, div_one]
  -- the two-power part depends only on the two-power label
  have two : (classMom P.D side j (sp (a, x)) / classMom P.D side j i₀) ^ P.oddPeriod =
      (classMom P.D side j (sp (a₁, x)) / classMom P.D side j i₀) ^ P.oddPeriod := by
    have esp : (if side then P.column else P.row).symm = sp := by rw [hsp]; cases side <;> rfl
    have t0 := P.laws.twoPart side j x a a₁
    rw [esp] at t0
    have t1 := t0 (nmne _ ha) (nmne _ h₁)
    rw [div_pow, div_pow]
    simp only [hW, mul_pow]
    rw [t1]
  obtain ⟨k, hk⟩ : P.oddPeriod ∣ P.oddPeriod ^ Nat.totient (2 ^ P.t) :=
    dvd_pow_self _ (Nat.totient_pos.2 (by positivity)).ne'
  have hpe : (classMom P.D side j (sp (a, x)) / classMom P.D side j i₀) ^ p =
      (classMom P.D side j (sp (a₁, x)) / classMom P.D side j i₀) ^ (P.oddPeriod ^ Nat.totient (2 ^ P.t)) := by
    rw [pow_eq_pow_of_modEq (root _ ha) (e2_modEq hodd hpo hp2), hk, pow_mul, pow_mul, two]
  have hz2 : (F.complexEmbedding ((classMom P.D side j (sp (a₁, x)) / classMom P.D side j i₀) ^
      (P.oddPeriod ^ Nat.totient (2 ^ P.t)))) ^ (2 ^ P.t) = 1 := by
    rw [← map_pow, ← pow_mul, hk, mul_assoc, mul_comm k, ← mul_assoc, pow_mul, root _ h₁, one_pow, map_one]
  rw [hpe]
  exact (zexp_spec hz2).2.symm

/-- **Every outcome of Lemma 45.1 is encoded** by numbers describing it. -/
theorem encodeOf_encodes (P : PrimaryData F B) : Encodes (encodeOf P) P :=
  (encodeOf_certMatches P).encodes

/-! ### The normal form of the exponents -/

/-- **The normal form of numbers describing candidate data**: every listed exponent reduced below `2^t`. -/
def normEnc (w : PrimCert) : PrimCert :=
  (w.1, w.2.1, (w.oddPeriod, w.t, w.period, w.couponExponent,
    w.cExp.map (List.map (· % 2 ^ w.t)),
    w.moments.map (List.map (Option.map (List.map (Option.map (· % 2 ^ w.t))))), w.bLoc))

theorem getD_map_default {α β : Type*} (f : α → β) (L : List α) (i : ℕ) (d : α) :
    (L.map f).getD i (f d) = f (L.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> rfl

theorem expAt_normEnc (w : PrimCert) (u v : ℕ) : expAt (normEnc w) u v = expAt w u v % 2 ^ w.t := by
  unfold expAt
  change ((w.cExp.map (List.map (· % 2 ^ w.t))).getD u ((fun L => L.map (· % 2 ^ w.t)) [])).getD v
    ((fun e => e % 2 ^ w.t) 0) = _
  rw [getD_map_default, getD_map_default]

theorem momEntry_normEnc (w : PrimCert) (side : Bool) (j : ℕ) :
    momEntry (normEnc w) side j = (momEntry w side j).map (List.map (Option.map (· % 2 ^ w.t))) := by
  unfold momEntry
  change ((w.moments.map (List.map (Option.map (List.map (Option.map (· % 2 ^ w.t)))))).getD (shoreK side)
    ((fun L => L.map (Option.map (List.map (Option.map (· % 2 ^ w.t))))) [])).getD j
      ((Option.map (List.map (Option.map (· % 2 ^ w.t)))) none) = _
  rw [getD_map_default, getD_map_default]

theorem encCxAt_normEnc (w : PrimCert) (u v : ℕ) : encCxAt (normEnc w) u v = encCxAt w u v := by
  unfold encCxAt
  simp only [expAt_normEnc]
  have hU : encU0 (normEnc w) = encU0 w := rfl
  have hV : encV0 (normEnc w) = encV0 w := rfl
  have ht : (normEnc w).t = w.t := rfl
  rw [hU, hV, ht]
  refine Nat.ModEq.add (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _))
    (Nat.ModEq.mul_left _ (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)))

theorem encShift_normEnc (w : PrimCert) (side : Bool) (j i₀ x e : ℕ) :
    encShift (normEnc w) side j i₀ x (e % 2 ^ w.t) = encShift w side j i₀ x e := by
  have hf : ∀ y, encFac (normEnc w) side y = encFac w side y % 2 ^ w.t := fun y => by
    cases side
    · exact expAt_normEnc w _ _
    · exact expAt_normEnc w _ _
  have hr : encRef (normEnc w) side i₀ = encRef w side i₀ := rfl
  unfold encShift
  rw [hf, hf, hr]
  change (e % 2 ^ w.t + j * (encFac w side x % 2 ^ w.t) +
    (2 ^ w.t - 1) * (j * (encFac w side (encRef w side i₀) % 2 ^ w.t))) % 2 ^ w.t = _
  refine Nat.ModEq.add (Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)))
    (Nat.ModEq.mul_left _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)))

/-- **The re-gauged data do not depend on the representatives of the exponents**: reducing the exponents of the
given numbers below `2^t` gives the same re-gauged data. -/
theorem regCert_normEnc (c : SheetCode) (w : PrimCert) : regCert c (normEnc w) = regCert c w := by
  have hcx : encCx (normEnc w) = encCx w := by
    unfold encCx
    simp only [encCxAt_normEnc]
    rfl
  have hmo : ∀ side, (List.range (normEnc w).period).map (encMom (normEnc w) side) =
      (List.range w.period).map (encMom w side) := by
    intro side
    refine List.map_congr_left fun j _ => ?_
    unfold encMom
    rw [momEntry_normEnc]
    have hb : bLocEntry (normEnc w) side j = bLocEntry w side j := rfl
    rw [hb]
    cases momEntry w side j with
    | none => rfl
    | some f =>
      simp only [Option.map_some]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      rw [show (List.map (Option.map (· % 2 ^ w.t)) f).getD x none =
          Option.map (· % 2 ^ w.t) (f.getD x none) from getD_map_default _ f x none]
      cases f.getD x none with
      | none => rfl
      | some e => exact congrArg some (encShift_normEnc w side j _ x e)
  have hbl : ∀ side, (List.range (normEnc w).period).map (encBl (normEnc w) side) =
      (List.range w.period).map (encBl w side) := fun side => rfl
  unfold regCert
  rw [hcx, hmo false, hmo true, hbl false, hbl true]
  rfl

end SymPlGH.Decision.Branch
