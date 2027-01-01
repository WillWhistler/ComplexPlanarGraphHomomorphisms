module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TwistMap
public import SymPlGH.Evaluation.Odd.Overlap.Programs.RecordPins

/-!
# Parity twists of the block spinors

The proof of Theorem 15.22: on a site `End(S)` a parity bit is conjugation by the parity
operator of `S`; inserted at the source, it changes a block spinor by a fixed homogeneous unitary on
that site; the test spinors are the block spinors with a parity twist at any set of
their slots.

The twist of the spinor `ψ_k` at the slots `T` is `ψ_k^T(ℓ) = (-1)^{Σ_{j ∈ T} p(ℓ_j)} ψ_k(ℓ)`
(`twistSpinors`). Its density is the density of `ψ_k` with the curl of the site at each slot of `T`
(`densityVector_twist`), so the twisted list has actual densities (`spinorsActual_twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Twist

open Moves Doubling GradedDensity RecordPins
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The exponent of a twist at the slots `T` on a list of basis indices. -/
def twistExp : (ts : List (Fin S.types)) → (Fin ts.length → Bool) → List ℕ → ZMod 2
  | [], _, _ => 0
  | t :: ts, T, ℓ => (if T 0 then S.parity t (ℓ.headD 0) else 0) + twistExp ts (fun j => T j.succ) ℓ.tail

/-- The indices of the twisted spinors: a spinor and a set of its slots. -/
abbrev TIndex (spinors : SpinorList L S) := Σ k : Fin spinors.size, (Fin (spinors.sites k).length → Bool)

/-- The enumeration of the twisted spinors. -/
def tEnum (spinors : SpinorList L S) : TIndex spinors ≃ Fin (Fintype.card (TIndex spinors)) :=
  Fintype.equivFin _

/-- **The twisted spinor list**: every spinor twisted at every set of its slots. -/
def twistSpinors (spinors : SpinorList L S) : SpinorList L S where
  size := Fintype.card (TIndex spinors)
  sites n := spinors.sites ((tEnum spinors).symm n).1
  coeff n ℓ := signOf L (twistExp (spinors.sites ((tEnum spinors).symm n).1) ((tEnum spinors).symm n).2 ℓ) *
    spinors.coeff ((tEnum spinors).symm n).1 ℓ

/-- The index of the spinor `k` twisted at `T`. -/
def tIdx (spinors : SpinorList L S) (k : Fin spinors.size) (T : Fin (spinors.sites k).length → Bool) :
    Fin (twistSpinors spinors).size :=
  tEnum spinors ⟨k, T⟩

/-- Twisting keeps the sites of a spinor. -/
theorem sites_tIdx (spinors : SpinorList L S) (k : Fin spinors.size) (T : Fin (spinors.sites k).length → Bool) :
    (twistSpinors spinors).sites (tIdx spinors k T) = spinors.sites k := by
  unfold twistSpinors tIdx
  dsimp only
  rw [Equiv.symm_apply_apply]

/-- The coefficients of a twisted spinor carry the twist sign. -/
theorem coeff_tIdx (spinors : SpinorList L S) (k : Fin spinors.size) (T : Fin (spinors.sites k).length → Bool)
    (ℓ : List ℕ) :
    (twistSpinors spinors).coeff (tIdx spinors k T) ℓ =
      signOf L (twistExp (spinors.sites k) T ℓ) * spinors.coeff k ℓ := by
  unfold twistSpinors tIdx
  dsimp only
  rw [Equiv.symm_apply_apply]

/-! ### The twist of a density -/

variable {conj : L.K →+* L.K}

/-- The curls at the slots `T` of a word. -/
def twistOp (conj : L.K →+* L.K) : (ts : List (Fin S.types)) → (Fin ts.length → Bool) → SiteTensor L S ts ts
  | [], _ => 1
  | t :: ts, T => siteKron (if T 0 then gradeMap conj t else 1) (twistOp conj ts fun j => T j.succ)

/-- The parity twist operators are actual. -/
theorem twistOp_mem (P : ActualCollection L S conj) :
    ∀ (ts : List (Fin S.types)) (T : Fin ts.length → Bool), twistOp conj ts T ∈ P.actual ts ts
  | [], _ => P.id_mem []
  | t :: ts, T => by
    have h1 : (if T 0 then gradeMap conj t else 1 : SiteTensor L S [t] [t]) ∈ P.actual [t] [t] := by
      split_ifs
      · exact gradeMap_mem P t
      · exact P.id_mem [t]
    exact P.tensor_mem (X := [t]) (Y := [t]) (X' := ts) (Y' := ts) _ _ h1 (twistOp_mem P ts _)

/-- The twist exponent of a matrix unit: the parities of the sites at the slots of `T`. -/
def unitTwist : (ts : List (Fin S.types)) → (Fin ts.length → Bool) → WordSiteIdx S ts → ZMod 2
  | [], _, _ => 0
  | _ :: ts, T, y => (if T 0 then siteParity S y.1 else 0) + unitTwist ts (fun j => T j.succ) y.2

/-- Entries of the parity twist operator: a sign on the diagonal. -/
theorem twistOp_apply : ∀ (ts : List (Fin S.types)) (T : Fin ts.length → Bool) (y x : WordSiteIdx S ts),
    twistOp conj ts T y x = if y = x then sgn L.K (unitTwist ts T x) else 0
  | [], _, y, x => by simp [twistOp, unitTwist, sgn]
  | t :: ts, T, y, x => by
    change (if T 0 then gradeMap conj t else 1) (y.1, ()) (x.1, ()) *
      twistOp conj ts (fun j => T j.succ) y.2 x.2 = _
    rw [twistOp_apply ts _ y.2 x.2]
    by_cases hT : T 0
    · simp only [hT, ↓reduceIte, gradeMap_apply, unitTwist, sgn_add]
      by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;> simp [h1, h2, Prod.ext_iff]
    · simp only [hT, Bool.false_eq_true, ↓reduceIte, unitTwist, zero_add, Matrix.one_apply]
      by_cases h1 : y.1 = x.1 <;> by_cases h2 : y.2 = x.2 <;> simp [h1, h2, Prod.ext_iff]

/-- The twist exponents of the two halves of a density index add up to the unit twist. -/
theorem twistExp_left_right : ∀ (ts : List (Fin S.types)) (T : Fin ts.length → Bool) (y : WordSiteIdx S ts),
    twistExp ts T (densityVector.left y) + twistExp ts T (densityVector.right y) = unitTwist ts T y
  | [], _, _ => by simp [twistExp, unitTwist]
  | t :: ts, T, y => by
    have ih := twistExp_left_right ts (fun j => T j.succ) y.2
    change (if T 0 then S.parity t y.1.1.val else 0) + twistExp ts (fun j => T j.succ) (densityVector.left y.2) +
      ((if T 0 then S.parity t y.1.2.val else 0) + twistExp ts (fun j => T j.succ) (densityVector.right y.2)) =
        (if T 0 then siteParity S y.1 else 0) + unitTwist ts (fun j => T j.succ) y.2
    rw [← ih]
    by_cases hT : T 0
    · simp [hT, siteParity]; ring
    · simp [hT]

/-- **The density of a twisted spinor** is the density with the curls at the twisted slots. -/
theorem densityVector_twist (spinors : SpinorList L S) (n : Fin (twistSpinors spinors).size)
    (y : WordSiteIdx S (spinors.sites ((tEnum spinors).symm n).1)) :
    densityVector (twistSpinors spinors) conj n y () =
      (mulM (B := WordSiteIdx S (spinors.sites ((tEnum spinors).symm n).1))
        (twistOp conj (spinors.sites ((tEnum spinors).symm n).1) ((tEnum spinors).symm n).2)
        (densityVector spinors conj ((tEnum spinors).symm n).1) :
          SiteTensor L S [] (spinors.sites ((tEnum spinors).symm n).1)) y () := by
  unfold mulM
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · rw [twistOp_apply]
    simp only [↓reduceIte]
    rw [← twistExp_left_right]
    change (twistSpinors spinors).coeff n (densityVector.left y) *
        conj ((twistSpinors spinors).coeff n (densityVector.right y)) *
        signOf L (densityExponent (letterParities S (spinors.sites ((tEnum spinors).symm n).1)
          (densityVector.left y)) (letterParities S (spinors.sites ((tEnum spinors).symm n).1)
          (densityVector.right y))) =
      _ * (spinors.coeff ((tEnum spinors).symm n).1 (densityVector.left y) *
        conj (spinors.coeff ((tEnum spinors).symm n).1 (densityVector.right y)) *
        signOf L (densityExponent (letterParities S (spinors.sites ((tEnum spinors).symm n).1)
          (densityVector.left y)) (letterParities S (spinors.sites ((tEnum spinors).symm n).1)
          (densityVector.right y))))
    simp only [twistSpinors, map_mul, Doubling.conj_signOf, sgn_add, ← Doubling.signOf_eq_sgn]
    ring
  · intro x _ hx
    rw [twistOp_apply]
    simp [Ne.symm hx]
  · simp

/-- Twisting preserves actual spinors. -/
theorem spinorsActual_twist (P : ActualCollection L S conj) (spinors : SpinorList L S)
    (hsp : P.SpinorsActual spinors) : P.SpinorsActual (twistSpinors spinors) := by
  intro n
  obtain ⟨c, hc, hmem⟩ := hsp ((tEnum spinors).symm n).1
  refine ⟨c, hc, ?_⟩
  have h := P.comp_mem _ _ hmem (twistOp_mem P _ ((tEnum spinors).symm n).2)
  have e : (c • densityVector (twistSpinors spinors) conj n :
      SiteTensor L S [] (spinors.sites ((tEnum spinors).symm n).1)) =
      twistOp conj (spinors.sites ((tEnum spinors).symm n).1) ((tEnum spinors).symm n).2 *
        c • densityVector spinors conj ((tEnum spinors).symm n).1 := by
    funext y u
    have hd := densityVector_twist (conj := conj) spinors n y
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_smul]
    show c * _ = c * _
    erw [hd]
    rfl
  show (c • densityVector (twistSpinors spinors) conj n :
      SiteTensor L S [] (spinors.sites ((tEnum spinors).symm n).1)) ∈ _
  rw [e]
  exact h

/-! ### Conditioned marginals of twisted spinors -/

/-- The twist exponent is the sum of the parities at the twisted sites. -/
theorem twistExp_eq_sum : ∀ (ts : List (Fin S.types)) (T : Fin ts.length → Bool) (ℓ : List ℕ),
    twistExp ts T ℓ = ∑ j : Fin ts.length, if T j then S.parity ts[j] (ℓ.getD j 0) else 0
  | [], _, _ => by simp [twistExp]
  | t :: ts, T, ℓ => by
    rw [twistExp, twistExp_eq_sum ts _ ℓ.tail]
    show _ = ∑ j : Fin (ts.length + 1), (if T j then S.parity (t :: ts)[j] (ℓ.getD j 0) else 0)
    rw [Fin.sum_univ_succ]
    congr 1
    · cases ℓ <;> simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      cases ℓ <;> simp

variable {m : Fin S.types → ℕ} {C : ActualCollection L S conj}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The nonzero entries of a resolution point join indices of equal parity. -/
theorem siteEntry_parity (hres : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t))
    (a b : ℕ) (h : siteEntry (r t d) a b ≠ 0) : S.parity t a = S.parity t b := by
  unfold siteEntry at h
  split_ifs at h with hab
  · have := Pins.entry_even (hres t) d ((⟨a, hab.1⟩, ⟨b, hab.2⟩)) h
    unfold siteParity at this
    have two : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact two _ _ this
  · exact absurd rfl h

/-- The conditioned marginal of a coefficient function on a word of sites (`condMarginal`). -/
def margAbs (conj : L.K →+* L.K) (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])
    (ts : List (Fin S.types)) (ψ : List ℕ → L.K) (i : Fin ts.length)
    (z : (j : Fin ts.length) → Fin (m ts[j])) (s s' : ℕ) : L.K :=
  ∑ ℓ ∈ blockMarginal.validLists ts, ∑ ℓ' ∈ blockMarginal.validLists ts,
    ψ ℓ * conj (ψ ℓ') * (siteEntry (r _ (z i)) s (ℓ.getD i 0) * siteEntry (r _ (z i)) (ℓ'.getD i 0) s') *
      ∏ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0)

/-- Twisting the spinor multiplies the marginal by the sign of the parities at a twisted site. -/
theorem margAbs_twist (hres : ∀ t, IsResolution C t (m t) (r t)) (ts : List (Fin S.types))
    (T : Fin ts.length → Bool) (ψ : List ℕ → L.K) (i : Fin ts.length)
    (z : (j : Fin ts.length) → Fin (m ts[j])) (s s' : ℕ) :
    margAbs conj r ts (fun ℓ => signOf L (twistExp ts T ℓ) * ψ ℓ) i z s s' =
      signOf L (if T i then S.parity ts[i] s + S.parity ts[i] s' else 0) * margAbs conj r ts ψ i z s s' := by
  unfold margAbs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ' _ => ?_
  set R := siteEntry (r _ (z i)) s (ℓ.getD i 0) * siteEntry (r _ (z i)) (ℓ'.getD i 0) s' *
    ∏ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0) with hR
  have lhs : signOf L (twistExp ts T ℓ) * ψ ℓ * conj (signOf L (twistExp ts T ℓ') * ψ ℓ') *
      (siteEntry (r _ (z i)) s (ℓ.getD i 0) * siteEntry (r _ (z i)) (ℓ'.getD i 0) s') *
      ∏ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0) =
      signOf L (twistExp ts T ℓ + twistExp ts T ℓ') * (ψ ℓ * conj (ψ ℓ')) * R := by
    rw [hR, map_mul, Doubling.conj_signOf, Doubling.signOf_add]; ring
  have rhs : signOf L (if T i then S.parity ts[i] s + S.parity ts[i] s' else 0) *
      (ψ ℓ * conj (ψ ℓ') * (siteEntry (r _ (z i)) s (ℓ.getD i 0) * siteEntry (r _ (z i)) (ℓ'.getD i 0) s') *
      ∏ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0)) =
      signOf L (if T i then S.parity ts[i] s + S.parity ts[i] s' else 0) * (ψ ℓ * conj (ψ ℓ')) * R := by
    rw [hR]; ring
  rw [lhs, rhs]
  by_cases hz : R = 0
  · rw [hz, mul_zero, mul_zero]
  · congr 2
    have h1 : siteEntry (r _ (z i)) s (ℓ.getD i 0) ≠ 0 := by
      intro h0; apply hz; rw [hR, h0]; ring
    have h2 : siteEntry (r _ (z i)) (ℓ'.getD i 0) s' ≠ 0 := by
      intro h0; apply hz; rw [hR, h0]; ring
    have h3 : ∀ j ∈ Finset.univ.erase i, siteEntry (r _ (z j)) (ℓ'.getD j 0) (ℓ.getD j 0) ≠ 0 := by
      intro j hj h0; apply hz; rw [hR, Finset.prod_eq_zero hj h0]; ring
    rw [twistExp_eq_sum, twistExp_eq_sum, ← Finset.sum_add_distrib, Fintype.sum_eq_single i]
    · have p1 := siteEntry_parity hres _ _ _ h1
      have p2 := siteEntry_parity hres _ _ _ h2
      by_cases hT : T i
      · simp only [hT, ↓reduceIte]; rw [p1, p2]
      · simp [hT]
    · intro j hj
      have p := siteEntry_parity hres _ _ _ (h3 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
      by_cases hT : T j
      · simp only [hT, ↓reduceIte]; rw [p]
        have two : ∀ x : ZMod 2, x + x = 0 := by decide
        exact two _
      · simp [hT]

/-- **Conditioned marginals of a twisted spinor** are those of the spinor (the curls cancel against
the even points; at the conditioned slot they meet the even point `r_{z_i}`). -/
theorem condMarginal_twist (hres : ∀ t, IsResolution C t (m t) (r t)) (spinors : SpinorList L S)
    (hcond : ∀ (k : Fin spinors.size) (i : Fin (spinors.sites k).length)
      (z : (j : Fin (spinors.sites k).length) → Fin (m (spinors.sites k)[j])), ∃ c : L.K,
        condMarginal spinors conj r k i z = c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val)
    (n : Fin (twistSpinors spinors).size) (i : Fin ((twistSpinors spinors).sites n).length)
    (z : (j : Fin ((twistSpinors spinors).sites n).length) → Fin (m ((twistSpinors spinors).sites n)[j])) :
    ∃ c : L.K, condMarginal (twistSpinors spinors) conj r n i z =
      c • Matrix.of fun s s' => siteEntry (r _ (z i)) s.val s'.val := by
  obtain ⟨c, hc⟩ := hcond ((tEnum spinors).symm n).1 i z
  refine ⟨c, ?_⟩
  ext s s'
  have hc' := congrFun (congrFun hc s) s'
  change margAbs conj r (spinors.sites ((tEnum spinors).symm n).1) (spinors.coeff ((tEnum spinors).symm n).1)
    i z s.val s'.val = _ at hc'
  change margAbs conj r (spinors.sites ((tEnum spinors).symm n).1) (fun ℓ => signOf L
    (twistExp (spinors.sites ((tEnum spinors).symm n).1) ((tEnum spinors).symm n).2 ℓ) *
    spinors.coeff ((tEnum spinors).symm n).1 ℓ) i z s.val s'.val = _
  have ht := margAbs_twist (conj := conj) hres (spinors.sites ((tEnum spinors).symm n).1)
    ((tEnum spinors).symm n).2 (spinors.coeff ((tEnum spinors).symm n).1) i z s.val s'.val
  erw [ht, hc']
  show signOf L _ * (c * siteEntry (r _ (z i)) s.val s'.val) = c * siteEntry (r _ (z i)) s.val s'.val
  by_cases hr : siteEntry (r _ (z i)) s.val s'.val = 0
  · rw [hr]; ring
  · have p := siteEntry_parity hres _ _ _ hr
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    have hs : signOf L (if ((tEnum spinors).symm n).2 i then
        S.parity (spinors.sites ((tEnum spinors).symm n).1)[i] s.val +
          S.parity (spinors.sites ((tEnum spinors).symm n).1)[i] s'.val else 0) = 1 := by
      split_ifs
      · erw [p, two]; rfl
      · rfl
    erw [hs, one_mul]

end Twist

end SymPlGH.Evaluation.Odd.Overlap
