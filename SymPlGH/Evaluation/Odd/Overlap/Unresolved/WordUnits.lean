module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.TensorUnits
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.StructureStatements

/-!
# Tensor vectors indexed by spin tuples of a word of slots

See Section 15.

For a word `u ++ [f]` of slot types whose first slots carry a list of systems (`SlotRel`) and whose
last slot carries an orthonormal basis `r_k` of the common range of the `e_{00}`, the tensor vectors
`W a y = ((∏_l e^{(l)}_{y_l 0}) r_{y_last}) a` form a unitary (`wordW_unitary`); a system acts on
its slot by the graded embedding (`cnj_wordW_sys`), every operator supercommuting with the systems
acts on the last slot (`cnj_wordW_act`), and `W` is even and algebraic.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open GradedDensity (SpinIdx idxList tot)
open scoped BigOperators

variable {S' : SiteAlphabet} {f : Fin S'.types}

/-- The index lists of the system slots and the index of the last slot. -/
def splitIdx (f : Fin S'.types) : ∀ (u : List (Fin S'.types)), SpinIdx S' (u ++ [f]) → List ℕ × ℕ
  | [], y => ([], y.1.val)
  | _ :: u, y => (y.1.val :: (splitIdx f u y.2).1, (splitIdx f u y.2).2)

variable {N : Type} [Fintype N] [DecidableEq N]

/-- The slots of `u` carry the systems `ss`: equal spins, and slot parities `q a + q 0`. -/
def SlotRel (u : List (Fin S'.types)) (ss : List (SlotSys N)) : Prop :=
  List.Forall₂ (fun g s => S'.spin g = s.d ∧ ∀ a, S'.parity g a = s.q a + s.q 0) u ss

/-- A sum over spin tuples of `u ++ [f]` is a sum over valid indices of the slot systems and the
    spin of the last slot. -/
theorem sum_splitIdx {M : Type} [AddCommMonoid M] :
    ∀ (u : List (Fin S'.types)) (ss : List (SlotSys N)), SlotRel u ss →
      ∀ G : List ℕ × ℕ → M, ∑ y : SpinIdx S' (u ++ [f]), G (splitIdx f u y) =
        ∑ as ∈ validE ss, ∑ k : Fin (S'.spin f), G (as, k.val)
  | [], [], _, G => by
    simp only [validE, Finset.sum_singleton]
    change ∑ y : Fin (S'.spin f) × Unit, G (splitIdx f [] y) = _
    rw [Fintype.sum_prod_type]
    simp [splitIdx]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | g :: u, s :: ss, .cons hgs h, G => by
    change ∑ y : Fin (S'.spin g) × SpinIdx S' (u ++ [f]), G (splitIdx f (g :: u) y) = _
    rw [Fintype.sum_prod_type]
    change ∑ a : Fin (S'.spin g), ∑ y : SpinIdx S' (u ++ [f]),
      G (a.val :: (splitIdx f u y).1, (splitIdx f u y).2) = _
    have ih : ∀ a : ℕ, ∑ y : SpinIdx S' (u ++ [f]), G (a :: (splitIdx f u y).1, (splitIdx f u y).2) =
        ∑ as ∈ validE ss, ∑ k : Fin (S'.spin f), G (a :: as, k.val) :=
      fun a => sum_splitIdx u ss h (fun p => G (a :: p.1, p.2))
    simp_rw [ih]
    rw [validE, Finset.sum_image (fun p _ q _ e => by
      simp only [List.cons.injEq] at e; exact Prod.ext e.1 e.2), Finset.sum_product]
    rw [← hgs.1]
    exact Fin.sum_univ_eq_sum_range (fun a => ∑ as ∈ validE ss, ∑ k : Fin (S'.spin f), G (a :: as, k.val)) _

/-- Splitting a spin tuple of `u ++ [f]` gives a valid index of the slot systems and a spin below
    that of `f`. -/
theorem splitIdx_mem : ∀ (u : List (Fin S'.types)) (ss : List (SlotSys N)), SlotRel u ss →
    ∀ y : SpinIdx S' (u ++ [f]), (splitIdx f u y).1 ∈ validE ss ∧ (splitIdx f u y).2 < S'.spin f
  | [], [], _, y => ⟨by simp [splitIdx, validE], y.1.isLt⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | g :: u, s :: ss, .cons hgs h, y => by
    obtain ⟨h1, h2⟩ := splitIdx_mem u ss h y.2
    refine ⟨mem_validE_cons.mpr ⟨y.1.val, _, rfl, ?_, h1⟩, h2⟩
    rw [← hgs.1]; exact y.1.isLt

/-- Splitting off the last spin of a tuple is injective. -/
theorem splitIdx_injective : ∀ (u : List (Fin S'.types)) {y y' : SpinIdx S' (u ++ [f])},
    splitIdx f u y = splitIdx f u y' → y = y'
  | [], y, y', h => by
    simp only [splitIdx, Prod.mk.injEq, true_and] at h
    exact Prod.ext (Fin.ext h) rfl
  | g :: u, y, y', h => by
    simp only [splitIdx, Prod.mk.injEq, List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1.1) (splitIdx_injective u (Prod.ext h.1.2 h.2))

/-- The total parity of an index of `u ++ [f]` splits as the total exponent and the parity of the
    last letter. -/
theorem tot_splitIdx : ∀ (u : List (Fin S'.types)) (ss : List (SlotSys N)), SlotRel u ss →
    ∀ y : SpinIdx S' (u ++ [f]),
      tot y = totE ss (splitIdx f u y).1 + S'.parity f (splitIdx f u y).2
  | [], [], _, y => by simp [tot, totE, splitIdx]
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | g :: u, s :: ss, .cons hgs h, y => by
    change S'.parity g y.1.val + tot y.2 = s.q y.1.val + s.q 0 + totE ss (splitIdx f u y.2).1 +
      S'.parity f (splitIdx f u y.2).2
    rw [tot_splitIdx u ss h y.2, hgs.2]
    ring

/-- **The graded embedding at the last slot** in split coordinates. -/
theorem embedH_last (e : ZMod 2) (x : ℕ → ℕ → ℂ) :
    ∀ (u : List (Fin S'.types)) (ss : List (SlotSys N)), SlotRel u ss →
      ∀ y y' : SpinIdx S' (u ++ [f]),
        embedH (u ++ [f]) u.length e x y y' =
          if (splitIdx f u y).1 = (splitIdx f u y').1 then
            Algebra.Super.sgn (e * totE ss (splitIdx f u y).1) *
              x (splitIdx f u y).2 (splitIdx f u y').2 else 0
  | [], [], _, y, y' => by
    change x y.1.val y'.1.val * (if y.2 = y'.2 then 1 else 0) = _
    simp [splitIdx, totE, Algebra.Super.sgn_zero]
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | g :: u, s :: ss, .cons hgs h, y, y' => by
    change (if y.1 = y'.1 then Algebra.Super.sgn (e * S'.parity g y.1.val) else 0) *
      embedH (u ++ [f]) u.length e x y.2 y'.2 = _
    rw [embedH_last e x u ss h y.2 y'.2]
    simp only [splitIdx, List.cons.injEq, totE]
    by_cases ha : y.1 = y'.1
    · have hv : y.1.val = y'.1.val := congrArg Fin.val ha
      simp only [ha, ite_true, true_and]
      split_ifs
      · rw [hgs.2, ← mul_assoc, ← Algebra.Super.sgn_add]; congr 2; ring
      · simp
    · have hv : y.1.val ≠ y'.1.val := fun e => ha (Fin.ext e)
      simp [ha, hv]

/-- **The graded embedding at a system slot** in split coordinates. -/
theorem embedH_slot (p : ZMod 2) (b c : ℕ) :
    ∀ (u : List (Fin S'.types)) (ss : List (SlotSys N)), SlotRel u ss → ∀ j, j < u.length →
      ∀ y y' : SpinIdx S' (u ++ [f]),
        embedH (u ++ [f]) j p (fun a a' => if a = b ∧ a' = c then 1 else 0) y y' =
          Algebra.Super.sgn (p * totE (ss.take j) ((splitIdx f u y').1.take j)) *
            if (splitIdx f u y').1[j]? = some c ∧
                (splitIdx f u y).1 = (splitIdx f u y').1.set j b ∧
                (splitIdx f u y).2 = (splitIdx f u y').2 then 1 else 0
  | [], _, _, j, hj, _, _ => by simp at hj
  | _ :: _, [], h, _, _, _, _ => by cases h
  | g :: u, s :: ss, .cons hgs h, 0, _, y, y' => by
    change (if y.1.val = b ∧ y'.1.val = c then (1 : ℂ) else 0) * (if y.2 = y'.2 then 1 else 0) = _
    simp only [splitIdx, List.take_zero, totE, mul_zero, Algebra.Super.sgn_zero, one_mul,
      List.getElem?_cons_zero, Option.some.injEq, List.set_cons_zero, List.cons.injEq]
    have hinj : y.2 = y'.2 ↔ splitIdx f u y.2 = splitIdx f u y'.2 :=
      ⟨fun e => by rw [e], splitIdx_injective u⟩
    by_cases h1 : y.1.val = b <;> by_cases h2 : y'.1.val = c <;> by_cases h3 : y.2 = y'.2 <;>
      simp_all [Prod.ext_iff]
  | g :: u, s :: ss, .cons hgs h, j + 1, hj, y, y' => by
    change (if y.1 = y'.1 then Algebra.Super.sgn (p * S'.parity g y.1.val) else 0) *
      embedH (u ++ [f]) j p (fun a a' => if a = b ∧ a' = c then 1 else 0) y.2 y'.2 = _
    rw [embedH_slot p b c u ss h j (by simpa using hj) y.2 y'.2]
    simp only [splitIdx, List.take_succ_cons, totE, List.getElem?_cons_succ, List.set_cons_succ,
      List.cons.injEq]
    by_cases ha : y.1 = y'.1
    · have hv : y.1.val = y'.1.val := congrArg Fin.val ha
      simp only [ha, ite_true, true_and]
      rw [hgs.2, ← mul_assoc, ← Algebra.Super.sgn_add]; congr 2; ring
    · have hv : y.1.val ≠ y'.1.val := fun e => ha (Fin.ext e)
      simp [ha, hv]

/-! ## The unitary of the tensor vectors -/

/-- The tensor vectors as a matrix: column `y` is `(∏_l e^{(l)}_{y_l 0}) r_{y_last}`. -/
def wordW (f : Fin S'.types) (u : List (Fin S'.types)) (ss : List (SlotSys N)) (rN : ℕ → N → ℂ) :
    Matrix N (SpinIdx S' (u ++ [f])) ℂ :=
  fun a y => (prodE ss (splitIdx f u y).1 *ᵥ rN (splitIdx f u y).2) a

/-- Entries of `W^* X W` are inner products of columns. -/
theorem cnj_apply {M : Type} [Fintype M] (W : Matrix N M ℂ) (X : Matrix N N ℂ) (y y' : M) :
    (Wᴴ * X * W) y y' = star (fun a => W a y) ⬝ᵥ (X *ᵥ fun a => W a y') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring


variable (par : N → ZMod 2) {u : List (Fin S'.types)} {ss : List (SlotSys N)} {rN : ℕ → N → ℂ}

/-- **`W` is unitary.** -/
theorem wordW_unitary (hrel : SlotRel u ss) (hv : ∀ s ∈ ss, s.Valid par) (hsc : ss.Pairwise SysSC)
    (hro : ∀ k k' : Fin (S'.spin f), star (rN k) ⬝ᵥ rN k' = if k = k' then 1 else 0)
    (hrs : P0 ss = ∑ k : Fin (S'.spin f), vecMulVec (rN k) (star (rN k))) :
    (wordW f u ss rN)ᴴ * wordW f u ss rN = 1 ∧ wordW f u ss rN * (wordW f u ss rN)ᴴ = 1 := by
  constructor
  · ext y y'
    have h := cnj_apply (wordW f u ss rN) 1 y y'
    rw [Matrix.mul_one] at h
    rw [h, one_mulVec]
    obtain ⟨m1, m2⟩ := splitIdx_mem u ss hrel y
    obtain ⟨m1', m2'⟩ := splitIdx_mem u ss hrel y'
    have := tvec_orth par hv hsc (r := fun k : Fin (S'.spin f) => rN k.val) hro hrs _ m1 _ m1'
      ⟨_, m2⟩ ⟨_, m2'⟩
    refine this.trans ?_
    rw [Matrix.one_apply]
    by_cases hy : y = y'
    · subst hy; simp
    · have : ¬ ((splitIdx f u y).1 = (splitIdx f u y').1 ∧
          (⟨(splitIdx f u y).2, m2⟩ : Fin (S'.spin f)) = ⟨(splitIdx f u y').2, m2'⟩) := by
        rintro ⟨e1, e2⟩
        exact hy (splitIdx_injective u (Prod.ext e1 (congrArg Fin.val e2)))
      simp only [hy, ite_false, ite_eq_right_iff]
      exact fun h3 => absurd h3 this
  · have hc := tvec_complete par hv hsc (r := fun k : Fin (S'.spin f) => rN k.val) hrs
    ext a a'
    rw [← hc]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    have := sum_splitIdx (f := f) u ss hrel (fun p => (prodE ss p.1 *ᵥ rN p.2) a *
      star ((prodE ss p.1 *ᵥ rN p.2) a'))
    exact this

/-- **`W` is even.** -/
theorem wordW_even (hrel : SlotRel u ss) (hv : ∀ s ∈ ss, s.Valid par)
    (hr : ∀ (k : Fin (S'.spin f)) a, rN k a ≠ 0 → par a = S'.parity f k) (a : N)
    (y : SpinIdx S' (u ++ [f])) (h : wordW f u ss rN a y ≠ 0) : par a = tot y := by
  rw [tot_splitIdx u ss hrel y]
  have m2 := (splitIdx_mem u ss hrel y).2
  exact tvec_hom par hv (r := fun k : Fin (S'.spin f) => rN k.val) (pr := fun k => S'.parity f k)
    (fun k a h => hr k a h) _ ⟨_, m2⟩ a h

/-- **`W` is algebraic.** -/
theorem wordW_alg (hv : ∀ s ∈ ss, s.Valid par) (hr : ∀ k a, IsAlgebraic ℚ (rN k a)) (a : N)
    (y : SpinIdx S' (u ++ [f])) : IsAlgebraic ℚ (wordW f u ss rN a y) :=
  alg_sumT _ _ fun x _ => (prodE_alg par ss _ hv a x).mul (hr _ x)

/-- **An operator supercommuting with the systems acts on the last slot.** -/
theorem cnj_wordW_act (hrel : SlotRel u ss) (hv : ∀ s ∈ ss, s.Valid par) (hsc : ss.Pairwise SysSC)
    (hro : ∀ k k' : Fin (S'.spin f), star (rN k) ⬝ᵥ rN k' = if k = k' then 1 else 0)
    (hrs : P0 ss = ∑ k : Fin (S'.spin f), vecMulVec (rN k) (star (rN k)))
    {X : Matrix N N ℂ} {p : ZMod 2} (hX : ∀ s ∈ ss, SCWith X p s) :
    (wordW f u ss rN)ᴴ * X * wordW f u ss rN =
      embedH (u ++ [f]) u.length p (fun k k' => star (rN k) ⬝ᵥ (X *ᵥ rN k')) := by
  ext y y'
  rw [cnj_apply, embedH_last p _ u ss hrel]
  obtain ⟨m1, m2⟩ := splitIdx_mem u ss hrel y
  obtain ⟨m1', m2'⟩ := splitIdx_mem u ss hrel y'
  have := tvec_act par hv hsc (r := fun k : Fin (S'.spin f) => rN k.val) hro hrs hX _ m1 _ m1'
    ⟨_, m2⟩ ⟨_, m2'⟩
  exact this

/-- **A system acts on its slot.** -/
theorem cnj_wordW_sys (hrel : SlotRel u ss) (hv : ∀ s ∈ ss, s.Valid par) (hsc : ss.Pairwise SysSC)
    (hro : ∀ k k' : Fin (S'.spin f), star (rN k) ⬝ᵥ rN k' = if k = k' then 1 else 0)
    (hrs : P0 ss = ∑ k : Fin (S'.spin f), vecMulVec (rN k) (star (rN k)))
    {j : ℕ} (hj : j < u.length) {s : SlotSys N} (hs : ss[j]? = some s) {b c : ℕ} (hb : b < s.d)
    (hc : c < s.d) :
    (wordW f u ss rN)ᴴ * s.e b c * wordW f u ss rN =
      embedH (u ++ [f]) j (s.q b + s.q c) (fun a a' => if a = b ∧ a' = c then 1 else 0) := by
  ext y y'
  rw [cnj_apply, embedH_slot _ b c u ss hrel j hj]
  obtain ⟨m1, m2⟩ := splitIdx_mem u ss hrel y
  obtain ⟨m1', m2'⟩ := splitIdx_mem u ss hrel y'
  have := tvec_sys par hv hsc (r := fun k : Fin (S'.spin f) => rN k.val) hro hrs hs hb hc _ m1 _ m1'
    ⟨_, m2⟩ ⟨_, m2'⟩
  refine this.trans ?_
  simp only [Fin.mk.injEq]

end Structure

end SymPlGH.Evaluation.Odd.Overlap
