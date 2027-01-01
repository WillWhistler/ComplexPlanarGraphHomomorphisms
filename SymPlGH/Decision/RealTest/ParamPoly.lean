module

public import SymPlGH.Decision.RealTest.Branch

/-!
# Parametric polynomial arithmetic: trimming, division, square-free part

Section 45: to eliminate one existential
variable `x`, branch on degrees in `x`, including identically zero polynomials,
by coefficient tests, and take the monic square-free part `Q` by the Euclidean
algorithm with degree branching.

The coefficients are fractions of polynomials in the remaining variables
(`Frac`).  At a point `y` the branch whose conditions hold computes, on the
values of the coefficients ("shadows"):

* `trimB`: `trimL` on the shadows (removal of trailing zeros, i.e. the degree);
* `divModWith`: Euclidean division by a list whose leading entry is invertible
  at `y`, given its inverse (no branching);
* `euclidB`: the Euclidean remainder sequence, ending at a greatest common
  divisor `G` with `G = S a + T b`, `G ∣ a`, `G ∣ b` (certificates exist in
  `ℝ[X]`; the algorithm carries no cofactors);
* `sqfreeB`: the monic square-free part, with the root properties needed by
  Hermite's theorem (`sim_sqfreeB`).
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Frac

/-! ### Trimming -/

/-- One step of trimming, from the top coefficient down: the flag records
whether a nonzero coefficient was met. -/
def trimStep (a : Frac) (st : Bool × List Frac) : Br (Bool × List Frac) :=
  if st.1 then Br.pure (true, a :: st.2)
  else Br.map (fun z => if z then (false, []) else (true, [a])) (isZeroB a)

/-- Remove the trailing coefficients that vanish (branching on each). -/
def trimB (l : List Frac) : Br (List Frac) :=
  Br.map Prod.snd (l.foldr (fun a acc => Br.bind acc (trimStep a)) (Br.pure (false, [])))

section Trim

variable {y : ℕ → ℝ}

/-- Trimming a list of fractions branch by branch gives defined fractions with the trimmed values,
    no longer than the list. -/
theorem sim_trim_fold (l : List Frac) (hl : LGood y l) :
    Br.Sim y (l.foldr (fun a acc => Br.bind acc (trimStep a)) (Br.pure (false, [])))
      fun st => LGood y st.2 ∧ sh y st.2 = trimL (sh y l) ∧ (st.1 = true ↔ st.2 ≠ []) ∧
        st.2.length ≤ l.length := by
  induction l with
  | nil => exact Br.sim_pure (by simp [trimL])
  | cons a l ih =>
    rw [lgood_cons] at hl
    refine Br.sim_bind (ih hl.2) fun st hst => ?_
    obtain ⟨hg, hsh, hflag, hlen⟩ := hst
    unfold trimStep
    split
    · rename_i h1
      have hne : st.2 ≠ [] := hflag.1 h1
      refine Br.sim_pure ⟨lgood_cons.2 ⟨hl.1, hg⟩, ?_, by simp, by simp; omega⟩
      have : trimL (sh y l) ≠ [] := by rw [← hsh]; simpa [sh] using hne
      simp only [sh_cons, trimL, this, false_and, ↓reduceIte, hsh]
    · rename_i h1
      have hnil : st.2 = [] := by
        by_contra hne; exact h1 (hflag.2 hne)
      have htl : trimL (sh y l) = [] := by rw [← hsh, hnil]; rfl
      refine Br.sim_map (Br.sim_mono (sim_isZeroB hl.1) fun z hz => ?_)
      subst hz
      by_cases h0 : ev y a = 0
      · simp [h0, trimL, htl]
      · simp [h0, trimL, htl, LGood, hl.1]

/-- Trimming a well-defined coefficient list in the branching search gives a well-defined list with
    the trimmed values. -/
theorem sim_trimB (l : List Frac) (hl : LGood y l) :
    Br.Sim y (trimB l) fun r => LGood y r ∧ sh y r = trimL (sh y l) ∧ r.length ≤ l.length :=
  Br.sim_map (Br.sim_mono (sim_trim_fold l hl) fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)

/-- Facts about a trimmed list. -/
theorem trim_facts {l r : List Frac} (h : sh y r = trimL (sh y l)) :
    toPoly (sh y r) = toPoly (sh y l) ∧ Normal (sh y r) ∧
      (r = [] ↔ toPoly (sh y l) = 0) := by
  refine ⟨by rw [h, toPoly_trimL], by rw [h]; exact normal_trimL _, ?_⟩
  rw [← trimL_eq_nil_iff, ← h]
  simp [sh]

end Trim

/-! ### Division -/

/-- One step of long division by `b` given the inverse `ci` of its leading
coefficient. -/
def divStep (ci : Frac) (b : List Frac) (st : List Frac × List Frac) : List Frac × List Frac :=
  if st.2.length < b.length then st else
    let k := st.2.length - b.length
    let c := mul (leadLF st.2) ci
    (addLF st.1 (List.replicate k zero ++ [c]),
      (subLF st.2 (List.replicate k zero ++ smulLF c b)).dropLast)

/-- Quotient and remainder of `a` by `b`, given the inverse `ci` of the leading
coefficient of `b`. -/
def divModWith (ci : Frac) (b a : List Frac) : List Frac × List Frac :=
  (divStep ci b)^[a.length] ([], a)

section Division

variable {R : Type*} [Field R] {y : ℕ → R}

/-- One division step keeps the fractions defined, preserves `q b + r` and shortens the remainder
    until it is shorter than `b`. -/
theorem divStep_spec {ci : Frac} {b : List Frac} (hb : b ≠ []) (hbg : LGood y b)
    (hlb : leadL (sh y b) ≠ 0) (hci : Good y ci) (hciv : ev y ci = (leadL (sh y b))⁻¹)
    {q r : List Frac} (hq : LGood y q) (hr : LGood y r) :
    LGood y (divStep ci b (q, r)).1 ∧ LGood y (divStep ci b (q, r)).2 ∧
      toPoly (sh y q) * toPoly (sh y b) + toPoly (sh y r) =
        toPoly (sh y (divStep ci b (q, r)).1) * toPoly (sh y b) +
          toPoly (sh y (divStep ci b (q, r)).2) ∧
      (r.length < b.length → divStep ci b (q, r) = (q, r)) ∧
      (b.length ≤ r.length → (divStep ci b (q, r)).2.length + 1 = r.length) := by
  unfold divStep
  by_cases hlt : r.length < b.length
  · simp only [hlt, ↓reduceIte]
    refine ⟨hq, hr, ?_, ?_, ?_⟩ <;> simp_all
  simp only [hlt, ↓reduceIte, false_implies, true_and]
  have hb0 : b.length ≠ 0 := by simpa using hb
  set k := r.length - b.length with hk
  have hkb : b.length + k = r.length := by omega
  set c := mul (leadLF r) ci with hc
  have hcg : Good y c := hr.lead.mul hci
  have hcv : ev y c = leadL (sh y r) / leadL (sh y b) := by
    rw [hc, ev_mul, ev_leadLF, hciv, div_eq_mul_inv]
  have hm1 : LGood y (List.replicate k zero ++ [c]) :=
    lgood_append.2 ⟨lgood_replicate k, lgood_cons.2 ⟨hcg, lgood_nil⟩⟩
  obtain ⟨gq, sq⟩ := addLF_spec hq hm1
  obtain ⟨gs, ss⟩ := smulLF_spec hcg hbg
  have hm2 : LGood y (List.replicate k zero ++ smulLF c b) := lgood_append.2 ⟨lgood_replicate k, gs⟩
  obtain ⟨gr, sr⟩ := subLF_spec hr hm2
  refine ⟨gq, gr.dropLast, ?_, ?_⟩
  · have hslen : (sh y (subLF r (List.replicate k zero ++ smulLF c b))).length = r.length := by
      rw [length_sh, subLF, addLF, List.length_map, List.length_range, smulLF,
        List.length_map, List.length_append, List.length_replicate, smulLF, List.length_map]
      omega
    have hslead : leadL (sh y (subLF r (List.replicate k zero ++ smulLF c b))) = 0 := by
      rw [leadL, hslen, sr, subL, getD_addL, getD_smulL, sh_append, sh_replicate,
        getD_replicate_append]
      simp only [show ¬ (r.length - 1 < k) by omega, ↓reduceIte]
      rw [show r.length - 1 - k = b.length - 1 by omega]
      have h1 : (sh y (smulLF c b)).getD (b.length - 1) 0 = ev y c * leadL (sh y b) := by
        rw [ss, getD_smulL, leadL, length_sh]
      rw [h1, hcv, div_mul_cancel₀ _ hlb]
      have h2 : (sh y r).getD (r.length - 1) 0 = leadL (sh y r) := by rw [leadL, length_sh]
      rw [h2]; ring
    rw [sh_dropLast, toPoly_dropLast hslead, sr, toPoly_subL, sh_append,
      sh_replicate, toPoly_append_replicate, ss, toPoly_smulL, sq, toPoly_addL, sh_append,
      sh_replicate, toPoly_append_replicate]
    simp only [sh_cons, sh_nil, toPoly_cons, toPoly_nil, mul_zero, add_zero]
    ring
  · rw [List.length_dropLast, subLF, addLF, List.length_map, List.length_range, smulLF,
      List.length_map, List.length_append, List.length_replicate, smulLF, List.length_map]
    omega

/-- **Long division** (Lemma 17.29): `a = q b + r` with `r` shorter than `b`. -/
theorem divModWith_spec {ci : Frac} {b a : List Frac} (hb : b ≠ []) (hbg : LGood y b)
    (hlb : leadL (sh y b) ≠ 0) (hci : Good y ci) (hciv : ev y ci = (leadL (sh y b))⁻¹)
    (ha : LGood y a) :
    LGood y (divModWith ci b a).1 ∧ LGood y (divModWith ci b a).2 ∧
      toPoly (sh y a) = toPoly (sh y (divModWith ci b a).1) * toPoly (sh y b) +
        toPoly (sh y (divModWith ci b a).2) ∧
      (divModWith ci b a).2.length < b.length := by
  have key : ∀ n, n ≤ a.length →
      LGood y ((divStep ci b)^[n] ([], a)).1 ∧ LGood y ((divStep ci b)^[n] ([], a)).2 ∧
        toPoly (sh y a) = toPoly (sh y ((divStep ci b)^[n] ([], a)).1) * toPoly (sh y b) +
          toPoly (sh y ((divStep ci b)^[n] ([], a)).2) ∧
        (((divStep ci b)^[n] ([], a)).2.length < b.length ∨
          ((divStep ci b)^[n] ([], a)).2.length + n = a.length) := by
    intro n
    induction n with
    | zero => intro _; simp [ha]
    | succ n ih =>
      intro hn
      obtain ⟨g1, g2, he, hl⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      generalize (divStep ci b)^[n] ([], a) = st at g1 g2 he hl
      obtain ⟨q, r⟩ := st
      obtain ⟨h1, h2, h3, h4, h5⟩ := divStep_spec hb hbg hlb hci hciv g1 g2
      refine ⟨h1, h2, he.trans h3, ?_⟩
      by_cases hlt : r.length < b.length
      · left; rw [h4 hlt]; exact hlt
      · right
        have := h5 (Nat.le_of_not_lt hlt)
        simp only at hl this ⊢
        rcases hl with hl | hl
        · omega
        · omega
  obtain ⟨g1, g2, he, hl⟩ := key a.length le_rfl
  refine ⟨g1, g2, he, ?_⟩
  have hb0 : b.length ≠ 0 := by simpa using hb
  rcases hl with hl | hl
  · exact hl
  · change (divModWith ci b a).2.length + a.length = a.length at hl
    omega

end Division

/-! ### The Euclidean algorithm -/

/-- One step of the remainder sequence: the state is `(r₀, r₁, done)`. -/
def euclidStep (st : List Frac × List Frac × Bool) : Br (List Frac × List Frac × Bool) :=
  if st.2.2 then Br.pure st else
    Br.bind (trimB st.2.1) fun t =>
      if t = [] then Br.pure (st.1, [], true) else
        Br.pure (t, (divModWith (inv (leadLF t)) t st.1).2, false)

/-- The remainder sequence of `a` and `b`, run until the remainder vanishes. -/
def euclidB (a b : List Frac) : Br (List Frac × List Frac × Bool) :=
  Br.iter (b.length + 1) (fun _ => euclidStep) (a, b, false)

section Euclid

variable {y : ℕ → ℝ}

/-- Invariant of the remainder sequence. -/
def EuclidInv (y : ℕ → ℝ) (A B : ℝ[X]) (L i : ℕ) (st : List Frac × List Frac × Bool) : Prop :=
  LGood y st.1 ∧ LGood y st.2.1 ∧
    (∃ S0 T0 S1 T1 : ℝ[X], toPoly (sh y st.1) = S0 * A + T0 * B ∧
      toPoly (sh y st.2.1) = S1 * A + T1 * B) ∧
    (∃ U0 U1 W0 W1 : ℝ[X], A = U0 * toPoly (sh y st.1) + U1 * toPoly (sh y st.2.1) ∧
      B = W0 * toPoly (sh y st.1) + W1 * toPoly (sh y st.2.1)) ∧
    (st.2.2 = true → toPoly (sh y st.2.1) = 0) ∧
    (st.2.2 = true ∨ st.2.1.length + i ≤ L)

/-- One Euclidean step keeps the Euclidean invariant. -/
theorem sim_euclidStep {A B : ℝ[X]} {L i : ℕ} {st : List Frac × List Frac × Bool}
    (h : EuclidInv y A B L i st) : Br.Sim y (euclidStep st) (EuclidInv y A B L (i + 1)) := by
  obtain ⟨g0, g1, ⟨S0, T0, S1, T1, hs0, hs1⟩, ⟨U0, U1, W0, W1, hu, hw⟩, hdone, hlen⟩ := h
  obtain ⟨r0, r1, d⟩ := st
  simp only at *
  unfold euclidStep
  by_cases hd : d = true
  · simp only [hd, ↓reduceIte]
    exact Br.sim_pure ⟨g0, g1, ⟨S0, T0, S1, T1, hs0, hs1⟩, ⟨U0, U1, W0, W1, hu, hw⟩,
      fun _ => hdone hd, Or.inl rfl⟩
  have hd' : d = false := by simpa using hd
  simp only [hd', Bool.false_eq_true, ↓reduceIte]
  have hlen' : r1.length + i ≤ L := hlen.resolve_left hd
  refine Br.sim_bind (sim_trimB r1 g1) fun t ⟨gt, ht, htl⟩ => ?_
  obtain ⟨htp, htn, htnil⟩ := trim_facts ht
  split
  · rename_i h0
    have hR1 : toPoly (sh y r1) = 0 := htnil.1 h0
    refine Br.sim_pure ⟨g0, lgood_nil, ⟨S0, T0, 0, 0, hs0, by simp⟩,
      ⟨U0, 0, W0, 0, by rw [hu, hR1]; simp, by rw [hw, hR1]; simp⟩, fun _ => by simp,
      Or.inl rfl⟩
  · rename_i h0
    obtain ⟨-, hlc, hlead⟩ := natDegree_toPoly_of_normal htn (by simpa [sh] using h0)
    have hci : Good y (inv (leadLF t)) := Good.inv (by rw [ev_leadLF]; exact hlead)
    obtain ⟨gq, gr, hdiv, hrl⟩ := divModWith_spec h0 gt hlead hci
      (by rw [ev_inv, ev_leadLF]) g0
    set q := (divModWith (inv (leadLF t)) t r0).1
    set r2 := (divModWith (inv (leadLF t)) t r0).2
    refine Br.sim_pure ⟨gt, gr, ⟨S1, T1, S0 - toPoly (sh y q) * S1, T0 - toPoly (sh y q) * T1,
      by rw [htp, hs1], ?_⟩, ⟨U0 * toPoly (sh y q) + U1, U0, W0 * toPoly (sh y q) + W1, W0,
      ?_, ?_⟩, by simp, Or.inr (by show r2.length + (i + 1) ≤ L; omega)⟩
    · have : toPoly (sh y r2) = toPoly (sh y r0) - toPoly (sh y q) * toPoly (sh y t) := by
        rw [hdiv]; ring
      rw [this, hs0, htp, hs1]; ring
    · rw [hu, hdiv, htp]; ring
    · rw [hw, hdiv, htp]; ring

/-- **Euclidean algorithm** (Lemma 17.29): the final `r₀` is a gcd with Bezout
cofactors. -/
theorem sim_euclidB (a b : List Frac) (ha : LGood y a) (hb : LGood y b) :
    Br.Sim y (euclidB a b) fun st => LGood y st.1 ∧
      (∃ S T : ℝ[X], toPoly (sh y st.1) = S * toPoly (sh y a) + T * toPoly (sh y b)) ∧
      toPoly (sh y st.1) ∣ toPoly (sh y a) ∧ toPoly (sh y st.1) ∣ toPoly (sh y b) := by
  have h := Br.sim_iter (I := fun i => EuclidInv y (toPoly (sh y a)) (toPoly (sh y b))
    b.length i) (step := fun _ => euclidStep) (init := (a, b, false)) (y := y) (b.length + 1)
    ⟨ha, hb, ⟨1, 0, 0, 1, by ring, by ring⟩, ⟨1, 0, 0, 1, by ring, by ring⟩,
      fun h => absurd h (by simp), Or.inr (by simp)⟩ fun i st hst => sim_euclidStep hst
  refine Br.sim_mono h fun st hst => ?_
  obtain ⟨g0, -, ⟨S0, T0, -, -, hs0, -⟩, ⟨U0, U1, W0, W1, hu, hw⟩, hdone, hlen⟩ := hst
  have hd : st.2.2 = true := hlen.resolve_right (by omega)
  have hR1 := hdone hd
  refine ⟨g0, ⟨S0, T0, hs0⟩, ⟨U0, by rw [hu, hR1]; ring⟩, ⟨W0, by rw [hw, hR1]; ring⟩⟩

end Euclid

/-! ### Square-free part -/

/-- The monic square-free part of a nonzero normal list. -/
def sqfreeCore (p : List Frac) : Br (List Frac) :=
  Br.bind (euclidB p (derivLF p)) fun st =>
    Br.bind (trimB st.1) fun g =>
      Br.bind (trimB (divModWith (inv (leadLF g)) g p).1) fun q =>
        Br.pure (smulLF (inv (leadLF q)) q)

/-- The monic square-free part (`[1]` for the zero polynomial). -/
def sqfreeB (p : List Frac) : Br (List Frac) :=
  Br.bind (trimB p) fun t => if t = [] then Br.pure [one] else sqfreeCore t

section Sqfree

variable {y : ℕ → ℝ}

/-- What the square-free part provides. -/
def SqfreeOut (y : ℕ → ℝ) (P : ℝ[X]) (Q : List Frac) : Prop :=
  LGood y Q ∧ Q ≠ [] ∧ Normal (sh y Q) ∧ (toPoly (sh y Q)).Monic ∧
    ∀ {L : Type} [Field L] [CharZero L] [DecidableEq L] (φ : ℝ →+* L) (t : L),
      rootMultiplicity t ((toPoly (sh y Q)).map φ) = if t ∈ (P.map φ).roots then 1 else 0

/-- The square-free core computes the square-free part of a nonzero polynomial. -/
theorem sim_sqfreeCore (p : List Frac) (hp : LGood y p) (hne : toPoly (sh y p) ≠ 0) :
    Br.Sim y (sqfreeCore p) (SqfreeOut y (toPoly (sh y p))) := by
  obtain ⟨gd, hd⟩ := derivLF_spec hp
  refine Br.sim_bind (sim_euclidB p (derivLF p) hp gd) fun st ⟨g0, ⟨S, T, hbez⟩, hda, hdb⟩ => ?_
  rw [hd] at hbez hdb
  refine Br.sim_bind (sim_trimB _ g0) fun g ⟨gg, hg, _⟩ => ?_
  obtain ⟨hgp, hgn, hgnil⟩ := trim_facts hg
  have hG0 : toPoly (sh y st.1) ≠ 0 := fun h => hne (zero_dvd_iff.1 (h ▸ hda))
  have hgne : g ≠ [] := fun h => hG0 (hgnil.1 h)
  obtain ⟨-, -, hlg⟩ := natDegree_toPoly_of_normal hgn (by simpa [sh] using hgne)
  have hci : Good y (inv (leadLF g)) := Good.inv (by rw [ev_leadLF]; exact hlg)
  obtain ⟨gq0, -, hdiv, hrl⟩ := divModWith_spec hgne gg hlg hci (by rw [ev_inv, ev_leadLF]) hp
  set q0 := (divModWith (inv (leadLF g)) g p).1
  set r := (divModWith (inv (leadLF g)) g p).2
  -- the remainder vanishes
  have hR : toPoly (sh y r) = 0 := by
    have hdeg : (toPoly (sh y r)).degree < (toPoly (sh y g)).degree := by
      have hd' := natDegree_toPoly_of_normal hgn (by simpa [sh] using hgne)
      have hg0 : toPoly (sh y g) ≠ 0 := by rw [hgp]; exact hG0
      rw [degree_eq_natDegree hg0, hd'.1]
      calc (toPoly (sh y r)).degree < ((sh y r).length : WithBot ℕ) := degree_toPoly_lt _
        _ ≤ (((sh y g).length - 1 : ℕ) : WithBot ℕ) := by
          simp only [length_sh]; exact_mod_cast (by omega)
    apply eq_zero_of_dvd_of_degree_lt _ hdeg
    rw [hgp]
    have h1 : toPoly (sh y r) = toPoly (sh y p) - toPoly (sh y q0) * toPoly (sh y st.1) := by
      rw [hdiv, hgp]; ring
    rw [h1]
    exact dvd_sub hda (dvd_mul_left _ _)
  have hPQ : toPoly (sh y p) = toPoly (sh y q0) * toPoly (sh y st.1) := by
    rw [hdiv, hR, add_zero, hgp]
  refine Br.sim_bind (sim_trimB _ gq0) fun q ⟨gq, hq, _⟩ => ?_
  obtain ⟨hqp, hqn, hqnil⟩ := trim_facts hq
  have hQ0 : toPoly (sh y q0) ≠ 0 := fun h => hne (by rw [hPQ, h, zero_mul])
  have hqne : q ≠ [] := fun h => hQ0 (hqnil.1 h)
  obtain ⟨-, hlc, hlq⟩ := natDegree_toPoly_of_normal hqn (by simpa [sh] using hqne)
  have hcq : Good y (inv (leadLF q)) := Good.inv (by rw [ev_leadLF]; exact hlq)
  obtain ⟨gQ, sQ⟩ := smulLF_spec hcq gq
  have hcv : ev y (inv (leadLF q)) = (leadL (sh y q))⁻¹ := by rw [ev_inv, ev_leadLF]
  have hQpoly : toPoly (sh y (smulLF (inv (leadLF q)) q)) =
      C (leadL (sh y q))⁻¹ * toPoly (sh y q0) := by
    rw [sQ, toPoly_smulL, hcv, hqp]
  refine Br.sim_pure ⟨gQ, ?_, ?_, ?_, ?_⟩
  · simpa [smulLF] using hqne
  · rw [sQ, smulL_eq_map, hcv]
    intro h
    rw [List.getLast_map]
    exact mul_ne_zero (inv_ne_zero hlq) (hqn (by simpa using h))
  · rw [Monic, hQpoly, leadingCoeff_mul, leadingCoeff_C, ← hqp, hlc, inv_mul_cancel₀ hlq]
  · intro L _ _ _ φ t
    have hPm : (toPoly (sh y p)).map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hne
    have key := rootMultiplicity_quot_gcd (P := (toPoly (sh y p)).map φ)
      (Q := (toPoly (sh y q0)).map φ) (G := (toPoly (sh y st.1)).map φ)
      (S := S.map φ) (T := T.map φ) hPm (by rw [hPQ, Polynomial.map_mul])
      (by rw [hbez, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, derivative_map])
      (by rw [derivative_map]; exact Polynomial.map_dvd φ hdb) t
    rw [hQpoly, Polynomial.map_mul, map_C, ← count_roots,
      roots_C_mul _ (by simpa using inv_ne_zero hlq), count_roots, key]
    simp only [Polynomial.mem_roots hPm]

/-- The square-free part of a well-defined coefficient list in the branching search is a
    square-free output for its polynomial. -/
theorem sim_sqfreeB (p : List Frac) (hp : LGood y p) :
    Br.Sim y (sqfreeB p) (SqfreeOut y (toPoly (sh y p))) := by
  refine Br.sim_bind (sim_trimB p hp) fun t ⟨gt, ht, _⟩ => ?_
  obtain ⟨htp, -, htnil⟩ := trim_facts ht
  split
  · rename_i h0
    have h0' : toPoly (sh y p) = 0 := htnil.1 h0
    refine Br.sim_pure ⟨by simp [LGood], by simp, by intro _; simp, by simp, ?_⟩
    intro L _ _ _ φ t
    simp [h0']
  · rename_i h0
    rw [← htp]
    exact sim_sqfreeCore t gt (by rw [htp]; exact fun h => h0 (htnil.2 h))

/-- The consequences used by the root test: distinct complex roots, and the
real roots of `P`. -/
theorem SqfreeOut.nodup {P : ℝ[X]} {Q : List Frac} (h : SqfreeOut y P Q) :
    ((toPoly (sh y Q)).map (algebraMap ℝ ℂ)).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro t
  rw [count_roots, h.2.2.2.2 (algebraMap ℝ ℂ) t]
  split_ifs <;> omega

/-- A square-free output has the same real roots as the polynomial. -/
theorem SqfreeOut.mem_roots {P : ℝ[X]} {Q : List Frac} (h : SqfreeOut y P Q) (t : ℝ) :
    t ∈ (toPoly (sh y Q)).roots ↔ t ∈ P.roots := by
  classical
  have hm := h.2.2.2.2 (RingHom.id ℝ) t
  rw [Polynomial.map_id, Polynomial.map_id] at hm
  rw [← Multiset.count_pos, count_roots, hm]
  split_ifs <;> simp_all

end Sqfree

end SymPlGH.Decision.RealTest
