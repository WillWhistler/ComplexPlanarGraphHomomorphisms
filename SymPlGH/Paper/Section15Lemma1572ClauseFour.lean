module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section13StepsBimoduleMaps

/-!
# Lemma 15.72(iv): minimal projections

An algebra of cuts (`CutAlgebra`): central elements `z` of an algebra with the product `p`, acting on operators `G`
by the cuts `zG` at the left end (`a`) and `Gz` at the right end (`b`), the two cuts commuting. A realisable class
`Av` of central idempotents is closed under products; a minimal realisable projection is a nonzero realisable one
with no nonzero realisable projection strictly below it (`MinAv`).

* `CutAlgebra.minAv_orth`: distinct minimal realisable projections are orthogonal.
* `CutAlgebra.near_transport`: **the paragraph on minimal projections of the proof of Lemma 15.72**: for a minimal
  realisable `k′` with `Gk′ ≠ 0` there is a minimal realisable `k` with `kGk′ = Gk′` (15.transport), from the left
  weight of `Gk′` a nonzero multiple of a nonzero realisable projection (PF), the cuts under `k` with
  `eG = Gẽ` (15.leftright), and the scalar law for the right weights at `k′`.
* `CutAlgebra.CutTransports`: the two transports at a piece; `CutAlgebra.clauseFour_of_wholeTransports`: **Lemma
  15.72(iv)** from them: for minimal realisable `k ≤ sp′` and `k′ ≤ sp` either `kG = Gk′ ≠ 0` or `kGk′ = 0`; for
  every such `k` exactly one such `k′` has `kG = Gk′`, and for every such `k′` exactly one such `k`; and the sums of
  the classes that these equations generate over a family of pieces are central idempotents that pass every piece.

Paper: Lemma 15.72(iv); step 15.p.9.min; Lemma 15.17(d).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

/-- **An algebra of cuts**: elements `z` with a product `p` and a class `Cen` of central elements, acting on
operators by the cut at the left end `a z G = zG` and the cut at the right end `b z G = Gz`. -/
structure CutAlgebra (Z O : Type) [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O] where
  p : Z → Z → Z
  Cen : Z → Prop
  a : Z → O → O
  b : Z → O → O

namespace CutAlgebra

variable {Z O : Type} [AddCommGroup Z] [Module ℂ Z] [AddCommGroup O] (S : CutAlgebra Z O)

/-- **The laws of an algebra of cuts**: the central elements form a commutative associative algebra under `p`, `p`
is bilinear, the cuts at either end are additive and multiplicative in the central element, and the two cuts
commute. -/
structure Laws : Prop where
  cen_p : ∀ x y, S.Cen x → S.Cen y → S.Cen (S.p x y)
  cen_add : ∀ x y, S.Cen x → S.Cen y → S.Cen (x + y)
  cen_zero : S.Cen 0
  comm : ∀ x y, S.Cen x → S.Cen y → S.p x y = S.p y x
  assoc : ∀ x y z, S.p (S.p x y) z = S.p x (S.p y z)
  p_add_left : ∀ x y z, S.p (x + y) z = S.p x z + S.p y z
  p_add_right : ∀ x y z, S.p x (y + z) = S.p x y + S.p x z
  p_smul_right : ∀ (c : ℂ) x y, S.p x (c • y) = c • S.p x y
  a_mul : ∀ x y G, S.Cen x → S.Cen y → S.a x (S.a y G) = S.a (S.p x y) G
  b_mul : ∀ x y G, S.Cen x → S.Cen y → S.b x (S.b y G) = S.b (S.p x y) G
  ab : ∀ x y G, S.Cen x → S.Cen y → S.a x (S.b y G) = S.b y (S.a x G)
  a_add : ∀ x y G, S.a (x + y) G = S.a x G + S.a y G
  b_add : ∀ x y G, S.b (x + y) G = S.b x G + S.b y G
  a_zero : ∀ x, S.a x 0 = 0
  b_zero : ∀ x, S.b x 0 = 0

/-- The algebra of cuts with the two ends exchanged. -/
def swap : CutAlgebra Z O := ⟨S.p, S.Cen, S.b, S.a⟩

variable {S}

theorem Laws.swap (hS : S.Laws) : S.swap.Laws where
  cen_p := hS.cen_p
  cen_add := hS.cen_add
  cen_zero := hS.cen_zero
  comm := hS.comm
  assoc := hS.assoc
  p_add_left := hS.p_add_left
  p_add_right := hS.p_add_right
  p_smul_right := hS.p_smul_right
  a_mul := hS.b_mul
  b_mul := hS.a_mul
  ab x y G hx hy := (hS.ab y x G hy hx).symm
  a_add := hS.b_add
  b_add := hS.a_add
  a_zero := hS.b_zero
  b_zero := hS.a_zero

variable (hS : S.Laws)
include hS

theorem a_zero_left (G : O) : S.a 0 G = 0 := by
  have h := hS.a_add 0 0 G
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem b_zero_left (G : O) : S.b 0 G = 0 := a_zero_left hS.swap G

theorem p_zero_left (y : Z) : S.p 0 y = 0 := by
  have h := hS.p_add_left 0 0 y
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem p_zero_right (x : Z) : S.p x 0 = 0 := by
  have h := hS.p_add_right x 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

theorem a_sum {ι : Type} (s : Finset ι) (f : ι → Z) (G : O) : S.a (∑ i ∈ s, f i) G = ∑ i ∈ s, S.a (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [a_zero_left hS]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hS.a_add, ih]

theorem b_sum {ι : Type} (s : Finset ι) (f : ι → Z) (G : O) : S.b (∑ i ∈ s, f i) G = ∑ i ∈ s, S.b (f i) G :=
  a_sum hS.swap s f G

theorem p_sum_left {ι : Type} (s : Finset ι) (f : ι → Z) (y : Z) : S.p (∑ i ∈ s, f i) y = ∑ i ∈ s, S.p (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p_zero_left hS]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hS.p_add_left, ih]

theorem p_sum_right {ι : Type} (s : Finset ι) (f : ι → Z) (x : Z) : S.p x (∑ i ∈ s, f i) = ∑ i ∈ s, S.p x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p_zero_right hS]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hS.p_add_right, ih]

theorem cen_sum {ι : Type} (s : Finset ι) (f : ι → Z) (hf : ∀ i ∈ s, S.Cen (f i)) : S.Cen (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hS.cen_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hS.cen_add _ _ (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A product of two central idempotents is a central idempotent. -/
theorem idem_p {x y : Z} (hx : S.Cen x) (hy : S.Cen y) (hxx : S.p x x = x) (hyy : S.p y y = y) :
    S.p (S.p x y) (S.p x y) = S.p x y := by
  have hxy := hS.cen_p x y hx hy
  have h1 : S.p y (S.p x y) = S.p x y := by
    rw [← hS.assoc y x y, hS.comm y x hy hx, hS.assoc x y y, hyy]
  rw [hS.assoc x y _, h1, ← hS.assoc x x y, hxx]

/-- `xy ≤ x` for central idempotents. -/
theorem p_le_left {x y : Z} (hx : S.Cen x) (hy : S.Cen y) (hxx : S.p x x = x) :
    S.p (S.p x y) x = S.p x y := by
  rw [hS.assoc x y x, hS.comm y x hy hx, ← hS.assoc x x y, hxx]

omit hS in
/-- **A minimal realisable projection**: realisable, nonzero, with no nonzero realisable projection strictly below
it. -/
def MinAv (S : CutAlgebra Z O) (Av : Z → Prop) (h : Z) : Prop :=
  Av h ∧ h ≠ 0 ∧ ∀ h', Av h' → S.p h' h = h' → h' = 0 ∨ h' = h

variable {Av : Z → Prop} (hAv : ∀ z, Av z → S.Cen z ∧ S.p z z = z) (hmul : ∀ x y, Av x → Av y → Av (S.p x y))
include hAv hmul

/-- **Distinct minimal realisable projections are orthogonal.** -/
theorem minAv_orth {h h' : Z} (hh : S.MinAv Av h) (hh' : S.MinAv Av h') (hne : h ≠ h') : S.p h h' = 0 := by
  obtain ⟨hc, hi⟩ := hAv h hh.1
  obtain ⟨hc', hi'⟩ := hAv h' hh'.1
  have hx := hmul h h' hh.1 hh'.1
  have h1 : S.p (S.p h h') h = S.p h h' := p_le_left hS hc hc' hi
  have h2 : S.p (S.p h h') h' = S.p h h' := by rw [hS.assoc h h' h', hi']
  rcases hh.2.2 _ hx h1 with z | e1
  · exact z
  rcases hh'.2.2 _ hx h2 with z | e2
  · exact z
  exact absurd (e1.symm.trans e2) hne

/-! ### The transport through a piece -/

/-- **The paragraph on minimal projections** (15.transport): let `G` be a piece with its left end projection `sp′`
realisable (`sp′G = G`) and its right end projection `sp`, below which no nonzero central projection (a class `Pj` of
central idempotents closed under products) annihilates `G` from the right. Let the left weight `w_a` and the right weight `w_b` be read as central elements,
`w_a(zX) = z w_a(X)`, `w_b(Xz) = z w_b(X)`. Assume, for minimal realisable `k′` with `Gk′ ≠ 0` and minimal realisable
`k`:

* (PF) the left weight of `Gk′` is a nonzero multiple of a nonzero realisable projection;
* (scalar law, Lemma 15.70) the right weights of `Gk′` and of `kGk′` are multiples of `k′`;
* the right weight is faithful on `kGk′`, and the projections `kGk′ ≤ Gk′` with equal right weights are equal;
* (Lemma 15.72(iii), (i)) the cuts under a minimal realisable `k ≤ sp′` are finitely many orthogonal central
  projections with the sum `k`, and each cut `e` has a central projection `ẽ ≤ sp` with `eG = Gẽ` (15.leftright);
* every nonzero realisable projection lies over a minimal one.

Then for every minimal realisable `k′` with `Gk′ ≠ 0` there is a minimal realisable `k` with `kGk′ = Gk′`. -/
theorem near_transport {G : O} {spa spb : Z} (hspa : Av spa) (hGa : S.a spa G = G)
    {Pj : Z → Prop} (hPj : ∀ y, Pj y → S.Cen y ∧ S.p y y = y) (hPjmul : ∀ x y, Pj x → Pj y → Pj (S.p x y))
    (hfb : ∀ y, Pj y → S.p y spb = y → S.b y G = 0 → y = 0)
    (hmin : ∀ z, Av z → z ≠ 0 → ∃ k, S.MinAv Av k ∧ S.p k z = k)
    (wa wb : O → Z) (hwa : ∀ z X, S.Cen z → wa (S.a z X) = S.p z (wa X)) (hwa0 : wa 0 = 0)
    (hwb : ∀ z X, S.Cen z → wb (S.b z X) = S.p z (wb X))
    (hPF : ∀ k', S.MinAv Av k' → S.b k' G ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ ∃ q, Av q ∧ q ≠ 0 ∧ wa (S.b k' G) = c • q)
    (hscal : ∀ k' k, S.MinAv Av k' → S.MinAv Av k →
      (∃ β : ℂ, wb (S.b k' G) = β • k') ∧ ∃ β' : ℂ, wb (S.a k (S.b k' G)) = β' • k')
    (hfaith : ∀ k' k, S.MinAv Av k' → S.MinAv Av k → wb (S.a k (S.b k' G)) = 0 → S.a k (S.b k' G) = 0)
    (htrace : ∀ k' k, S.MinAv Av k' → S.MinAv Av k → wb (S.a k (S.b k' G)) = wb (S.b k' G) →
      S.a k (S.b k' G) = S.b k' G)
    (hcuts : ∀ k, S.MinAv Av k → S.p k spa = k → ∃ T : Finset Z, k = ∑ e ∈ T, e ∧
      (∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → S.p e e' = 0) ∧ (∀ e ∈ T, S.Cen e) ∧
      ∀ e ∈ T, ∃ t, Pj t ∧ S.p t spb = t ∧ S.a e G = S.b t G)
    {k' : Z} (hk' : S.MinAv Av k') (hlive : S.b k' G ≠ 0) :
    ∃ k, S.MinAv Av k ∧ S.a k (S.b k' G) = S.b k' G := by
  classical
  obtain ⟨hk'c, hk'k'⟩ := hAv k' hk'.1
  obtain ⟨hspac, -⟩ := hAv spa hspa
  -- (PF): the left weight of `Gk′`, and a minimal realisable `k` under it
  obtain ⟨c, hc0, q, hq, hq0, hwq⟩ := hPF k' hk' hlive
  obtain ⟨k, hk, hkq⟩ := hmin q hq hq0
  obtain ⟨hkc, hkk⟩ := hAv k hk.1
  have hlivek : S.a k (S.b k' G) ≠ 0 := by
    intro h0
    have h1 := hwa k (S.b k' G) hkc
    rw [h0, hwa0, hwq, hS.p_smul_right, hkq] at h1
    exact hk.2.1 ((smul_eq_zero.mp h1.symm).resolve_left hc0)
  -- `k ≤ sp′`
  have hkspa : S.p k spa = k := by
    rcases hk.2.2 _ (hmul k spa hk.1 hspa) (p_le_left hS hkc hspac hkk) with h0 | h1
    · exfalso; apply hlivek
      rw [← hGa, ← hS.ab spa k' G hspac hk'c, hS.a_mul k spa _ hkc hspac, h0, a_zero_left hS]
    · exact h1
  -- the cuts under `k`, and `kG = G k̃`
  obtain ⟨T, hTsum, hTorth, hTcen, hTt⟩ := hcuts k hk hkspa
  let t : Z → Z := fun e => if he : e ∈ T then (hTt e he).choose else 0
  have ht0 : ∀ e ∈ T, Pj (t e) ∧ S.p (t e) spb = t e ∧ S.a e G = S.b (t e) G :=
    fun e he => by simp only [t, dite_eq_left he]; exact (hTt e he).choose_spec
  have ht : ∀ e ∈ T, S.Cen (t e) ∧ S.p (t e) (t e) = t e ∧ S.p (t e) spb = t e ∧ S.a e G = S.b (t e) G :=
    fun e he => ⟨(hPj _ (ht0 e he).1).1, (hPj _ (ht0 e he).1).2, (ht0 e he).2⟩
  set kt := ∑ e ∈ T, t e with hkt
  have hkG : S.a k G = S.b kt G := by
    rw [hTsum, a_sum hS, hkt, b_sum hS]
    exact Finset.sum_congr rfl fun e he => (ht e he).2.2.2
  have htorth : ∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → S.p (t e) (t e') = 0 := by
    intro e he e' he' hne
    obtain ⟨hc1, hi1, hs1, hG1⟩ := ht e he
    obtain ⟨hc2, hi2, hs2, hG2⟩ := ht e' he'
    refine hfb _ (hPjmul _ _ (ht0 e he).1 (ht0 e' he').1) (by rw [hS.assoc _ _ _, hs2]) ?_
    rw [← hS.b_mul _ _ G hc1 hc2, ← hG2, ← hS.ab e' (t e) G (hTcen e' he') hc1, ← hG1,
      hS.a_mul e' e G (hTcen e' he') (hTcen e he), hTorth e' he' e he (Ne.symm hne), a_zero_left hS]
  have hktc : S.Cen kt := cen_sum hS T t fun e he => (ht e he).1
  have hktt : S.p kt kt = kt := by
    rw [hkt, p_sum_left hS]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [p_sum_right hS, Finset.sum_eq_single e]
    · exact (ht e he).2.1
    · intro e' he' hne; exact htorth e he e' he' (Ne.symm hne)
    · intro hn; exact absurd he hn
  -- the right weights
  obtain ⟨⟨β, hβ⟩, β', hβ'⟩ := hscal k' k hk' hk
  have hX : S.a k (S.b k' G) = S.b kt (S.b k' G) := by
    rw [hS.ab k k' G hkc hk'c, hkG, hS.b_mul k' kt G hk'c hktc, hS.comm k' kt hk'c hktc,
      ← hS.b_mul kt k' G hktc hk'c]
  have heq : β' • k' = β • S.p kt k' := by
    rw [← hβ', hX, hwb kt _ hktc, hβ, hS.p_smul_right]
  have hβ'0 : β' ≠ 0 := by
    rintro rfl
    exact hlivek (hfaith k' k hk' hk (by rw [hβ', zero_smul]))
  set m := S.p kt k' with hm
  have hmm : S.p kt m = m := by rw [hm, ← hS.assoc kt kt k', hktt]
  have heq2 : β' • m = β • m := by
    have h := congrArg (S.p kt) heq
    rwa [hS.p_smul_right, hS.p_smul_right, hmm] at h
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at heq
    exact hk'.2.1 ((smul_eq_zero.mp heq).resolve_left hβ'0)
  have hββ : β' = β := by
    have h : (β' - β) • m = 0 := by rw [sub_smul, heq2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hm0)
  subst hββ
  refine ⟨k, hk, htrace k' k hk' hk ?_⟩
  rw [hβ', hβ]

/-! ### The two transports, the dichotomy and the bijection -/

omit hS hAv hmul in
/-- **The two transports at a piece** `G`: for a minimal realisable `k` with `Gk ≠ 0` a minimal realisable `e` with
`e(Gk) = Gk`, and for a minimal realisable `h` with `hG ≠ 0` a minimal realisable `k` with `(hG)k = hG`. -/
structure CutTransports (S : CutAlgebra Z O) (Av : Z → Prop) (G : O) : Prop where
  right : ∀ k, S.MinAv Av k → S.b k G ≠ 0 → ∃ e, S.MinAv Av e ∧ S.a e (S.b k G) = S.b k G
  left : ∀ h, S.MinAv Av h → S.a h G ≠ 0 → ∃ k, S.MinAv Av k ∧ S.b k (S.a h G) = S.a h G

omit hS hAv hmul in
theorem CutTransports.swap {G : O} (T : S.CutTransports Av G) : S.swap.CutTransports Av G :=
  ⟨T.left, T.right⟩

/-- **Existence on the right**: for a minimal realisable `h` with `hG ≠ 0` a minimal realisable `k` with
`hG = Gk`. -/
theorem exists_right_of_whole {G : O} (T : S.CutTransports Av G) {h : Z} (hh : S.MinAv Av h)
    (hlive : S.a h G ≠ 0) : ∃ k, S.MinAv Av k ∧ S.a h G = S.b k G := by
  obtain ⟨hhc, -⟩ := hAv h hh.1
  obtain ⟨k, hk, hhk⟩ := T.left h hh hlive
  obtain ⟨hkc, -⟩ := hAv k hk.1
  have hk0 : S.b k G ≠ 0 := fun h0 => hlive (by rw [← hhk, ← hS.ab h k G hhc hkc, h0, hS.a_zero])
  obtain ⟨e, he, hek⟩ := T.right k hk hk0
  obtain ⟨hec, -⟩ := hAv e he.1
  have heh : h = e := by
    by_contra hne
    apply hlive
    rw [← hhk, ← hS.ab h k G hhc hkc, ← hek, hS.a_mul h e _ hhc hec, minAv_orth hS hAv hmul hh he hne,
      a_zero_left hS]
  subst heh
  refine ⟨k, hk, ?_⟩
  rw [← hhk, ← hS.ab h k G hhc hkc, hek]

/-- **Existence on the left**: for a minimal realisable `k` with `Gk ≠ 0` a minimal realisable `h` with
`hG = Gk`. -/
theorem exists_left_of_whole {G : O} (T : S.CutTransports Av G) {k : Z} (hk : S.MinAv Av k)
    (hlive : S.b k G ≠ 0) : ∃ h, S.MinAv Av h ∧ S.a h G = S.b k G := by
  obtain ⟨h, hh, he⟩ := exists_right_of_whole hS.swap hAv hmul T.swap hk hlive
  exact ⟨h, hh, he.symm⟩

/-- **The dichotomy**: for minimal realisable `h` and `k`, either `hG = Gk ≠ 0` or `hGk = 0`. -/
theorem minAv_dichotomy {G : O} (T : S.CutTransports Av G) {h k : Z} (hh : S.MinAv Av h) (hk : S.MinAv Av k) :
    (S.a h G = S.b k G ∧ S.b k G ≠ 0) ∨ S.a h (S.b k G) = 0 := by
  obtain ⟨hhc, -⟩ := hAv h hh.1
  obtain ⟨hkc, -⟩ := hAv k hk.1
  by_cases H : S.a h (S.b k G) = 0
  · exact Or.inr H
  left
  have hlive : S.a h G ≠ 0 := fun h0 => H (by rw [hS.ab h k G hhc hkc, h0, hS.b_zero])
  obtain ⟨k₁, hk₁, he⟩ := exists_right_of_whole hS hAv hmul T hh hlive
  obtain ⟨hk₁c, -⟩ := hAv k₁ hk₁.1
  have hkk : k = k₁ := by
    by_contra hne
    apply H
    rw [hS.ab h k G hhc hkc, he, hS.b_mul k k₁ G hkc hk₁c, minAv_orth hS hAv hmul hk hk₁ hne, b_zero_left hS]
  subst hkk
  exact ⟨he, he ▸ hlive⟩

/-- **At most one partner on the right.** -/
theorem right_unique {G : O} {k k' : Z} (hk : S.MinAv Av k) (hk' : S.MinAv Av k')
    (he : S.b k G = S.b k' G) (h0 : S.b k G ≠ 0) : k = k' := by
  by_contra hne
  obtain ⟨hkc, hkk⟩ := hAv k hk.1
  obtain ⟨hk'c, -⟩ := hAv k' hk'.1
  apply h0
  calc S.b k G = S.b (S.p k k) G := by rw [hkk]
    _ = S.b k (S.b k G) := (hS.b_mul k k G hkc hkc).symm
    _ = S.b k (S.b k' G) := by rw [he]
    _ = S.b (S.p k k') G := hS.b_mul k k' G hkc hk'c
    _ = 0 := by rw [minAv_orth hS hAv hmul hk hk' hne, b_zero_left hS]

/-- **At most one partner on the left.** -/
theorem left_unique {G : O} {h h' : Z} (hh : S.MinAv Av h) (hh' : S.MinAv Av h')
    (he : S.a h G = S.a h' G) (h0 : S.a h G ≠ 0) : h = h' :=
  right_unique hS.swap hAv hmul hh hh' he h0

/-- A minimal realisable `k` with `Gk ≠ 0` lies under a realisable `Q` with `GQ = G`. -/
theorem le_right_end {G : O} {Q : Z} (hQ : Av Q) (hGQ : S.b Q G = G) {k : Z} (hk : S.MinAv Av k)
    (hlive : S.b k G ≠ 0) : S.p k Q = k := by
  obtain ⟨hkc, hkk⟩ := hAv k hk.1
  obtain ⟨hQc, -⟩ := hAv Q hQ
  refine (hk.2.2 _ (hmul _ _ hk.1 hQ) (p_le_left hS hkc hQc hkk)).resolve_left fun h0 => hlive ?_
  rw [← hGQ, hS.b_mul k Q G hkc hQc, h0, b_zero_left hS]

/-- A minimal realisable `h` with `hG ≠ 0` lies under a realisable `Q′` with `Q′G = G`. -/
theorem le_left_end {G : O} {Q : Z} (hQ : Av Q) (hGQ : S.a Q G = G) {h : Z} (hh : S.MinAv Av h)
    (hlive : S.a h G ≠ 0) : S.p h Q = h :=
  le_right_end hS.swap hAv hmul hQ hGQ hh hlive

omit hS hAv hmul in
/-- **The end projections of a piece** among the realisable projections: `sp′` realisable with `sp′G = G`, `sp`
realisable with `G sp = G`, and no nonzero realisable projection below either annihilating `G` at that end. -/
structure Ends (S : CutAlgebra Z O) (Av : Z → Prop) (G : O) (spa spb : Z) : Prop where
  a_avail : Av spa
  a_fix : S.a spa G = G
  a_faithful : ∀ y, Av y → S.p y spa = y → S.a y G = 0 → y = 0
  b_avail : Av spb
  b_fix : S.b spb G = G
  b_faithful : ∀ y, Av y → S.p y spb = y → S.b y G = 0 → y = 0

omit hS hAv hmul in
/-- **Lemma 15.72(iv) at one piece** `G` with the end projections `sp′`, `sp`. -/
def PieceClause (S : CutAlgebra Z O) (Av : Z → Prop) (G : O) (spa spb : Z) : Prop :=
  (∀ k k', S.MinAv Av k → S.p k spa = k → S.MinAv Av k' → S.p k' spb = k' →
      (S.a k G = S.b k' G ∧ S.b k' G ≠ 0) ∨ S.a k (S.b k' G) = 0) ∧
    (∀ k, S.MinAv Av k → S.p k spa = k → ∃! k', S.MinAv Av k' ∧ S.p k' spb = k' ∧ S.a k G = S.b k' G) ∧
    (∀ k', S.MinAv Av k' → S.p k' spb = k' → ∃! k, S.MinAv Av k ∧ S.p k spa = k ∧ S.a k G = S.b k' G)

/-- **Lemma 15.72(iv) at one piece**, from the two transports. -/
theorem pieceClause_of_whole {G : O} {spa spb : Z} (T : S.CutTransports Av G) (E : S.Ends Av G spa spb) :
    S.PieceClause Av G spa spb := by
  refine ⟨fun k k' hk _ hk' _ => minAv_dichotomy hS hAv hmul T hk hk', fun k hk hka => ?_, fun k' hk' hkb => ?_⟩
  · obtain ⟨hkc, hkk⟩ := hAv k hk.1
    have hlive : S.a k G ≠ 0 := fun h0 => hk.2.1 (E.a_faithful k hk.1 hka h0)
    obtain ⟨k', hk', he⟩ := exists_right_of_whole hS hAv hmul T hk hlive
    refine ⟨k', ⟨hk', le_right_end hS hAv hmul E.b_avail E.b_fix hk' (he ▸ hlive), he⟩, fun k'' hk'' => ?_⟩
    exact (right_unique hS hAv hmul hk' hk''.1 (he.symm.trans hk''.2.2) (he ▸ hlive)).symm
  · obtain ⟨hkc, hkk⟩ := hAv k' hk'.1
    have hlive : S.b k' G ≠ 0 := fun h0 => hk'.2.1 (E.b_faithful k' hk'.1 hkb h0)
    obtain ⟨k, hk, he⟩ := exists_left_of_whole hS hAv hmul T hk' hlive
    refine ⟨k, ⟨hk, le_left_end hS hAv hmul E.a_avail E.a_fix hk (he ▸ hlive), he⟩, fun k'' hk'' => ?_⟩
    exact (left_unique hS hAv hmul hk hk''.1 (he.trans hk''.2.2.symm) (he ▸ hlive)).symm

/-! ### The classes over a family of pieces -/

variable {ι : Type} (Gs : ι → O)

omit hS hAv hmul in
variable (S Av) in
/-- **One step of the transport** over a family of pieces: `hG_i = G_ik ≠ 0` for some piece. -/
def CutStep (h k : Z) : Prop :=
  S.MinAv Av h ∧ S.MinAv Av k ∧ ∃ i, S.a h (Gs i) = S.b k (Gs i) ∧ S.b k (Gs i) ≠ 0

omit hS hAv hmul in
variable (S Av) in
/-- **The class of `s`**: the minimal realisable projections joined to `s` by the equivalence generated by the
steps. -/
def CutClass (s h : Z) : Prop := S.MinAv Av h ∧ Relation.EqvGen (CutStep S Av Gs) s h

omit hS hAv hmul in
variable (S Av) in
open Classical in
/-- **The projection of a class**: the sum of its members. -/
def cutClassSum (s : Z) : Z :=
  if hf : {h | CutClass S Av Gs s h}.Finite then ∑ h ∈ hf.toFinset, h else 0

/-- The projection of a class is the sum of its members, when the minimal realisable projections are finitely
many. -/
theorem cutClassSum_eq (hfin : {h | S.MinAv Av h}.Finite) (s : Z) :
    ∃ hf : {h | CutClass S Av Gs s h}.Finite, cutClassSum S Av Gs s = ∑ h ∈ hf.toFinset, h := by
  classical
  have hf : {h | CutClass S Av Gs s h}.Finite := hfin.subset fun h hh => hh.1
  exact ⟨hf, by simp only [cutClassSum, hf, dite_true]⟩

/-- **The projection of a class is a central idempotent.** -/
theorem cutClassSum_centralIdem (hfin : {h | S.MinAv Av h}.Finite) (s : Z) :
    S.Cen (cutClassSum S Av Gs s) ∧ S.p (cutClassSum S Av Gs s) (cutClassSum S Av Gs s) = cutClassSum S Av Gs s := by
  classical
  obtain ⟨hf, he⟩ := cutClassSum_eq hS hAv hmul Gs hfin s
  rw [he]
  have mem : ∀ h ∈ hf.toFinset, S.MinAv Av h := fun h hh => ((Set.Finite.mem_toFinset hf).mp hh).1
  refine ⟨cen_sum hS _ _ fun h hh => (hAv h (mem h hh).1).1, ?_⟩
  rw [p_sum_left hS]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [p_sum_right hS, Finset.sum_eq_single h]
  · exact (hAv h (mem h hh).1).2
  · intro h' hh' hne
    exact minAv_orth hS hAv hmul (mem h hh) (mem h' hh') (Ne.symm hne)
  · intro hn; exact absurd hh hn

/-- **The projections of the classes pass every piece**: `c G_i = G_i c`, from the two transports at every piece. -/
theorem cutClassSum_pass (hfin : {h | S.MinAv Av h}.Finite) (T : ∀ i, S.CutTransports Av (Gs i)) (s : Z) (i : ι) :
    S.a (cutClassSum S Av Gs s) (Gs i) = S.b (cutClassSum S Av Gs s) (Gs i) := by
  classical
  obtain ⟨hf, he⟩ := cutClassSum_eq hS hAv hmul Gs hfin s
  rw [he]
  set F := hf.toFinset with hF
  have memF : ∀ h, h ∈ F ↔ CutClass S Av Gs s h := fun h => Set.Finite.mem_toFinset hf
  rw [a_sum hS, b_sum hS]
  conv_lhs => rw [← Finset.sum_filter_ne_zero]
  conv_rhs => rw [← Finset.sum_filter_ne_zero]
  have hex : ∀ h ∈ F.filter (fun h => S.a h (Gs i) ≠ 0), ∃ k, S.MinAv Av k ∧ S.a h (Gs i) = S.b k (Gs i) :=
    fun h hh => by
      obtain ⟨hhF, hlive⟩ := Finset.mem_filter.mp hh
      exact exists_right_of_whole hS hAv hmul (T i) ((memF h).mp hhF).1 hlive
  let τ : ∀ h ∈ F.filter (fun h => S.a h (Gs i) ≠ 0), Z := fun h hh => (hex h hh).choose
  have hτ : ∀ h hh, S.MinAv Av (τ h hh) ∧ S.a h (Gs i) = S.b (τ h hh) (Gs i) := fun h hh => (hex h hh).choose_spec
  refine Finset.sum_bij τ (fun h hh => ?_) (fun h₁ hh₁ h₂ hh₂ he => ?_) (fun k hk => ?_) (fun h hh => (hτ h hh).2)
  · obtain ⟨hhF, hlive⟩ := Finset.mem_filter.mp hh
    have hc := (memF h).mp hhF
    have hstep : CutStep S Av Gs h (τ h hh) := ⟨hc.1, (hτ h hh).1, i, (hτ h hh).2, (hτ h hh).2 ▸ hlive⟩
    exact Finset.mem_filter.mpr ⟨(memF _).mpr ⟨(hτ h hh).1, Relation.EqvGen.trans _ _ _ hc.2
      (Relation.EqvGen.rel _ _ hstep)⟩, (hτ h hh).2 ▸ hlive⟩
  · obtain ⟨hhF₁, hlive₁⟩ := Finset.mem_filter.mp hh₁
    obtain ⟨hhF₂, -⟩ := Finset.mem_filter.mp hh₂
    refine left_unique hS hAv hmul ((memF h₁).mp hhF₁).1 ((memF h₂).mp hhF₂).1 ?_ hlive₁
    rw [(hτ h₁ hh₁).2, (hτ h₂ hh₂).2, he]
  · obtain ⟨hkF, hlive⟩ := Finset.mem_filter.mp hk
    have hkc := (memF k).mp hkF
    obtain ⟨h, hh, he⟩ := exists_left_of_whole hS hAv hmul (T i) hkc.1 hlive
    have hstep : CutStep S Av Gs h k := ⟨hh, hkc.1, i, he, hlive⟩
    have hhc : CutClass S Av Gs s h :=
      ⟨hh, Relation.EqvGen.trans _ _ _ hkc.2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hstep))⟩
    have hmem : h ∈ F.filter (fun h => S.a h (Gs i) ≠ 0) := Finset.mem_filter.mpr ⟨(memF h).mpr hhc, he ▸ hlive⟩
    refine ⟨h, hmem, ?_⟩
    exact right_unique hS hAv hmul (hτ h hmem).1 hkc.1 ((hτ h hmem).2.symm.trans he) ((hτ h hmem).2 ▸ he ▸ hlive)

omit hS hAv hmul in
variable (S Av) in
/-- **Lemma 15.72(iv)** for a family of pieces `G_i` with the end projections `sp′_i`, `sp_i`: the clause at every
piece, and the projections of the classes generated over all pieces are central idempotents, sums of minimal
realisable projections, that pass every piece. -/
def ClauseFour (spa spb : ι → Z) : Prop :=
  (∀ i, S.PieceClause Av (Gs i) (spa i) (spb i)) ∧
    ∀ s, (∃ F : Finset Z, (∀ h ∈ F, S.MinAv Av h) ∧ cutClassSum S Av Gs s = ∑ h ∈ F, h) ∧
      S.Cen (cutClassSum S Av Gs s) ∧ S.p (cutClassSum S Av Gs s) (cutClassSum S Av Gs s) = cutClassSum S Av Gs s ∧
      ∀ i, S.a (cutClassSum S Av Gs s) (Gs i) = S.b (cutClassSum S Av Gs s) (Gs i)

/-- **Lemma 15.72(iv) from the two transports at every piece.** -/
theorem clauseFour_of_whole (hfin : {h | S.MinAv Av h}.Finite) {spa spb : ι → Z}
    (T : ∀ i, S.CutTransports Av (Gs i)) (E : ∀ i, S.Ends Av (Gs i) (spa i) (spb i)) :
    S.ClauseFour Av Gs spa spb := by
  refine ⟨fun i => pieceClause_of_whole hS hAv hmul (T i) (E i), fun s => ⟨?_,
    (cutClassSum_centralIdem hS hAv hmul Gs hfin s).1, (cutClassSum_centralIdem hS hAv hmul Gs hfin s).2, cutClassSum_pass hS hAv hmul Gs hfin T s⟩⟩
  obtain ⟨hf, he⟩ := cutClassSum_eq hS hAv hmul Gs hfin s
  exact ⟨hf.toFinset, fun h hh => ((Set.Finite.mem_toFinset hf).mp hh).1, he⟩

/-! ### Finitely many minimal projections, and one under every realisable projection -/

/-- **The minimal realisable projections are finitely many**: they are nonzero and pairwise orthogonal idempotents,
hence linearly independent. -/
theorem minAv_finite [FiniteDimensional ℂ Z] : {h | S.MinAv Av h}.Finite := by
  classical
  have hli : LinearIndependent ℂ (fun h : {h | S.MinAv Av h} => (h : Z)) := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have h1 := congrArg (S.p (j : Z)) hg
    rw [p_sum_right hS, p_zero_right hS] at h1
    simp only [hS.p_smul_right] at h1
    rw [Finset.sum_eq_single j] at h1
    · rw [(hAv _ j.2.1).2] at h1
      exact (smul_eq_zero.mp h1).resolve_right j.2.2.1
    · intro i _ hij
      rw [minAv_orth hS hAv hmul j.2 i.2 (fun e => hij (Subtype.ext e.symm)), smul_zero]
    · intro hn; exact absurd hj hn
  exact Set.finite_coe_iff.mp hli.finite

/-- **Under every nonzero realisable projection lies a minimal one.** Among the nonzero realisable `y ≤ z` take one
whose multiplication `w ↦ y w` has the least rank; a nonzero realisable `y′ < y` would have a smaller rank. -/
theorem exists_minAv_under [FiniteDimensional ℂ Z] {z : Z} (hz : Av z) (hz0 : z ≠ 0) :
    ∃ k, S.MinAv Av k ∧ S.p k z = k := by
  classical
  let lin : Z → Z →ₗ[ℂ] Z := fun y =>
    { toFun := S.p y, map_add' := hS.p_add_right y, map_smul' := fun c w => hS.p_smul_right c y w }
  let rk : Z → ℕ := fun y => Module.finrank ℂ (LinearMap.range (lin y))
  have hex : ∃ m, ∃ y, Av y ∧ y ≠ 0 ∧ S.p y z = y ∧ rk y = m := ⟨_, z, hz, hz0, (hAv z hz).2, rfl⟩
  obtain ⟨y, hy, hy0, hyz, hrk⟩ := Nat.find_spec hex
  refine ⟨y, ⟨hy, hy0, fun y' hy' hy'y => ?_⟩, hyz⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hyc, hyy⟩ := hAv y hy
  obtain ⟨hy'c, hy'y'⟩ := hAv y' hy'
  have hle : LinearMap.range (lin y') < LinearMap.range (lin y) := by
    refine lt_of_le_of_ne ?_ fun heq => hne.2 ?_
    · rintro _ ⟨w, rfl⟩
      refine ⟨S.p y' w, ?_⟩
      change S.p y (S.p y' w) = S.p y' w
      rw [← hS.assoc y y' w, hS.comm y y' hyc hy'c, hy'y]
    · have hmem : y ∈ LinearMap.range (lin y') := heq ▸ ⟨y, hyy⟩
      obtain ⟨w, hw⟩ := hmem
      change S.p y' w = y at hw
      rw [← hy'y, ← hw, ← hS.assoc y' y' w, hy'y']
  have hlt : rk y' < rk y := Submodule.finrank_lt_finrank_of_lt hle
  have hy'z : S.p y' z = y' := by
    rw [← hy'y, hS.assoc y' y z, hyz]
  exact Nat.find_min hex (hrk ▸ hlt) ⟨y', hy', hne.1, hy'z, rfl⟩

omit hS hAv hmul in
/-- **The inputs of the transport at one end of a piece** `G` (the hypotheses of `near_transport`): the weights `w_a`
at the near end and `w_b` at the far end read as central elements, (PF) for the near weight of `Gk′`, the scalar law
for the far weights at `k′`, the faithfulness and the trace comparison of the far weight, and the cuts under a minimal
realisable `k ≤ sp′` with (15.leftright). -/
structure SideInputs (S : CutAlgebra Z O) (Av Pj : Z → Prop) (G : O) (spa spb : Z) (wa wb : O → Z) : Prop where
  wa_cut : ∀ z X, S.Cen z → wa (S.a z X) = S.p z (wa X)
  wa_zero : wa 0 = 0
  wb_cut : ∀ z X, S.Cen z → wb (S.b z X) = S.p z (wb X)
  pf : ∀ k', S.MinAv Av k' → S.b k' G ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ ∃ q, Av q ∧ q ≠ 0 ∧ wa (S.b k' G) = c • q
  scal : ∀ k' k, S.MinAv Av k' → S.MinAv Av k →
    (∃ β : ℂ, wb (S.b k' G) = β • k') ∧ ∃ β' : ℂ, wb (S.a k (S.b k' G)) = β' • k'
  faith : ∀ k' k, S.MinAv Av k' → S.MinAv Av k → wb (S.a k (S.b k' G)) = 0 → S.a k (S.b k' G) = 0
  trace : ∀ k' k, S.MinAv Av k' → S.MinAv Av k → wb (S.a k (S.b k' G)) = wb (S.b k' G) →
    S.a k (S.b k' G) = S.b k' G
  cuts : ∀ k, S.MinAv Av k → S.p k spa = k → ∃ T : Finset Z, k = ∑ e ∈ T, e ∧
    (∀ e ∈ T, ∀ e' ∈ T, e ≠ e' → S.p e e' = 0) ∧ (∀ e ∈ T, S.Cen e) ∧
    ∀ e ∈ T, ∃ t, Pj t ∧ S.p t spb = t ∧ S.a e G = S.b t G

/-- **The two transports at a piece from the inputs at its two ends**: (15.transport) at the right end and, for the
algebra of cuts with the two ends exchanged, at the left end. -/
theorem wholeTransports_of_sides [FiniteDimensional ℂ Z] {Pj : Z → Prop} (hPj : ∀ y, Pj y → S.Cen y ∧ S.p y y = y)
    (hPjmul : ∀ x y, Pj x → Pj y → Pj (S.p x y)) {G : O} {spa spb : Z} (E : S.Ends Av G spa spb)
    (hfa : ∀ y, Pj y → S.p y spa = y → S.a y G = 0 → y = 0) (hfb : ∀ y, Pj y → S.p y spb = y → S.b y G = 0 → y = 0)
    {wa wb : O → Z} (D : SideInputs S Av Pj G spa spb wa wb) (D' : SideInputs S.swap Av Pj G spb spa wb wa) :
    S.CutTransports Av G where
  right _ hk hlive := near_transport hS hAv hmul E.a_avail E.a_fix hPj hPjmul hfb
    (fun _ hz hz0 => exists_minAv_under hS hAv hmul hz hz0) wa wb D.wa_cut D.wa_zero D.wb_cut D.pf D.scal D.faith
    D.trace D.cuts hk hlive
  left _ hh hlive := near_transport hS.swap hAv hmul E.b_avail E.b_fix hPj hPjmul hfa
    (fun _ hz hz0 => exists_minAv_under hS.swap hAv hmul hz hz0) wb wa D'.wa_cut D'.wa_zero D'.wb_cut D'.pf D'.scal
    D'.faith D'.trace D'.cuts hh hlive

end CutAlgebra

/-! ### At the family of Lemma 15.67(a) -/

section Printed

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **The algebra of cuts at the family of Lemma 15.67(a)**: the algebra `𝒩` of numberings with its centre, acting on
the operators on `𝒩 ⊗ Vᵛ V` by the cuts `zG` and `Gz`. -/
def printedCuts : CutAlgebra (Fin k → ℂ)
    (Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ) where
  p := regAlgProd (frobRegAlg R)
  Cen := RegAlgCentral (frobRegAlg R)
  a := leftCut M xfer roots conj keep positive d lxfer hpc R
  b := rightCut M xfer roots conj keep positive d lxfer hpc R

theorem printedCuts_laws : (printedCuts M xfer roots conj keep positive d lxfer hpc R).Laws := by
  set A := frobRegAlg R
  have hA := frobRegAlg_assoc R
  have hLp : ∀ x y, leftMulR A (regAlgProd A x y) = leftMulR A x * leftMulR A y :=
    fun x y => leftMulR_regAlgProd A hA x y
  have hRp : ∀ x y, rightMulR A (regAlgProd A x y) = rightMulR A y * rightMulR A x :=
    fun x y => rightMulR_regAlgProd A hA x y
  have hLR : ∀ x z, leftMulR A x * rightMulR A z = rightMulR A z * leftMulR A x :=
    fun x z => SymPlGH.Paper.StepsBimoduleMaps.leftMulR_mul_rightMulR A hA x z
  have hL0 : leftMulR A 0 = 0 := by
    have h := leftMulR_sub' (A := A) (0 : Fin k → ℂ) 0
    rwa [sub_self, sub_self] at h
  have hR0 : rightMulR A 0 = 0 := by
    have h := rightMulR_sub' (A := A) (0 : Fin k → ℂ) 0
    rwa [sub_self, sub_self] at h
  refine
    { cen_p := fun x y hx hy => ?_
      cen_add := fun x y hx hy => ?_
      cen_zero := ?_
      comm := fun x y hx hy => regAlgProd_comm_of_central hx
      assoc := fun x y z => ?_
      p_add_left := fun x y z => ?_
      p_add_right := fun x y z => ?_
      p_smul_right := fun c x y => ?_
      a_mul := fun x y G _ _ => ?_
      b_mul := fun x y G _ _ => ?_
      ab := fun x y G _ _ => ?_
      a_add := fun x y G => ?_
      b_add := fun x y G => ?_
      a_zero := fun x => ?_
      b_zero := fun x => ?_ }
  · change leftMulR A (regAlgProd A x y) = rightMulR A (regAlgProd A x y)
    have hx' : leftMulR A x = rightMulR A x := hx
    have hy' : leftMulR A y = rightMulR A y := hy
    rw [hLp, hRp, ← hx', ← hy']
    conv_lhs => rw [hy', hLR, ← hy']
  · change leftMulR A (x + y) = rightMulR A (x + y)
    rw [leftMulR_add', rightMulR_add']
    rw [show leftMulR A x = rightMulR A x from hx, show leftMulR A y = rightMulR A y from hy]
  · change leftMulR A 0 = rightMulR A 0
    rw [hL0, hR0]
  · change regAlgProd A (regAlgProd A x y) z = regAlgProd A x (regAlgProd A y z)
    rw [regAlgProd_eq_leftMulR A (regAlgProd A x y) z, hLp, ← Matrix.mulVec_mulVec, ← regAlgProd_eq_leftMulR A y z,
      ← regAlgProd_eq_leftMulR A x]
  · change regAlgProd A (x + y) z = regAlgProd A x z + regAlgProd A y z
    funext i
    simp only [regAlgProd, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  · change regAlgProd A x (y + z) = regAlgProd A x y + regAlgProd A x z
    funext i
    simp only [regAlgProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · change regAlgProd A x (c • y) = c • regAlgProd A x y
    funext i
    simp only [regAlgProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · change leftCut M xfer roots conj keep positive d lxfer hpc R x (leftCut M xfer roots conj keep positive d lxfer hpc R y G) =
      leftCut M xfer roots conj keep positive d lxfer hpc R (regAlgProd A x y) G
    simp only [leftCut]
    rw [← Matrix.mul_assoc]
    exact congrArg (· * G) (numLeft_prod M xfer roots conj keep positive d lxfer hpc R x y).symm
  · change rightCut M xfer roots conj keep positive d lxfer hpc R x (rightCut M xfer roots conj keep positive d lxfer hpc R y G) =
      rightCut M xfer roots conj keep positive d lxfer hpc R (regAlgProd A x y) G
    simp only [rightCut]
    rw [Matrix.mul_assoc]
    exact congrArg (G * ·) (numRight_prod M xfer roots conj keep positive d lxfer hpc R x y).symm
  · change leftCut M xfer roots conj keep positive d lxfer hpc R x (rightCut M xfer roots conj keep positive d lxfer hpc R y G) =
      rightCut M xfer roots conj keep positive d lxfer hpc R y (leftCut M xfer roots conj keep positive d lxfer hpc R x G)
    simp only [leftCut, rightCut, Matrix.mul_assoc]
  · change leftCut M xfer roots conj keep positive d lxfer hpc R (x + y) G =
      leftCut M xfer roots conj keep positive d lxfer hpc R x G + leftCut M xfer roots conj keep positive d lxfer hpc R y G
    have h : numLeft M xfer roots conj keep positive d lxfer hpc R (x + y) =
        numLeft M xfer roots conj keep positive d lxfer hpc R x + numLeft M xfer roots conj keep positive d lxfer hpc R y := by
      unfold numLeft
      rw [leftMulR_add']
      ext ⟨a, b⟩ ⟨c, e⟩
      simp [add_mul]
    simp only [leftCut, h, Matrix.add_mul]
  · change rightCut M xfer roots conj keep positive d lxfer hpc R (x + y) G =
      rightCut M xfer roots conj keep positive d lxfer hpc R x G + rightCut M xfer roots conj keep positive d lxfer hpc R y G
    have h : numRight M xfer roots conj keep positive d lxfer hpc R (x + y) =
        numRight M xfer roots conj keep positive d lxfer hpc R x + numRight M xfer roots conj keep positive d lxfer hpc R y := by
      ext p r
      simp [numRight, SymPlGH.Paper.numberedRightAct, mul_add, Finset.sum_add_distrib]
    simp only [rightCut, h, Matrix.mul_add]
  · change leftCut M xfer roots conj keep positive d lxfer hpc R x 0 = 0
    simp only [leftCut, Matrix.mul_zero]
  · change rightCut M xfer roots conj keep positive d lxfer hpc R x 0 = 0
    simp only [rightCut, Matrix.zero_mul]

/-- **Lemma 15.72(iv) at the family of Lemma 15.67(a), from the two transports**: for the pieces `G_x = Θ_x` of the
labels `x` of `J`, with their end projections `sp′ = leftEndProj G_x` and `sp = rightEndProj G_x` realisable, the two
transports at every piece give clause (iv): the dichotomy and the bijection of the minimal realisable central
projections under the two end projections, and the projections of the classes, sums of minimal realisable central
projections, central idempotents passing every piece. -/
theorem lemma_15_72_iv_of_transports
    (hmul : ∀ x y, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R x →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R y →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R (regAlgProd (frobRegAlg R) x y))
    (hends : ∀ x, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) ∧
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
        (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (T : ∀ x, (printedCuts M xfer roots conj keep positive d lxfer hpc R).CutTransports
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).ClauseFour
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R)
      (fun x => leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (fun x => rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  have hAv : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z →
      RegAlgCentral (frobRegAlg R) z ∧ regAlgProd (frobRegAlg R) z z = z := fun z hz => ⟨hz.1, hz.2.1⟩
  refine CutAlgebra.clauseFour_of_whole hS hAv hmul _ (CutAlgebra.minAv_finite hS hAv hmul) T fun x => ?_
  have hL := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
  have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
  exact
    { a_avail := (hends x).1
      a_fix := hL.2.1
      a_faithful := fun y hy hle h0 => hL.2.2 y ⟨hy.1, hy.2.1, hy.2.2.1⟩ hle h0
      b_avail := (hends x).2
      b_fix := hR.2.1
      b_faithful := fun y hy hle h0 => hR.2.2 y ⟨hy.1, hy.2.1, hy.2.2.1⟩ hle h0 }

/-- **Lemma 15.72(iv) at the family of Lemma 15.67(a), from the inputs at the two ends of every piece**: with the
end projections realisable, the realisable central projections closed under products, and at every piece `G_x` the
inputs of (15.transport) at its right end (`SideInputs`, weights `w_a`, `w_b`) and at its left end (the same for the
two ends exchanged), the central projections of `𝒩` being the class of (15.leftright). -/
theorem lemma_15_72_iv_of_sides
    (hmul : ∀ x y, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R x →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R y →
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R (regAlgProd (frobRegAlg R) x y))
    (hends : ∀ x, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
        (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) ∧
      RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R
        (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)))
    (wa wb : Cs.X pieceSort →
      Matrix (Fin k × strType q [false, true]) (Fin k × strType q [false, true]) ℂ → Fin k → ℂ)
    (D : ∀ x, CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R)
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (wa x) (wb x))
    (D' : ∀ x, CutAlgebra.SideInputs (printedCuts M xfer roots conj keep positive d lxfer hpc R).swap
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
      (rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (wb x) (wa x)) :
    (printedCuts M xfer roots conj keep positive d lxfer hpc R).ClauseFour
      (RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R)
      (pieceProj M xfer roots conj keep positive d lxfer hpc R)
      (fun x => leftEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x))
      (fun x => rightEndProj M xfer roots conj keep positive d lxfer hpc R (pieceProj M xfer roots conj keep positive d lxfer hpc R x)) := by
  have hS := printedCuts_laws M xfer roots conj keep positive d lxfer hpc R
  have hAv : ∀ z, RealisableCentralProj M xfer roots conj keep positive d lxfer hpc hper R z →
      RegAlgCentral (frobRegAlg R) z ∧ regAlgProd (frobRegAlg R) z z = z := fun z hz => ⟨hz.1, hz.2.1⟩
  have hPj : ∀ y, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R y →
      RegAlgCentral (frobRegAlg R) y ∧ regAlgProd (frobRegAlg R) y y = y := fun y hy => ⟨hy.1, hy.2.1⟩
  have hPjmul : ∀ x y, IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R x →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R y →
      IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R (regAlgProd (frobRegAlg R) x y) :=
    fun x y hx hy => isRegCentralProj_prod (frobRegAlg_assoc R) (frobRegAlg_mul_unit R) (frobRegAlg_leftMulR_adj R) hx hy
  refine lemma_15_72_iv_of_transports M xfer roots conj keep positive d lxfer hpc hper R hmul hends fun x => ?_
  have hL := leftEndProj_spec M xfer roots conj keep positive d lxfer hpc R
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
  have hR := rightEndProj_spec M xfer roots conj keep positive d lxfer hpc R
    (pieceProj M xfer roots conj keep positive d lxfer hpc R x)
  exact CutAlgebra.wholeTransports_of_sides hS hAv hmul hPj hPjmul
    { a_avail := (hends x).1
      a_fix := hL.2.1
      a_faithful := fun y hy hle h0 => hL.2.2 y ⟨hy.1, hy.2.1, hy.2.2.1⟩ hle h0
      b_avail := (hends x).2
      b_fix := hR.2.1
      b_faithful := fun y hy hle h0 => hR.2.2 y ⟨hy.1, hy.2.1, hy.2.2.1⟩ hle h0 }
    (fun y hy hle h0 => hL.2.2 y hy hle h0) (fun y hy hle h0 => hR.2.2 y hy hle h0) (D x) (D' x)

end Printed

end SymPlGH.Paper.Section15Steps
