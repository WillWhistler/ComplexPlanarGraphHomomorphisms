module

public import SymPlGH.Decision.Branch.PrimMatch
public import SymPlGH.Decision.Branch.PrimZeta

/-!
# The description of the outcome of Lemma 45.1 in a certificate

Lemma 45.1: at an outcome of Lemma 45.1 the two-power table is `ζ^{cExp}` and the
two-power parts of the moments are powers of `ζ = exp(2πi/2^t)`. From the finite tests
(`BuildFacts`) the tables `cxT`, `moT`, `blT` record these exponents (`zexp`), and a certificate
carrying them passes the tests of its description (`certMatchB_of_tables`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest PlanarCounting.Statement
open scoped Classical

/-! ### Exponents of `ζ` -/

/-- The exponent of a `2^t`-th root of unity in `ζ = exp(2πi/2^t)`. -/
noncomputable def zexp (t : ℕ) (z : ℂ) : ℕ :=
  if h : ∃ e, e < 2 ^ t ∧ zetaTwo t ^ e = z then Classical.choose h else 0

/-- For a `2^t`-th root of unity `z`, the exponent `zexp t z` is below `2^t` and `ζ^(zexp t z) =
    z`. -/
theorem zexp_spec {t : ℕ} {z : ℂ} (hz : z ^ (2 ^ t) = 1) :
    zexp t z < 2 ^ t ∧ zetaTwo t ^ zexp t z = z := by
  have : NeZero (2 ^ t) := ⟨by positivity⟩
  have hp : IsPrimitiveRoot (zetaTwo t) (2 ^ t) := by
    unfold zetaTwo
    exact Complex.isPrimitiveRoot_exp (2 ^ t) (by positivity)
  obtain ⟨e, he, hz'⟩ := hp.eq_pow_of_pow_eq_one hz
  have hex : ∃ e, e < 2 ^ t ∧ zetaTwo t ^ e = z := ⟨e, he, hz'⟩
  unfold zexp
  split
  · exact Classical.choose_spec ‹_›
  · exact absurd hex ‹_›

/-! ### The tables of an outcome -/

section Tables

variable {F : ExactFieldPresentation} {l r : ℕ} (B : Fin l → Fin r → F.K) (I : PrimIn l r)

/-- The exponent of a number of the field. -/
noncomputable def zexpK (t : ℕ) (z : F.K) : ℕ := zexp t (F.complexEmbedding z)

/-- The exponents of the two-power table. -/
noncomputable def cxT : List (List ℕ) :=
  List.ofFn fun u : Fin I.n => List.ofFn fun v : Fin I.n => zexpK I.t (I.twoTab B u v)

/-- The class `b_j` of a moment that does not vanish identically. -/
noncomputable def baseCls (side : Bool) (j : ℕ) (hz : ¬ ∀ i, I.mom B side j i = 0) : Fin I.q :=
  Classical.choose (not_forall.1 hz)

/-- The exponent of a column of a moment. -/
noncomputable def colTab (side : Bool) (j : ℕ) (i₀ : Fin I.q) (x : Fin I.n) : Option ℕ :=
  if hc : ∀ a, I.mom B side j (I.sp side (a, x)) = 0 then none
  else some (zexpK I.t ((I.mom B side j (I.sp side (Classical.choose (not_forall.1 hc), x)) /
    I.mom B side j i₀) ^ I.e2))

/-- The two-power parts of a moment. -/
noncomputable def momTab (side : Bool) (j : ℕ) : Option (List (Option ℕ)) :=
  if hz : ∀ i, I.mom B side j i = 0 then none
  else some (List.ofFn fun x => colTab B I side j (baseCls B I side j hz) x)

/-- The class of `b_j`. -/
noncomputable def bTab (side : Bool) (j : ℕ) : Option ℕ :=
  if hz : ∀ i, I.mom B side j i = 0 then none else some (baseCls B I side j hz).val

/-- The table of the two-power parts of the moments. -/
noncomputable def moT : List (List (Option (List (Option ℕ)))) :=
  [List.ofFn fun j : Fin I.period => momTab B I false j, List.ofFn fun j : Fin I.period => momTab B I true j]

/-- The table of the classes `b_j`. -/
noncomputable def blT : List (List (Option ℕ)) :=
  [List.ofFn fun j : Fin I.period => bTab B I false j, List.ofFn fun j : Fin I.period => bTab B I true j]

end Tables

/-- The in-range lookup in `List.ofFn f` is `f`. -/
theorem getD_ofFn'' {α : Type*} {k : ℕ} (f : Fin k → α) (d : α) (i : ℕ) (hi : i < k) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

/-! ### The tests of the description pass -/

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {w : PrimCert} {L : List ℝ}

/-- **A certificate carrying the tables of its outcome passes the tests of its description.** -/
theorem certMatchB_of_tables (hL : List.Forall₂ Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y))) (h : ShapeOK w l r)
    (hf : BuildFacts B (toIn h)) (hcx : w.cExp = cxT B (toIn h)) (hmo : w.moments = moT B (toIn h))
    (hbl : w.bLoc = blT B (toIn h)) : certMatchB c w = true := by
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have vt : ∀ u v : Fin (toIn h).n, NumC.Good (envOf L) (twoTabN c w u v) ∧
      NumC.val (envOf L) (twoTabN c w u v) = F.complexEmbedding ((toIn h).twoTab B u v) := fun u v =>
    ⟨(val_twoTabN E h u v).1, (val_twoTabN E h u v).2.trans ((toIn h).map_twoTab B F.complexEmbedding u v).symm⟩
  have vm : ∀ side s (i : Fin (toIn h).q), NumC.Good (envOf L) (momN c w side s i) ∧
      NumC.val (envOf L) (momN c w side s i) = F.complexEmbedding ((toIn h).mom B side s i) := fun side s i =>
    ⟨(val_momN E h side s i).1, (val_momN E h side s i).2.trans ((toIn h).map_mom B F.complexEmbedding side s i).symm⟩
  have zm : ∀ side s (i : Fin (toIn h).q), zB c (momN c w side s i) = true ↔ (toIn h).mom B side s i = 0 := by
    intro side s i
    rw [zB_iff hL (vm side s i).1, (vm side s i).2, map_eq_zero]
  have zX : ∀ side s (a : Fin (toIn h).m) (u : Fin (toIn h).n), zB c (momN c w side s (spN w side a u)) = true ↔
      (toIn h).mom B side s ((toIn h).sp side (a, u)) = 0 := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact zm side s _
  have zeq : ∀ a e, NumC.Good (envOf L) a →
      (zetaEqB c w a e = true ↔ NumC.val (envOf L) a = zetaTwo w.t ^ e) := by
    intro a e ga
    rw [zetaEqB, zetaB_iff hL w.t _ (by simpa using ga)]
    simp
  have shore : ∀ side, ∀ j < w.period, shoreB c w side j = true := by
    intro side j hj
    have hj' : j < (toIn h).period := hj
    have hme : momEntry w side j = momTab B (toIn h) side j := by
      unfold momEntry; rw [hmo]
      cases side
      · simp only [moT, shoreK, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero]
        exact getD_ofFn'' _ _ j hj'
      · simp only [moT, shoreK, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
        exact getD_ofFn'' _ _ j hj'
    have hbe : bLocEntry w side j = bTab B (toIn h) side j := by
      unfold bLocEntry; rw [hbl]
      cases side
      · simp only [blT, shoreK, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero]
        exact getD_ofFn'' _ _ j hj'
      · simp only [blT, shoreK, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]
        exact getD_ofFn'' _ _ j hj'
    unfold shoreB
    rw [hme, hbe]
    by_cases hz : ∀ i, (toIn h).mom B side j i = 0
    · simp only [momTab, hz, implies_true, ↓reduceDIte]
      exact allLt_iff.2 fun i hi => (zm side j ⟨i, hi⟩).2 (hz _)
    simp only [momTab, bTab, hz, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      allLt_iff]
    set i₀ := baseCls B (toIn h) side j hz
    have h₀ : (toIn h).mom B side j i₀ ≠ 0 := Classical.choose_spec (not_forall.1 hz)
    refine ⟨⟨i₀.isLt, ?_⟩, fun x hx => ?_⟩
    · cases hb : zB c (momN c w side j i₀)
      · rfl
      · exact absurd ((zm side j i₀).1 hb) h₀
    set X : Fin (toIn h).n := ⟨x, hx⟩
    unfold colB
    rw [getD_ofFn'' _ _ x (show x < (toIn h).n from hx)]
    by_cases hc : ∀ a, (toIn h).mom B side j ((toIn h).sp side (a, X)) = 0
    · rw [colTab, dite_eq_left_of_eq_true (eq_true hc)]
      exact allLt_iff.2 fun a ha => (zX side j ⟨a, ha⟩ X).2 (hc _)
    rw [colTab, dite_eq_right_of_eq_false (eq_false hc)]
    simp only [Bool.and_eq_true, anyLt_iff, allLt_iff, Bool.or_eq_true, Bool.not_eq_true']
    set a₁ := Classical.choose (not_forall.1 hc)
    have h₁ : (toIn h).mom B side j ((toIn h).sp side (a₁, X)) ≠ 0 := Classical.choose_spec (not_forall.1 hc)
    have nzX : ∀ a : Fin (toIn h).m, (toIn h).mom B side j ((toIn h).sp side (a, X)) ≠ 0 →
        zB c (momN c w side j (spN w side a x)) = false := fun a ha => by
      cases hb : zB c (momN c w side j (spN w side a x))
      · rfl
      · exact absurd ((zX side j a X).1 hb) ha
    -- the exponent `e₂` is a multiple of the odd period
    obtain ⟨k, hk⟩ : (toIn h).oddPeriod ∣ (toIn h).e2 :=
      dvd_pow_self _ (Nat.totient_pos.2 (by positivity)).ne'
    have hroot : (F.complexEmbedding (((toIn h).mom B side j ((toIn h).sp side (a₁, X)) /
        (toIn h).mom B side j i₀) ^ (toIn h).e2)) ^ (2 ^ (toIn h).t) = 1 := by
      rw [← map_pow, ← pow_mul, hk, mul_comm (toIn h).oddPeriod k, mul_assoc, pow_mul', div_pow,
        hf.momRoots side j hj _ _ h₁ h₀, div_self (pow_ne_zero _ h₀), one_pow, map_one]
    refine ⟨⟨a₁.val, a₁.isLt, by rw [nzX a₁ h₁]⟩, fun a ha => ?_⟩
    by_cases hza : (toIn h).mom B side j ((toIn h).sp side (⟨a, ha⟩, X)) = 0
    · exact .inl ((zX side j ⟨a, ha⟩ X).2 hza)
    right
    have hsp : spN w side a x = ((toIn h).sp side (⟨a, ha⟩, X)).val := PrimIn.sp_val_toIn h side ⟨a, ha⟩ X
    have g₀ := vm side j i₀
    have gin : NumC.Good (envOf L) (NumC.inv (momN c w side j i₀)) :=
      good_inv_of g₀.1 (by rw [g₀.2]; exact (map_ne_zero _).2 h₀)
    have ga := vm side j ((toIn h).sp side (⟨a, ha⟩, X))
    have gr : NumC.Good (envOf L) (ratioN c w side j i₀ (spN w side a x)) := by
      unfold ratioN; rw [hsp]; exact NumC.good_npow _ (NumC.good_mul _ ga.1 gin) _
    refine (zeq _ _ gr).2 ?_
    unfold ratioN
    rw [hsp, NumC.val_npow, NumC.val_mul, NumC.val_inv, ga.2, g₀.2, ← map_inv₀, ← map_mul, ← map_pow,
      ← div_eq_mul_inv]
    have indep : ((toIn h).mom B side j ((toIn h).sp side (⟨a, ha⟩, X)) / (toIn h).mom B side j i₀) ^ (toIn h).e2 =
        ((toIn h).mom B side j ((toIn h).sp side (a₁, X)) / (toIn h).mom B side j i₀) ^ (toIn h).e2 := by
      rw [hk, pow_mul, pow_mul, div_pow, div_pow, hf.twoPart side j hj X ⟨a, ha⟩ a₁ hza h₁]
      ring
    rw [show e2N w = (toIn h).e2 from rfl, indep]
    exact (zexp_spec hroot).2.symm
  simp only [certMatchB, cExpB, Bool.and_eq_true, allLt_iff]
  refine ⟨fun u hu v hv => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · -- the two-power table
    have hz : (F.complexEmbedding ((toIn h).twoTab B ⟨u, hu⟩ ⟨v, hv⟩)) ^ (2 ^ (toIn h).t) = 1 := by
      rw [← map_pow, hf.twoTab_pow, map_one]
    refine (zeq _ _ (vt ⟨u, hu⟩ ⟨v, hv⟩).1).2 ?_
    rw [(vt ⟨u, hu⟩ ⟨v, hv⟩).2, hcx]
    simp only [cxT]
    rw [getD_ofFn'' _ _ u (show u < (toIn h).n from hu), getD_ofFn'' _ _ v (show v < (toIn h).n from hv)]
    exact (zexp_spec hz).2.symm
  · exact shore false j hj
  · exact shore true j hj

end SymPlGH.Decision.Branch
