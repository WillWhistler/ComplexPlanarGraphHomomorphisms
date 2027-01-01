module

public import SymPlGH.Decision.Branch.PrimCheck
public import SymPlGH.Decision.Branch.PrimZetaF

/-!
# The certificate describes the outcome of Lemma 45.1

`primaryCertFull c w` adds to `primaryCert c w` the tests that the outcome is the
one `w` describes (`CertMatches`): the two-power table is `ζ^{cExp}` (`cExpB`), and
on each shore and for each exponent `j` below the period (`shoreB`) the moments vanish
identically exactly when `moments` says so; otherwise the class `bLoc` carries a nonzero
moment `b_j`, a column `x` vanishes exactly when `moments` says so, and at every nonzero
moment `W` of a listed column `(W/b_j)^{e₂}` is the listed power of `ζ`. Every test of
`ζ` is the sentence `zetaB` at the numbers of `c`. A passing certificate at a code of a
sorted sheet describes the outcome `buildData hf` of every reading of its shape
(`certMatches_buildData`, hence `primaryCertFull_matches`): the power `e₂ = oddPeriod^{φ(2^t)}` is `≡ p` modulo
`oddPeriod · 2^t` for every `p` of `CertMatches`, and the quotients of nonzero moments
are roots of unity of that order. Its index `t` is positive and `2 ^ t` divides its coupon
exponent and its period (`primaryCertFull_twoPow`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Assembly PlanarCounting.Statement

section Tests

variable (c : SheetCode) (w : PrimCert)

/-- `a = ζ^e` at the numbers of `c`, with `ζ = exp(2πi/2^t)`. -/
def zetaEqB (a : NumC) (e : ℕ) : Bool := zetaB c.vars w.t [(a, e)]

/-- The index of a shore in the certificate. -/
def shoreK (side : Bool) : ℕ := if side then 1 else 0

/-- The listed two-power parts at a shore and an exponent. -/
def momEntry (side : Bool) (j : ℕ) : Option (List (Option ℕ)) :=
  (w.moments.getD (shoreK side) []).getD j none

/-- The listed class of `b_j` at a shore and an exponent. -/
def bLocEntry (side : Bool) (j : ℕ) : Option ℕ := (w.bLoc.getD (shoreK side) []).getD j none

/-- `(W(i)/W(i₀))^{e₂}` for the class moments `W` at `j`. -/
def ratioN (side : Bool) (j i₀ i : ℕ) : NumC :=
  NumC.npow (NumC.mul (momN c w side j i) (NumC.inv (momN c w side j i₀))) (e2N w)

/-- The test of the column `x` of the moments at `j`. -/
def colB (side : Bool) (j i₀ : ℕ) (f : List (Option ℕ)) (x : ℕ) : Bool :=
  match f.getD x none with
  | none => allLt w.m fun a => zB c (momN c w side j (spN w side a x))
  | some e => anyLt w.m (fun a => !zB c (momN c w side j (spN w side a x))) &&
      allLt w.m fun a => zB c (momN c w side j (spN w side a x)) ||
        zetaEqB c w (ratioN c w side j i₀ (spN w side a x)) e

/-- The test of the moments at a shore and an exponent. -/
def shoreB (side : Bool) (j : ℕ) : Bool :=
  match momEntry w side j with
  | none => allLt w.q fun i => zB c (momN c w side j i)
  | some f =>
    match bLocEntry w side j with
    | none => false
    | some i₀ => decide (i₀ < w.q) && !zB c (momN c w side j i₀) && allLt w.n (colB c w side j i₀ f)

/-- The test of the two-power table. -/
def cExpB : Bool :=
  allLt w.n fun u => allLt w.n fun v => zetaEqB c w (twoTabN c w u v) ((w.cExp.getD u []).getD v 0)

/-- The tests that the outcome is the one the certificate describes. -/
def certMatchB : Bool := cExpB c w && allLt w.period fun j => shoreB c w false j && shoreB c w true j

/-- **The check of a certificate of Lemma 45.1 with its description of the outcome.** -/
def primaryCertFull : Bool := primaryCert c w && certMatchB c w

end Tests

/-- `e₂ = oddPeriod^{φ(2^t)}` is `≡ p` modulo `oddPeriod · 2^t` when `oddPeriod ∣ p` and
`p ≡ 1` modulo `2^t`. -/
theorem e2_modEq {o t p : ℕ} (ho : Odd o) (hp : o ∣ p) (hp2 : p ≡ 1 [MOD 2 ^ t]) :
    p ≡ o ^ Nat.totient (2 ^ t) [MOD o * 2 ^ t] := by
  have hc : o.Coprime (2 ^ t) := Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ho)
  refine (Nat.modEq_and_modEq_iff_modEq_mul hc).1 ⟨?_, ?_⟩
  · have h1 : o ∣ o ^ Nat.totient (2 ^ t) :=
      dvd_pow_self _ (Nat.totient_pos.2 (pow_pos two_pos t)).ne'
    exact (Nat.modEq_zero_iff_dvd.2 hp).trans (Nat.modEq_zero_iff_dvd.2 h1).symm
  · exact hp2.trans (Nat.ModEq.pow_totient hc).symm

/-- If `z ^ N = 1` and `p ≡ p' (mod N)`, then `z ^ p = z ^ p'`. -/
theorem pow_eq_pow_of_modEq {M : Type*} [Monoid M] {z : M} {N p p' : ℕ} (hz : z ^ N = 1)
    (h : p ≡ p' [MOD N]) : z ^ p = z ^ p' := by
  rw [← Nat.div_add_mod p N, ← Nat.div_add_mod p' N, pow_add, pow_add, pow_mul, pow_mul, hz,
    one_pow, one_pow, h]

/-- **A passing certificate describes the outcome of its reading**: at every reading `h` of the shape of the
certificate and every proof `hf` of the finite tests, the outcome `buildData hf` is the one the certificate
describes. -/
theorem certMatches_buildData {c : SheetCode} {w : PrimCert} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (hp : primaryCertFull c w = true) (h : ShapeOK w l r) (hf : BuildFacts B (toIn h)) :
    CertMatches w (buildData hf) := by
  simp only [primaryCertFull, Bool.and_eq_true] at hp
  obtain ⟨-, hm⟩ := hp
  obtain ⟨L, hL, E⟩ := entryVals_of_denotes hd hs
  set I := toIn h with hI
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have vt : ∀ u v : Fin I.n, NumC.Good (envOf L) (twoTabN c w u v) ∧
      NumC.val (envOf L) (twoTabN c w u v) = F.complexEmbedding (I.twoTab B u v) := fun u v =>
    ⟨(val_twoTabN E h u v).1, (val_twoTabN E h u v).2.trans (I.map_twoTab B F.complexEmbedding u v).symm⟩
  have vm : ∀ side s (i : Fin I.q), NumC.Good (envOf L) (momN c w side s i) ∧
      NumC.val (envOf L) (momN c w side s i) = F.complexEmbedding (I.mom B side s i) := fun side s i =>
    ⟨(val_momN E h side s i).1, (val_momN E h side s i).2.trans (I.map_mom B F.complexEmbedding side s i).symm⟩
  have zm : ∀ side s (i : Fin I.q), zB c (momN c w side s i) = true ↔ I.mom B side s i = 0 := by
    intro side s i
    rw [zB_iff hL (vm side s i).1, (vm side s i).2, map_eq_zero]
  have zX : ∀ side s (a : Fin I.m) (u : Fin I.n), zB c (momN c w side s (spN w side a u)) = true ↔
      I.mom B side s (I.sp side (a, u)) = 0 := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact zm side s _
  have zeq : ∀ a e, NumC.Good (envOf L) a →
      (zetaEqB c w a e = true ↔ NumC.val (envOf L) a = zetaTwo w.t ^ e) := by
    intro a e ga
    rw [zetaEqB, zetaB_iff hL w.t _ (by simpa using ga)]
    simp
  simp only [certMatchB, Bool.and_eq_true, allLt_iff] at hm
  obtain ⟨hc, hsh⟩ := hm
  simp only [cExpB, allLt_iff] at hc
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => rfl, fun y => rfl, fun i => rfl, fun j => rfl,
    ?_, ?_⟩
  · intro u v
    have e := (zeq _ _ (vt u v).1).1 (hc u u.isLt v v.isLt)
    rw [(vt u v).2] at e
    exact e
  intro side j hj
  have hsj : shoreB c w side j = true := by
    have := hsh j hj
    cases side
    · exact this.1
    · exact this.2
  have hcm : ∀ i, classMom (buildData hf).D side j i = I.mom B side j i :=
    classMom_buildD hf side j
  have hsp : ∀ z, (if side then (buildData hf).column.symm else (buildData hf).row.symm) z = I.sp side z := by
    intro z; cases side <;> rfl
  simp only [hcm, hsp]
  have hk : (if side then 1 else 0) = shoreK side := rfl
  rw [hk]
  change ((momEntry w side j = none) ↔ _) ∧ ∀ f, momEntry w side j = some f → _
  unfold shoreB at hsj
  rcases hme : momEntry w side j with _ | f
  · rw [hme] at hsj
    simp only [allLt_iff] at hsj
    refine ⟨⟨fun _ i => (zm side j i).1 (hsj i i.isLt), fun _ => rfl⟩, fun f hf => absurd hf (by simp)⟩
  rw [hme] at hsj
  rcases hbe : bLocEntry w side j with _ | i₀
  · rw [hbe] at hsj; exact absurd hsj (by simp)
  rw [hbe] at hsj
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', allLt_iff] at hsj
  obtain ⟨⟨hi₀, hz₀⟩, hcol⟩ := hsj
  have hz₀' : I.mom B side j ⟨i₀, hi₀⟩ ≠ 0 := by
    intro e
    have := (zm side j ⟨i₀, hi₀⟩).2 e
    simp only at this
    rw [this] at hz₀
    exact Bool.noConfusion hz₀
  refine ⟨⟨fun e => absurd e (by simp), fun H => absurd (H ⟨i₀, hi₀⟩) hz₀'⟩, ?_⟩
  rintro f' hf'
  cases hf'
  refine ⟨⟨i₀, hi₀⟩, ?_, hz₀', fun x => ?_⟩
  · exact hbe
  have hx := hcol x x.isLt
  unfold colB at hx
  rcases hfx : f.getD x none with _ | e
  · rw [hfx] at hx
    simp only [allLt_iff] at hx
    refine ⟨⟨fun _ a => (zX side j a x).1 (hx a a.isLt), fun _ => rfl⟩, fun e' he' => absurd he' (by simp)⟩
  rw [hfx] at hx
  simp only [Bool.and_eq_true, anyLt_iff, allLt_iff, Bool.or_eq_true, Bool.not_eq_true'] at hx
  obtain ⟨⟨a₁, ha₁, hn₁⟩, hall⟩ := hx
  refine ⟨⟨fun e' => absurd e' (by simp), fun H => ?_⟩, ?_⟩
  · have := (zX side j ⟨a₁, ha₁⟩ x).2 (H ⟨a₁, ha₁⟩)
    rw [this] at hn₁
    exact Bool.noConfusion hn₁
  rintro e' he' a ha p hpo hp2
  cases he'
  have hza : zB c (momN c w side j (spN w side a x)) = false := by
    cases hb : zB c (momN c w side j (spN w side a x))
    · rfl
    · exact absurd ((zX side j a x).1 hb) ha
  rcases hall a a.isLt with hb | hb
  · rw [hza] at hb; exact Bool.noConfusion hb
  -- the value of the tested quotient
  set i := I.sp side (a, x)
  have hspi : spN w side a x = i.val := PrimIn.sp_val_toIn h side a x
  rw [hspi] at hb
  have gi := vm side j i
  have g₀ := vm side j ⟨i₀, hi₀⟩
  have gin : NumC.Good (envOf L) (NumC.inv (momN c w side j i₀)) :=
    good_inv_of g₀.1 (by rw [g₀.2]; exact (map_ne_zero _).2 hz₀')
  have gr : NumC.Good (envOf L) (ratioN c w side j i₀ i) :=
    NumC.good_npow _ (NumC.good_mul _ gi.1 gin) _
  have e := (zeq _ _ gr).1 hb
  rw [ratioN, NumC.val_npow, NumC.val_mul, NumC.val_inv, gi.2] at e
  have e0 : NumC.val (envOf L) (momN c w side j i₀) = F.complexEmbedding (I.mom B side j ⟨i₀, hi₀⟩) :=
    g₀.2
  rw [e0, ← map_inv₀, ← map_mul, ← map_pow, ← div_eq_mul_inv] at e
  refine Eq.trans ?_ e
  congr 1
  -- the quotient is a root of unity of order dividing `oddPeriod · 2^t`
  have hroot : (I.mom B side j i / I.mom B side j ⟨i₀, hi₀⟩) ^ (I.oddPeriod * 2 ^ I.t) = 1 := by
    rw [div_pow, hf.momRoots side j hj i ⟨i₀, hi₀⟩ ha hz₀', div_self (pow_ne_zero _ hz₀')]
  exact pow_eq_pow_of_modEq hroot (e2_modEq hf.oddP hpo hp2)

/-- **A passing certificate describes an outcome of Lemma 45.1.** -/
theorem primaryCertFull_matches {c : SheetCode} {w : PrimCert} {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (hp : primaryCertFull c w = true) : ∃ P : PrimaryData F B, CertMatches w P := by
  have hp1 : primaryCert c w = true := by
    simp only [primaryCertFull, Bool.and_eq_true] at hp
    exact hp.1
  obtain ⟨h, hf⟩ := primaryCert_data hd hs hp1
  exact ⟨buildData hf, certMatches_buildData hd hs hp h hf⟩

end SymPlGH.Decision.Branch
