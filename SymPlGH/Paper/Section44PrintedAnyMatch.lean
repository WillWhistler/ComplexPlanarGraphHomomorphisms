module

public import SymPlGH.Decision.Branch.PrimFull
public import SymPlGH.Decision.Branch.PrimComplete

/-!
# A certificate that describes its outcome passes the tests of the description

Lemma 45.1(b). The tests `certMatchB` of a certificate are the finite tests of exact arithmetic that the outcome
is the one it describes. At a reading of the shape of a certificate that passes the finite tests, a certificate
that describes the outcome of the reading (`CertMatches`) passes these tests, whatever its exponents: they are
tested as powers of `ζ = exp(2πi/2^t)`.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest PlanarCounting.Statement SymPlGH.Assembly

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {w : PrimCert} {L : List ℝ}

/-- **A certificate describing the outcome of its reading passes the tests of the description.** -/
theorem certMatchB_of_certMatches (hL : List.Forall₂ Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y))) (h : ShapeOK w l r)
    (hf : BuildFacts B (toIn h)) (hm : CertMatches w (buildData hf)) : certMatchB c w = true := by
  set I := toIn h with hI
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hC, hM⟩ := hm
  have hcop : Nat.Coprime I.oddPeriod (2 ^ I.t) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hf.oddP)
  have he2o : I.oddPeriod ∣ I.e2 := dvd_pow_self _ (Nat.totient_pos.2 (by positivity)).ne'
  have he21 : I.e2 ≡ 1 [MOD 2 ^ I.t] := Nat.ModEq.pow_totient hcop
  have shore : ∀ side, ∀ j < w.period, shoreB c w side j = true := by
    intro side j hj
    have hx := hM side j hj
    have hcm : ∀ i, classMom (buildData hf).D side j i = I.mom B side j i := classMom_buildD hf side j
    have hsp : ∀ z, (if side then (buildData hf).column.symm else (buildData hf).row.symm) z = I.sp side z := by
      intro z; cases side <;> rfl
    simp only [hcm, hsp] at hx
    have hk : (if side then 1 else 0) = shoreK side := rfl
    rw [hk] at hx
    change ((momEntry w side j = none) ↔ _) ∧ ∀ f, momEntry w side j = some f → _ at hx
    obtain ⟨hnone, hsome⟩ := hx
    unfold shoreB
    rcases hme : momEntry w side j with _ | f
    · exact allLt_iff.2 fun i hi => (zm side j ⟨i, hi⟩).2 (hnone.1 hme ⟨i, hi⟩)
    obtain ⟨i₀, hb, hne, hcol⟩ := hsome f hme
    change bLocEntry w side j = some i₀.val at hb
    rw [hb]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', allLt_iff]
    refine ⟨⟨i₀.isLt, ?_⟩, fun x hx => ?_⟩
    · cases hz : zB c (momN c w side j i₀)
      · rfl
      · exact absurd ((zm side j i₀).1 hz) hne
    set X : Fin I.n := ⟨x, hx⟩
    obtain ⟨hcn, hcs⟩ := hcol X
    unfold colB
    rcases hfx : f.getD x none with _ | e
    · exact allLt_iff.2 fun a ha => (zX side j ⟨a, ha⟩ X).2 (hcn.1 hfx ⟨a, ha⟩)
    have hnz : ¬ ∀ a, I.mom B side j (I.sp side (a, X)) = 0 := fun H => by
      have := hcn.2 H
      change f.getD x none = none at this
      rw [hfx] at this
      exact absurd this (by simp)
    obtain ⟨a₁, h₁⟩ := not_forall.1 hnz
    simp only [Bool.and_eq_true, anyLt_iff, allLt_iff, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨a₁.val, a₁.isLt, ?_⟩, fun a ha => ?_⟩
    · cases hb' : zB c (momN c w side j (spN w side a₁ x))
      · rfl
      · exact absurd ((zX side j a₁ X).1 hb') h₁
    by_cases hza : I.mom B side j (I.sp side (⟨a, ha⟩, X)) = 0
    · exact .inl ((zX side j ⟨a, ha⟩ X).2 hza)
    right
    have hsp' : spN w side a x = (I.sp side (⟨a, ha⟩, X)).val := PrimIn.sp_val_toIn h side ⟨a, ha⟩ X
    have g₀ := vm side j i₀
    have gin : NumC.Good (envOf L) (NumC.inv (momN c w side j i₀)) :=
      good_inv_of g₀.1 (by rw [g₀.2]; exact (map_ne_zero _).2 hne)
    have ga := vm side j (I.sp side (⟨a, ha⟩, X))
    have gr : NumC.Good (envOf L) (ratioN c w side j i₀ (spN w side a x)) := by
      unfold ratioN; rw [hsp']; exact NumC.good_npow _ (NumC.good_mul _ ga.1 gin) _
    refine (zeq _ _ gr).2 ?_
    unfold ratioN
    rw [hsp', NumC.val_npow, NumC.val_mul, NumC.val_inv, ga.2, g₀.2, ← map_inv₀, ← map_mul, ← map_pow,
      ← div_eq_mul_inv]
    exact hcs e (by simpa using hfx) ⟨a, ha⟩ hza I.e2 he2o he21
  simp only [certMatchB, cExpB, Bool.and_eq_true, allLt_iff]
  refine ⟨fun u hu v hv => ?_, fun j hj => ⟨shore false j hj, shore true j hj⟩⟩
  refine (zeq _ _ (vt ⟨u, hu⟩ ⟨v, hv⟩).1).2 ?_
  rw [(vt ⟨u, hu⟩ ⟨v, hv⟩).2]
  exact hC ⟨u, hu⟩ ⟨v, hv⟩

/-- **A certificate describing the outcome of its reading passes the full check**: at a code of a sorted
sheet, a certificate of the shape of Lemma 45.1 with a reading passing the finite tests, with a positive index
`t` and `2^t` dividing its coupon exponent and its period, that describes the outcome of the reading passes the
full check of Lemma 45.1(b). -/
theorem primaryCertFull_of_certMatches (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (h : ShapeOK w l r) (htw : 1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period)
    (hf : BuildFacts B (toIn h)) (hm : CertMatches w (buildData hf)) : primaryCertFull c w = true := by
  obtain ⟨L, hL, E⟩ := entryVals_of_denotes hd hs
  exact Bool.and_eq_true_iff.mpr ⟨primaryCert_of_buildFacts hL E hd.1 h htw hf,
    certMatchB_of_certMatches hL E h hf hm⟩

end SymPlGH.Decision.Branch
