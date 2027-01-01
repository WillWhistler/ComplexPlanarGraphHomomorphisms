module

public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Paper.Section44AnyPeriodShapes

/-!
# Normal certificates at the period of the primary data

The tables of the finite choices are encoded at their own exponents. No bound on
the size of the certificate or equality with the period of the code is needed.
-/

@[expose] public section
noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.TwoSorted
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record (CandidateDataAny)
open SymPlGH.Decision.Compile.Bal.OddCol (NormMoments NormCExp)

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SheetCode}

/-- The canonical tables for a choice of split have normalized moments and exponents. -/
theorem normal_tables {w : PrimCert} (I : PrimIn l r)
    (hn : w.n = I.n) (ht : w.t = I.t) (hm : w.moments = moT B I) (hc : w.cExp = cxT B I) :
    NormMoments w ∧ NormCExp w := by
  unfold NormMoments NormCExp
  rw [hn, ht, hm, hc]
  constructor
  · intro k j f hf
    have key (side : Bool)
        (h : some f ∈ List.ofFn (fun s : Fin I.period => momTab B I side s)) :
        f.length ≤ I.n ∧ ∀ v, some v ∈ f → v < 2 ^ I.t := by
      obtain ⟨s, hs⟩ := List.mem_ofFn.mp h
      unfold momTab at hs
      split at hs
      · contradiction
      cases hs
      refine ⟨by simp, fun v hv => ?_⟩
      obtain ⟨x, hx⟩ := List.mem_ofFn.mp hv
      unfold colTab at hx
      split at hx
      · contradiction
      cases hx
      exact zexp_lt _ _
    rcases k with _ | _ | k
    · exact key false (mem_of_getD_eq_some hf)
    · exact key true (mem_of_getD_eq_some hf)
    · exact absurd hf (by simp [moT])
  · refine ⟨by simp [cxT], fun a ha => ?_⟩
    obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha
    refine ⟨by simp, fun v hv => ?_⟩
    obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hv
    exact zexp_lt _ _

/-- An encoding of any finite choices at their own period. -/
def PrimIn.normalCert (B : Fin l → Fin r → F.K) (I : PrimIn l r) : PrimCert :=
  ((I.q, List.ofFn (fun x => (I.lcl x).val), List.ofFn (fun y => (I.rcl y).val),
    List.ofFn (fun i => (I.lrep i).val), List.ofFn (fun j => (I.rrep j).val)),
   (I.m, I.n, List.ofFn (fun i => ((I.row i).1.val, (I.row i).2.val)),
    List.ofFn (fun j => ((I.col j).1.val, (I.col j).2.val))),
   (I.oddPeriod, I.t, I.period, I.coupon, cxT B I, moT B I, blT B I))

/-- The indices and representatives use colour zero, as required by the combinatorial check. -/
structure PrimIn.Anchored (I : PrimIn l r) : Prop where
  xl : I.x₀.val = 0
  yr : I.y₀.val = 0
  rl : I.lrep ⟨0, I.q_pos⟩ = I.x₀
  rr : I.rrep ⟨0, I.q_pos⟩ = I.y₀

theorem normalCert_shape (c : SheetCode) {I : PrimIn l r} (hf : BuildFacts B I) (ha : I.Anchored) :
    ∃ h : ShapeOK (I.normalCert B) l r, toIn h = I := by
  let hl := I.x₀.pos
  let hr := I.y₀.pos
  have hex : (⟨0, hl⟩ : Fin l) = I.x₀ := Fin.ext ha.xl.symm
  have hey : (⟨0, hr⟩ : Fin r) = I.y₀ := Fin.ext ha.yr.symm
  have hw : ShapeOK (primWitT c I.lcl I.rcl I.lrep I.rrep I.row I.col (cxT B I) (moT B I) (blT B I)) l r :=
    shapeOK_primWitT hl hr I.q_pos hf.repL hf.repR
      (by rw [hex, ← ha.rl, hf.repL]) (by rw [hey, ← ha.rr, hf.repR])
      (by rw [ha.rl, ha.xl]) (by rw [ha.rr, ha.yr]) hf.oddm
  have h : ShapeOK (I.normalCert B) l r :=
    ⟨hw.hq, hw.hl, hw.hr, hw.lcLt, hw.rcLt, hw.lrLt, hw.rrLt, hw.lrCls, hw.rrCls,
      hw.l0, hw.r0, hw.lr0, hw.rr0, hw.rsLen, hw.csLen, hw.rsLt, hw.csLt,
      hw.rsInj, hw.csInj, hw.qmn, hw.oddm, Nat.odd_iff.mp hf.oddP, hf.wide, hf.period_pos, hf.parent⟩
  refine ⟨h, ?_⟩
  have e := congrArg (fun J : PrimIn l r =>
    {J with oddPeriod := I.oddPeriod, t := I.t, period := I.period, coupon := I.coupon})
      (toIn_primWitT hl hr I.q_pos hw)
  change toIn h = {I with x₀ := ⟨0, hl⟩, y₀ := ⟨0, hr⟩} at e
  rw [hex, hey] at e
  exact e

/-- Every anchored choice satisfying the arithmetic tests and the witness laws has a
passing normal certificate, with exactly its original reading, at its own period. -/
theorem normalCert_complete (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    {I : PrimIn l r} (hf : BuildFacts B I) (laws : WitLaws B I) (ha : I.Anchored)
    (ht : 1 ≤ I.t) (hdvd : 2 ^ I.t ∣ I.period) :
    CandidateDataAny c (.sorted F B) (I.normalCert B) ∧ CertMatches (I.normalCert B) (buildData hf) := by
  obtain ⟨L, hL, E⟩ := entryVals_of_denotes hd hs
  obtain ⟨h, he⟩ := normalCert_shape c hf ha
  have hf' : BuildFacts B (toIn h) := he.symm ▸ hf
  have hp : primaryCertFull c (I.normalCert B) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨primaryCert_of_buildFacts hL E hd.1 h
      ⟨ht, (show 2 ^ I.t ∣ I.coupon by rw [laws.coupon]; exact hdvd), hdvd⟩ hf',
      certMatchB_of_tables hL E h hf' ?_ ?_ ?_⟩ <;> rw [he] <;> rfl
  obtain ⟨hm, hc⟩ := normal_tables (B := B) (w := I.normalCert B) I rfl rfl rfl rfl
  refine ⟨⟨hp, hm, hc, fun h' => ?_⟩, ?_⟩
  · have : toIn h' = I := he
    rw [this]
    exact laws
  · have aux : ∀ J : PrimIn l r, toIn h = J → ∀ hfJ : BuildFacts B J,
        CertMatches (I.normalCert B) (buildData hfJ) := by
      rintro _ rfl hfJ
      exact certMatches_buildData hd hs hp h hfJ
    exact aux I he hf

/-- Normalizing the tables leaves all finite choices and the resulting data unchanged. -/
theorem exists_normalCert_of_primaryCert {w : PrimCert}
    (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (hp : primaryCert c w = true) (laws : ∀ h : ShapeOK w l r, WitLaws B (toIn h)) :
    ∃ w' : PrimCert, CandidateDataAny c (.sorted F B) w' ∧ w'.t = w.t ∧ w'.n = w.n ∧
      ∀ h : ShapeOK w l r, (∀ h' : ShapeOK w' l r, toIn h' = toIn h) ∧
        ∀ hf : BuildFacts B (toIn h), CertMatches w' (buildData hf) := by
  obtain ⟨h, hf⟩ := primaryCert_data hd hs hp
  have ha : (toIn h).Anchored := ⟨rfl, rfl, Fin.ext h.lr0, Fin.ext h.rr0⟩
  obtain ⟨ht, -, hdvd⟩ := primaryCert_twoPow hp
  obtain ⟨h', he⟩ := normalCert_shape c hf ha
  obtain ⟨hc, hm⟩ := normalCert_complete hd hs hf (laws h) ha ht hdvd
  exact ⟨_, hc, rfl, rfl, fun _ => ⟨fun _ => he, fun _ => hm⟩⟩

namespace PrimaryData

variable (P : PrimaryData F B)

/-- The conventions on a choice used by the certificate.
Colour zero has class zero on both shores and the core is dephased there.
The remaining hypotheses are the witness laws on the original core
and the two-power conditions on the chosen period. -/
structure ChoiceLaws : Prop where
  hl : 0 < l
  hr : 0 < r
  clsL : P.D.leftClass ⟨0, hl⟩ = ⟨0, P.positive⟩
  clsR : P.D.rightClass ⟨0, hr⟩ = ⟨0, P.positive⟩
  rowOne : ∀ b, P.D.core ⟨0, P.positive⟩ b = 1
  colOne : ∀ a, P.D.core a ⟨0, P.positive⟩ = 1
  index : 1 ≤ P.t
  divides : 2 ^ P.t ∣ P.D.period
  coupon : P.D.couponExponent = P.D.period
  leftSize : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // P.D.leftClass x = i} = s
  rightSize : ∃ s, 0 < s ∧ ∀ j, Fintype.card {y // P.D.rightClass y = j} = s
  periodic : ∀ i j, P.D.core i j ^ P.D.period = 1
  rows : ∀ i i', ∑ j, P.D.core i j * P.D.core i' j ^ (P.D.period - 1) =
    if i = i' then (P.q : F.K) else 0
  columns : ∀ j j', ∑ i, P.D.core i j * P.D.core i j' ^ (P.D.period - 1) =
    if j = j' then (P.q : F.K) else 0

private theorem chooseRep {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (cl : Fin p → Fin q)
    (h0 : cl ⟨0, hp⟩ = ⟨0, hq⟩) (hs : ∃ s, 0 < s ∧ ∀ i, Fintype.card {x // cl x = i} = s) :
    ∃ rep : Fin q → Fin p, (∀ i, cl (rep i) = i) ∧ rep ⟨0, hq⟩ = ⟨0, hp⟩ := by
  obtain ⟨s, hpos, hcard⟩ := hs
  have h : ∀ i, ∃ x, cl x = i := by
    intro i
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {x // cl x = i} by rw [hcard]; exact hpos)
    exact ⟨x.val, x.property⟩
  refine ⟨fun i => if i = ⟨0, hq⟩ then ⟨0, hp⟩ else (h i).choose, fun i => ?_, by simp⟩
  beta_reduce
  split
  · exact h0.trans (Eq.symm ‹_›)
  · exact (h i).choose_spec

variable (H : P.ChoiceLaws) (L : Fin P.q → Fin l) (R : Fin P.q → Fin r)

private abbrev input : PrimIn l r where
  q := P.q
  m := P.m
  n := P.n
  q_pos := P.positive
  lcl := P.D.leftClass
  rcl := P.D.rightClass
  lrep := L
  rrep := R
  x₀ := ⟨0, H.hl⟩
  y₀ := ⟨0, H.hr⟩
  row := P.row
  col := P.column
  oddPeriod := P.oddPeriod
  t := P.t
  period := P.D.period
  coupon := P.D.couponExponent

variable (hlr : ∀ i, P.D.leftClass (L i) = i) (hrr : ∀ i, P.D.rightClass (R i) = i)

local notation "I" => P.input H L R

include hlr hrr in
private theorem readCore (c : SheetCode) (i j : Fin P.q) : (I).core B i j = P.D.core i j :=
  core_wI H.hl H.hr P.positive P.D P.κ H.clsL H.clsR H.rowOne H.colOne P.κ_ne P.factor L R
    hlr hrr P.row P.column (c := c) i j

include hlr hrr in
private theorem readSplit (c : SheetCode) :
    (∀ a b, (I).oddTab B a b = P.A a b) ∧ (∀ u v, (I).twoTab B u v = P.C u v) := by
  have hcore := readCore P H L R hlr hrr c
  have hp : Nat.Coprime (2 ^ P.t) P.oddPeriod :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr P.oddPeriodOdd)
  have ht : (I).eo ≡ 1 [MOD P.oddPeriod] := Nat.ModEq.pow_totient hp
  have ho : (I).e2 ≡ 1 [MOD 2 ^ P.t] := Nat.ModEq.pow_totient hp.symm
  have de : 2 ^ P.t ∣ (I).eo := dvd_pow_self _ (Nat.totient_pos.mpr P.oddPeriodOdd.pos).ne'
  have do' : P.oddPeriod ∣ (I).e2 := dvd_pow_self _ (Nat.totient_pos.mpr (show 0 < 2 ^ P.t by positivity)).ne'
  constructor
  · intro a b
    change (I).core B (P.row.symm (a, (I).u₀)) (P.column.symm (b, (I).u₀)) ^ (I).eo = _
    rw [hcore, P.tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
      pow_eq_one_of_dvd' (P.innerRoots _ _) de, mul_one, pow_eq_pow_of_modEq (P.outerRoots a b) ht, pow_one]
  · intro u v
    change (I).core B (P.row.symm ((I).a₀, u)) (P.column.symm ((I).a₀, v)) ^ (I).e2 = _
    rw [hcore, P.tensor, Equiv.apply_symm_apply, Equiv.apply_symm_apply, mul_pow,
      pow_eq_one_of_dvd' (P.outerRoots _ _) do', one_mul, pow_eq_pow_of_modEq (P.innerRoots u v) ho, pow_one]

include hlr hrr in
private theorem inputLaws (c : SheetCode) : WitLaws B I := by
  have hcore := readCore P H L R hlr hrr c
  exact {
    coupon := H.coupon
    wide := by
      have ht : 2 ∣ 2 ^ P.t := dvd_pow_self _ (by have := H.index; omega)
      exact Nat.le_of_dvd P.D.period_pos (ht.trans H.divides)
    leftSize := H.leftSize
    rightSize := H.rightSize
    periodic := fun i j => by rw [hcore]; exact H.periodic i j
    rows := fun i i' => by simp only [hcore]; exact H.rows i i'
    columns := fun j j' => by simp only [hcore]; exact H.columns j j'
  }

include hlr hrr in
private theorem inputFacts (c : SheetCode) (nzB : ∀ x y, B x y ≠ 0) : BuildFacts B I := by
  have hcore := readCore P H L R hlr hrr c
  obtain ⟨hA, hC⟩ := readSplit P H L R hlr hrr c
  have xi : ∀ x, (I).xi B x = P.D.leftPhase x / P.D.leftPhase ⟨0, H.hl⟩ :=
    xi_wI H.hl H.hr P.positive P.D P.κ H.clsL H.clsR H.colOne P.κ_ne P.factor L R P.row P.column (c := c)
  have eta : ∀ y, (I).eta B y = P.D.rightPhase y / P.D.rightPhase ⟨0, H.hr⟩ :=
    eta_wI H.hl H.hr P.positive P.D P.κ H.clsL H.clsR H.rowOne P.κ_ne P.factor L R P.row P.column (c := c)
  have readT : ∀ a b, F.complexEmbedding ((I).oddTab B a b) = (P.oddColumns b (P.oddRows a) : ℂ) :=
    fun a b => by rw [hA, P.read]
  have sep : ∀ g g' : P.G, (∀ b, (P.oddColumns b g : ℂ) = P.oddColumns b g') → g = g' := by
    intro g g' h
    refine (CommGroup.forall_apply_eq_apply_iff P.G (M := ℂ)).1 fun φ => ?_
    obtain ⟨b, rfl⟩ := P.oddColumns.surjective φ
    exact Units.ext (h b)
  have hrelL : ∀ x g a, P.oddRows x * P.oddRows g = P.oddRows a ↔ SRel (oddC B I) x g a := by
    intro x g a
    simp only [SRel, oddC, readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← map_mul, h]
    · intro h
      exact sep _ _ fun b => by rw [map_mul, Units.val_mul]; exact h b
  have hrelR : ∀ x g a, P.oddColumns x * P.oddColumns g = P.oddColumns a ↔
      SRel (fun b α => oddC B I α b) x g a := by
    intro x g a
    simp only [SRel, oddC, readT]
    constructor
    · intro h β; rw [← Units.val_mul, ← MonoidHom.mul_apply, h]
    · intro h
      refine MonoidHom.ext fun γ => Units.ext ?_
      obtain ⟨β, rfl⟩ := P.oddRows.surjective γ
      rw [MonoidHom.mul_apply, Units.val_mul]; exact h β
  have hsp : ∀ side (z : Fin P.m × Fin P.n), (I).sp side z = (if side then P.column else P.row).symm z := by
    intro side z
    cases side <;> rfl
  have moments : ∀ side s, ∃ k : F.K, k ≠ 0 ∧ ∀ i, (I).mom B side s i = k * P.D.normalizedMomentAt side s i :=
    mom_nm H.hl H.hr P.positive P.D P.κ H.clsL H.clsR H.rowOne H.colOne P.κ_ne P.factor L R P.row P.column (c := c)
  refine {
    nz := nzB
    repL := hlr
    repR := hrr
    factor := fun x y => by
      change B x y * B (L (P.D.leftClass x)) ⟨0, H.hr⟩ * B ⟨0, H.hl⟩ (R (P.D.rightClass y)) =
        B x ⟨0, H.hr⟩ * B ⟨0, H.hl⟩ y * B (L (P.D.leftClass x)) (R (P.D.rightClass y))
      simp only [P.factor, hlr, hrr]
      ring
    period_pos := P.D.period_pos
    phL := fun x => by
      change _ ^ P.D.period = _
      rw [xi, div_pow, P.D.leftPhase_pow, P.D.leftPhase_pow, div_one]
    phR := fun y => by
      change _ ^ P.D.period = _
      rw [eta, div_pow, P.D.rightPhase_pow, P.D.rightPhase_pow, div_one]
    kRoots := fun i j => by rw [hcore]; exact pow_eq_one_of_dvd' (H.periodic i j) P.parentPeriod
    oddP := P.oddPeriodOdd
    wide := P.wide
    parent := P.parentPeriod
    oddm := by
      have h := Nat.card_congr P.oddRows
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
      show Odd P.m
      rw [h]; exact P.odd
    tensor := fun i j => by rw [hcore, hA, hC]; exact P.tensor i j
    hadC := by
      have e : Matrix.of ((I).twoTab B) = P.C := by ext u v; exact hC u v
      rw [e]; exact P.hadC
    rowsMul := fun a a' => ⟨P.oddRows.symm (P.oddRows a * P.oddRows a'), fun b => by
      apply F.complexEmbedding.injective
      rw [map_mul, readT, readT, readT, Equiv.apply_symm_apply, map_mul, Units.val_mul]⟩
    rowsDist := fun a a' h => by
      apply P.oddRows.injective
      exact sep _ _ fun b => by rw [← readT, ← readT, h b]
    colsDist := fun b b' h => by
      apply P.oddColumns.injective
      refine MonoidHom.ext fun γ => Units.ext ?_
      obtain ⟨a, rfl⟩ := P.oddRows.surjective γ
      rw [← readT, ← readT, h a]
    momRoots := fun side s _ i i' h1 h2 => by
      obtain ⟨k, hk, e⟩ := moments side s
      have v1 : P.D.normalizedMomentAt side s i ≠ 0 := fun h0 => h1 (by rw [e, h0, mul_zero])
      have v2 : P.D.normalizedMomentAt side s i' ≠ 0 := fun h0 => h2 (by rw [e, h0, mul_zero])
      change _ ^ (P.oddPeriod * 2 ^ P.t) = _ ^ (P.oddPeriod * 2 ^ P.t)
      rw [e, e, mul_pow, mul_pow, (P.roots side s i).resolve_left v1, (P.roots side s i').resolve_left v2]
    rect := fun side s _ a u => by
      obtain ⟨k, hk, e⟩ := moments side s
      have nzi : ∀ i, (I).mom B side s i ≠ 0 ↔ P.D.normalizedMomentAt side s i ≠ 0 :=
        fun i => by rw [e, mul_ne_zero_iff, and_iff_right hk]
      simp only [nzi, hsp]
      exact P.laws.rectangle side s a u
    twoPart := fun side s _ u a a' h1 h2 => by
      obtain ⟨k, hk, e⟩ := moments side s
      have nzi : ∀ i, (I).mom B side s i ≠ 0 ↔ P.D.normalizedMomentAt side s i ≠ 0 :=
        fun i => by rw [e, mul_ne_zero_iff, and_iff_right hk]
      rw [nzi, hsp] at h1 h2
      rw [e, e, hsp, hsp, mul_pow, mul_pow]
      exact congrArg (_ * ·) (P.laws.twoPart side s u a a' h1 h2)
    oddPart := fun side s _ a u u' h1 h2 => by
      obtain ⟨k, hk, e⟩ := moments side s
      have nzi : ∀ i, (I).mom B side s i ≠ 0 ↔ P.D.normalizedMomentAt side s i ≠ 0 :=
        fun i => by rw [e, mul_ne_zero_iff, and_iff_right hk]
      rw [nzi, hsp] at h1 h2
      rw [e, e, hsp, hsp, mul_pow, mul_pow]
      exact congrArg (_ * ·) (P.laws.oddPart side s a u u' h1 h2)
    quadL := fun s _ u => by
      obtain ⟨k, _, e⟩ := moments false s
      refine quadIdx_of_easyMark P.oddRows hrelL ?_
      convert SymPlGH.Core.groupCopyEasyMark_scale (P.quadraticLeft s u)
        (F.complexEmbedding k ^ (2 ^ P.t)) using 2 with g
      rw [e, map_mul, mul_pow]
    quadR := fun s _ u => by
      obtain ⟨k, _, e⟩ := moments true s
      refine quadIdx_of_easyMark P.oddColumns hrelR ?_
      convert SymPlGH.Core.groupCopyEasyMark_scale (P.quadraticRight s u)
        (F.complexEmbedding k ^ (2 ^ P.t)) using 2 with g
      rw [e, map_mul, mul_pow]
  }

include hlr hrr in
private theorem inputMatches (c : SheetCode) {w : PrimCert}
    (hf : BuildFacts B I) (hm : CertMatches w (buildData hf)) :
    CertMatches w P := by
  obtain ⟨hq, hm, hn, ht, ho, hp, hcp, hcl, hcr, hr, hc, hC, hmom⟩ := hm
  refine ⟨hq, hm, hn, ht, ho, hp, hcp, hcl, hcr, hr, hc, ?_, ?_⟩
  · intro x y
    rw [← (readSplit P H L R hlr hrr c).2 x y]
    exact hC x y
  · intro side j hj
    obtain ⟨k, hk, e⟩ := mom_wI H.hl H.hr P.positive P.D P.κ H.clsL H.clsR H.rowOne H.colOne
      P.κ_ne P.factor L R P.row P.column (c := c) side j
    have scale : ∀ i, classMom (buildData hf).D side j i = k * classMom P.D side j i :=
      fun i => (classMom_buildD hf side j i).trans (e i)
    have h := hmom side j hj
    simp only [scale, mul_eq_zero, hk, false_or, mul_ne_zero_iff, and_iff_right hk, mul_div_mul_left _ _ hk] at h
    exact h

include H in
/-- Every dephased choice with the indexing and witness laws has a passing normal
certificate describing that very choice, at its own period and two-power index. -/
theorem exists_normalCert (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet) :
    ∃ w : PrimCert, CandidateDataAny c (.sorted F B) w ∧ CertMatches w P ∧
      w.t = P.t ∧ w.n = P.n ∧ w.period = P.D.period := by
  obtain ⟨L, hlr, hl0⟩ := chooseRep H.hl P.positive P.D.leftClass H.clsL H.leftSize
  obtain ⟨R, hrr, hr0⟩ := chooseRep H.hr P.positive P.D.rightClass H.clsR H.rightSize
  obtain ⟨_, _, E⟩ := entryVals_of_denotes hd hs
  have nz : ∀ x y, B x y ≠ 0 := fun x y h0 => E.nz x y (by rw [h0, map_zero])
  have hf := inputFacts P H L R hlr hrr c nz
  have laws := inputLaws P H L R hlr hrr c
  obtain ⟨hc, hm⟩ := normalCert_complete hd hs hf laws ⟨rfl, rfl, hl0, hr0⟩ H.index H.divides
  exact ⟨_, hc, inputMatches P H L R hlr hrr c hf hm, rfl, rfl, rfl⟩

end PrimaryData

/-- Conversely, the actual data read from any passing choice with the witness laws have
the stated dephasing, indexing and period conventions. -/
theorem choiceLaws_of_primaryCert {w : PrimCert}
    (hp : primaryCert c w = true) (laws : ∀ h : ShapeOK w l r, WitLaws B (toIn h)) :
    ∀ (h : ShapeOK w l r) (hf : BuildFacts B (toIn h)), (buildData hf).ChoiceLaws := by
  intro h hf
  obtain ⟨ht, -, hdvd⟩ := primaryCert_twoPow hp
  have hl : (toIn h).lrep ⟨0, h.hq⟩ = (toIn h).x₀ := Fin.ext h.lr0
  have hr : (toIn h).rrep ⟨0, h.hq⟩ = (toIn h).y₀ := Fin.ext h.rr0
  have nz := hf.nz
  refine ⟨h.hl, h.hr, Fin.ext h.l0, Fin.ext h.r0, ?_, ?_, ht, hdvd, (laws h).coupon,
    (laws h).leftSize, (laws h).rightSize, (laws h).periodic, (laws h).rows, (laws h).columns⟩
  · intro b
    change (toIn h).core B ⟨0, h.hq⟩ b = 1
    simp only [PrimIn.core, PrimIn.kap, hl]
    rw [mul_comm, div_self (mul_ne_zero (nz _ _) (nz _ _))]
  · intro a
    change (toIn h).core B a ⟨0, h.hq⟩ = 1
    simp only [PrimIn.core, PrimIn.kap, hr]
    rw [div_self (mul_ne_zero (nz _ _) (nz _ _))]

end SymPlGH.Decision.Branch

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Bounded SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.Decision.Run
open SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.RealTest
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Record (CandidateDataAny)

/-- Theorem 44.4 for any dephased primary choice satisfying the witness laws.
The normal certificate describes the given data and uses their own order and period. -/
theorem theorem_44_4_primaryData {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (c : SheetCode) (L : List ℝ) (hb : branchOf c = .sortedOdd)
    (hd : Denotes c (.sorted F B)) (hs : (EdgeProblem.sorted F B).IsSheet)
    (hf : (EdgeProblem.sorted F B).FRT) (hL : Described c (.sorted F B) L)
    (P : PrimaryData F B) (hP : P.ChoiceLaws) :
    ∃ w : PrimCert, CandidateDataAny c (.sorted F B) w ∧ CertMatches w P ∧
      w.t = P.t ∧ w.n = P.n ∧ w.period = P.D.period ∧ ∃ y ∈ printedListAny c w,
        PrintedWithinAny c (y.1, y.2, w) ∧ oddSpecP.valid c (oddSpecP.fill (y.1, y.2, w)) = true ∧
        (oddSpecP.sent c (oddSpecP.fill (y.1, y.2, w))).Holds (envOf L) ∧
        ∃ lay, y.1.layout Cols.ColsLayout = some lay ∧
          ∀ r ∈ lay.2.2.2.2, r.2.2.length ≤ nRep P.n (OddCol.printedPeriodOf P.t) := by
  obtain ⟨w, hw, hm, ht, hn, hp⟩ := P.exists_normalCert hP hd hs
  refine ⟨w, hw, hm, ht, hn, hp, ?_⟩
  obtain ⟨y, hy, hW, hv, hs', lay, hlay, hr⟩ := theorem_44_4Any c _ L hb hd hs hf hL w hw
  rw [OddCol.printedPeriod_eq, ht, hn] at hr
  exact ⟨y, hy, hW, hv, hs', lay, hlay, hr⟩


end SymPlGH.Paper.PrintedRows
