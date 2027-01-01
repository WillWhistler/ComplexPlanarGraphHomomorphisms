module

public import SymPlGH.Decision.Branch.PrimQuadSem
public import SymPlGH.Decision.Branch.PrimBuild

/-!
# A passing numerical check gives the finite tests of Lemma 45.1

Lemma 45.1. At a code whose entries are the embedded entries of a
zero-free sorted edge `B`, a certificate passing the combinatorial check (`ShapeOK`)
and the numerical check (`numB`) gives `BuildFacts B (toIn h)` (`buildFacts_of_check`),
hence the outcome of Lemma 45.1 (`buildData`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest PlanarCounting.Statement
open scoped ComplexConjugate

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {w : PrimCert} {L : List ℝ}

/-- The bounded test `anyLt n p` passes exactly when `p i` holds for some `i < n`. -/
theorem anyLt_iff {n : ℕ} {p : ℕ → Bool} : anyLt n p = true ↔ ∃ i < n, p i = true := by
  simp [anyLt]

/-- The split index read from the certificate is the split index of the finite choices built from
    it. -/
theorem PrimIn.sp_val_toIn (h : ShapeOK w l r) (side : Bool) (a : Fin (toIn h).m) (u : Fin (toIn h).n) :
    spN w side a u = ((toIn h).sp side (a, u)).val := by
  cases side
  · exact (toIn_row_symm h a u).symm
  · exact (toIn_col_symm h a u).symm

/-- **A passing check gives the finite tests of Lemma 45.1.** -/
theorem buildFacts_of_check (hL : List.Forall₂ Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y))) (h : ShapeOK w l r)
    (hn : numB c w = true) : BuildFacts B (toIn h) := by
  set I := toIn h with hI
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have xlt : ∀ x : Fin l, (x : ℕ) < c.rows := fun x => E.rows ▸ x.isLt
  have ylt : ∀ y : Fin r, (y : ℕ) < c.cols := fun y => E.cols ▸ y.isLt
  have ent := good_val_entry E
  simp only [numB, Bool.and_eq_true, allLt_iff] at hn
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfac, hphL⟩, hphR⟩, hk⟩, hten⟩, hhad⟩, hmul⟩, hrd⟩, hcd⟩, hmom⟩ := hn
  -- values
  have vk : ∀ i j : Fin I.q, NumC.Good (envOf L) (coreN c w i j) ∧
      NumC.val (envOf L) (coreN c w i j) = F.complexEmbedding (I.core B i j) := fun i j =>
    ⟨(val_coreN E h i j).1, (val_coreN E h i j).2.trans (I.map_core B F.complexEmbedding i j).symm⟩
  have vo : ∀ a b : Fin I.m, NumC.Good (envOf L) (oddTabN c w a b) ∧
      NumC.val (envOf L) (oddTabN c w a b) = F.complexEmbedding (I.oddTab B a b) := fun a b =>
    ⟨(val_oddTabN E h a b).1, (val_oddTabN E h a b).2.trans (I.map_oddTab B F.complexEmbedding a b).symm⟩
  have vt : ∀ u v : Fin I.n, NumC.Good (envOf L) (twoTabN c w u v) ∧
      NumC.val (envOf L) (twoTabN c w u v) = F.complexEmbedding (I.twoTab B u v) := fun u v =>
    ⟨(val_twoTabN E h u v).1, (val_twoTabN E h u v).2.trans (I.map_twoTab B F.complexEmbedding u v).symm⟩
  have vm : ∀ side s (i : Fin I.q), NumC.Good (envOf L) (momN c w side s i) ∧
      NumC.val (envOf L) (momN c w side s i) = F.complexEmbedding (I.mom B side s i) := fun side s i =>
    ⟨(val_momN E h side s i).1, (val_momN E h side s i).2.trans (I.map_mom B F.complexEmbedding side s i).symm⟩
  have nzm : ∀ side s (i : Fin I.q), (!zB c (momN c w side s i)) = true ↔ I.mom B side s i ≠ 0 := by
    intro side s i
    rw [Bool.not_eq_true', ← Bool.not_eq_true, zB_iff hL (vm side s i).1, (vm side s i).2,
      map_eq_zero]
  have zm : ∀ side s (i : Fin I.q), zB c (momN c w side s i) = true ↔ I.mom B side s i = 0 := by
    intro side s i
    rw [zB_iff hL (vm side s i).1, (vm side s i).2, map_eq_zero]
  -- the group of rows
  have rd : ∀ a a' : Fin I.m, (∀ b, I.oddTab B a b = I.oddTab B a' b) → a = a' := by
    intro a a' H
    have := hrd a a.isLt a' a'.isLt
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rcases this with e | e
    · exact Fin.ext e
    · exfalso
      have : Spec.decideAt c.vars ((List.range w.m).flatMap fun b =>
          eqAtoms (oddTabN c w a b) (oddTabN c w a' b)) = true := by
        rw [Spec.decideAt_iff hL]
        simp only [List.mem_flatMap, List.mem_range]
        rintro t ⟨b, hb, ht⟩
        refine (holds_eqAtoms _ (vo a ⟨b, hb⟩).1 (vo a' ⟨b, hb⟩).1).2 ?_ t ht
        rw [(vo a ⟨b, hb⟩).2, (vo a' ⟨b, hb⟩).2, H]
      rw [this] at e; exact Bool.noConfusion e
  have cd : ∀ b b' : Fin I.m, (∀ a, I.oddTab B a b = I.oddTab B a b') → b = b' := by
    intro b b' H
    have := hcd b b.isLt b' b'.isLt
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rcases this with e | e
    · exact Fin.ext e
    · exfalso
      have : Spec.decideAt c.vars ((List.range w.m).flatMap fun a =>
          eqAtoms (oddTabN c w a b) (oddTabN c w a b')) = true := by
        rw [Spec.decideAt_iff hL]
        simp only [List.mem_flatMap, List.mem_range]
        rintro t ⟨a, ha, ht⟩
        refine (holds_eqAtoms _ (vo ⟨a, ha⟩ b).1 (vo ⟨a, ha⟩ b').1).2 ?_ t ht
        rw [(vo ⟨a, ha⟩ b).2, (vo ⟨a, ha⟩ b').2, H]
      rw [this] at e; exact Bool.noConfusion e
  have hTr : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w false a b) ∧
      NumC.val (envOf L) (tabN c w false a b) = oddC B I a b := fun a b => vo a b
  have hTc : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w true a b) ∧
      NumC.val (envOf L) (tabN c w true a b) = (fun b α => oddC B I α b) a b := fun a b => vo b a
  have rm : ∀ a a' : Fin I.m, ∃ a'', ∀ b, I.oddTab B a b * I.oddTab B a' b = I.oddTab B a'' b := by
    intro a a'
    obtain ⟨d, hd, hs⟩ := anyLt_iff.1 (hmul a a.isLt a' a'.isLt)
    have := (srelB_iff hL hTr a a' ⟨d, hd⟩).1 hs
    exact ⟨⟨d, hd⟩, fun b => inj (by rw [map_mul]; exact this b)⟩
  have kr : ∀ i j : Fin I.q, I.core B i j ^ (I.oddPeriod * 2 ^ I.t) = 1 := by
    intro i j
    apply inj
    have e := (eqB_iff hL (NumC.good_npow _ (vk i j).1 _) (NumC.good_one _)).1 (hk i i.isLt j j.isLt)
    rw [NumC.val_npow, (vk i j).2, NumC.val_one] at e
    rw [map_pow, map_one]; exact e
  have rt : RowTable (oddC B I) I.oddPeriod :=
    { pos := I.m_pos
      period_pos := by have := h.wide; exact lt_trans Nat.one_pos this
      roots := fun a b => by
        simp only [oddC]
        rw [← map_pow]
        unfold PrimIn.oddTab
        rw [← pow_mul]
        rw [pow_eq_one_of_dvd (kr _ _) (by
          rw [mul_comm I.eo]
          refine mul_dvd_mul_left _ ?_
          unfold PrimIn.eo
          exact dvd_pow_self _ (Nat.totient_pos.2 (by have := h.wide; exact lt_trans Nat.one_pos this)).ne'),
          map_one]
      mul := fun a a' => by
        obtain ⟨a'', h''⟩ := rm a a'
        exact ⟨a'', fun b => by simp only [oddC]; rw [← map_mul, h'' b]⟩
      rows := fun a a' e => rd a a' fun b => inj (e b)
      cols := fun b b' e => cd b b' fun a => inj (e a) }
  have vX : ∀ side s (a : Fin I.m) (u : Fin I.n), NumC.Good (envOf L) (momN c w side s (spN w side a u)) ∧
      NumC.val (envOf L) (momN c w side s (spN w side a u)) =
        F.complexEmbedding (I.mom B side s (I.sp side (a, u))) := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact vm side s _
  have hX : ∀ side s (a : Fin I.m) (u : Fin I.n), (!zB c (momN c w side s (spN w side a u))) = true ↔
      I.mom B side s (I.sp side (a, u)) ≠ 0 := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact nzm side s _
  have zX : ∀ side s (a : Fin I.m) (u : Fin I.n), zB c (momN c w side s (spN w side a u)) = true ↔
      I.mom B side s (I.sp side (a, u)) = 0 := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact zm side s _
  have hm : ∀ side s, s < w.period →
      (allLt w.q (fun i => allLt w.q (fun i' => zB c (momN c w side s i) || zB c (momN c w side s i') ||
        eqB c (NumC.npow (momN c w side s i) (bigP w)) (NumC.npow (momN c w side s i') (bigP w)))) &&
      allLt w.m (fun a => allLt w.n (fun u =>
        (!zB c (momN c w side s (spN w side a u))) ==
          (anyLt w.n (fun v => !zB c (momN c w side s (spN w side a v))) &&
            anyLt w.m (fun x => !zB c (momN c w side s (spN w side x u)))))) &&
      allLt w.n (fun u => allLt w.m (fun a => allLt w.m (fun a' =>
        zB c (momN c w side s (spN w side a u)) || zB c (momN c w side s (spN w side a' u)) ||
          eqB c (NumC.npow (momN c w side s (spN w side a u)) w.oddPeriod)
            (NumC.npow (momN c w side s (spN w side a' u)) w.oddPeriod)))) &&
      allLt w.m (fun a => allLt w.n (fun u => allLt w.n (fun u' =>
        zB c (momN c w side s (spN w side a u)) || zB c (momN c w side s (spN w side a u')) ||
          eqB c (NumC.npow (momN c w side s (spN w side a u)) (2 ^ w.t))
            (NumC.npow (momN c w side s (spN w side a u')) (2 ^ w.t))))) &&
      allLt w.n (fun u => quadB c w side s u)) = true := by
    intro side s hs
    have := List.all_eq_true.1 hmom side (by cases side <;> simp)
    exact allLt_iff.1 this s hs
  refine BuildFacts.mk ?nz ?repL ?repR ?factor h.perPos ?phL ?phR ?kRoots ?oddP h.wide h.perDvd
    ?oddm ?tensor ?hadC ?rowsMul ?rowsDist ?colsDist ?momRoots ?rect ?twoPart ?oddPart ?quadL ?quadR
  case nz =>
    intro x y h0
    exact E.nz x y (by simp [h0])
  case repL => intro i; exact Fin.ext (h.lrCls i i.isLt)
  case repR => intro j; exact Fin.ext (h.rrCls j j.isLt)
  case oddP => exact Nat.odd_iff.2 h.oddP
  case oddm => exact Nat.odd_iff.2 h.oddm
  case factor =>
    intro x y
    apply inj
    have g1 := ent x y
    have g2 := ent (I.lrep (I.lcl x)) I.y₀
    have g3 := ent I.x₀ (I.rrep (I.rcl y))
    have g4 := ent x I.y₀
    have g5 := ent I.x₀ y
    have g6 := ent (I.lrep (I.lcl x)) (I.rrep (I.rcl y))
    have e := (eqB_iff hL (NumC.good_mul _ (NumC.good_mul _ g1.1 g2.1) g3.1)
      (NumC.good_mul _ (NumC.good_mul _ g4.1 g5.1) g6.1)).1 (hfac x (xlt x) y (ylt y))
    simp only [NumC.val_mul, g1.2, g2.2, g3.2, g4.2, g5.2, g6.2] at e
    simpa only [map_mul] using e
  case phL =>
    intro x
    apply inj
    have g := val_xiN E h x
    have e := (eqB_iff hL (NumC.good_npow _ g.1 _) (NumC.good_one _)).1 (hphL x (xlt x))
    rw [NumC.val_npow, g.2, NumC.val_one] at e
    rw [map_pow, map_one, I.map_xi]; exact e
  case phR =>
    intro y
    apply inj
    have g := val_etaN E h y
    have e := (eqB_iff hL (NumC.good_npow _ g.1 _) (NumC.good_one _)).1 (hphR y (ylt y))
    rw [NumC.val_npow, g.2, NumC.val_one] at e
    rw [map_pow, map_one, I.map_eta]; exact e
  case kRoots => exact kr
  case tensor =>
    intro i j
    apply inj
    have e := (eqB_iff hL (vk i j).1 (NumC.good_mul _ (vo (I.row i).1 (I.col j).1).1
      (vt (I.row i).2 (I.col j).2).1)).1 (hten i i.isLt j j.isLt)
    rw [NumC.val_mul, (vk i j).2, (vo _ _).2, (vt _ _).2] at e
    rw [map_mul]; exact e
  case hadC =>
    have hC : (Matrix.of (I.twoTab B)).map F.complexEmbedding =
        Matrix.of fun u v => F.complexEmbedding (I.twoTab B u v) := rfl
    rw [hC]
    have hs : ∀ u v : Fin I.n,
        F.complexEmbedding (I.twoTab B u v) * starRingEnd ℂ (F.complexEmbedding (I.twoTab B u v)) = 1 ∧
        (∑ x : Fin I.n, F.complexEmbedding (I.twoTab B u x) *
          starRingEnd ℂ (F.complexEmbedding (I.twoTab B v x))) = (if u = v then (I.n : ℂ) else 0) ∧
        (∑ x : Fin I.n, starRingEnd ℂ (F.complexEmbedding (I.twoTab B x u)) *
          F.complexEmbedding (I.twoTab B x v)) = (if u = v then (I.n : ℂ) else 0) := by
      intro u v
      have hh := hhad u u.isLt v v.isLt
      beta_reduce at hh
      obtain ⟨⟨e1, e2⟩, e3⟩ := hh
      refine ⟨?_, ?_, ?_⟩
      · have := (eqB_iff hL (NumC.good_mul _ (vt u v).1 (NumC.good_conj _ (vt u v).1))
          (NumC.good_one _)).1 e1
        rwa [NumC.val_mul, NumC.val_conj, (vt u v).2, NumC.val_one] at this
      · have gs : ∀ x < w.n, NumC.Good (envOf L) (NumC.mul (twoTabN c w u x) (NumC.conj (twoTabN c w v x))) :=
          fun x hx => NumC.good_mul _ (vt u ⟨x, hx⟩).1 (NumC.good_conj _ (vt v ⟨x, hx⟩).1)
        have := (eqB_iff hL (sumR_spec _ _ _ gs).1 (NumC.good_ofInt _ _)).1 e2
        rw [(sumR_spec _ _ _ gs).2, NumC.val_ofInt] at this
        simp only [NumC.val_mul, NumC.val_conj] at this
        rw [show (∑ x : Fin I.n, F.complexEmbedding (I.twoTab B u x) *
            starRingEnd ℂ (F.complexEmbedding (I.twoTab B v x))) = ∑ x : Fin w.n,
            NumC.val (envOf L) (twoTabN c w u x) * starRingEnd ℂ (NumC.val (envOf L) (twoTabN c w v x)) from
          Finset.sum_congr rfl fun x _ => by rw [(vt u x).2, (vt v x).2], this]
        by_cases e : u = v
        · subst e; simp; rfl
        · simp only [e, ↓reduceIte]
          have e'' : ¬ ((u : ℕ) = v) := fun e' => e (Fin.ext e')
          simp [e'']
      · have gs : ∀ x < w.n, NumC.Good (envOf L) (NumC.mul (NumC.conj (twoTabN c w x u)) (twoTabN c w x v)) :=
          fun x hx => NumC.good_mul _ (NumC.good_conj _ (vt ⟨x, hx⟩ u).1) (vt ⟨x, hx⟩ v).1
        have := (eqB_iff hL (sumR_spec _ _ _ gs).1 (NumC.good_ofInt _ _)).1 e3
        rw [(sumR_spec _ _ _ gs).2, NumC.val_ofInt] at this
        simp only [NumC.val_mul, NumC.val_conj] at this
        rw [show (∑ x : Fin I.n, starRingEnd ℂ (F.complexEmbedding (I.twoTab B x u)) *
            F.complexEmbedding (I.twoTab B x v)) = ∑ x : Fin w.n,
            starRingEnd ℂ (NumC.val (envOf L) (twoTabN c w x u)) * NumC.val (envOf L) (twoTabN c w x v) from
          Finset.sum_congr rfl fun x _ => by rw [(vt x u).2, (vt x v).2], this]
        by_cases e : u = v
        · subst e; simp; rfl
        · simp only [e, ↓reduceIte]
          have e'' : ¬ ((u : ℕ) = v) := fun e' => e (Fin.ext e')
          simp [e'']
    refine ⟨fun u v => ?_, ?_, ?_⟩
    · rw [Unitary.mem_iff]
      have := (hs u v).1
      exact ⟨by rw [mul_comm]; exact this, this⟩
    · ext u v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fintype.card_fin, mul_ite, mul_one, mul_zero]
      exact (hs u v).2.1
    · ext u v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fintype.card_fin, mul_ite, mul_one, mul_zero]
      exact (hs u v).2.2
  case rowsMul => exact rm
  case rowsDist => exact rd
  case colsDist => exact cd
  case momRoots =>
    intro side s hs i i' h1 h2
    have hm' := hm side s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    have p := hm'.1.1.1.1 i i.isLt i' i'.isLt
    simp only [Bool.or_eq_true] at p
    rcases p with (p | p) | p
    · exact absurd ((zm side s i).1 p) h1
    · exact absurd ((zm side s i').1 p) h2
    · apply inj
      have e := (eqB_iff hL (NumC.good_npow _ (vm side s i).1 _) (NumC.good_npow _ (vm side s i').1 _)).1 p
      rw [NumC.val_npow, NumC.val_npow, (vm side s i).2, (vm side s i').2] at e
      rw [map_pow, map_pow]; exact e
  case rect =>
    intro side s hs a u
    have hm' := hm side s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    have p := hm'.1.1.1.2 a a.isLt u u.isLt
    rw [beq_iff_eq] at p
    rw [← hX side s a u, p, Bool.and_eq_true, anyLt_iff, anyLt_iff]
    constructor
    · rintro ⟨⟨v, hv, e1⟩, ⟨x, hx, e2⟩⟩
      exact ⟨⟨⟨v, hv⟩, (hX side s a ⟨v, hv⟩).1 e1⟩, ⟨⟨x, hx⟩, (hX side s ⟨x, hx⟩ u).1 e2⟩⟩
    · rintro ⟨⟨v, e1⟩, ⟨x, e2⟩⟩
      exact ⟨⟨v, v.isLt, (hX side s a v).2 e1⟩, ⟨x, x.isLt, (hX side s x u).2 e2⟩⟩
  case twoPart =>
    intro side s hs u a a' h1 h2
    have hm' := hm side s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    have p := hm'.1.1.2 u u.isLt a a.isLt a' a'.isLt
    simp only [Bool.or_eq_true] at p
    rcases p with (p | p) | p
    · exact absurd ((zX side s a u).1 p) h1
    · exact absurd ((zX side s a' u).1 p) h2
    · apply inj
      have g1 := vX side s a u
      have g2 := vX side s a' u
      have e := (eqB_iff hL (NumC.good_npow _ g1.1 _) (NumC.good_npow _ g2.1 _)).1 p
      rw [NumC.val_npow, NumC.val_npow, g1.2, g2.2] at e
      rw [map_pow, map_pow]; exact e
  case oddPart =>
    intro side s hs a u u' h1 h2
    have hm' := hm side s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    have p := hm'.1.2 a a.isLt u u.isLt u' u'.isLt
    simp only [Bool.or_eq_true] at p
    rcases p with (p | p) | p
    · exact absurd ((zX side s a u).1 p) h1
    · exact absurd ((zX side s a u').1 p) h2
    · apply inj
      have g1 := vX side s a u
      have g2 := vX side s a u'
      have e := (eqB_iff hL (NumC.good_npow _ g1.1 _) (NumC.good_npow _ g2.1 _)).1 p
      rw [NumC.val_npow, NumC.val_npow, g1.2, g2.2] at e
      rw [map_pow, map_pow]; exact e
  case quadL =>
    intro s hs u
    have hm' := hm false s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    refine quadB_sound hL hTr (fun a => ?_) (fun a a' e => rt.rows a a' e) (fun a b => rt.mul a b)
      (hm'.2 u u.isLt)
    have g := vX false s a u
    refine ⟨NumC.good_npow _ g.1 _, ?_⟩
    rw [markN, NumC.val_npow, g.2]
    rfl
  case quadR =>
    intro s hs u
    have hm' := hm true s hs
    simp only [Bool.and_eq_true, allLt_iff] at hm'
    refine quadB_sound hL hTc (fun a => ?_) (fun a a' e => rt.cols a a' e) (fun a b =>
      ⟨(colEquiv rt).symm (colEquiv rt a * colEquiv rt b), (colEquiv_rel rt a b _).1 (by simp)⟩)
      (hm'.2 u u.isLt)
    have g := vX true s a u
    refine ⟨NumC.good_npow _ g.1 _, ?_⟩
    rw [markN, NumC.val_npow, g.2]
    rfl

end SymPlGH.Decision.Branch
