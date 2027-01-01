module

public import SymPlGH.Decision.Branch.PrimQuadComp
public import SymPlGH.Decision.Branch.PrimCheck

/-!
# The finite tests of Lemma 45.1 pass the numerical check

Lemma 45.1. The converse of `buildFacts_of_check`: at a code whose entries
are the embedded entries of a sorted edge `B`, a certificate with `ShapeOK` whose choices
satisfy `BuildFacts B (toIn h)` passes the numerical check (`numB_of_buildFacts`), hence,
with the dyadic test, the check `primaryCert` at a sorted code (`primaryCert_of_buildFacts`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest PlanarCounting.Statement SymPlGH.Assembly
open scoped ComplexConjugate

variable {F : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F.K} {c : SheetCode}
  {w : PrimCert} {L : List ℝ}

/-- **The finite tests of Lemma 45.1 pass the numerical check.** -/
theorem numB_of_buildFacts (hL : List.Forall₂ Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y))) (h : ShapeOK w l r)
    (hf : BuildFacts B (toIn h)) : numB c w = true := by
  set I := toIn h with hI
  have inj : Function.Injective F.complexEmbedding := F.complexEmbedding.injective
  have xl : ∀ x < c.rows, x < l := fun x hx => E.rows ▸ hx
  have yl : ∀ y < c.cols, y < r := fun y hy => E.cols ▸ hy
  have ent := good_val_entry E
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
  have zm : ∀ side s (i : Fin I.q), zB c (momN c w side s i) = true ↔ I.mom B side s i = 0 := by
    intro side s i
    rw [zB_iff hL (vm side s i).1, (vm side s i).2, map_eq_zero]
  have vX : ∀ side s (a : Fin I.m) (u : Fin I.n), NumC.Good (envOf L) (momN c w side s (spN w side a u)) ∧
      NumC.val (envOf L) (momN c w side s (spN w side a u)) =
        F.complexEmbedding (I.mom B side s (I.sp side (a, u))) := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact vm side s _
  have zX : ∀ side s (a : Fin I.m) (u : Fin I.n), zB c (momN c w side s (spN w side a u)) = true ↔
      I.mom B side s (I.sp side (a, u)) = 0 := by
    intro side s a u
    rw [PrimIn.sp_val_toIn h]; exact zm side s _
  have nX : ∀ side s (a : Fin I.m) (u : Fin I.n), (!zB c (momN c w side s (spN w side a u))) = true ↔
      I.mom B side s (I.sp side (a, u)) ≠ 0 := by
    intro side s a u
    rw [Bool.not_eq_true', ← Bool.not_eq_true, zX]
  have rt := hf.rowTable
  have hTr : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w false a b) ∧
      NumC.val (envOf L) (tabN c w false a b) = oddC B I a b := fun a b => vo a b
  have hTc : ∀ a b : Fin w.m, NumC.Good (envOf L) (tabN c w true a b) ∧
      NumC.val (envOf L) (tabN c w true a b) = (fun b α => oddC B I α b) a b := fun a b => vo b a
  -- one numerical equation from an equation in the field
  have eqv : ∀ {a b : NumC} {x y : F.K}, NumC.Good (envOf L) a ∧ NumC.val (envOf L) a = F.complexEmbedding x →
      NumC.Good (envOf L) b ∧ NumC.val (envOf L) b = F.complexEmbedding y → x = y → eqB c a b = true :=
    fun ga gb e => (eqB_iff hL ga.1 gb.1).2 (by rw [ga.2, gb.2, e])
  have powv : ∀ {a : NumC} {x : F.K} (k : ℕ), NumC.Good (envOf L) a ∧
      NumC.val (envOf L) a = F.complexEmbedding x →
      NumC.Good (envOf L) (NumC.npow a k) ∧ NumC.val (envOf L) (NumC.npow a k) = F.complexEmbedding (x ^ k) :=
    fun k g => ⟨NumC.good_npow _ g.1 _, by rw [NumC.val_npow, g.2, map_pow]⟩
  have onev : NumC.Good (envOf L) NumC.one ∧ NumC.val (envOf L) NumC.one = F.complexEmbedding 1 :=
    ⟨NumC.good_one _, by rw [NumC.val_one, map_one]⟩
  have mulv : ∀ {a b : NumC} {x y : F.K}, NumC.Good (envOf L) a ∧ NumC.val (envOf L) a = F.complexEmbedding x →
      NumC.Good (envOf L) b ∧ NumC.val (envOf L) b = F.complexEmbedding y →
      NumC.Good (envOf L) (NumC.mul a b) ∧ NumC.val (envOf L) (NumC.mul a b) = F.complexEmbedding (x * y) :=
    fun ga gb => ⟨NumC.good_mul _ ga.1 gb.1, by rw [NumC.val_mul, ga.2, gb.2, map_mul]⟩
  have entv : ∀ (x : Fin l) (y : Fin r), NumC.Good (envOf L) (c.entry x y) ∧
      NumC.val (envOf L) (c.entry x y) = F.complexEmbedding (B x y) := fun x y => ent x y
  have xiv : ∀ x : Fin l, NumC.Good (envOf L) (xiN c x) ∧
      NumC.val (envOf L) (xiN c x) = F.complexEmbedding (I.xi B x) := fun x =>
    ⟨(val_xiN E h x).1, (val_xiN E h x).2.trans (I.map_xi B F.complexEmbedding x).symm⟩
  have etav : ∀ y : Fin r, NumC.Good (envOf L) (etaN c y) ∧
      NumC.val (envOf L) (etaN c y) = F.complexEmbedding (I.eta B y) := fun y =>
    ⟨(val_etaN E h y).1, (val_etaN E h y).2.trans (I.map_eta B F.complexEmbedding y).symm⟩
  simp only [numB, Bool.and_eq_true, allLt_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?fac, ?phL⟩, ?phR⟩, ?kr⟩, ?ten⟩, ?had⟩, ?mul⟩, ?rd⟩, ?cd⟩, ?mom⟩
  case fac =>
    intro x hx y hy
    let X : Fin l := ⟨x, xl x hx⟩
    let Y : Fin r := ⟨y, yl y hy⟩
    exact eqv (mulv (mulv (entv X Y) (entv (I.lrep (I.lcl X)) I.y₀)) (entv I.x₀ (I.rrep (I.rcl Y))))
      (mulv (mulv (entv X I.y₀) (entv I.x₀ Y)) (entv (I.lrep (I.lcl X)) (I.rrep (I.rcl Y))))
      (hf.factor _ _)
  case phL =>
    intro x hx
    exact eqv (powv _ (xiv ⟨x, xl x hx⟩)) onev (hf.phL _)
  case phR =>
    intro y hy
    exact eqv (powv _ (etav ⟨y, yl y hy⟩)) onev (hf.phR _)
  case kr =>
    intro i hi j hj
    exact eqv (powv _ (vk ⟨i, hi⟩ ⟨j, hj⟩)) onev (hf.kRoots _ _)
  case ten =>
    intro i hi j hj
    exact eqv (vk ⟨i, hi⟩ ⟨j, hj⟩) (mulv (vo (I.row ⟨i, hi⟩).1 (I.col ⟨j, hj⟩).1)
      (vt (I.row ⟨i, hi⟩).2 (I.col ⟨j, hj⟩).2)) (hf.tensor _ _)
  case had =>
    intro u hu v hv
    have H := hf.hadC
    set U : Fin I.n := ⟨u, hu⟩
    set V : Fin I.n := ⟨v, hv⟩
    have e1 := (Unitary.mem_iff.1 (H.apply_mem U V)).2
    have e2 := congrFun (congrFun H.mul_conjTranspose U) V
    have e3 := congrFun (congrFun H.conjTranspose_mul U) V
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_fin, mul_ite, mul_one, mul_zero] at e1 e2 e3
    have gs1 : ∀ x < w.n, NumC.Good (envOf L) (NumC.mul (twoTabN c w u x) (NumC.conj (twoTabN c w v x))) :=
      fun x hx => NumC.good_mul _ (vt U ⟨x, hx⟩).1 (NumC.good_conj _ (vt V ⟨x, hx⟩).1)
    have gs2 : ∀ x < w.n, NumC.Good (envOf L) (NumC.mul (NumC.conj (twoTabN c w x u)) (twoTabN c w x v)) :=
      fun x hx => NumC.good_mul _ (NumC.good_conj _ (vt ⟨x, hx⟩ U).1) (vt ⟨x, hx⟩ V).1
    have hite : ((if u = v then (w.n : ℤ) else 0 : ℤ) : ℂ) = if U = V then (I.n : ℂ) else 0 := by
      by_cases e : u = v
      · have : U = V := Fin.ext e
        simp [e, this]; rfl
      · have : U ≠ V := fun e' => e (congrArg Fin.val e')
        simp [e, this]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine (eqB_iff hL (NumC.good_mul _ (vt U V).1 (NumC.good_conj _ (vt U V).1)) (NumC.good_one _)).2 ?_
      rw [NumC.val_mul, NumC.val_conj, (vt U V).2, NumC.val_one]
      exact e1
    · refine (eqB_iff hL (sumR_spec _ _ _ gs1).1 (NumC.good_ofInt _ _)).2 ?_
      rw [(sumR_spec _ _ _ gs1).2, NumC.val_ofInt, hite, ← e2]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [NumC.val_mul, NumC.val_conj, (vt U x).2, (vt V x).2]; rfl
    · refine (eqB_iff hL (sumR_spec _ _ _ gs2).1 (NumC.good_ofInt _ _)).2 ?_
      rw [(sumR_spec _ _ _ gs2).2, NumC.val_ofInt, hite, ← e3]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [NumC.val_mul, NumC.val_conj, (vt x U).2, (vt x V).2]; rfl
  case mul =>
    intro a ha a' ha'
    obtain ⟨d, hd⟩ := hf.rowsMul ⟨a, ha⟩ ⟨a', ha'⟩
    refine anyLt_iff.2 ⟨d, d.isLt, (srelB_iff hL hTr ⟨a, ha⟩ ⟨a', ha'⟩ d).2 fun β => ?_⟩
    simp only [oddC]
    rw [← map_mul]
    exact congrArg _ (hd β)
  case rd =>
    intro a ha a' ha'
    by_cases e : a = a'
    · simp [e]
    · simp only [e, decide_false, Bool.false_or, Bool.not_eq_true']
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [Spec.decideAt_iff hL] at hc
      apply e
      have := hf.rowsDist ⟨a, ha⟩ ⟨a', ha'⟩ fun b => by
        apply inj
        have := (holds_eqAtoms _ (vo ⟨a, ha⟩ b).1 (vo ⟨a', ha'⟩ b).1).1 fun t ht =>
          hc t (List.mem_flatMap.2 ⟨b, List.mem_range.2 b.isLt, ht⟩)
        rwa [(vo _ _).2, (vo _ _).2] at this
      exact congrArg Fin.val this
  case cd =>
    intro b hb b' hb'
    by_cases e : b = b'
    · simp [e]
    · simp only [e, decide_false, Bool.false_or, Bool.not_eq_true']
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      rw [Spec.decideAt_iff hL] at hc
      apply e
      have := hf.colsDist ⟨b, hb⟩ ⟨b', hb'⟩ fun a => by
        apply inj
        have := (holds_eqAtoms _ (vo a ⟨b, hb⟩).1 (vo a ⟨b', hb'⟩).1).1 fun t ht =>
          hc t (List.mem_flatMap.2 ⟨a, List.mem_range.2 a.isLt, ht⟩)
        rwa [(vo _ _).2, (vo _ _).2] at this
      exact congrArg Fin.val this
  case mom =>
    refine List.all_eq_true.2 fun side _ => allLt_iff.2 fun s hs => ?_
    simp only [Bool.and_eq_true, allLt_iff, Bool.or_eq_true]
    refine ⟨⟨⟨⟨fun i hi i' hi' => ?_, fun a ha u hu => ?_⟩, fun u hu a ha a' ha' => ?_⟩,
      fun a ha u hu u' hu' => ?_⟩, fun u hu => ?_⟩
    · by_cases h1 : I.mom B side s ⟨i, hi⟩ = 0
      · exact .inl (.inl ((zm side s ⟨i, hi⟩).2 h1))
      by_cases h2 : I.mom B side s ⟨i', hi'⟩ = 0
      · exact .inl (.inr ((zm side s ⟨i', hi'⟩).2 h2))
      exact .inr (eqv (powv _ (vm side s ⟨i, hi⟩)) (powv _ (vm side s ⟨i', hi'⟩))
        (hf.momRoots side s hs _ _ h1 h2))
    · rw [beq_iff_eq]
      refine Bool.eq_iff_iff.2 ?_
      rw [nX side s ⟨a, ha⟩ ⟨u, hu⟩, Bool.and_eq_true, anyLt_iff, anyLt_iff, hf.rect side s hs]
      constructor
      · rintro ⟨⟨v, e1⟩, ⟨x, e2⟩⟩
        exact ⟨⟨v, v.isLt, (nX side s ⟨a, ha⟩ v).2 e1⟩, ⟨x, x.isLt, (nX side s x ⟨u, hu⟩).2 e2⟩⟩
      · rintro ⟨⟨v, hv, e1⟩, ⟨x, hx, e2⟩⟩
        exact ⟨⟨⟨v, hv⟩, (nX side s ⟨a, ha⟩ ⟨v, hv⟩).1 e1⟩, ⟨⟨x, hx⟩, (nX side s ⟨x, hx⟩ ⟨u, hu⟩).1 e2⟩⟩
    · by_cases h1 : I.mom B side s (I.sp side (⟨a, ha⟩, ⟨u, hu⟩)) = 0
      · exact .inl (.inl ((zX side s ⟨a, ha⟩ ⟨u, hu⟩).2 h1))
      by_cases h2 : I.mom B side s (I.sp side (⟨a', ha'⟩, ⟨u, hu⟩)) = 0
      · exact .inl (.inr ((zX side s ⟨a', ha'⟩ ⟨u, hu⟩).2 h2))
      exact .inr (eqv (powv _ (vX side s ⟨a, ha⟩ ⟨u, hu⟩)) (powv _ (vX side s ⟨a', ha'⟩ ⟨u, hu⟩))
        (hf.twoPart side s hs _ _ _ h1 h2))
    · by_cases h1 : I.mom B side s (I.sp side (⟨a, ha⟩, ⟨u, hu⟩)) = 0
      · exact .inl (.inl ((zX side s ⟨a, ha⟩ ⟨u, hu⟩).2 h1))
      by_cases h2 : I.mom B side s (I.sp side (⟨a, ha⟩, ⟨u', hu'⟩)) = 0
      · exact .inl (.inr ((zX side s ⟨a, ha⟩ ⟨u', hu'⟩).2 h2))
      exact .inr (eqv (powv _ (vX side s ⟨a, ha⟩ ⟨u, hu⟩)) (powv _ (vX side s ⟨a, ha⟩ ⟨u', hu'⟩))
        (hf.oddPart side s hs _ _ _ h1 h2))
    · have hmk : ∀ a : Fin w.m, NumC.Good (envOf L) (markN c w side s u a) ∧
          NumC.val (envOf L) (markN c w side s u a) =
            F.complexEmbedding (I.mom B side s (I.sp side (a, ⟨u, hu⟩))) ^ (2 ^ I.t) := by
        intro a
        have g := vX side s a ⟨u, hu⟩
        exact ⟨NumC.good_npow _ g.1 _, by rw [markN, NumC.val_npow, g.2]; rfl⟩
      cases side
      · exact quadB_complete hL hTr hmk (fun a a' e => rt.rows a a' e) (fun a b => rt.mul a b)
          (hf.quadL s hs ⟨u, hu⟩)
      · exact quadB_complete hL hTc hmk (fun a a' e => rt.cols a a' e) (fun a b =>
          ⟨(colEquiv rt).symm (colEquiv rt a * colEquiv rt b), (colEquiv_rel rt a b _).1 (by simp)⟩)
          (hf.quadR s hs ⟨u, hu⟩)

/-- **The finite tests of Lemma 45.1 pass the check at a sorted code**, at a certificate whose
index `t` is positive with `2 ^ t` dividing the coupon exponent and the period. -/
theorem primaryCert_of_buildFacts (hL : List.Forall₂ Describes c.vars L)
    (E : EntryVals c L (fun x y => F.complexEmbedding (B x y))) (hc : c.ordinary = false)
    (h : ShapeOK w l r) (htw : 1 ≤ w.t ∧ 2 ^ w.t ∣ w.couponExponent ∧ 2 ^ w.t ∣ w.period)
    (hf : BuildFacts B (toIn h)) : primaryCert c w = true := by
  simp only [primaryCert, Bool.and_eq_true, hc, Bool.not_false, true_and]
  refine ⟨⟨?_, numB_of_buildFacts hL E h hf⟩, (twoPowB_iff w).2 htw⟩
  rw [E.rows, E.cols, shapeB_iff]
  exact h

end SymPlGH.Decision.Branch
