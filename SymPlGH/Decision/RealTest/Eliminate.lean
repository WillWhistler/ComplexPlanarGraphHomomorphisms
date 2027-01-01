module

public import SymPlGH.Decision.RealTest.ParamSig

/-!
# One existential elimination with parameters

Section 45, for one existential variable:
branch on the degrees in `x`; sample the two tails and the real roots of the
product `P` and of `P'`; count the real roots with every sign pattern from
the signatures of the trace forms (Hermite) by inverting the tensor power of
the evaluation matrix of `1, t, t²` at `-1, 0, 1`.  All tests on coefficients
are sign conditions on polynomials in the remaining variables (the branches
of `Br`).

`decideSignsB ps cs` takes polynomials in `x` whose coefficients are
fractions in the remaining variables, and allowed signs `cs`.  At every point
`y` of the remaining variables the branch whose conditions hold returns
`true` exactly when some real `x` gives each `ps[i]` an allowed sign
(`sim_decideSignsB`).
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Frac

/-- The conditions hold for a list of signs of the same length. -/
def condsHoldZ (cs : List Cond) (ss : List ℤ) : Bool :=
  (cs.length == ss.length) && (cs.zip ss).all fun p => p.1.holds p.2

/-- Signs as integers. -/
def zl (s : List SignType) : List ℤ := s.map fun t => ((t : SignType) : ℤ)

/-- The integer weights `2 · signInv`. -/
def weightZ (a : ℤ) (e : ℕ) : ℤ :=
  if e = 0 then (if a = 0 then 2 else 0) else if e = 1 then a else (if a = 0 then -2 else 1)

/-- `∏ᵢ weightZ sᵢ eᵢ`. -/
def prodW (s : List ℤ) (es : List ℕ) : ℤ := ((s.zip es).map fun p => weightZ p.1 p.2).prod

/-- All exponent lists of length `k` over `{0, 1, 2}`. -/
def allExps : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allExps k).flatMap fun e => [0 :: e, 1 :: e, 2 :: e]

/-- All sign lists of length `k` over `{-1, 0, 1}`. -/
def allSignsZ : ℕ → List (List ℤ)
  | 0 => [[]]
  | k + 1 => (allSignsZ k).flatMap fun s => [-1 :: s, 0 :: s, 1 :: s]

/-- `2^k` times the count of roots with sign list `s`, from the signature table. -/
def invZ (s : List ℤ) (table : List ℤ) : ℤ :=
  (((allExps s.length).zip table).map fun p => prodW s p.1 * p.2).sum

/-- Some root of the counted set satisfies the conditions. -/
def rootDecide (C : List Cond) (k : ℕ) (table : List ℤ) : Bool :=
  (allSignsZ k).any fun s => condsHoldZ C s && decide (0 < invZ s table)

section Counting

/-- The integer sign lists are the cast sign lists. -/
theorem allSignsZ_eq (k : ℕ) : allSignsZ k = (allSigns k).map zl := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [allSignsZ, allSigns, ih, List.flatMap_map, List.map_flatMap, zl]

/-- The listed exponent lists are the lists of length `k` with entries below three. -/
theorem mem_allExps (k : ℕ) (es : List ℕ) : es ∈ allExps k ↔ es.length = k ∧ ∀ e ∈ es, e < 3 := by
  induction k generalizing es with
  | zero => simp [allExps, List.length_eq_zero_iff]; rintro rfl; simp
  | succ k ih =>
    simp only [allExps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ⟨t, ⟨ht, hlt⟩, h | h | h⟩ <;> subst h <;> refine ⟨by simp [ht], ?_⟩ <;>
        simpa using hlt
    · intro ⟨hl, hlt⟩
      cases es with
      | nil => simp at hl
      | cons e t =>
        refine ⟨t, ⟨by simpa using hl, fun x hx => hlt x (by simp [hx])⟩, ?_⟩
        have := hlt e (by simp)
        interval_cases e
        all_goals simp

/-- The sum of a flat map is the sum of the sums of the images. -/
theorem sum_flatMap' {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- The integer weight of a sign and an exponent is twice the sign inverse. -/
theorem weightZ_eq (t : SignType) (e : Fin 3) :
    ((weightZ ((t : SignType) : ℤ) (e : ℕ) : ℤ) : ℚ) = 2 * signInv t e := by
  fin_cases e <;> cases t <;> norm_num [weightZ, signInv]

/-- The inverse tensor power in closed form. -/
theorem invTensor_closed (s : List SignType) (τ : List ℕ → ℚ) :
    (2 : ℚ) ^ s.length * invTensor s (fun es => τ (es.map Fin.val)) =
      ((allExps s.length).map fun es => (prodW (zl s) es : ℚ) * τ es).sum := by
  induction s generalizing τ with
  | nil => simp [invTensor, allExps, prodW, zl]
  | cons a t ih =>
    rw [invTensor_cons, Fin.sum_univ_three, List.length_cons, allExps, List.map_flatMap, sum_flatMap']
    have e : ∀ h : Fin 3, (2 : ℚ) ^ (t.length + 1) * (signInv a h *
        invTensor t (fun es => τ ((h :: es).map Fin.val))) =
        ((allExps t.length).map fun es =>
          (weightZ ((a : SignType) : ℤ) h : ℚ) * ((prodW (zl t) es : ℚ) * τ (h :: es))).sum := by
      intro h
      have := ih (fun es => τ (h :: es))
      simp only [List.map_cons] at this ⊢
      rw [List.sum_map_mul_left, ← this, weightZ_eq]
      ring
    rw [mul_add, mul_add, e 0, e 1, e 2, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun es _ => ?_
    simp [prodW, zl]
    ring

/-- Summing over a list zipped with its image is summing over the list. -/
theorem sum_zip_map {α β γ : Type*} [AddCommMonoid γ] (L : List α) (g : α → β)
    (h : α × β → γ) : ((L.zip (L.map g)).map h).sum = (L.map fun e => h (e, g e)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

end Counting

/-- The table of signatures of the trace forms, then the root decision. -/
def rootB (C : List Cond) (F : List (List Frac)) (Q : List Frac) : Br Bool :=
  Br.map (rootDecide C F.length) (Br.mapM (sigmaB Q F) (allExps F.length))

/-- The integer value of a natural below 3 as `Fin 3`. -/
def toFin3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩

/-- Converting entries below three to `Fin 3` and back gives the list. -/
theorem map_toFin3 {es : List ℕ} (h : ∀ e ∈ es, e < 3) : (es.map toFin3).map Fin.val = es := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id es]
  refine List.map_congr_left fun e he => ?_
  simp [toFin3, Nat.mod_eq_of_lt (h e he)]

section RootTest

variable {y : ℕ → ℝ}

/-- The real polynomials of a family. -/
noncomputable def realF (y : ℕ → ℝ) (F : List (List Frac)) : List ℝ[X] :=
  F.map fun p => toPoly (sh y p)

/-- **Root test** (Lemma 17.29): some real root of `P` has an allowed sign list. -/
theorem sim_rootB (C : List Cond) (F : List (List Frac)) (hF : ∀ p ∈ F, LGood y p)
    {P : ℝ[X]} {Q : List Frac} (hQ : SqfreeOut y P Q) :
    Br.Sim y (rootB C F Q) fun r =>
      r = true ↔ ∃ x ∈ P.roots, condsHoldZ C (zl (signList (realF y F) x)) = true := by
  classical
  set R := (toPoly (sh y Q)).roots.toFinset
  let g : List ℕ → ℤ := fun es =>
    ∑ r ∈ R, ((SignType.sign ((powProd (realF y F) (es.map toFin3)).eval r) : SignType) : ℤ)
  refine Br.sim_map (Br.sim_mono (Br.sim_mapM (g := g) _ fun es hes => ?_) fun table ht => ?_)
  · rw [mem_allExps] at hes
    have := sim_sigmaB hQ F hF (es.map toFin3)
    rw [map_toFin3 hes.2] at this
    exact this
  · rw [ht]
    -- the count of roots with sign list `s`
    have hcount : ∀ s : List SignType, s.length = F.length →
        ((2 : ℚ) ^ F.length * (R.filter fun x => (realF y F).map
          (fun p => SignType.sign (p.eval x)) = s).card) =
          (invZ (zl s) ((allExps F.length).map g) : ℚ) := by
      intro s hs
      rw [signCount_eq R (realF y F) s (by simp [realF, hs])]
      have hc := invTensor_closed s (fun es => (g es : ℚ))
      rw [hs] at hc
      have e1 : (fun es : List (Fin 3) => (g (es.map Fin.val) : ℚ)) = fun es =>
          ((∑ x ∈ R, ((SignType.sign ((powProd (realF y F) es).eval x) : SignType) : ℤ) : ℤ) : ℚ) := by
        funext es
        have : (es.map Fin.val).map toFin3 = es := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id es]
          refine List.map_congr_left fun e _ => ?_
          simp [toFin3, Nat.mod_eq_of_lt e.2]
        simp only [g, this]
      rw [e1] at hc
      rw [hc, invZ, show (zl s).length = F.length by simp [zl, hs], sum_zip_map]
      simp [List.map_map, Function.comp_def]
    simp only [rootDecide, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, allSignsZ_eq,
      List.mem_map, mem_allSigns]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hC, hpos⟩
      have h2 : (0 : ℚ) < (2 : ℚ) ^ F.length * (R.filter fun x => (realF y F).map
          (fun p => SignType.sign (p.eval x)) = s).card := by
        rw [hcount s hs]; exact_mod_cast hpos
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by
        have := pos_of_mul_pos_right h2 (by positivity)
        exact_mod_cast this)
      rw [Finset.mem_filter] at hx
      refine ⟨x, (hQ.mem_roots x).1 (Multiset.mem_toFinset.1 hx.1), ?_⟩
      rw [signList, hx.2]; exact hC
    · rintro ⟨x, hx, hC⟩
      refine ⟨_, ⟨signList (realF y F) x, by simp [signList, realF], rfl⟩, hC, ?_⟩
      have hmem : x ∈ R.filter (fun x' => (realF y F).map (fun p => SignType.sign (p.eval x')) =
          signList (realF y F) x) :=
        Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((hQ.mem_roots x).2 hx), rfl⟩
      have h1 := hcount (signList (realF y F) x) (by simp [signList, realF])
      have h2 : (0 : ℚ) < (2 : ℚ) ^ F.length * (R.filter fun x' => (realF y F).map
          (fun p => SignType.sign (p.eval x')) = signList (realF y F) x).card := by
        have := Finset.card_pos.2 ⟨x, hmem⟩
        positivity
      rw [h1] at h2
      exact_mod_cast h2

end RootTest

/-- Signs of the leading coefficients. -/
def topB (F : List (List Frac)) : Br (List ℤ) := Br.mapM (fun p => signB (leadLF p)) F

/-- Signs at `-∞`. -/
def botB (F : List (List Frac)) : Br (List ℤ) :=
  Br.mapM (fun p => signB (mul (ofInt ((-1) ^ (p.length - 1))) (leadLF p))) F

/-- The decision for a family of polynomials of known positive length and
nonzero leading coefficient. -/
def decideNZ (F : List (List Frac)) (C : List Cond) : Br Bool :=
  Br.bind (topB F) fun t => Br.bind (botB F) fun b =>
  Br.bind (sqfreeB (prodLF F)) fun Q1 => Br.bind (rootB C F Q1) fun r1 =>
  Br.bind (sqfreeB (derivLF (prodLF F))) fun Q2 => Br.bind (rootB C F Q2) fun r2 =>
    Br.pure (condsHoldZ C t || condsHoldZ C b || r1 || r2)

section Decide

variable {y : ℕ → ℝ}

/-- Families of lists with nonzero leading entry. -/
def NormalFam (y : ℕ → ℝ) (F : List (List Frac)) : Prop :=
  ∀ p ∈ F, LGood y p ∧ p ≠ [] ∧ Normal (sh y p)

/-- The nonzero decision computes whether some real point satisfies the conditions. -/
theorem sim_decideNZ (F : List (List Frac)) (C : List Cond) (hF : NormalFam y F) :
    Br.Sim y (decideNZ F C) fun r =>
      r = true ↔ ∃ x : ℝ, condsHoldZ C (zl (signList (realF y F) x)) = true := by
  have hG : ∀ p ∈ F, LGood y p := fun p hp => (hF p hp).1
  have hnz : ∀ p ∈ realF y F, p ≠ 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, hlc, hl⟩ := natDegree_toPoly_of_normal (hF p hp).2.2 (by simpa [sh] using (hF p hp).2.1)
    intro h; rw [h, leadingCoeff_zero] at hlc; exact hl hlc.symm
  have hlead : ∀ p ∈ F, (toPoly (sh y p)).leadingCoeff = ev y (leadLF p) ∧
      (toPoly (sh y p)).natDegree = p.length - 1 := by
    intro p hp
    obtain ⟨hd, hlc, -⟩ := natDegree_toPoly_of_normal (hF p hp).2.2 (by simpa [sh] using (hF p hp).2.1)
    rw [ev_leadLF, ← hlc, hd, length_sh]
    exact ⟨rfl, rfl⟩
  have htop : Br.Sim y (topB F) fun t => t = zl (topSigns (realF y F)) := by
    refine Br.sim_mono (Br.sim_mapM (g := fun p => sgn (ev y (leadLF p))) F
      fun p hp => sim_signB (hG p hp).lead) fun t ht => ?_
    rw [ht, zl, topSigns, realF, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp [sgn, (hlead p hp).1]
  have hbot : Br.Sim y (botB F) fun t => t = zl (botSigns (realF y F)) := by
    refine Br.sim_mono (Br.sim_mapM
      (g := fun p => sgn (ev y (mul (ofInt ((-1) ^ (p.length - 1))) (leadLF p)))) F
      fun p hp => sim_signB (a := mul (ofInt ((-1) ^ (p.length - 1))) (leadLF p))
        ((good_ofInt y _).mul (hG p hp).lead)) fun t ht => ?_
    rw [ht, zl, botSigns, realF, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    simp [sgn, ev_mul, (hlead p hp).1, (hlead p hp).2]
  obtain ⟨gP, sP⟩ := prodLF_spec hG
  have hP : toPoly (sh y (prodLF F)) = (realF y F).prod := by
    rw [sP, toPoly_prodL, List.map_map]; rfl
  obtain ⟨gP', sP'⟩ := derivLF_spec gP
  rw [hP] at sP'
  refine Br.sim_bind htop fun t ht => Br.sim_bind hbot fun b hb =>
    Br.sim_bind (sim_sqfreeB _ gP) fun Q1 hQ1 => Br.sim_bind (sim_rootB C F hG hQ1) fun r1 hr1 =>
    Br.sim_bind (sim_sqfreeB _ gP') fun Q2 hQ2 => Br.sim_bind (sim_rootB C F hG hQ2) fun r2 hr2 =>
    Br.sim_pure ?_
  rw [hP] at hr1
  rw [sP'] at hr2
  simp only [Bool.or_eq_true, hr1, hr2, ht, hb]
  constructor
  · rintro (((h | h) | ⟨x, -, hx⟩) | ⟨x, -, hx⟩)
    · obtain ⟨x, hx⟩ := exists_topSigns _ hnz; exact ⟨x, hx ▸ h⟩
    · obtain ⟨x, hx⟩ := exists_botSigns _ hnz; exact ⟨x, hx ▸ h⟩
    · exact ⟨x, hx⟩
    · exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    rcases sample_points _ hnz x with ⟨z, hz, he⟩ | ⟨z, hz, he⟩ | h | h
    · exact Or.inl (Or.inr ⟨z, hz, he ▸ hx⟩)
    · exact Or.inr ⟨z, hz, he ▸ hx⟩
    · exact Or.inl (Or.inl (Or.inl (h ▸ hx)))
    · exact Or.inl (Or.inl (Or.inr (h ▸ hx)))

end Decide

/-- Remove the polynomials that vanish identically, checking that their
conditions allow zero. -/
def splitStep (pc : List Frac × Cond) (acc : Option (List (List Frac) × List Cond)) :
    Br (Option (List (List Frac) × List Cond)) :=
  match acc with
  | none => Br.pure none
  | some r =>
    Br.bind (trimB pc.1) fun t =>
      if t = [] then (if pc.2.2.1 then Br.pure (some r) else Br.pure none)
      else Br.pure (some (t :: r.1, pc.2 :: r.2))

/-- Split off the zero polynomials. -/
def splitZeroB (ps : List (List Frac)) (cs : List Cond) :
    Br (Option (List (List Frac) × List Cond)) :=
  if ps.length = cs.length then
    (ps.zip cs).foldr (fun pc acc => Br.bind acc (splitStep pc)) (Br.pure (some ([], [])))
  else Br.pure none

/-- **The parametric sign test** (Lemma 17.29). -/
def decideSignsB (ps : List (List Frac)) (cs : List Cond) : Br Bool :=
  Br.bind (splitZeroB ps cs) fun o =>
    match o with
    | none => Br.pure false
    | some r => decideNZ r.1 r.2

section Split

variable {y : ℕ → ℝ}

/-- The signs at `x` of a family of coefficient lists. -/
noncomputable def sgnsAt (y : ℕ → ℝ) (ps : List (List Frac)) (x : ℝ) : List ℤ :=
  ps.map fun p => sgn ((toPoly (sh y p)).eval x)

/-- The integer sign list of the real family at `x` is the sign vector at `x`. -/
theorem zl_signList (F : List (List Frac)) (x : ℝ) :
    zl (signList (realF y F) x) = sgnsAt y F x := by
  simp [zl, signList, realF, sgnsAt, sgn]

/-- A list of sign conditions holds at a list of signs exactly when the first holds at the first
    and the rest at the rest. -/
theorem condsHoldZ_cons (c : Cond) (cs : List Cond) (s : ℤ) (ss : List ℤ) :
    condsHoldZ (c :: cs) (s :: ss) = (c.holds s && condsHoldZ cs ss) := by
  simp only [condsHoldZ, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases c.holds s <;> simp

/-- The fold of the zero splitting steps either shows that no point satisfies the conditions or
    gives a normal family with equivalent conditions. -/
theorem sim_splitZero_fold (ps : List (List Frac)) (cs : List Cond) (hlen : ps.length = cs.length)
    (hp : ∀ p ∈ ps, LGood y p) :
    Br.Sim y ((ps.zip cs).foldr (fun pc acc => Br.bind acc (splitStep pc))
      (Br.pure (some ([], [])))) fun o =>
      match o with
      | none => ∀ x, condsHoldZ cs (sgnsAt y ps x) = false
      | some r => NormalFam y r.1 ∧ ∀ x, condsHoldZ cs (sgnsAt y ps x) =
          condsHoldZ r.2 (sgnsAt y r.1 x) := by
  induction ps generalizing cs with
  | nil =>
    cases cs with
    | nil => exact Br.sim_pure ⟨by simp [NormalFam], fun x => rfl⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hpg := hp p (by simp)
      refine Br.sim_bind (ih cs hlen fun q hq => hp q (by simp [hq])) fun o ho => ?_
      rcases o with _ | r
      · refine Br.sim_pure fun x => ?_
        simp only [sgnsAt, List.map_cons, condsHoldZ_cons] at ho ⊢
        rw [ho x]; simp
      · obtain ⟨hr, hrx⟩ := ho
        show Br.Sim y (Br.bind (trimB p) fun t =>
          if t = [] then (if c.2.1 then Br.pure (some r) else Br.pure none)
          else Br.pure (some (t :: r.1, c :: r.2))) _
        refine Br.sim_bind (sim_trimB p hpg) fun t ⟨gt, ht, _⟩ => ?_
        obtain ⟨htp, htn, htnil⟩ := trim_facts ht
        by_cases h0 : t = []
        · have hz : ∀ x, sgn ((toPoly (sh y p)).eval x) = 0 := by
            intro x; rw [htnil.1 h0]; simp [sgn]
          simp only [h0, ↓reduceIte]
          by_cases hc : c.2.1 = true
          · simp only [hc, ↓reduceIte]
            refine Br.sim_pure ⟨hr, fun x => ?_⟩
            simp only [sgnsAt, List.map_cons, condsHoldZ_cons, hz] at hrx ⊢
            rw [← hrx x]; simp [Cond.holds, hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            refine Br.sim_pure fun x => ?_
            simp only [sgnsAt, List.map_cons, condsHoldZ_cons, hz]
            simp [Cond.holds, hc]
        · simp only [h0, ↓reduceIte]
          refine Br.sim_pure ⟨?_, fun x => ?_⟩
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨gt, h0, htn⟩
            · exact hr q hq
          · simp only [sgnsAt, List.map_cons, condsHoldZ_cons, htp] at hrx ⊢
            rw [hrx x]

/-- Splitting off the zero conditions either shows that no point satisfies them or gives a normal
    family with equivalent conditions. -/
theorem sim_splitZeroB (ps : List (List Frac)) (cs : List Cond) (hp : ∀ p ∈ ps, LGood y p) :
    Br.Sim y (splitZeroB ps cs) fun o =>
      match o with
      | none => ∀ x, condsHoldZ cs (sgnsAt y ps x) = false
      | some r => NormalFam y r.1 ∧ ∀ x, condsHoldZ cs (sgnsAt y ps x) =
          condsHoldZ r.2 (sgnsAt y r.1 x) := by
  unfold splitZeroB
  split
  · rename_i h; exact sim_splitZero_fold ps cs h hp
  · rename_i h
    refine Br.sim_pure fun x => ?_
    simp only [condsHoldZ, sgnsAt, List.length_map]
    simp [Ne.symm h]

/-- **One existential elimination** (Lemma 17.29): at every `y` the selected
branch decides whether some real `x` gives every polynomial an allowed sign. -/
theorem sim_decideSignsB (ps : List (List Frac)) (cs : List Cond) (hp : ∀ p ∈ ps, LGood y p) :
    Br.Sim y (decideSignsB ps cs) fun r =>
      r = true ↔ ∃ x : ℝ, condsHoldZ cs (sgnsAt y ps x) = true := by
  refine Br.sim_bind (sim_splitZeroB ps cs hp) fun o ho => ?_
  rcases o with _ | r
  · exact Br.sim_pure (by simp [ho])
  · obtain ⟨hr, hrx⟩ := ho
    refine Br.sim_mono (sim_decideNZ r.1 r.2 hr) fun b hb => ?_
    rw [hb]
    simp only [zl_signList, hrx]

end Split

end SymPlGH.Decision.RealTest
