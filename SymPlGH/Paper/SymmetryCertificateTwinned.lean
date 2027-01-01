module

public import SymPlGH.Paper.SymmetryCertificate

/-!
# A certificate by a symmetry for the Hadamard part of the example `X`

The permutation of a certificate by a symmetry may be built fibre by fibre: when the entries of the
synchronised power depend only on a label `κ(u)` of each tuple, through a function of the two labels
that a bijection `ψ` of the labels preserves, any permutation that moves each fibre of `κ` onto the
fibre of `ψ ∘ κ` fixes every entry; and such a permutation can be chosen to carry every head to its
tail as soon as matched fibres have equally many tuples (`exists_perm_fibres`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

/-! ### Extending a matching of heads to tails, fibre by fibre -/

/-- A bijection between two subsets of two finite types of one size extends to a bijection of the
types. -/
theorem exists_equiv_extend {α β : Type} [Fintype α] [Fintype β]
    (hc : Fintype.card α = Fintype.card β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (e : {a // p a} ≃ {b // q b}) : ∃ E : α ≃ β, ∀ a (ha : p a), E a = e ⟨a, ha⟩ := by
  have hc' : Fintype.card {a // ¬ p a} = Fintype.card {b // ¬ q b} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc, Fintype.card_congr e]
  let ec : {a // ¬ p a} ≃ {b // ¬ q b} := Fintype.equivOfCardEq hc'
  refine ⟨(Equiv.sumCompl p).symm.trans ((e.sumCongr ec).trans (Equiv.sumCompl q)), fun a ha => ?_⟩
  simp [Equiv.sumCompl_symm_apply_of_pos ha]

/-- **A permutation moving each fibre onto its image and every head to its tail.** -/
theorem exists_perm_fibres {T β I : Type} [Fintype T] [DecidableEq T] [DecidableEq β]
    (κ : T → β) (ψ : β ≃ β) (h h' : I → T) (hh : Function.Injective h)
    (hh' : Function.Injective h') (hκ : ∀ i, κ (h' i) = ψ (κ (h i)))
    (hcard : ∀ b, Fintype.card {t // κ t = b} = Fintype.card {t // κ t = ψ b}) :
    ∃ s : T ≃ T, (∀ t, κ (s t) = ψ (κ t)) ∧ ∀ i, s (h i) = h' i := by
  classical
  -- the matching on one fibre
  have hb : ∀ b, ∃ E : {t // κ t = b} ≃ {t // κ t = ψ b},
      ∀ (i : I) (hi : κ (h i) = b), (E ⟨h i, hi⟩ : T) = h' i := by
    intro b
    let P : {t // κ t = b} → Prop := fun t => ∃ i, h i = t.1
    let Q : {t // κ t = ψ b} → Prop := fun t => ∃ i, h' i = t.1
    let f : {t // P t} → {t // Q t} := fun t =>
      ⟨⟨h' t.2.choose, by rw [hκ, t.2.choose_spec, t.1.2]⟩, ⟨t.2.choose, rfl⟩⟩
    have hf : Function.Bijective f := by
      constructor
      · intro t u e
        have e1 : h' t.2.choose = h' u.2.choose := congrArg (fun z => (z.1 : T)) e
        have e2 := hh' e1
        apply Subtype.ext
        apply Subtype.ext
        rw [← t.2.choose_spec, ← u.2.choose_spec, e2]
      · intro u
        obtain ⟨i, hi⟩ := u.2
        have hki : κ (h i) = b := by
          apply ψ.injective
          rw [← hκ, hi, u.1.2]
        refine ⟨⟨⟨h i, hki⟩, ⟨i, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        show h' (Classical.choose (⟨i, rfl⟩ : ∃ j, h j = h i)) = u.1.1
        have := Classical.choose_spec (⟨i, rfl⟩ : ∃ j, h j = h i)
        rw [hh this, hi]
    obtain ⟨E, hE⟩ := exists_equiv_extend (hcard b) P Q (Equiv.ofBijective f hf)
    refine ⟨E, fun i hi => ?_⟩
    rw [hE ⟨h i, hi⟩ ⟨i, rfl⟩]
    show h' (Classical.choose (⟨i, rfl⟩ : ∃ j, h j = h i)) = h' i
    rw [hh (Classical.choose_spec (⟨i, rfl⟩ : ∃ j, h j = h i))]
  choose E hE using hb
  let s : T → T := fun t => (E (κ t) ⟨t, rfl⟩ : T)
  have hs : ∀ b t (ht : κ t = b), s t = (E b ⟨t, ht⟩ : T) := by
    intro b t ht
    subst ht
    rfl
  have hinj : Function.Injective s := by
    intro t u e
    have hk : κ t = κ u := by
      apply ψ.injective
      rw [← (E (κ t) ⟨t, rfl⟩).2, ← (E (κ u) ⟨u, rfl⟩).2]
      exact congrArg κ e
    rw [hs (κ u) t hk, hs (κ u) u rfl] at e
    have := (E (κ u)).injective (Subtype.ext e)
    exact congrArg Subtype.val this
  refine ⟨Equiv.ofBijective s hinj.bijective_of_finite, fun t => (E (κ t) ⟨t, rfl⟩).2, fun i => ?_⟩
  show s (h i) = h' i
  exact hE (κ (h i)) i rfl


/-! ### The Hadamard part of `X` -/

section HadamardPartX

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica

/-- The root of unity `i = ζ_4` of `ℚ(ζ_4)`. -/
def unitI : cycField 4 := ⟨zetaC 4, zetaC_mem 4⟩

theorem unitI_pow_four : unitI ^ 4 = 1 :=
  Subtype.ext (by
    show (zetaC 4) ^ 4 = 1
    exact (zetaC_primitive (by norm_num)).pow_eq_one)

theorem unitI_pow_mod (n : ℕ) : unitI ^ (n % 4) = unitI ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul, unitI_pow_four, one_pow, mul_one]

/-- `i^r` for an exponent modulo `4`. -/
def powI (r : ZMod 4) : cycField 4 := unitI ^ r.val

theorem powI_add (r s : ZMod 4) : powI (r + s) = powI r * powI s := by
  unfold powI
  rw [ZMod.val_add, unitI_pow_mod, pow_add]

theorem powI_pow_four (r : ZMod 4) : powI r ^ 4 = 1 := by
  unfold powI
  rw [← pow_mul, mul_comm, pow_mul, unitI_pow_four, one_pow]

theorem cycTwist_powI {a : ℕ} (ha : a.Coprime 4) (r : ZMod 4) :
    cycTwist 4 a (powI r) = powI ((a : ZMod 4) * r) := by
  rw [cycTwist_root (by norm_num) ha (powI_pow_four r)]
  unfold powI
  rw [← pow_mul, ZMod.val_mul, ZMod.val_natCast, unitI_pow_mod, ← unitI_pow_mod (r.val * a),
    ← unitI_pow_mod (a % 4 * r.val), Nat.mod_mul_mod, mul_comm]

/-- The exponent `2ab` of the entry `(-1)^{ab}` of `H₂`, modulo `4`. -/
def twiceX (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 2

theorem twiceX_add (x y : ZMod 2) : twiceX (x + y) = twiceX x + twiceX y := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> decide

theorem two_mul_twiceX (x : ZMod 2) : 2 * twiceX x = 0 := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> decide

/-- The colours of the Hadamard part of `X`: an index of `H₂` and one of four twins. -/
abbrev ColourX := ZMod 2 × Fin 4

/-- The phases of the twins, as exponents of `i`: `(1, i, 1, -i)` at index `0` and
`(1, -1, 1, -1)` at index `1`. -/
def phaseExpX (c : ColourX) : ZMod 4 := if c.1 = 0 then ![0, 1, 0, 3] c.2 else ![0, 2, 0, 2] c.2

/-- **The Hadamard part of `X`**, `D(x, y) = θ_x θ_y H₂(a_x, a_y)`, with four twins in each class.
    -/
def hadamardPartX : Matrix ColourX ColourX (cycField 4) :=
  fun c c' => powI (phaseExpX c + phaseExpX c' + twiceX (c.1 * c'.1))

/-- The exponents `(1, 1, 1, 3)` of the synchronised power. -/
def lamX (j : Fin 4) : ℕ := if j = 3 then 3 else 1

theorem lamX_eq : lamX = ![1, 1, 1, 3] := by
  funext j
  fin_cases j <;> rfl

/-- The phase exponent of a tuple in the synchronised power. -/
def tuplePhase (u : Fin 4 → ColourX) : ZMod 4 := ∑ j, (lamX j : ZMod 4) * phaseExpX (u j)

/-- The indices of a tuple. -/
def tupleIndex (u : Fin 4 → ColourX) : Fin 4 → ZMod 2 := fun j => (u j).1

theorem syncPower_hadamardPartX (u v : Fin 4 → ColourX) :
    syncPower lamX hadamardPartX u v =
      powI (tuplePhase u + tuplePhase v + twiceX (dot4 (tupleIndex u) (tupleIndex v))) := by
  have h1 : Nat.Coprime 1 4 := by norm_num
  have h3 : Nat.Coprime 3 4 := by norm_num
  simp only [syncPower, hadamardPartX, Fin.prod_univ_four, lamX]
  simp only [show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, ite_true, ite_false, cycTwist_powI h1,
    cycTwist_powI h3, ← powI_add]
  congr 1
  simp only [tuplePhase, tupleIndex, dot4, Fin.sum_univ_four, lamX,
    show ((0 : Fin 4) = 3) = False by decide, show ((1 : Fin 4) = 3) = False by decide,
    show ((2 : Fin 4) = 3) = False by decide, ite_true, ite_false, twiceX_add, Nat.cast_one,
    Nat.cast_ofNat]
  linear_combination two_mul_twiceX ((u 3).1 * (v 3).1)

end HadamardPartX


/-! ### The certificate for the Hadamard part of `X` -/

section HadamardPartXCert

open SymPlGH.Decision.Arithmetic SymPlGH.Decision.Replica

/-- The label of a tuple: its indices and its phase exponent. -/
def tupleLabel (u : Fin 4 → ColourX) : (Fin 4 → ZMod 2) × ZMod 4 := (tupleIndex u, tuplePhase u)

/-- The transvection on the indices, the identity on the phase exponent. -/
def labelMap : ((Fin 4 → ZMod 2) × ZMod 4) ≃ ((Fin 4 → ZMod 2) × ZMod 4) :=
  Equiv.prodCongr transvection4_involutive.toPerm (Equiv.refl _)

theorem labelMap_apply (b : (Fin 4 → ZMod 2) × ZMod 4) : labelMap b =
    (transvection4 b.1, b.2) := rfl

/-- A permutation of the tuples that moves each label by `labelMap` fixes every entry of the
synchronised power. -/
theorem syncPower_perm (s : (Fin 4 → ColourX) ≃ (Fin 4 → ColourX))
    (hs : ∀ u, tupleLabel (s u) = labelMap (tupleLabel u)) (u v : Fin 4 → ColourX) :
    syncPower lamX hadamardPartX (s u) (s v) = syncPower lamX hadamardPartX u v := by
  rw [syncPower_hadamardPartX, syncPower_hadamardPartX]
  have hu := hs u
  have hv := hs v
  simp only [tupleLabel, labelMap_apply, Prod.mk.injEq] at hu hv
  rw [hu.1, hu.2, hv.1, hv.2, dot4_transvection4]

theorem tupleIndex_replicaHead (x y : ColourX) :
    tupleIndex (replicaHead 3 x y) = replicaHead 3 x.1 y.1 := by
  funext j
  unfold tupleIndex replicaHead
  split_ifs <;> rfl

theorem tuplePhase_replicaHead (x y : ColourX) :
    tuplePhase (replicaHead 3 x y) = 3 * phaseExpX x + 3 * phaseExpX y := by
  simp only [tuplePhase, Fin.sum_univ_four, replicaHead, lamX]
  simp
  ring

theorem tupleLabel_tail (p : ColourX × ColourX) :
    tupleLabel (replicaTail 3 p.1 p.2) = labelMap (tupleLabel (replicaHead 3 p.1 p.2)) := by
  rw [labelMap_apply]
  simp only [tupleLabel, replicaTail, tupleIndex_replicaHead, tuplePhase_replicaHead]
  refine Prod.ext ?_ ?_
  · exact (transvection4_replicaHead p.1.1 p.2.1).symm
  · show 3 * phaseExpX p.2 + 3 * phaseExpX p.1 = 3 * phaseExpX p.1 + 3 * phaseExpX p.2
    ring

theorem replicaHead_injective :
    Function.Injective fun p : ColourX × ColourX => replicaHead 3 p.1 p.2 := by
  intro p p' h
  have h0 := congrFun h 0
  have h3 := congrFun h 3
  simp [replicaHead] at h0 h3
  exact Prod.ext h0 h3

theorem replicaTail_injective :
    Function.Injective fun p : ColourX × ColourX => replicaTail 3 p.1 p.2 := by
  intro p p' h
  have h0 := congrFun h 0
  have h3 := congrFun h 3
  simp [replicaTail, replicaHead] at h0 h3
  exact Prod.ext h3 h0

/-! #### Counting the tuples of one label -/

/-- The shift of the twins at one colour of index `0` and one of index `1`: the phase exponent
grows by one. -/
def shiftOne : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(1, 0), (1, 1), (1, 2), (1, 3)], ![(0, 1), (0, 0), (0, 3), (0, 2)],
    ![(3, 1), (3, 0), (3, 3), (3, 2)], ![(2, 0), (2, 1), (2, 2), (2, 3)]]

/-- The same when the colour of index `0` has the exponent `3`. -/
def shiftThree : Fin 4 → Fin 4 → Fin 4 × Fin 4 :=
  ![![(1, 1), (1, 0), (1, 3), (1, 2)], ![(0, 0), (0, 1), (0, 2), (0, 3)],
    ![(3, 0), (3, 1), (3, 2), (3, 3)], ![(2, 1), (2, 0), (2, 3), (2, 2)]]

/-- The shift for the exponent of the colour of index `0`. -/
def shiftAt (b : Bool) : Fin 4 → Fin 4 → Fin 4 × Fin 4 := if b then shiftThree else shiftOne

theorem shiftAt_spec : ∀ (b : Bool) (ν : ZMod 4), ν = 1 ∨ ν = 3 → ∀ k k' : Fin 4,
    (if b then (3 : ZMod 4) else 1) * phaseExpX (0, (shiftAt b k k').1) +
        ν * phaseExpX (1, (shiftAt b k k').2) =
      (if b then (3 : ZMod 4) else 1) * phaseExpX (0, k) + ν * phaseExpX (1, k') + 1 := by
  decide

theorem shiftAt_injective : ∀ (b : Bool) (k k' l l' : Fin 4),
    shiftAt b k k' = shiftAt b l l' → k = l ∧ k' = l' := by
  decide

theorem lamX_cast (j : Fin 4) : (lamX j : ZMod 4) = if j = 3 then 3 else 1 := by
  unfold lamX
  split_ifs <;> rfl

theorem lamX_odd (j : Fin 4) : (lamX j : ZMod 4) = 1 ∨ (lamX j : ZMod 4) = 3 := by
  fin_cases j <;> decide

theorem sum_update_update (f : Fin 4 → ColourX → ZMod 4) (t : Fin 4 → ColourX) {j₀ l₀ : Fin 4}
    (hne : j₀ ≠ l₀) (v w : ColourX) :
    ∑ j, f j (Function.update (Function.update t j₀ v) l₀ w j) =
      ∑ j, f j (t j) - f j₀ (t j₀) + f j₀ v - f l₀ (t l₀) + f l₀ w := by
  fin_cases j₀ <;> fin_cases l₀ <;> simp_all [Fin.sum_univ_four, Function.update_apply] <;> ring

/-- The shift of a tuple at a colour `j₀` of index `0` and a colour `l₀` of index `1`. -/
def shiftTuple (j₀ l₀ : Fin 4) (t : Fin 4 → ColourX) : Fin 4 → ColourX :=
  Function.update (Function.update t j₀ (0, (shiftAt (decide (j₀ = 3)) (t j₀).2 (t l₀).2).1)) l₀
    (1, (shiftAt (decide (j₀ = 3)) (t j₀).2 (t l₀).2).2)

theorem shiftTuple_label {a : Fin 4 → ZMod 2} {j₀ l₀ : Fin 4} (h0 : a j₀ = 0) (h1 : a l₀ = 1)
    {t : Fin 4 → ColourX} (ht : tupleIndex t = a) :
    tupleLabel (shiftTuple j₀ l₀ t) = (a, tuplePhase t + 1) := by
  have hne : j₀ ≠ l₀ := by
    rintro rfl
    rw [h0] at h1
    exact absurd h1 (by decide)
  have htj : (t j₀).1 = 0 := by rw [← h0, ← ht]; rfl
  have htl : (t l₀).1 = 1 := by rw [← h1, ← ht]; rfl
  refine Prod.ext ?_ ?_
  · funext j
    show (shiftTuple j₀ l₀ t j).1 = a j
    unfold shiftTuple
    by_cases hj : j = l₀
    · subst hj
      simp [h1]
    · rw [Function.update_of_ne hj]
      by_cases hj' : j = j₀
      · subst hj'
        simp [h0]
      · rw [Function.update_of_ne hj', ← ht]
        rfl
  · show tuplePhase (shiftTuple j₀ l₀ t) = tuplePhase t + 1
    unfold tuplePhase shiftTuple
    rw [sum_update_update (fun j c => (lamX j : ZMod 4) * phaseExpX c) t hne]
    have hl : (lamX l₀ : ZMod 4) = 1 ∨ (lamX l₀ : ZMod 4) = 3 := lamX_odd l₀
    have key := shiftAt_spec (decide (j₀ = 3)) _ hl (t j₀).2 (t l₀).2
    have e0 : (t j₀) = (0, (t j₀).2) := Prod.ext htj rfl
    have e1 : (t l₀) = (1, (t l₀).2) := Prod.ext htl rfl
    have hj : (lamX j₀ : ZMod 4) = if decide (j₀ = 3) then 3 else 1 := by
      rw [lamX_cast]
      by_cases h : j₀ = 3 <;> simp [h]
    rw [hj]
    conv_lhs => rw [e0, e1]
    linear_combination key

theorem shiftTuple_injective {a : Fin 4 → ZMod 2} {j₀ l₀ : Fin 4} (h0 : a j₀ = 0) (h1 : a l₀ = 1)
    {t t' : Fin 4 → ColourX} (ht : tupleIndex t = a) (ht' : tupleIndex t' = a)
    (h : shiftTuple j₀ l₀ t = shiftTuple j₀ l₀ t') : t = t' := by
  have hne : j₀ ≠ l₀ := by
    rintro rfl
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hj := congrFun h j₀
  have hl := congrFun h l₀
  unfold shiftTuple at hj hl
  rw [Function.update_self, Function.update_self] at hl
  rw [Function.update_of_ne hne, Function.update_self, Function.update_of_ne hne,
    Function.update_self] at hj
  have hs : shiftAt (decide (j₀ = 3)) (t j₀).2 (t l₀).2 =
      shiftAt (decide (j₀ = 3)) (t' j₀).2 (t' l₀).2 := by
    have a1 := congrArg Prod.snd hj
    have a2 := congrArg Prod.snd hl
    exact Prod.ext_iff.2 ⟨a1, a2⟩
  obtain ⟨e1, e2⟩ := shiftAt_injective _ _ _ _ _ hs
  funext j
  by_cases hj0 : j = j₀
  · subst hj0
    refine Prod.ext ?_ e1
    have a1 : (t j).1 = a j := by rw [← ht]; rfl
    have a2 : (t' j).1 = a j := by rw [← ht']; rfl
    rw [a1, a2]
  by_cases hl0 : j = l₀
  · subst hl0
    refine Prod.ext ?_ e2
    have a1 : (t j).1 = a j := by rw [← ht]; rfl
    have a2 : (t' j).1 = a j := by rw [← ht']; rfl
    rw [a1, a2]
  have := congrFun h j
  unfold shiftTuple at this
  rwa [Function.update_of_ne hl0, Function.update_of_ne hj0, Function.update_of_ne hl0,
    Function.update_of_ne hj0] at this

/-- The number of tuples of a label. -/
def labelCount (b : (Fin 4 → ZMod 2) × ZMod 4) : ℕ := Fintype.card {t // tupleLabel t = b}

theorem labelCount_le_succ {a : Fin 4 → ZMod 2} {j₀ l₀ : Fin 4} (h0 : a j₀ = 0) (h1 : a l₀ = 1)
    (r : ZMod 4) : labelCount (a, r) ≤ labelCount (a, r + 1) := by
  unfold labelCount
  refine Fintype.card_le_of_injective (fun t => ⟨shiftTuple j₀ l₀ t.1, ?_⟩) ?_
  · have hi : tupleIndex t.1 = a := congrArg Prod.fst t.2
    have hr : tuplePhase t.1 = r := congrArg Prod.snd t.2
    rw [shiftTuple_label h0 h1 hi, hr]
  · intro t t' e
    apply Subtype.ext
    exact shiftTuple_injective h0 h1 (congrArg Prod.fst t.2) (congrArg Prod.fst t'.2)
      (congrArg Subtype.val e)

theorem labelCount_eq {a : Fin 4 → ZMod 2} {j₀ l₀ : Fin 4} (h0 : a j₀ = 0) (h1 : a l₀ = 1)
    (r : ZMod 4) : labelCount (a, r) = labelCount (a, 0) := by
  have step := labelCount_le_succ h0 h1
  have e4 : ∀ r : ZMod 4, r + 1 + 1 + 1 + 1 = r := by decide
  have cyc : ∀ r : ZMod 4, labelCount (a, r) = labelCount (a, r + 1) := by
    intro r
    refine le_antisymm (step r) ?_
    have := (step (r + 1)).trans ((step (r + 1 + 1)).trans (step (r + 1 + 1 + 1)))
    rwa [e4] at this
  fin_cases r
  · rfl
  · exact (cyc 0).symm
  · exact (cyc 1).symm.trans (cyc 0).symm
  · exact (cyc 2).symm.trans ((cyc 1).symm.trans (cyc 0).symm)

theorem card_index (a : Fin 4 → ZMod 2) : Fintype.card {t // tupleIndex t = a} = 256 := by
  have e : {t // tupleIndex t = a} ≃ (Fin 4 → Fin 4) :=
    { toFun := fun t j => (t.1 j).2
      invFun := fun k => ⟨fun j => (a j, k j), rfl⟩
      left_inv := fun t => by
        apply Subtype.ext
        funext j
        refine Prod.ext ?_ rfl
        show a j = (t.1 j).1
        exact (congrFun t.2 j).symm
      right_inv := fun k => rfl }
  rw [Fintype.card_congr e]
  simp

theorem sum_labelCount (a : Fin 4 → ZMod 2) :
    ∑ r : ZMod 4, labelCount (a, r) = 256 := by
  rw [← card_index a]
  unfold labelCount
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := tuplePhase)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.card_subtype, Finset.filter_filter]
  congr 1

theorem labelCount_mixed {a : Fin 4 → ZMod 2} {j₀ l₀ : Fin 4} (h0 : a j₀ = 0) (h1 : a l₀ = 1)
    (r : ZMod 4) : labelCount (a, r) = 64 := by
  have hs := sum_labelCount a
  have : ∑ r : ZMod 4, labelCount (a, r) = ∑ _r : ZMod 4, labelCount (a, 0) :=
    Finset.sum_congr rfl fun r _ => labelCount_eq h0 h1 r
  rw [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hs
  rw [labelCount_eq h0 h1 r]
  omega

theorem exists_zero_one_of_transvection_ne {a : Fin 4 → ZMod 2} (h : transvection4 a ≠ a) :
    (∃ j, a j = 0) ∧ ∃ j, a j = 1 := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  by_contra hn
  apply h
  funext i
  simp only [transvection4, Fin.sum_univ_four]
  rw [not_and_or] at hn
  rcases hn with hn | hn
  · push Not at hn
    have : ∀ j, a j = 1 := fun j => (hz (a j)).resolve_left (hn j)
    rw [this 0, this 1, this 2, this 3, this i, show (1 : ZMod 2) + (1 + 1 + 1 + 1) = 1 by decide]
  · push Not at hn
    have : ∀ j, a j = 0 := fun j => (hz (a j)).resolve_right (hn j)
    rw [this 0, this 1, this 2, this 3]
    simp

theorem transvection4_eq_add_one {a : Fin 4 → ZMod 2} (h : transvection4 a ≠ a) :
    transvection4 a = fun j => a j + 1 := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hs : ∑ j, a j = 1 := by
    rcases hz (∑ j, a j) with h' | h'
    · exact absurd (funext fun i => by simp [transvection4, h']) h
    · exact h'
  funext i
  simp [transvection4, hs]

theorem labelCount_labelMap (b : (Fin 4 → ZMod 2) × ZMod 4) :
    labelCount b = labelCount (labelMap b) := by
  obtain ⟨a, r⟩ := b
  rw [labelMap_apply]
  by_cases h : transvection4 a = a
  · rw [h]
  · obtain ⟨⟨j₀, h0⟩, ⟨l₀, h1⟩⟩ := exists_zero_one_of_transvection_ne h
    have h' := transvection4_eq_add_one h
    have h0' : transvection4 a l₀ = 0 := by
      rw [h']
      show a l₀ + 1 = 0
      rw [h1]
      decide
    have h1' : transvection4 a j₀ = 1 := by
      rw [h']
      show a j₀ + 1 = 1
      rw [h0]
      decide
    rw [labelCount_mixed h0 h1, labelCount_mixed h0' h1']

/-- **A certificate by a symmetry for the Hadamard part of `X`.** -/
theorem exists_symmetry_hadamardPartX :
    ∃ s : (Fin 4 → ColourX) ≃ (Fin 4 → ColourX),
      (∀ u v, syncPower lamX hadamardPartX (s u) (s v) = syncPower lamX hadamardPartX u v) ∧
        ∀ x y : ColourX, s (replicaHead 3 x y) = replicaTail 3 x y := by
  obtain ⟨s, hs, hh⟩ := exists_perm_fibres tupleLabel labelMap
    (fun p : ColourX × ColourX => replicaHead 3 p.1 p.2)
    (fun p : ColourX × ColourX => replicaTail 3 p.1 p.2) replicaHead_injective replicaTail_injective
    tupleLabel_tail fun b => labelCount_labelMap b
  exact ⟨s, syncPower_perm s hs, fun x y => hh (x, y)⟩

/-- **Every gadget value of the Hadamard part of `X` is a torsion value**, at every boundary with
terminals possibly repeated: a certificate by a symmetry for the exponents `(1,1,1,3)`. -/
theorem hadamardPartX_torsion {n m : ℕ} (occ : Fin n → Fin m) (hocc : Function.Surjective occ) :
    ∀ T ∈ identifyTerminals occ '' gadgetValues hadamardPartX m, IsTorsionValue T := by
  obtain ⟨s, hfix, hswap⟩ := exists_symmetry_hadamardPartX
  have hlam : DetectsTorsion 4 lamX := by
    rw [lamX_eq]
    exact detectsTorsion_three (by norm_num) (by decide) (by norm_num)
  exact torsion_of_symmetry hlam hadamardPartX s hfix hswap occ hocc

end HadamardPartXCert

end SymPlGH.Paper
