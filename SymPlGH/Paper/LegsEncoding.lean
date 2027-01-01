module

public import SymPlGH.Paper.GadgetsUnitDiagonal
public import SymPlGH.FiniteType.Fans

/-!
# Legs: an injective encoding of values on twin classes (nonbipartite kind)

For a twinned Hadamard matrix and a period `ℓ`, every terminal of a gadget can
be replaced by a group of legs (terminals of degree one): at a terminal of
degree `d` take `1 ≤ j ≤ ℓ` with `j ≡ d` modulo `ℓ`, put `j` new terminals on
the outer face beside it and join each to it by an equality path, with the
conjugate edge at the old terminal, which becomes a neutral inner vertex.
On twin classes this sends the basis vector of the index `a` at the old
terminal to `t (m t)^j` times the `j`-fold tensor power of that basis vector.
These maps are linear, injective, and depend only on the degrees modulo `ℓ`;
their composite over the terminals is the encoding.

* `TwinnedHadamard.realisedAt_fan`: one terminal replaced by `r + 1` legs,
  the legs appended after the other terminals;
* `TwinnedHadamard.exists_legs_encoding`: for every number `n` of terminals
  and every choice of their degrees modulo `ℓ` there are `w ≤ ℓ n` and an
  injective linear map `Φ` from functions of `n` indices to functions of `w`
  indices, such that every gadget with such terminals has a gadget with `w`
  legs whose value on twin classes is `Φ` of its value on twin classes.

The planar constructions are those of the library (`degTensors_fan`), applied
to the matrix with scalar one, on which a gadget value is the value on twin
classes times the phases of the terminals.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped BigOperators Classical

namespace TwinnedHadamard

variable {q : ℕ} {M : Fin q → Fin q → Qbar} (T : TwinnedHadamard M)

/-! ### The matrix with scalar one -/

/-- The twinned Hadamard matrix with the same factor, classes and phases as
`T`, and scalar one. -/
def unitMatrix : Fin q → Fin q → Qbar :=
  fun x y => T.phase x * T.phase y * T.core (T.twinClass x) (T.twinClass y)

/-- The presentation of `unitMatrix` with scalar one. -/
def unitScale : TwinnedHadamard T.unitMatrix where
  order := T.order
  order_pos := T.order_pos
  core := T.core
  core_hadamard := T.core_hadamard
  core_symmetric := T.core_symmetric
  twinClass := T.twinClass
  twinSize := T.twinSize
  twinSize_pos := T.twinSize_pos
  twinClass_card := T.twinClass_card
  scale := 1
  scale_ne_zero := one_ne_zero
  phase := T.phase
  phase_root := T.phase_root
  entry := fun x y => by simp [unitMatrix]

theorem unitScale_classValue {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) : T.unitScale.classValue G = T.classValue G := rfl

variable {T}

theorem IsPeriod.unitScale {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) : T.unitScale.IsPeriod ℓ where
  pos := hℓ.pos
  even := hℓ.even
  phase_pow := hℓ.phase_pow
  core_pow := hℓ.core_pow

variable (T)

/-- On the matrix with scalar one a gadget value is the phases of the
terminals to their degrees times the value on twin classes. -/
theorem gadgetValue_unitMatrix {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) (x : Fin n → Fin q) :
    gadgetValue (Matrix.of T.unitMatrix) G x =
      (∏ i, T.phase (x i) ^ vertexDegree G (.inl i)) * T.classValue G (T.twinClass ∘ x) := by
  rw [T.unitScale.gadgetValue_eq_classValue G x]
  simp only [unitScale, one_pow, one_mul]
  rfl

/-! ### Realised values: casts -/

variable {T}

theorem RealisedAt.congr {n : ℕ} {deg deg' : Fin n → ℕ} {z z' : (Fin n → Fin T.order) → Qbar}
    (h : T.RealisedAt n deg z) (hd : deg = deg') (hz : z = z') : T.RealisedAt n deg' z' := by
  subst hd hz; exact h

theorem RealisedAt.cast {n n' : ℕ} {deg : Fin n → ℕ} {z : (Fin n → Fin T.order) → Qbar}
    (h : T.RealisedAt n deg z) (e : n = n') :
    T.RealisedAt n' (deg ∘ Fin.cast e.symm) (fun x => z (x ∘ Fin.cast e)) := by
  subst e; exact h

/-- The linear map of a reindexing of the terminals. -/
def castMap (A : Type) {n n' : ℕ} (e : n = n') :
    ((Fin n → A) → Qbar) →ₗ[Qbar] ((Fin n' → A) → Qbar) :=
  LinearMap.funLeft Qbar Qbar (fun x : Fin n' → A => x ∘ Fin.cast e)

theorem castMap_apply (A : Type) {n n' : ℕ} (e : n = n') (z : (Fin n → A) → Qbar) :
    castMap A e z = fun x => z (x ∘ Fin.cast e) := rfl

theorem castMap_injective (A : Type) {n n' : ℕ} (e : n = n') :
    Function.Injective (castMap A e) := by
  subst e
  intro z z' h
  exact h

/-! ### One terminal replaced by legs -/

/-- The class identity of one fan: the value with `r + 1` legs at the first
terminal, read at indices `β`. -/
def fanValue (T : TwinnedHadamard M) (n r : ℕ) (z : (Fin (n + 1) → Fin T.order) → Qbar)
    (β : Fin (n + r + 1) → Fin T.order) : Qbar :=
  T.twinSize * ((T.order : Qbar) * T.twinSize) ^ (r + 1) *
    ∑ a, (∏ l : Fin (r + 1), if β ⟨n + l, by omega⟩ = a then (1 : Qbar) else 0) *
      z (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩)

/-- The value of the equality path on the matrix with scalar one. -/
theorem pathT_unitMatrix {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (y X : Fin q) :
    pathT (Matrix.of T.unitMatrix) ℓ y X =
      (if T.twinClass y = T.twinClass X then (1 : Qbar) else 0) *
        ((T.order : Qbar) * T.twinSize * T.phase y * (T.phase X)⁻¹) := by
  have h := hℓ.unitScale.gadgetValue_equalityPath ![y, X]
  rw [gadgetValue_equalityPath_eq_sum] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  unfold pathT
  rw [h]
  simp only [unitScale, one_pow, one_mul]
  split_ifs <;> simp

/-- **One terminal replaced by legs.** If a value on twin classes is realised
by a gadget whose first terminal has degree `D 0 ≡ r + 1` modulo the period,
then `fanValue` of it is realised by a gadget with the other terminals in
their order followed by `r + 1` legs. -/
theorem realisedAt_fan {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) {n : ℕ} {D : Fin (n + 1) → ℕ}
    {z : (Fin (n + 1) → Fin T.order) → Qbar} (hz : T.RealisedAt (n + 1) D z) (r : ℕ)
    (hr : (r + 1) % ℓ = D 0 % ℓ) :
    T.RealisedAt (n + r + 1) (fun i => if hi : (i : ℕ) < n then D ⟨i + 1, by omega⟩ else 1)
      (fanValue T n r z) := by
  obtain ⟨V, E, _, _, G, ⟨dr⟩, hdeg, rfl⟩ := hz
  have hf : boundaryGraphValue (toLibGraph G) (fun _ => Matrix.of T.unitMatrix) (fun _ => 1) ∈
      degTensors (Matrix.of T.unitMatrix) (n + 1) D :=
    ⟨V, E, inferInstance, inferInstance, toLibGraph G, ⟨dr.toOrdered⟩, hdeg, rfl⟩
  obtain ⟨V', E', _, _, G₂, ⟨dr₂⟩, hdeg₂, hs⟩ := degTensors_fan ℓ hf r
  refine ⟨V', E', inferInstance, inferInstance, ofLibGraph G₂, ⟨TerminalDrawing.ofOrdered dr₂⟩,
    hdeg₂, ?_⟩
  funext β
  -- colours with the prescribed classes
  choose rep hrep using T.twinClass_surjective
  set p : Fin (n + r + 1) → Fin q := fun i => rep (β i) with hp
  have hcl : T.twinClass ∘ p = β := funext fun i => hrep _
  have hs' := congrFun hs p
  have eG : boundaryGraphValue (toLibGraph G) (fun _ => Matrix.of T.unitMatrix) (fun _ => 1) =
      gadgetValue (Matrix.of T.unitMatrix) G := (gadgetValue_ofLibGraph _ (toLibGraph G)).symm
  rw [eG, ← gadgetValue_ofLibGraph, T.gadgetValue_unitMatrix (ofLibGraph G₂), hcl] at hs'
  -- the phase product at the new terminals
  set P : Qbar := ∏ i, T.phase (p i) ^ vertexDegree (ofLibGraph G₂) (.inl i) with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (T.phase_ne_zero _)
  have hPsplit : P = (∏ i : Fin n, T.phase (p ⟨i, by omega⟩) ^ D i.succ) *
      ∏ l : Fin (r + 1), T.phase (p ⟨n + l, by omega⟩) := by
    rw [hP]
    change ∏ i : Fin (n + (r + 1)), _ = _
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [vertexDegree_ofLibGraph, hdeg₂]
      have : ((Fin.castAdd (r + 1) i : Fin (n + (r + 1))) : ℕ) < n := by simp
      simp only [Fin.val_castAdd, i.isLt, dite_true]
      rfl
    · refine Finset.prod_congr rfl fun l _ => ?_
      rw [vertexDegree_ofLibGraph, hdeg₂]
      have : ¬ ((Fin.natAdd n l : Fin (n + (r + 1))) : ℕ) < n := by simp
      simp only [this, dite_false, pow_one]
      rfl
  -- each term of the fan sum
  have hterm : ∀ X : Fin q,
      gadgetValue (Matrix.of T.unitMatrix) G (Fin.cons X fun i : Fin n => p ⟨i, by omega⟩) *
        ∏ l : Fin (r + 1), pathT (Matrix.of T.unitMatrix) ℓ (p ⟨n + l, by omega⟩) X =
      P * (((T.order : Qbar) * T.twinSize) ^ (r + 1) *
        ((∏ l : Fin (r + 1), if β ⟨n + l, by omega⟩ = T.twinClass X then (1 : Qbar) else 0) *
          T.classValue G (Fin.cons (T.twinClass X) fun i : Fin n => β ⟨i, by omega⟩))) := by
    intro X
    have hcons : T.twinClass ∘ (Fin.cons X fun i : Fin n => p ⟨i, by omega⟩) =
        Fin.cons (T.twinClass X) fun i : Fin n => β ⟨i, by omega⟩ := by
      funext i
      refine Fin.cases rfl (fun k => ?_) i
      simp [hrep, p]
    have hpcl : ∀ i, T.twinClass (p i) = β i := fun i => hrep _
    rw [T.gadgetValue_unitMatrix, Fin.prod_univ_succ (n := n), hcons]
    simp only [Fin.cons_zero, Fin.cons_succ, pathT_unitMatrix hℓ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hdeg, hpcl, hPsplit]
    have hph : T.phase X ^ D 0 * (T.phase X)⁻¹ ^ (r + 1) = 1 := by
      rw [inv_pow, hℓ.phase_pow_mod X (D 0), hℓ.phase_pow_mod X (r + 1), hr]
      exact mul_inv_cancel₀ (pow_ne_zero _ (T.phase_ne_zero X))
    linear_combination ((T.order : Qbar) ^ (r + 1) * (T.twinSize : Qbar) ^ (r + 1) *
      (∏ i : Fin n, T.phase (p ⟨i, by omega⟩) ^ D i.succ) *
      (∏ l : Fin (r + 1), T.phase (p ⟨n + l, by omega⟩)) *
      (∏ l : Fin (r + 1), if β ⟨n + l, by omega⟩ = T.twinClass X then (1 : Qbar) else 0) *
      T.classValue G (Fin.cons (T.twinClass X) fun i : Fin n => β ⟨i, by omega⟩)) * hph
  have hsum := Finset.sum_congr rfl fun X (_ : X ∈ Finset.univ) => hterm X
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [T.sum_comp_twinClass (fun a => (∏ l : Fin (r + 1), if β ⟨n + l, by omega⟩ = a then
    (1 : Qbar) else 0) * T.classValue G (Fin.cons a fun i : Fin n => β ⟨i, by omega⟩))] at hsum
  have key : P * fanValue T n r (T.classValue G) β = P * T.classValue (ofLibGraph G₂) β := by
    rw [← hs', hsum]
    unfold fanValue
    ring
  exact mul_left_cancel₀ hP0 key

/-! ### The fan map is linear and injective -/

/-- `fanValue` as a linear map. -/
def fanMap (T : TwinnedHadamard M) (n r : ℕ) :
    ((Fin (n + 1) → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin (n + r + 1) → Fin T.order) → Qbar) where
  toFun := fanValue T n r
  map_add' z z' := by
    funext β
    simp only [fanValue, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext β
    simp only [fanValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring

theorem fanMap_apply (n r : ℕ) (z : (Fin (n + 1) → Fin T.order) → Qbar) :
    fanMap T n r z = fanValue T n r z := rfl

theorem fanMap_injective (n r : ℕ) : Function.Injective (fanMap T n r) := by
  intro z z' h
  funext x
  let β : Fin (n + r + 1) → Fin T.order := fun i =>
    if hi : (i : ℕ) < n then x (Fin.succ ⟨i, hi⟩) else x 0
  have hx : (Fin.cons (x 0) fun i : Fin n => β ⟨i, by omega⟩ : Fin (n + 1) → Fin T.order) = x := by
    funext i
    refine Fin.cases rfl (fun k => ?_) i
    first | (simp [β]; done) | (simp [β]; rfl)
  have eval : ∀ w : (Fin (n + 1) → Fin T.order) → Qbar, fanMap T n r w β =
      T.twinSize * ((T.order : Qbar) * T.twinSize) ^ (r + 1) * w x := by
    intro w
    have hb : ∀ l : Fin (r + 1), β ⟨n + l, by omega⟩ = x 0 := fun l => by simp [β]
    rw [fanMap_apply, fanValue, Finset.sum_eq_single (x 0)]
    · simp only [hb, ite_true, Finset.prod_const_one, one_mul, hx]
    · intro a _ ha
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (r + 1)))
        (by rw [hb, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm ha))]), zero_mul]
    · simp
  have h1 := congrFun h β
  rw [eval, eval] at h1
  have hk : (T.twinSize : Qbar) * ((T.order : Qbar) * T.twinSize) ^ (r + 1) ≠ 0 := by
    have ht : (T.twinSize : Qbar) ≠ 0 := by exact_mod_cast T.twinSize_pos.ne'
    have hm : (T.order : Qbar) ≠ 0 := by exact_mod_cast T.order_pos.ne'
    exact mul_ne_zero ht (pow_ne_zero _ (mul_ne_zero hm ht))
  exact mul_left_cancel₀ hk h1

/-! ### All terminals replaced by legs -/

/-- **The encoding recursion**: the first `a` terminals, of degrees congruent
to `dOld` modulo the period, are replaced by legs; the last `b` terminals are
legs already. -/
theorem legs_aux {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) : ∀ (a b : ℕ) (dOld : Fin a → ℕ),
    ∃ w ≤ ℓ * a, ∃ Φ : ((Fin (a + b) → Fin T.order) → Qbar) →ₗ[Qbar]
      ((Fin (b + w) → Fin T.order) → Qbar), Function.Injective Φ ∧
      ∀ dd : Fin a → ℕ, (∀ i, dd i % ℓ = dOld i % ℓ) →
        ∀ z, T.RealisedAt (a + b) (Fin.append dd fun _ => 1) z →
          T.RealisedAt (b + w) (fun _ => 1) (Φ z)
  | 0, b, _ => by
    refine ⟨0, by simp, castMap (Fin T.order) (by omega : 0 + b = b + 0),
      castMap_injective _ _, fun dd _ z hz => ?_⟩
    refine (hz.cast (by omega : 0 + b = b + 0)).congr ?_ rfl
    funext i
    simp only [Function.comp_apply]
    rw [append_apply_val]
    simp
  | a + 1, b, dOld => by
    have hp := hℓ.pos
    set r0 : ℕ := (dOld 0 + ℓ - 1) % ℓ with hr0
    have hres : (r0 + 1) % ℓ = dOld 0 % ℓ := by
      rw [hr0, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : dOld 0 + ℓ - 1 + 1 = dOld 0 + ℓ := by omega
      rw [this, Nat.add_mod_right]
    obtain ⟨w', hw', Φ', hΦ', hreal⟩ := legs_aux hℓ a (b + (r0 + 1)) (fun i => dOld i.succ)
    have e1 : a + 1 + b = a + b + 1 := by omega
    have e2 : a + b + r0 + 1 = a + (b + (r0 + 1)) := by omega
    have e3 : b + (r0 + 1) + w' = b + (r0 + 1 + w') := by omega
    refine ⟨r0 + 1 + w', ?_, (castMap (Fin T.order) e3).comp (Φ'.comp
      ((castMap (Fin T.order) e2).comp ((fanMap T (a + b) r0).comp (castMap (Fin T.order) e1)))),
      ?_, ?_⟩
    · have : r0 < ℓ := Nat.mod_lt _ hp
      rw [Nat.mul_succ]; omega
    · exact (castMap_injective _ e3).comp (hΦ'.comp ((castMap_injective _ e2).comp
        ((fanMap_injective (a + b) r0).comp (castMap_injective _ e1))))
    · intro dd hdd z hz
      have h1 := hz.cast e1
      have hD0 : ((Fin.append dd fun _ : Fin b => 1) ∘ Fin.cast e1.symm) 0 = dd 0 := by
        simp only [Function.comp_apply]
        have : (Fin.cast e1.symm (0 : Fin (a + b + 1))) = Fin.castAdd b (0 : Fin (a + 1)) := by
          ext; simp
        rw [this, Fin.append_left]
      have h2 := realisedAt_fan hℓ h1 r0 (by rw [hD0, hres, hdd 0])
      have h3 := (h2.cast e2).congr (deg' := Fin.append (fun i : Fin a => dd i.succ)
        (fun _ : Fin (b + (r0 + 1)) => 1)) ?deg rfl
      case deg =>
        funext j
        simp only [Function.comp_apply, Fin.val_cast]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · rw [Fin.append_left]
          have hi : ((Fin.cast e2.symm (Fin.castAdd (b + (r0 + 1)) i) : Fin _) : ℕ) < a + b := by
            simp; omega
          simp only [Fin.val_cast, Fin.val_castAdd] at hi ⊢
          simp only [hi, ↓reduceDIte]
          have : (Fin.cast e1.symm ⟨(i : ℕ) + 1, by omega⟩ : Fin (a + 1 + b)) =
              Fin.castAdd b i.succ := by ext; simp
          simp only [this, Fin.append_left]
        · rw [Fin.append_right]
          simp only [Fin.val_natAdd]
          by_cases hi : a + (i : ℕ) < a + b
          · simp only [hi, ↓reduceDIte]
            have : (Fin.cast e1.symm ⟨a + (i : ℕ) + 1, by omega⟩ : Fin (a + 1 + b)) =
                Fin.natAdd (a + 1) ⟨i, by omega⟩ := by ext; simp; omega
            simp only [this, Fin.append_right]
          · simp only [hi, ↓reduceDIte]
      have h4 := hreal (fun i => dd i.succ) (fun i => hdd i.succ) _ h3
      exact (h4.cast e3).congr rfl rfl

/-- **Legs** (nonbipartite kind). Let `ℓ` be a period of the choice. For every
number `n` of terminals and every choice `d` of their degrees modulo `ℓ`, there
are a number `w ≤ ℓ n` and an injective linear map `Φ`, from the functions of
`n` indices to the functions of `w` indices, such that every plane gadget with
`n` terminals of degrees congruent to `d` modulo `ℓ` has a plane gadget with
`w` legs (terminals of degree one) whose value on twin classes is `Φ` of its
value on twin classes. -/
theorem exists_legs_encoding {ℓ : ℕ} (hℓ : T.IsPeriod ℓ) (n : ℕ) (d : Fin n → ℕ) :
    ∃ w ≤ ℓ * n, ∃ Φ : ((Fin n → Fin T.order) → Qbar) →ₗ[Qbar] ((Fin w → Fin T.order) → Qbar),
      Function.Injective Φ ∧
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E),
        Nonempty (TerminalDrawing G) → (∀ i, vertexDegree G (.inl i) ≡ d i [MOD ℓ]) →
        ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (G' : MultiGraph (Fin w ⊕ V') E'),
          Nonempty (TerminalDrawing G') ∧ (∀ i, vertexDegree G' (.inl i) = 1) ∧
            T.classValue G' = Φ (T.classValue G) := by
  obtain ⟨w, hw, Φ, hΦ, hreal⟩ := legs_aux hℓ n 0 d
  have e0 : n = n + 0 := rfl
  have e1 : 0 + w = w := by omega
  refine ⟨w, hw, (castMap (Fin T.order) e1).comp Φ, (castMap_injective _ e1).comp hΦ, ?_⟩
  intro V E _ _ G hG hdeg
  have hz : T.RealisedAt (n + 0) (Fin.append (fun i => vertexDegree G (.inl i)) fun _ => 1)
      (T.classValue G) := by
    refine ⟨V, E, inferInstance, inferInstance, G, hG, fun i => ?_, rfl⟩
    rw [append_apply_val]
    simp
  obtain ⟨V', E', _, _, G', hG', hdeg', hval⟩ := (hreal _ (fun i => hdeg i) _ hz).cast e1
  exact ⟨V', E', inferInstance, inferInstance, G', hG', fun i => hdeg' i, hval.symm⟩

end TwinnedHadamard

end SymPlGH.Paper
