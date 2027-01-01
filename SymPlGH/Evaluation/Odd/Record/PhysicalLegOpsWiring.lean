module

public import SymPlGH.Evaluation.Odd.Record.PhysicalLegOps

/-!
# The top wiring from the code-line operations

See Lemma 17.24. The top wiring of a
block (`WireReach`) is carried back along a diagram whose opening factors through a literal map of the leg values,
when the reduction is the reduction of the target composed with that map (`wireReach_pre`).

Every reduction identifying legs of one sort only is reached from the four code-line operations
(`topWiring_of_legOps`): the block is rebracketed to the top block of its sorts; then, by induction on the number
of legs, two legs reading the same leg or summed variable are exchanged to the last two places and merged by the
COPY product, a leg reading a summed variable alone is exchanged to the last place and summed by the counit
(the count gains the factor `q`), and when every leg reads its own family leg the identity diagram is the wiring,
with constant `q ^ vars`. The kernel of the composite is the composite of the elementary kernels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)

/-- **The top wiring of one block for one reduction** (the conclusion of `TopWiring`). -/
def WireReach {P n : ℕ} (β : PF.Block P) (ρ : LegReduction P n) : Prop :=
  ∃ (n' : ℕ) (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n)
    (W : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top τ'))) (c : ℂ),
    Function.Injective pos ∧
    (∀ (u : Fin n → Fin q) (x : PF.Typed (PF.blockSort β)),
      (¬ ∀ j, u (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j)) → ρ.count u x.1 = 0) ∧
    (∀ (u : Fin n → Fin q) (h : ∀ j, u (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j)) (i i' : R.Reg)
      (x : PF.Typed (PF.blockSort β)),
      (if i = i' then ρ.count u x.1 else 0) =
        c * (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) (i, ⟨fun j => u (pos j), h⟩) (i', x)) ∧
    (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W *
        ((PF.blockOpen β)ᴴ * PF.blockOpen β) =
      (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W

/-- Leg values of a top block are leg values of its sorts. -/
theorem PhysicalFrame.mem_top_iff {p : ℕ} {τ : Fin p → PF.LegSort} {x : Fin p → Fin q} :
    (∀ l, x l ∈ PF.legSet (PF.blockSort (PF.top τ) l)) ↔ ∀ l, x l ∈ PF.legSet (τ l) := by
  rw [PF.blockSort_top]

variable {PF}

/-- **The top wiring carried back along a factorizing diagram.** -/
theorem wireReach_pre {P P' n : ℕ} {β : PF.Block P} {β' : PF.Block P'} {ρ : LegReduction P n}
    {ρ' : LegReduction P' n} (F : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord β'))
    (f : (Fin P' → Fin q) → (Fin P → Fin q) → ℂ) (d : ℂ)
    (hF : PF.blockOpen β' * PF.B.read' F =
      PF.legKernel (PF.blockSort β') (PF.blockSort β) f * PF.blockOpen β)
    (hcount : ∀ (u : Fin n → Fin q) (x : PF.Typed (PF.blockSort β)),
      ρ.count u x.1 = d * ∑ y : PF.Typed (PF.blockSort β'), ρ'.count u y.1 * f y.1 x.1)
    (h : WireReach PF β' ρ') : WireReach PF β ρ := by
  obtain ⟨n', τ', pos, W, c, hinj, hz, hc, hr⟩ := h
  obtain ⟨hK, hFr⟩ := opening_factor (PF.blockOpen_coiso β) hF
  have hW : PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β')ᴴ * PF.blockOpen β') =
      PF.blockOpen (PF.top τ') * PF.B.read' W := by
    have := congrArg (PF.blockOpen (PF.top τ') * ·) hr
    simp only [← Matrix.mul_assoc, PF.blockOpen_coiso, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc] using this
  refine ⟨n', τ', pos, .comp F W, d * c, hinj, ?_, ?_, ?_⟩
  · intro u x hu
    rw [hcount u x]
    simp [hz u _ hu]
  · intro u hu i i' x
    have hAK : PF.blockOpen (PF.top τ') * PF.B.read' (.comp F W) * (PF.blockOpen β)ᴴ =
        (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β')ᴴ) *
          PF.legKernel (PF.blockSort β') (PF.blockSort β) f := by
      rw [← hK]
      calc PF.blockOpen (PF.top τ') * PF.B.read' (.comp F W) * (PF.blockOpen β)ᴴ
          = PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β')ᴴ * PF.blockOpen β') *
              PF.B.read' F * (PF.blockOpen β)ᴴ := by
            rw [hW]
            simp only [Alphabet.read', Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hAK, Matrix.mul_apply, Fintype.sum_prod_type, hcount u x, Finset.sum_comm]
    set A := PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β')ᴴ with hA
    have inner : ∀ y : PF.Typed (PF.blockSort β'), (∑ i'' : R.Reg,
        A (i, (⟨fun j => u (pos j), hu⟩ : PF.Typed (PF.blockSort (PF.top τ')))) (i'', y) *
          PF.legKernel (PF.blockSort β') (PF.blockSort β) f (i'', y) (i', x) : ℂ) =
        A (i, (⟨fun j => u (pos j), hu⟩ : PF.Typed (PF.blockSort (PF.top τ')))) (i', y) * f y.1 x.1 := by
      intro y
      simp only [PhysicalFrame.legKernel, Matrix.of_apply]
      rw [Finset.sum_eq_single i' (fun i'' _ hi'' => by simp [hi'']) (by simp)]
      simp
    simp only [inner]
    have hcy : ∀ y : PF.Typed (PF.blockSort β'),
        c * A (i, (⟨fun j => u (pos j), hu⟩ : PF.Typed (PF.blockSort (PF.top τ')))) (i', y) =
        if i = i' then ρ'.count u y.1 else 0 := fun y => (hc u hu i i' y).symm
    calc (if i = i' then d * ∑ y : PF.Typed (PF.blockSort β'), ρ'.count u y.1 * f y.1 x.1 else 0)
        = d * ∑ y : PF.Typed (PF.blockSort β'), (if i = i' then ρ'.count u y.1 else 0) * f y.1 x.1 := by
          split_ifs <;> simp
      _ = d * ∑ y : PF.Typed (PF.blockSort β'),
            c * (A (i, (⟨fun j => u (pos j), hu⟩ : PF.Typed (PF.blockSort (PF.top τ')))) (i', y) * f y.1 x.1) := by
          refine congrArg (d * ·) (Finset.sum_congr rfl fun (y : PF.Typed (PF.blockSort β')) _ => ?_)
          rw [← mul_assoc, hcy y]
      _ = d * c * ∑ y : PF.Typed (PF.blockSort β'),
            A (i, (⟨fun j => u (pos j), hu⟩ : PF.Typed (PF.blockSort (PF.top τ')))) (i', y) * f y.1 x.1 := by
          simp only [Finset.mul_sum, mul_assoc]
  · calc (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' (.comp F W) *
          ((PF.blockOpen β)ᴴ * PF.blockOpen β)
        = (PF.blockOpen (PF.top τ'))ᴴ * (PF.blockOpen (PF.top τ') * PF.B.read' W *
            ((PF.blockOpen β')ᴴ * PF.blockOpen β')) * PF.B.read' F * ((PF.blockOpen β)ᴴ * PF.blockOpen β) := by
          rw [hW]
          simp only [Alphabet.read', Matrix.mul_assoc]
      _ = (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W *
            ((PF.blockOpen β')ᴴ * PF.blockOpen β' * PF.B.read' F * ((PF.blockOpen β)ᴴ * PF.blockOpen β)) := by
          simp only [Matrix.mul_assoc]
      _ = (PF.blockOpen (PF.top τ'))ᴴ * PF.blockOpen (PF.top τ') * PF.B.read' W *
            ((PF.blockOpen β')ᴴ * PF.blockOpen β' * PF.B.read' F) := by rw [hFr]
      _ = (PF.blockOpen (PF.top τ'))ᴴ * (PF.blockOpen (PF.top τ') * PF.B.read' W *
            ((PF.blockOpen β')ᴴ * PF.blockOpen β')) * PF.B.read' F := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hW]
          simp only [Alphabet.read', Matrix.mul_assoc]

/-- The reduction composed with a map of the physical legs. -/
def LegReduction.comp {P P' n : ℕ} (ρ : LegReduction P n) (g : Fin P' → Fin P) : LegReduction P' n :=
  ⟨ρ.vars, ρ.read ∘ g⟩

/-- A sorted leg reduction stays sorted after composing with a reindexing. -/
theorem LegReduction.Sorted.comp {P P' n : ℕ} {S : Type} {ρ : LegReduction P n} {τ : Fin P → S}
    (h : ρ.Sorted τ) (g : Fin P' → Fin P) : (ρ.comp g).Sorted (τ ∘ g) :=
  fun i i' e => h (g i) (g i') e

/-- **A swap of two legs**. -/
theorem wireReach_swap (ops : TopLegOps PF) {P n : ℕ} (τ : Fin P → PF.LegSort) (ρ : LegReduction P n)
    (i j : Fin P) (h : WireReach PF (PF.top (τ ∘ Equiv.swap i j)) (ρ.comp (Equiv.swap i j))) :
    WireReach PF (PF.top τ) ρ := by
  obtain ⟨F, hF⟩ := ops.swap τ i j
  refine wireReach_pre F _ 1 hF (fun u x => ?_) h
  rw [one_mul]
  have hy : ∀ l, x.1 (Equiv.swap i j l) ∈ PF.legSet (PF.blockSort (PF.top (τ ∘ Equiv.swap i j)) l) :=
    PF.mem_top_iff.mpr fun l => PF.mem_top_iff.mp x.2 (Equiv.swap i j l)
  rw [Finset.sum_eq_single ⟨x.1 ∘ Equiv.swap i j, hy⟩ (fun y _ hy' => by
    rw [ite_eq_right_iff.mpr (fun e => absurd (Subtype.ext e) hy'), mul_zero]) (by simp)]
  simp only [ite_true, mul_one, LegReduction.count, LegReduction.comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply propext
  constructor
  · intro e
    funext l
    have := congrFun e (Equiv.swap i j l)
    simpa using this
  · intro e
    funext l
    have := congrFun e (Equiv.swap i j l)
    simpa using this

/-- **The rebracketing of a block.** -/
theorem wireReach_rebracket (ops : TopLegOps PF) {P n : ℕ} (β : PF.Block P) (ρ : LegReduction P n)
    (h : WireReach PF (PF.top (PF.blockSort β)) ρ) : WireReach PF β ρ := by
  obtain ⟨F, hF⟩ := ops.rebracket β
  refine wireReach_pre F _ 1 hF (fun u x => ?_) h
  rw [one_mul]
  have hy : ∀ l, x.1 l ∈ PF.legSet (PF.blockSort (PF.top (PF.blockSort β)) l) := by
    intro l
    rw [PF.blockSort_top]
    exact x.2 l
  rw [Finset.sum_eq_single ⟨x.1, hy⟩ (fun y _ hy' => by
    rw [ite_eq_right_iff.mpr (fun e => absurd (Subtype.ext e) hy'), mul_zero]) (by simp)]
  simp

/-- **The counit of the last leg**, which alone reads a summed variable. -/
theorem wireReach_counit (ops : TopLegOps PF) {P n : ℕ} (τ : Fin (P + 1) → PF.LegSort)
    (ρ : LegReduction (P + 1) n) (k : Fin ρ.vars) (hk : ρ.read (Fin.last P) = .inr k)
    (halone : ∀ i : Fin P, ρ.read (Fin.castSucc i) ≠ .inr k)
    (h : WireReach PF (PF.top (Fin.init τ)) (ρ.comp Fin.castSucc)) : WireReach PF (PF.top τ) ρ := by
  obtain ⟨F, hF⟩ := ops.counit τ
  refine wireReach_pre F _ ((q : ℂ)⁻¹) hF (fun u x => ?_) h
  have hy : ∀ l, Fin.init x.1 l ∈ PF.legSet (PF.blockSort (PF.top (Fin.init τ)) l) :=
    PF.mem_top_iff.mpr fun l => PF.mem_top_iff.mp x.2 (Fin.castSucc l)
  rw [Finset.sum_eq_single ⟨Fin.init x.1, hy⟩ (fun y _ hy' => by
    rw [ite_eq_right_iff.mpr (fun e => absurd (Subtype.ext e) hy'), mul_zero]) (by simp)]
  simp only [ite_true, mul_one]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (fun e => (e ▸ x.1 (Fin.last P)).elim0)
  have key : ∀ (v : Fin ρ.vars → Fin q) (a : Fin q) (l : Fin P),
      Sum.elim u (Function.update v k a) (ρ.read (Fin.castSucc l)) =
        Sum.elim u v (ρ.read (Fin.castSucc l)) := by
    intro v a l
    rcases h : ρ.read (Fin.castSucc l) with j | j
    · rfl
    · have : j ≠ k := fun e => halone l (by rw [h, e])
      simp [Function.update_of_ne this]
  have fiber : ∀ a b : Fin q, ∑ v : Fin ρ.vars → Fin q,
      (if Fin.init x.1 = (fun l => Sum.elim u v (ρ.read (Fin.castSucc l))) ∧ v k = a then (1 : ℂ) else 0) =
      ∑ v : Fin ρ.vars → Fin q,
      (if Fin.init x.1 = (fun l => Sum.elim u v (ρ.read (Fin.castSucc l))) ∧ v k = b then (1 : ℂ) else 0) := by
    intro a b
    let σ : (Fin ρ.vars → Fin q) ≃ (Fin ρ.vars → Fin q) :=
      ⟨fun v => Function.update v k (Equiv.swap a b (v k)), fun v => Function.update v k (Equiv.swap a b (v k)),
        fun v => by simp, fun v => by simp⟩
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [σ, Equiv.coe_fn_mk, key, Function.update_self, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_left]
  have hsplit : (ρ.comp Fin.castSucc).count u (Fin.init x.1) = q * ρ.count u x.1 := by
    have e1 : (ρ.comp Fin.castSucc).count u (Fin.init x.1) = ∑ a : Fin q, ∑ v : Fin ρ.vars → Fin q,
        (if Fin.init x.1 = (fun l => Sum.elim u v (ρ.read (Fin.castSucc l))) ∧ v k = a then (1 : ℂ) else 0) := by
      unfold LegReduction.count LegReduction.comp
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (v k) (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      simp [Function.comp_def]
    have e2 : ρ.count u x.1 = ∑ v : Fin ρ.vars → Fin q,
        (if Fin.init x.1 = (fun l => Sum.elim u v (ρ.read (Fin.castSucc l))) ∧ v k = x.1 (Fin.last P)
          then (1 : ℂ) else 0) := by
      unfold LegReduction.count
      refine Finset.sum_congr rfl fun v _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      apply propext
      constructor
      · intro e
        refine ⟨funext fun l => congrFun e (Fin.castSucc l), ?_⟩
        have := congrFun e (Fin.last P)
        rw [hk] at this
        exact this.symm
      · rintro ⟨e1, e2⟩
        funext l
        refine Fin.lastCases ?_ (fun l' => ?_) l
        · rw [hk]
          exact e2.symm
        · exact congrFun e1 l'
    rw [e1, e2]
    simp only [fiber _ (x.1 (Fin.last P)), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

/-- **The merge of the last two legs**, which read the same leg or summed variable. -/
theorem wireReach_merge (ops : TopLegOps PF) {P n : ℕ} (τ : Fin (P + 1) → PF.LegSort)
    (ρ : LegReduction (P + 2) n) (heq : ρ.read (Fin.last (P + 1)) = ρ.read (Fin.castSucc (Fin.last P)))
    (h : WireReach PF (PF.top τ) (ρ.comp Fin.castSucc)) :
    WireReach PF (PF.top (Fin.snoc τ (τ (Fin.last P)))) ρ := by
  obtain ⟨F, hF⟩ := ops.merge τ
  refine wireReach_pre F _ 1 hF (fun u x => ?_) h
  rw [one_mul]
  have hy : ∀ l, Fin.init x.1 l ∈ PF.legSet (PF.blockSort (PF.top τ) l) :=
    PF.mem_top_iff.mpr fun l => by
      have := PF.mem_top_iff.mp x.2 (Fin.castSucc l)
      simpa [Fin.init] using this
  have hread : ∀ (v : Fin ρ.vars → Fin q), (x.1 = fun l => Sum.elim u v (ρ.read l)) ↔
      (x.1 = Fin.snoc (Fin.init x.1) (Fin.init x.1 (Fin.last P)) ∧
        Fin.init x.1 = fun l => Sum.elim u v ((ρ.comp Fin.castSucc).read l)) := by
    intro v
    constructor
    · intro e
      refine ⟨?_, funext fun l => congrFun e (Fin.castSucc l)⟩
      funext l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp only [Fin.snoc_last, Fin.init]
        rw [congrFun e (Fin.last _), congrFun e (Fin.castSucc (Fin.last P)), heq]
      · simp [Fin.init]
    · rintro ⟨e1, e2⟩
      funext l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · rw [congrFun e1 (Fin.last _), Fin.snoc_last, heq]
        exact congrFun e2 (Fin.last P)
      · rw [congrFun e1 (Fin.castSucc l'), Fin.snoc_castSucc]
        exact congrFun e2 l'
  by_cases hx : x.1 = Fin.snoc (Fin.init x.1) (Fin.init x.1 (Fin.last P))
  · rw [Finset.sum_eq_single ⟨Fin.init x.1, hy⟩ (fun y _ hy' => by
      rw [ite_eq_right_iff.mpr (fun e => absurd (Subtype.ext (by
        show y.1 = Fin.init x.1
        rw [e, Fin.init_snoc])) hy'), mul_zero]) (by simp)]
    rw [ite_eq_left hx, mul_one]
    unfold LegReduction.count
    refine Finset.sum_congr rfl fun v _ => ?_
    exact if_congr ((hread v).trans ⟨fun e => e.2, fun e => ⟨hx, e⟩⟩) rfl rfl
  · rw [Finset.sum_eq_zero (fun y _ => by
      rw [ite_eq_right_iff.mpr (fun e => absurd (by
        have h1 : Fin.init x.1 = y.1 := by rw [e, Fin.init_snoc]
        rw [h1]
        exact e) hx), mul_zero])]
    unfold LegReduction.count
    exact Finset.sum_eq_zero fun v _ => ite_eq_right_iff.mpr fun e => absurd ((hread v).mp e).1 hx

/-- **The top wiring when every leg reads its own family leg.** -/
theorem wireReach_base {P n : ℕ} (τ : Fin P → PF.LegSort) (ρ : LegReduction P n) (pos : Fin P → Fin n)
    (hpos : ∀ i, ρ.read i = .inl (pos i)) (hinj : Function.Injective pos) : WireReach PF (PF.top τ) ρ := by
  have hc : ∀ (u : Fin n → Fin q) (x : Fin P → Fin q),
      ρ.count u x = if x = (fun j => u (pos j)) then (q : ℂ) ^ ρ.vars else 0 := by
    intro u x
    unfold LegReduction.count
    simp only [hpos, Sum.elim_inl]
    split_ifs <;> simp [Finset.card_univ]
  refine ⟨P, τ, pos, .id _, (q : ℂ) ^ ρ.vars, hinj, ?_, ?_, ?_⟩
  · intro u x hu
    rw [hc, ite_eq_right_iff]
    intro e
    exact absurd (fun j => by
      have := x.2 j
      rw [e] at this
      exact this) hu
  · intro u h i i' x
    simp only [Alphabet.read', Matrix.mul_one, PF.blockOpen_coiso, Matrix.one_apply, Prod.mk.injEq, hc]
    by_cases hii : i = i'
    · by_cases hx : x.1 = fun j => u (pos j)
      · have : (⟨fun j => u (pos j), h⟩ : PF.Typed (PF.blockSort (PF.top τ))) = x := Subtype.ext hx.symm
        simp [hii, hx, this]
      · have : ¬ (⟨fun j => u (pos j), h⟩ : PF.Typed (PF.blockSort (PF.top τ))) = x :=
          fun e => hx (by rw [← e])
        simp [hii, hx, this]
    · simp [hii]
  · simp only [Alphabet.read', Matrix.mul_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (PF.blockOpen (PF.top τ)), PF.blockOpen_coiso, Matrix.one_mul]


/-- **The top wiring of a top block**, by induction on the number of legs: two legs reading the same leg or
summed variable are brought to the end and merged; a leg reading a summed variable alone is brought to the end
and summed; otherwise every leg reads its own family leg. -/
theorem wireReach_top (ops : TopLegOps PF) {n : ℕ} :
    ∀ (P : ℕ) (τ : Fin P → PF.LegSort) (ρ : LegReduction P n), ρ.Sorted τ → WireReach PF (PF.top τ) ρ := by
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro τ ρ hs
  by_cases hA : ∃ i i' : Fin P, i ≠ i' ∧ ρ.read i = ρ.read i'
  · obtain ⟨i, i', hne, hii⟩ := hA
    obtain ⟨P₀, rfl⟩ : ∃ P₀, P = P₀ + 2 := ⟨P - 2, by
      have h1 := i.isLt
      have h2 := i'.isLt
      have h3 : i.val ≠ i'.val := fun e => hne (Fin.ext e)
      omega⟩
    let a : Fin (P₀ + 2) := Fin.last (P₀ + 1)
    let b : Fin (P₀ + 2) := Fin.castSucc (Fin.last P₀)
    have hab : a ≠ b := fun e => by
      have := congrArg Fin.val e
      simp [a, b] at this
    let i₁ := Equiv.swap a i' i
    have hi₁ : i₁ ≠ a := fun e => hne (by
      have := congrArg (Equiv.swap a i') e
      simpa [i₁] using this)
    apply wireReach_swap ops τ ρ a i'
    apply wireReach_swap ops (τ ∘ Equiv.swap a i') (ρ.comp (Equiv.swap a i')) b i₁
    set τ₂ := (τ ∘ Equiv.swap a i') ∘ Equiv.swap b i₁ with hτ₂
    set ρ₂ := (ρ.comp (Equiv.swap a i')).comp (Equiv.swap b i₁) with hρ₂
    have hra : ρ₂.read a = ρ.read i' := by
      simp [ρ₂, LegReduction.comp, Equiv.swap_apply_of_ne_of_ne hab hi₁.symm]
    have hrb : ρ₂.read b = ρ.read i := by
      simp [ρ₂, LegReduction.comp, i₁]
    have hs₂ : ρ₂.Sorted τ₂ := (hs.comp _).comp _
    have hτab : τ₂ a = τ₂ b := hs₂ a b (by rw [hra, hrb, hii])
    have hτ : τ₂ = Fin.snoc (Fin.init τ₂) (Fin.init τ₂ (Fin.last P₀)) := by
      funext l
      refine Fin.lastCases ?_ (fun l' => ?_) l
      · simp only [Fin.snoc_last, Fin.init]
        exact hτab
      · simp [Fin.init]
    rw [hτ]
    exact wireReach_merge ops (Fin.init τ₂) ρ₂ (by rw [show Fin.last (P₀ + 1) = a from rfl, hra, hrb, hii])
      (ih (P₀ + 1) (by omega) _ _ (hs₂.comp Fin.castSucc))
  · by_cases hB : ∃ (i : Fin P) (k : Fin ρ.vars), ρ.read i = .inr k
    · obtain ⟨i, k, hik⟩ := hB
      obtain ⟨P₀, rfl⟩ : ∃ P₀, P = P₀ + 1 := ⟨P - 1, by have := i.isLt; omega⟩
      apply wireReach_swap ops τ ρ (Fin.last P₀) i
      refine wireReach_counit ops _ _ k (by simp [LegReduction.comp, hik]) (fun l e => hA ?_)
        (ih P₀ (by omega) _ _ ?_)
      · refine ⟨Equiv.swap (Fin.last P₀) i (Fin.castSucc l), i, ?_, ?_⟩
        · intro e'
          have := congrArg (Equiv.swap (Fin.last P₀) i) e'
          simp at this
        · simpa [LegReduction.comp, hik] using e
      · exact (hs.comp (Equiv.swap (Fin.last P₀) i)).comp Fin.castSucc
    · have hl : ∀ i, ∃ j, ρ.read i = .inl j := by
        intro i
        rcases h : ρ.read i with j | k
        · exact ⟨j, rfl⟩
        · exact absurd ⟨i, k, h⟩ hB
      choose pos hpos using hl
      refine wireReach_base τ ρ pos hpos fun i i' e => ?_
      by_contra hne
      exact hA ⟨i, i', hne, by rw [hpos, hpos, e]⟩

/-- **The top wiring from the code-line operations** (Lemma 17.24). -/
theorem topWiring_of_legOps (ops : TopLegOps PF) : TopWiring PF := by
  intro P n β ρ hs
  exact wireReach_rebracket ops β ρ (wireReach_top ops P (PF.blockSort β) ρ hs)

end SymPlGH.Evaluation.Odd.Record
