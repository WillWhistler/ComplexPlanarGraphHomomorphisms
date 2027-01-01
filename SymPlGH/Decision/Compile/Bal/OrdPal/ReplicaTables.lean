module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Native
public import SymPlGH.Decision.ReplicaDatum.OrdinaryMixed
public import SymPlGH.Decision.Mixed.Pass
public import SymPlGH.Evaluation.Ordinary.Normal

/-!
# Two-mark tables of a mixed replica of a sheet

Lemma 41.2 (the sum over internal tuples separates into `d` sums and each
embedding preserves sums and products, so in the mixed replica the table is
`R_λ(f)(x_1, …, x_d) = ∏_i σ_{λ_i}(f(x_i))` for `f` over `ℚ(ζ_N)`) and Section 43 (the parity
palette of this lift is exactly the synchronized replica; two physical rows are proportional exactly when their
class tuples agree; all entries of this palette and of the normalized lift belong to `ℚ(ζ_l)`).

* `markedTwo_replica`: at a matrix `M₀` over `ℚ(ζ_N)` with entries in `μ_N`, every two-mark table of the digit product
  of the powers `M₀^{∘λ_t}` is the mixed replica of a two-mark table of `M₀`, read through the coordinates
  (`boundaryGraphValue_digitPowers`, `boundaryGraphValue_pow_twist`).
* `replica_class_factor`: if `c · τ(π X, π Y)` is the mixed replica of a table `g` over `ℚ(ζ_N)` of colour pairs, for
  a surjective class map `π`, then `g` factors through the classes and `τ` is `c⁻¹` times the mixed replica of the
  factor.
* `replica_classTable`: a class table of the replica whose pullback along its class map is a nonzero multiple of
  a two-mark tensor of the replica matrix is, at tuples of classes, `c⁻¹` times the mixed replica of a class table
  over `ℚ(ζ_N)` whose pullback is a two-mark tensor of `M₀` (the class library of the replica, Theorem 43.9).
* `mem_ordNative_of_classTable`: such a class table of a scaled sheet is native (`ordNative`);
  `mem_span_replicaReads_of_smul`: a flat matrix read at the replica tuples as a nonzero multiple of a replica
  of a member of `S` lies in the span of the replica reads of `S`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open PlanarHom SymPlGH SymPlGH.GHStatement SymPlGH.FiniteType SymPlGH.Decision.Replica
open SymPlGH.Decision.Arithmetic SymPlGH.Decision.ReplicaDatum
open scoped BigOperators Classical

/-! ### Two-mark tables of the mixed replica matrix -/

/-- **Every two-mark table of the mixed replica matrix is the mixed replica of a two-mark table over `ℚ(ζ_N)`** (the
same graph and ordered marks): at a matrix `M₀` with entries in `μ_N` and exponents coprime to `N`, the digit-`t`
table is the twist `σ_{λ_t}` of the two-mark table of `M₀`. -/
theorem markedTwo_replica {q Q d N : ℕ} (hN : 0 < N) (e : Fin Q ≃ (Fin d → Fin q)) {lam : Fin d → ℕ}
    (hlam : ∀ t, (lam t).Coprime N) (M₀ : Matrix (Fin q) (Fin q) (cycField N)) (hM₀ : ∀ x y, M₀ x y ^ N = 1)
    {Mr : Matrix (Fin Q) (Fin Q) ℂ} (hMr : ∀ X Y, Mr X Y = ∏ t, ((M₀ (e X t) (e Y t) ^ lam t : cycField N) : ℂ))
    {g : (Fin 2 → Fin Q) → ℂ} (hg : g ∈ orderedBoundaryGraphValues ({Mr} : Set (Matrix (Fin Q) (Fin Q) ℂ)) 2) :
    ∃ g₀ : (Fin 2 → Fin q) → cycField N,
      (fun x => (g₀ x : ℂ)) ∈ orderedBoundaryGraphValues
        ({M₀.map (cycField N).val.toRingHom} : Set (Matrix (Fin q) (Fin q) ℂ)) 2 ∧
      ∀ x : Fin 2 → Fin Q, g x = mixedReplica N lam g₀ fun t i => e (x i) t := by
  obtain ⟨V, E, _, _, G, hD, A, hA, rfl⟩ := hg
  have hAe : A = fun _ => Mr := funext fun e' => hA e'
  subst hAe
  refine ⟨boundaryGraphValue G (fun _ => M₀) (fun _ => 1), ⟨V, E, inferInstance, inferInstance, G, hD,
    fun _ => M₀.map (cycField N).val.toRingHom, fun _ => rfl, ?_⟩, fun x => ?_⟩
  · funext x
    exact (boundaryGraphValue_map G M₀ (cycField N).val.toRingHom x).symm
  · have hMs : ∀ X Y, Mr X Y = ∏ t, (M₀.map (· ^ lam t)).map (cycField N).val.toRingHom (e X t) (e Y t) :=
      fun X Y => hMr X Y
    rw [boundaryGraphValue_digitPowers G e _ hMs x, mixedReplica_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [boundaryGraphValue_map G (M₀.map (· ^ lam t)) (cycField N).val.toRingHom,
      boundaryGraphValue_pow_twist hN (hlam t) G M₀ hM₀]
    rfl

/-! ### Class factorization -/

/-- **A mixed replica class table factors through the classes** (Lemma 41.2 and Section 43): if `c · τ(π ∘ X, π ∘ Y)` is
the mixed replica of a table `g` over `ℚ(ζ_N)` of colour pairs, with `c ≠ 0`, `d > 0` and `π` surjective, then `g`
factors through the classes, and `τ` is `c⁻¹` times the mixed replica of the factor. A live pair of `g`, if any, is
put at every digit but the first, whose twist is injective. -/
theorem replica_class_factor {α β : Type} {π : α → β} (hπ : Function.Surjective π) {N d : ℕ} (hd : 0 < d)
    (lam : Fin d → ℕ) {g : α × α → cycField N} {τ : (Fin d → β) → (Fin d → β) → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ X Y : Fin d → α, c * τ (π ∘ X) (π ∘ Y) = mixedReplica N lam g fun t => (X t, Y t)) :
    ∃ τ₀ : β × β → cycField N, (∀ x y, g (x, y) = τ₀ (π x, π y)) ∧
      ∀ A B : Fin d → β, τ A B = c⁻¹ * mixedReplica N lam τ₀ fun t => (A t, B t) := by
  classical
  -- `g` is constant on pairs of classes
  have hconst : ∀ x y x' y', π x = π x' → π y = π y' → g (x, y) = g (x', y') := by
    by_cases hz : ∀ p, g p = 0
    · intro x y x' y' _ _
      rw [hz, hz]
    obtain ⟨⟨x₀, y₀⟩, h₀⟩ := not_forall.1 hz
    let t₀ : Fin d := ⟨0, hd⟩
    have hsplit : ∀ u v : α, (mixedReplica N lam g fun t =>
        ((fun t => if t = t₀ then u else x₀) t, (fun t => if t = t₀ then v else y₀) t)) =
        ((cycTwist N (lam t₀) (g (u, v)) : cycField N) : ℂ) *
          ∏ t ∈ Finset.univ.erase t₀, ((cycTwist N (lam t) (g (x₀, y₀)) : cycField N) : ℂ) := by
      intro u v
      rw [mixedReplica_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      refine congrArg₂ (· * ·) (by simp) (Finset.prod_congr rfl fun t ht => ?_)
      simp [Finset.ne_of_mem_erase ht]
    have hne : ∏ t ∈ Finset.univ.erase t₀, ((cycTwist N (lam t) (g (x₀, y₀)) : cycField N) : ℂ) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun t _ h0 => h₀ ?_
      have h1 : cycTwist N (lam t) (g (x₀, y₀)) = 0 := Subtype.ext h0
      exact (map_eq_zero_iff (cycTwist N (lam t)) (cycTwist N (lam t)).toRingHom.injective).mp h1
    intro x y x' y' hx hy
    have e1 := h (fun t => if t = t₀ then x else x₀) (fun t => if t = t₀ then y else y₀)
    have e2 := h (fun t => if t = t₀ then x' else x₀) (fun t => if t = t₀ then y' else y₀)
    have hX : (π ∘ fun t => if t = t₀ then x else x₀) = π ∘ fun t => if t = t₀ then x' else x₀ :=
      funext fun t => by simp only [Function.comp_apply]; split_ifs <;> simp [hx]
    have hY : (π ∘ fun t => if t = t₀ then y else y₀) = π ∘ fun t => if t = t₀ then y' else y₀ :=
      funext fun t => by simp only [Function.comp_apply]; split_ifs <;> simp [hy]
    rw [hX, hY, e2, hsplit, hsplit] at e1
    have e3 := mul_right_cancel₀ hne e1
    have e4 : cycTwist N (lam t₀) (g (x', y')) = cycTwist N (lam t₀) (g (x, y)) := Subtype.ext e3
    exact ((cycTwist N (lam t₀)).toRingHom.injective e4).symm
  -- the factor through the classes
  let sec : β → α := Function.surjInv hπ
  have hsec : ∀ b, π (sec b) = b := Function.surjInv_eq hπ
  refine ⟨fun p => g (sec p.1, sec p.2), fun x y => ?_, fun A B => ?_⟩
  · exact hconst x y (sec (π x)) (sec (π y)) (hsec _).symm (hsec _).symm
  · have hA : π ∘ (sec ∘ A) = A := funext fun t => hsec (A t)
    have hB : π ∘ (sec ∘ B) = B := funext fun t => hsec (B t)
    have e := h (sec ∘ A) (sec ∘ B)
    rw [hA, hB] at e
    have e' : (mixedReplica N lam (fun p : β × β => g (sec p.1, sec p.2)) fun t => (A t, B t)) = c * τ A B := by
      rw [e]
      rfl
    rw [e', ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-! ### Class tables of the replica -/

/-- **A class table of the mixed replica is a multiple of the mixed replica of a class table**
(Lemma 41.2 with Section 43:
two physical rows are proportional exactly when their class tuples agree): if the pullback of a class table `f`
of the replica along its class map is, up to a nonzero scalar, a two-mark tensor of the digit product of the powers of
`M₀`, and the classes of the replica are the tuples of classes, then `f` at tuples of classes is `c⁻¹` times the mixed
replica of a class table `τ₀` over `ℚ(ζ_N)` whose pullback along the class map is a two-mark tensor of `M₀`. -/
theorem replica_classTable {q Q nC NC d N : ℕ} (hN : 0 < N) (hd : 0 < d) (e : Fin Q ≃ (Fin d → Fin q))
    (J : Fin NC ≃ (Fin d → Fin nC)) {lam : Fin d → ℕ} (hlam : ∀ t, (lam t).Coprime N)
    (M₀ : Matrix (Fin q) (Fin q) (cycField N)) (hM₀ : ∀ x y, M₀ x y ^ N = 1) {Mr : Matrix (Fin Q) (Fin Q) ℂ}
    (hMr : ∀ X Y, Mr X Y = ∏ t, ((M₀ (e X t) (e Y t) ^ lam t : cycField N) : ℂ)) {π₀ : Fin q → Fin nC}
    (hπ₀ : Function.Surjective π₀) {πr : Fin Q → Fin NC} (hπr : ∀ X, J (πr X) = π₀ ∘ e X)
    {f : (Fin 2 → Fin NC) → ℂ} {g : (Fin 2 → Fin Q) → ℂ}
    (hg : g ∈ orderedBoundaryGraphValues ({Mr} : Set (Matrix (Fin Q) (Fin Q) ℂ)) 2)
    {c : ℂ} (hc : c ≠ 0) (hgf : ∀ x, g x = c * f fun i => πr (x i)) :
    ∃ g₀ : (Fin 2 → Fin q) → cycField N,
      (fun x => (g₀ x : ℂ)) ∈ orderedBoundaryGraphValues
        ({M₀.map (cycField N).val.toRingHom} : Set (Matrix (Fin q) (Fin q) ℂ)) 2 ∧
      ∃ τ₀ : Fin nC × Fin nC → cycField N, (∀ x y, g₀ ![x, y] = τ₀ (π₀ x, π₀ y)) ∧
        ∀ A B : Fin d → Fin nC, f ![J.symm A, J.symm B] = c⁻¹ * mixedReplica N lam τ₀ fun t => (A t, B t) := by
  have h1 := markedTwo_replica hN e hlam M₀ hM₀ hMr hg
  obtain ⟨g₀, hg₀, hrep⟩ := h1
  have hπr' : ∀ X, πr (e.symm X) = J.symm (π₀ ∘ X) := by
    intro X
    rw [Equiv.eq_symm_apply, hπr, Equiv.apply_symm_apply]
  have h : ∀ X Y : Fin d → Fin q, c * (fun A B => f ![J.symm A, J.symm B]) (π₀ ∘ X) (π₀ ∘ Y) =
      mixedReplica N lam (fun p : Fin q × Fin q => g₀ ![p.1, p.2]) fun t => (X t, Y t) := by
    intro X Y
    have e1 := hgf ![e.symm X, e.symm Y]
    have e2 := hrep ![e.symm X, e.symm Y]
    have hv : (fun i => πr ((![e.symm X, e.symm Y] : Fin 2 → Fin Q) i)) =
        ![J.symm (π₀ ∘ X), J.symm (π₀ ∘ Y)] := by
      funext i
      fin_cases i <;> simp [hπr']
    have hw : (fun t i => e ((![e.symm X, e.symm Y] : Fin 2 → Fin Q) i) t) = fun t => ![X t, Y t] := by
      funext t i
      fin_cases i <;> simp
    rw [hv] at e1
    rw [hw] at e2
    exact e1.symm.trans e2
  have h2 := replica_class_factor (g := fun p : Fin q × Fin q => g₀ ![p.1, p.2])
    (τ := fun A B => f ![J.symm A, J.symm B]) hπ₀ hd lam hc h
  obtain ⟨τ₀, hτ₀, hτ⟩ := h2
  exact ⟨g₀, hg₀, τ₀, fun x y => hτ₀ x y, fun A B => hτ A B⟩

/-! ### Native class tables and the span of their replicas -/

/-- **A class table of a two-mark tensor of a scaled sheet is native** (`ordNative`): a two-mark tensor of
`s • M` is `s^k` times a two-mark tensor of `M`. -/
theorem mem_ordNative_of_classTable {q : ℕ} (P : Presentation q) (c : SymPlGH.Decision.Run.SheetCode)
    {s : ℂ} (hs : s ≠ 0) {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) {g₀ : (Fin 2 → Fin q) → ℂ}
    (hg₀ : g₀ ∈ orderedBoundaryGraphValues
      ({s • (Matrix.of P.interaction.table).map P.field.complexEmbedding} : Set (Matrix (Fin q) (Fin q) ℂ)) 2)
    {τ₀ : Fin (nCls c) × Fin (nCls c) → ℂ} (h : ∀ x y, g₀ ![x, y] = τ₀ (π₀ x, π₀ y)) : τ₀ ∈ ordNative P c := by
  have hm : g₀ ∈ ordinaryMarkedTensors (s • (Matrix.of P.interaction.table).map P.field.complexEmbedding) 2 := hg₀
  have h1 := SymPlGH.Evaluation.Ordinary.ordinaryMarkedTensors_smul _ s 2 hm
  obtain ⟨k, g, hg, rfl⟩ := h1
  rw [ordinaryMarkedTensors_map] at hg
  obtain ⟨t, ht, rfl⟩ := hg
  refine ⟨t, ht, π₀, hπ₀, (s ^ k)⁻¹, inv_ne_zero (pow_ne_zero _ hs), fun x y => ?_⟩
  have e := h x y
  simp only [Pi.smul_apply, smul_eq_mul] at e
  rw [← e, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]

end SymPlGH.Decision.Compile.Bal.OrdPal
