module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameCoherence
public import SymPlGH.Evaluation.Odd.Record.PhysicalSlots
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameMirror

/-!
# Finite type of the planar family from the physical realization

See Lemmas 15.19 and 17.24.

* `PhysicalGens`, `physHolds_of_planarHolds`: every planar map with free legs is realized physically, given the
  closure statements of the frame operations and the realization of the given generators;
* `member_reading`: every member of the family is zero or a multiple of the fixed top reading of one
  palette diagram from the empty word to a top block of at most `n` legs;
* `planarFamily_rays_finite_of_physical_gens`, `planarFamily_rays_finite_of_physical`: when the palette diagrams
  between two physical words lie on finitely many rays, the family (with given generators realized physically)
  has finitely many rays at every arity.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **The reduction as a sum over physical leg values**, weighted by the number of readings. -/
theorem LegReduction.apply_eq_count {P n : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (ρ : LegReduction P n) (T : (Fin P → Fin q) → Matrix α β ℂ) (u : Fin n → Fin q) :
    ρ.apply T u = ∑ w, ρ.count u w • T w := by
  unfold LegReduction.apply LegReduction.count
  simp only [Finset.sum_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite_eq']
  simp

variable {PF : PhysicalFrame R q} {laws : R.Laws} {CL : RecordCodeLegs R laws q}

variable (PF) in
/-- **Generators realized physically**: every given generator with free legs is realized in the frame. -/
def PhysicalGens (X : LegGens R q) : Prop :=
  ∀ {m : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K}, X T → PhysHolds PF T

/-- **Every planar map with free legs is realized physically**, given the closure statements of the
frame operations (Section 13) and the realization of the given generators. -/
theorem physHolds_of_planarHolds (C : PhysicalClosure PF laws CL) {X : LegGens R q} (hX : PhysicalGens PF X) :
    ∀ {m : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K},
      PlanarHolds R laws CL X T → PhysHolds PF T := by
  intro m s t T h
  induction h with
  | base M hM =>
    cases hM with
    | unit => exact C.unit
    | mul => exact C.mul
    | passage w => exact C.passage w
    | passageInv w => exact C.passageInv w
    | coupon k => exact C.coupon k
    | appendRows v v' => exact physHolds_appendRows v v'
    | appendCols u u' => exact physHolds_appendCols u u'
    | unitVec => exact C.unitVec
    | split => exact physHolds_split
    | rootVec => exact C.rootVec
    | drop => exact physHolds_drop
    | mulAdj => exact C.mulAdj
    | couponAdj k => exact C.couponAdj k
    | appendRowsAdj v v' => exact physHolds_appendRowsAdj v v'
    | appendColsAdj u u' => exact physHolds_appendColsAdj u u'
    | splitAdj => exact physHolds_splitAdj
    | dropAdj => exact physHolds_dropAdj
  | res => exact C.res
  | resRev => exact C.resRev
  | rd a => exact C.rd a
  | one => exact physHolds_one _
  | mul M N _ _ ihM ihN => exact physHolds_mul M N ihM ihN
  | kron_one M _ ih => exact physHolds_kron_one M ih
  | const_kron M N _ _ ihM ihN => exact physHolds_const_kron M N ihM ihN
  | assoc => exact physHolds_assoc
  | assoc_symm => exact physHolds_assoc_symm
  | reindex T σ _ ih => exact physHolds_reindex σ ih
  | sumLast T _ ih => exact physHolds_sumLast ih
  | extra T hT => exact hX hT

/-- The reduction vanishing off the typed leg values is a sum over the typed leg values. -/
theorem LegReduction.apply_eq_typed {P n : ℕ} {S : Type} {legSet : S → Finset (Fin q)} {τ : Fin P → S}
    {α β : Type} [Fintype α] [Fintype β] (ρ : LegReduction P n) (T : (Fin P → Fin q) → Matrix α β ℂ)
    (hoff : ∀ w : Fin P → Fin q, (¬ ∀ j, w j ∈ legSet (τ j)) → T w = 0) (u : Fin n → Fin q) :
    ρ.apply T u = ∑ x : TypedLegs legSet τ, ρ.count u x.1 • T x.1 := by
  rw [ρ.apply_eq_count, ← Fintype.sum_subtype_add_sum_subtype (fun w => ∀ j, w j ∈ legSet (τ j))]
  have h0 : ∑ w : {w : Fin P → Fin q // ¬ ∀ j, w j ∈ legSet (τ j)}, ρ.count u w.1 • T w.1 = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [hoff w.1 w.2, smul_zero]
  rw [h0, add_zero]

/-- **Every member of the family is zero or a multiple of the fixed top reading** of one palette
diagram from the empty word to a top block of at most `n` legs Lemma 17.24. -/
theorem member_reading (C : PhysicalClosure PF laws CL) (top : TopWiring PF) {X : LegGens R q}
    (hX : PhysicalGens PF X) {n : ℕ}
    {V : (Fin n → Fin q) → Matrix ⟦.ref⟧ ⟦.word []⟧ L.K} (h : PlanarHolds R laws CL X V) :
    (fun u => L.complexEmbedding (R.readVec (V u))) = 0 ∨
      ∃ (n' : ℕ) (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n)
        (G : Diagram PF.B.Gen (PF.physWord (.word []) ()) (PF.blockWord (PF.top τ'))) (c : ℂ),
        n' ≤ n ∧ (fun u => L.complexEmbedding (R.readVec (V u))) = c • topReading PF τ' pos (PF.B.read' G) := by
  obtain ⟨⟨p, β⟩, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, hroot, hT⟩ := physHolds_of_planarHolds C hX h ()
  let F' : Diagram PF.B.Gen (PF.physWord (.word []) ()) (PF.blockWord β) := F
  let ρβ : LegReduction p n := ⟨ρ.vars, fun j => ρ.read (Fin.cast (Nat.add_zero P) (e j))⟩
  let T'' : (Fin p → Fin q) → Matrix ⟦.ref⟧ ⟦.word []⟧ ℂ :=
    fun y => T' (fun k => y (e.symm (Fin.castAdd 0 k)))
  have hred : ∀ u, ρ.apply T' u = ρβ.apply T'' u := by
    intro u
    unfold LegReduction.apply
    refine Finset.sum_congr rfl fun v _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext k
    simp only [ρβ, Equiv.apply_symm_apply]
    congr 2
  have hoff'' : ∀ y : Fin p → Fin q, (¬ ∀ j, y j ∈ PF.legSet (PF.blockSort β j)) → T'' y = 0 := by
    intro y hy
    apply hoff
    intro hall
    apply hy
    intro j
    have h1 := hall (Fin.cast (Nat.add_zero P) (e j))
    have h2 : (fun k => y (e.symm (Fin.castAdd 0 k))) (Fin.cast (Nat.add_zero P) (e j)) = y j := by
      simp only
      congr 1
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have h3 : PF.blockSort β j = τ (Fin.cast (Nat.add_zero P) (e j)) := by
      have := hsort j
      change PF.blockSort β j = Fin.append τ Fin.elim0 (e j) at this
      rw [this, Fin.append_elim0]
      rfl
    rw [h3, ← h2]
    exact h1
  let nil : PF.Typed (Attach.sorts PF (s := (Shape.word [] : Shape R.letters)) ()) :=
    TypedLegs.nil PF.legSet Fin.elim0
  have hentry : ∀ (i : R.Reg) (y : PF.Typed (PF.blockSort β)),
      (PF.blockOpen β * PF.B.read' F' * (PF.opening (.word []) ())ᴴ) (i, y) ((), nil) = c * T'' y.1 i () := by
    intro i y
    have := congrFun (congrFun hread (i, y)) ((), nil)
    rw [Matrix.smul_apply, smul_eq_mul] at this
    refine this.trans ?_
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    split_ifs with hh
    · rfl
    · exact absurd (funext fun i => i.elim0) hh
  have hV : ∀ u (i : R.Reg), L.complexEmbedding (V u i ()) = (ρβ.apply T'' u) i () := by
    intro u i
    have := congrArg (fun M : Matrix ⟦.ref⟧ ⟦.word []⟧ ℂ => M i ()) (congrFun hT u)
    simp only [Matrix.map_apply] at this
    rw [this, hred]
  have hf : ∀ u, L.complexEmbedding (R.readVec (V u)) =
      ∑ i, L.complexEmbedding (R.reading i) * (ρβ.apply T'' u) i () := by
    intro u
    simp only [RecordDatum.readVec, map_sum, map_mul, hV]
  by_cases hs : ρβ.Sorted (PF.blockSort β)
  · obtain ⟨n', τ', pos, W, c', hinj, hz, hcount, hrW⟩ := top p n β ρβ hs
    right
    refine ⟨n', τ', pos, .comp F' W, c' * c⁻¹, ?_, ?_⟩
    · simpa using Fintype.card_le_of_injective pos hinj
    · have hW : PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β)ᴴ * PF.blockOpen β) =
          PF.blockOpen (PF.top τ') * PF.B.read' W := by
        have := congrArg (PF.blockOpen (PF.top τ') * ·) hrW
        simp only [← Matrix.mul_assoc, PF.blockOpen_coiso, Matrix.one_mul] at this
        simpa only [Matrix.mul_assoc] using this
      have hAB : PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ *
          (PF.blockOpen β * PF.B.read' F' * (PF.opening (.word []) ())ᴴ) =
          PF.blockOpen (PF.top τ') * PF.B.read' (.comp F' W) * (PF.opening (.word []) ())ᴴ := by
        calc _ = PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β)ᴴ * PF.blockOpen β) *
              PF.B.read' F' * (PF.opening (.word []) ())ᴴ := by simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [hW]
            simp only [Alphabet.read', Matrix.mul_assoc]
      funext u
      simp only [Pi.smul_apply, topReading, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, hf]
      split_ifs with hu
      · let A := PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ
        let B := PF.blockOpen β * PF.B.read' F' * (PF.opening (.word []) ())ᴴ
        have key : ∀ i : R.Reg, (ρβ.apply T'' u) i () =
            c' * c⁻¹ * (A * B) (i, ⟨fun j => u (pos j), hu⟩) ((), nil) := by
          intro i
          rw [LegReduction.apply_eq_typed ρβ T'' hoff'' u, Matrix.sum_apply]
          calc ∑ y : PF.Typed (PF.blockSort β), (ρβ.count u y.1 • T'' y.1) i ()
              = ∑ y : PF.Typed (PF.blockSort β), ∑ i' : R.Reg,
                  (if i = i' then ρβ.count u y.1 else 0) * T'' y.1 i' () := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
                simp
            _ = ∑ y : PF.Typed (PF.blockSort β), ∑ i' : R.Reg,
                  c' * c⁻¹ * (A (i, ⟨fun j => u (pos j), hu⟩) (i', y) * B (i', y) ((), nil)) := by
                refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i' _ => ?_
                rw [hcount u hu i i' y]
                change c' * A (i, ⟨fun j => u (pos j), hu⟩) (i', y) * T'' y.1 i' () = _
                rw [show B (i', y) ((), nil) = c * T'' y.1 i' () from hentry i' y]
                field_simp
            _ = c' * c⁻¹ * (A * B) (i, ⟨fun j => u (pos j), hu⟩) ((), nil) := by
                rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
                refine Finset.sum_congr rfl fun i' _ => ?_
                rw [Finset.mul_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [key i, hAB]
        ring
      · have : ∀ y : PF.Typed (PF.blockSort β), ρβ.count u y.1 = 0 := fun y => hz u y hu
        simp only [LegReduction.apply_eq_typed ρβ T'' hoff'' u, this, zero_smul, Finset.sum_const_zero,
          Matrix.zero_apply, mul_zero]
  · left
    funext u
    have : ∀ y : PF.Typed (PF.blockSort β), ρβ.count u y.1 = 0 :=
      LegReduction.count_eq_zero_of_not_sorted PF.legSet_disjoint hs u
    simp only [hf, LegReduction.apply_eq_typed ρβ T'' hoff'' u, this, zero_smul, Finset.sum_const_zero,
      Matrix.zero_apply, mul_zero, Pi.zero_apply]

/-- Two functions read in `ℂ` by proportional vectors are proportional. -/
theorem ray_eq_of_complexRead {𝕂 : Type} [Field 𝕂] (ι : 𝕂 →+* ℂ) {V : Type}
    {F F' : V → 𝕂} (hF : projectiveRay ℂ (fun t => ι (F t)) = projectiveRay ℂ (fun t => ι (F' t))) :
    projectiveRay 𝕂 F = projectiveRay 𝕂 F' := by
  obtain ⟨u, hu⟩ := (Submodule.span_singleton_eq_span_singleton).mp hF
  have key : ∀ t, ι (F' t) = (u : ℂ) * ι (F t) := fun t => by
    have := congrFun hu t
    simpa [Units.smul_def] using this.symm
  by_cases h0 : F = 0
  · have h0' : F' = 0 := by
      funext t
      apply ι.injective
      rw [key t, h0]
      simp
    rw [h0, h0']
  · obtain ⟨t0, ht0⟩ : ∃ t, F t ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (funext hc)
    set k := F' t0 / F t0 with hk
    have hek : ι k = u := by
      rw [hk, map_div₀, key t0, mul_div_assoc, div_self, mul_one]
      exact fun e => ht0 (ι.injective (e.trans (map_zero _).symm))
    have hF'k : F' = k • F := by
      funext t
      apply ι.injective
      rw [key t, Pi.smul_apply, smul_eq_mul, map_mul, hek]
    have hk0 : k ≠ 0 := by
      intro e
      have : (u : ℂ) = 0 := by rw [← hek, e, map_zero]
      exact u.ne_zero this
    rw [hF'k]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk0) F).symm

/-- **Finitely many rays of the family with given generators from its physical realization**
(Lemmas 17.24 and 15.19): when the given generators are realized physically and the palette diagrams
between two physical
words lie on finitely many rays, the family has finitely many rays at every arity. -/
theorem planarFamily_rays_finite_of_physical_gens (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    {X : LegGens R q} (hX : PhysicalGens PF X) (n : ℕ) :
    (projectiveRay (L.toMatrixValuePresentation q).K '' (planarFamily R laws CL X).functions n).Finite := by
  classical
  let S := (planarFamily R laws CL X).functions n
  let emb : ((Fin n → Fin q) → L.K) → ((Fin n → Fin q) → ℂ) := fun F t => L.complexEmbedding (F t)
  let I := Σ n' : Fin (n + 1), (Fin n' → PF.LegSort) × (Fin n' → Fin n)
  let U : I → Set (Submodule ℂ ((Fin n → Fin q) → ℂ)) := fun k =>
    Submodule.map (topReading PF k.2.1 k.2.2) '' (projectiveRay ℂ '' Set.range
      (PF.B.read' : Diagram PF.B.Gen (PF.physWord (.word []) ()) (PF.blockWord (PF.top k.2.1)) → _))
  have hU : ({⊥} ∪ ⋃ k, U k).Finite :=
    (Set.finite_singleton _).union (Set.finite_iUnion fun k =>
      (finite (.word []) .ref () ⟨k.1, PF.top k.2.1⟩).image _)
  have hgood : ∀ F ∈ S, projectiveRay ℂ (emb F) ∈ ({⊥} ∪ ⋃ k, U k) := by
    rintro F ⟨V, hV, -, rfl⟩
    rcases member_reading C top hX hV with h0 | ⟨n', τ', pos, G, c, hn', hG⟩
    · left
      change projectiveRay ℂ (fun t => L.complexEmbedding (R.readVec (V t))) = ⊥
      rw [h0, projectiveRay_zero]
    · change projectiveRay ℂ (fun t => L.complexEmbedding (R.readVec (V t))) ∈ _
      rw [hG]
      by_cases hc : c = 0
      · left
        rw [hc, zero_smul, projectiveRay_zero]
        rfl
      · right
        refine Set.mem_iUnion.mpr ⟨⟨⟨n', Nat.lt_succ_of_le hn'⟩, τ', pos⟩, ?_⟩
        refine ⟨projectiveRay ℂ (PF.B.read' G), ⟨_, ⟨G, rfl⟩, rfl⟩, ?_⟩
        rw [projectiveRay_map, projectiveRay_smul_nonzero ℂ c hc]
  let g : Submodule ℂ ((Fin n → Fin q) → ℂ) → Submodule (L.toMatrixValuePresentation q).K
      ((Fin n → Fin q) → (L.toMatrixValuePresentation q).K) := fun ρ =>
    @dite _ (∃ F ∈ S, projectiveRay ℂ (emb F) = ρ) (Classical.propDecidable _)
      (fun h => projectiveRay (L.toMatrixValuePresentation q).K (Classical.choose h)) (fun _ => ⊥)
  refine (hU.image g).subset ?_
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨projectiveRay ℂ (emb F), hgood F hF, ?_⟩
  have h : ∃ F' ∈ S, projectiveRay ℂ (emb F') = projectiveRay ℂ (emb F) := ⟨F, hF, rfl⟩
  show g (projectiveRay ℂ (emb F)) = projectiveRay (L.toMatrixValuePresentation q).K F
  simp only [g]
  rw [dite_eq_left h]
  obtain ⟨-, hF0⟩ := Classical.choose_spec h
  exact ray_eq_of_complexRead L.complexEmbedding hF0

/-- **Finitely many rays of the family of a record datum from its physical realization**
(Lemmas 17.24 and 15.19): when the palette diagrams between two physical words lie on finitely many rays, the
family has finitely many rays at every arity. -/
theorem planarFamily_rays_finite_of_physical (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (n : ℕ) :
    (projectiveRay (L.toMatrixValuePresentation q).K '' (planarFamily R laws CL).functions n).Finite :=
  planarFamily_rays_finite_of_physical_gens C top finite (fun h => h.elim) n

end SymPlGH.Evaluation.Odd.Record
