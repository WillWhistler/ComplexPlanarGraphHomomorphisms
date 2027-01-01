module

public import SymPlGH.Evaluation.Odd.Record.PhysicalLegs

/-!
# Physical realization of tensor products

See Lemma 17.24. The tensor product of two realized maps is realized by the tensor
product of their diagrams, every block staying with its reference (`physHolds_tensor`); in particular
the identity of a word tensored on the right (`physHolds_kron_one`) and a map without legs tensored on
the left (`physHolds_const_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {PF : PhysicalFrame R q}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- The opening of a realized diagram factors through the opening of its source. -/
theorem PhysicalFrame.factor_of_read {s t : Shape R.letters} {a : PF.Attach s} {b : PF.Attach t}
    {F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b)}
    {W : Matrix (⟦t⟧ × PF.Typed (Attach.sorts PF b)) (⟦s⟧ × PF.Typed (Attach.sorts PF a)) ℂ}
    (hread : PF.opening t b * PF.B.read' F * (PF.opening s a)ᴴ = W)
    (hroot : PF.rangeProj t b * PF.B.read' F * PF.rangeProj s a = PF.rangeProj t b * PF.B.read' F) :
    PF.opening t b * PF.B.read' F = W * PF.opening s a := by
  calc PF.opening t b * PF.B.read' F
      = PF.opening t b * (PF.rangeProj t b * PF.B.read' F) := by
        rw [← Matrix.mul_assoc, PF.opening_mul_rangeProj]
    _ = PF.opening t b * (PF.rangeProj t b * PF.B.read' F * PF.rangeProj s a) := by rw [hroot]
    _ = (PF.opening t b * PF.rangeProj t b) * PF.B.read' F * (PF.opening s a)ᴴ * PF.opening s a := by
        simp only [rangeProj, Matrix.mul_assoc]
    _ = W * PF.opening s a := by rw [PF.opening_mul_rangeProj, hread]

/-- Reindexing a scalar multiple of a product splits along the middle index equivalence. -/
theorem smul_submatrix_mul {α β γ α' β' : Type} [Fintype β] [Fintype β'] (eα : α' → α) (eβ : β' ≃ β)
    (c : ℂ) (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    (c • (A * B)).submatrix eα id = (c • A.submatrix eα eβ) * B.submatrix eβ id := by
  rw [Matrix.smul_mul, Matrix.submatrix_mul_equiv]
  ext i k
  simp

/-! ### The legs of a tensor product -/

/-- The bookkeeping of the legs of a tensor product: the new legs of the two factors, then the
spectators of the two factors. -/
def tensorLegs {k₁ P₁ a₁ k₂ P₂ a₂ : ℕ} (e₁ : Fin k₁ ≃ Fin (P₁ + a₁)) (e₂ : Fin k₂ ≃ Fin (P₂ + a₂)) :
    Fin (k₁ + k₂) ≃ Fin ((P₁ + P₂) + (a₁ + a₂)) :=
  finSumFinEquiv.symm.trans <| (e₁.sumCongr e₂).trans <|
    ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans <|
      (finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv

section TensorLegs

variable {k₁ P₁ a₁ k₂ P₂ a₂ : ℕ} (e₁ : Fin k₁ ≃ Fin (P₁ + a₁)) (e₂ : Fin k₂ ≃ Fin (P₂ + a₂))

/-- The tensor leg equivalence sends a new leg of the first factor to its leg. -/
theorem tensorLegs_new_left (j : Fin P₁) :
    (tensorLegs e₁ e₂).symm (Fin.castAdd (a₁ + a₂) (Fin.castAdd P₂ j)) =
      Fin.castAdd k₂ (e₁.symm (Fin.castAdd a₁ j)) := by
  rw [Equiv.symm_apply_eq]
  simp [tensorLegs]

/-- The tensor leg equivalence sends a new leg of the second factor to its leg. -/
theorem tensorLegs_new_right (j : Fin P₂) :
    (tensorLegs e₁ e₂).symm (Fin.castAdd (a₁ + a₂) (Fin.natAdd P₁ j)) =
      Fin.natAdd k₁ (e₂.symm (Fin.castAdd a₂ j)) := by
  rw [Equiv.symm_apply_eq]
  simp [tensorLegs]

/-- The tensor leg equivalence sends a spectator of the first factor to its leg. -/
theorem tensorLegs_spect_left (i : Fin a₁) :
    (tensorLegs e₁ e₂).symm (Fin.natAdd (P₁ + P₂) (Fin.castAdd a₂ i)) =
      Fin.castAdd k₂ (e₁.symm (Fin.natAdd P₁ i)) := by
  rw [Equiv.symm_apply_eq]
  simp [tensorLegs]

/-- The tensor leg equivalence sends a spectator of the second factor to its leg. -/
theorem tensorLegs_spect_right (i : Fin a₂) :
    (tensorLegs e₁ e₂).symm (Fin.natAdd (P₁ + P₂) (Fin.natAdd a₁ i)) =
      Fin.natAdd k₁ (e₂.symm (Fin.natAdd P₂ i)) := by
  rw [Equiv.symm_apply_eq]
  simp [tensorLegs]

end TensorLegs

/-- Two functions on `Fin (k + l)` are equal exactly when their two parts are. -/
theorem fun_append_eq_iff {k l : ℕ} {α : Type} (u u' : Fin (k + l) → α) :
    u = u' ↔ (fun i => u (Fin.castAdd l i)) = (fun i => u' (Fin.castAdd l i)) ∧
      (fun i => u (Fin.natAdd k i)) = (fun i => u' (Fin.natAdd k i)) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    exact Fin.addCases (fun j => congrFun h₁ j) (fun j => congrFun h₂ j) i

/-- **The literal map of a tensor product** with its spectators is the tensor product of the two
literal maps with theirs. -/
theorem withSpectators_tensor {s t s' t' : Shape R.letters} {k₁ P₁ a₁ k₂ P₂ a₂ : ℕ}
    {σ₁ : Fin a₁ → PF.LegSort} {σ₂ : Fin a₂ → PF.LegSort} {σ₁' : Fin k₁ → PF.LegSort}
    {σ₂' : Fin k₂ → PF.LegSort} (e₁ : Fin k₁ ≃ Fin (P₁ + a₁)) (e₂ : Fin k₂ ≃ Fin (P₂ + a₂))
    (T₁ : (Fin P₁ → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) (T₂ : (Fin P₂ → Fin q) → Matrix ⟦t'⟧ ⟦s'⟧ ℂ)
    (y : (⟦t⟧ × ⟦t'⟧) × PF.Typed (Fin.append σ₁' σ₂')) (x : (⟦s⟧ × ⟦s'⟧) × PF.Typed (Fin.append σ₁ σ₂)) :
    PF.withSpectators (s := .prod s s') (t := .prod t t') (tensorLegs e₁ e₂)
      (fun w => T₁ (fun j => w (Fin.castAdd P₂ j)) ⊗ₖ T₂ (fun j => w (Fin.natAdd P₁ j))) y x =
      PF.withSpectators (σ := σ₁) (σ' := σ₁') e₁ T₁ (y.1.1, y.2.left) (x.1.1, x.2.left) *
        PF.withSpectators (σ := σ₂) (σ' := σ₂') e₂ T₂ (y.1.2, y.2.right) (x.1.2, x.2.right) := by
  obtain ⟨⟨y₁, y₂⟩, w⟩ := y
  obtain ⟨⟨x₁, x₂⟩, u⟩ := x
  simp only [withSpectators, Matrix.of_apply, Matrix.kroneckerMap_apply]
  have hspect : ((fun i => w.1 ((tensorLegs e₁ e₂).symm (Fin.natAdd (P₁ + P₂) i))) = u.1) ↔
      ((fun i => (w.left).1 (e₁.symm (Fin.natAdd P₁ i))) = (u.left).1 ∧
        (fun i => (w.right).1 (e₂.symm (Fin.natAdd P₂ i))) = (u.right).1) := by
    rw [fun_append_eq_iff]
    simp only [tensorLegs_spect_left, tensorLegs_spect_right]
    rfl
  have hl : (fun j => w.1 ((tensorLegs e₁ e₂).symm (Fin.castAdd (a₁ + a₂) (Fin.castAdd P₂ j)))) =
      fun j => (w.left).1 (e₁.symm (Fin.castAdd a₁ j)) := by
    funext j
    rw [tensorLegs_new_left]
    rfl
  have hr : (fun j => w.1 ((tensorLegs e₁ e₂).symm (Fin.castAdd (a₁ + a₂) (Fin.natAdd P₁ j)))) =
      fun j => (w.right).1 (e₂.symm (Fin.castAdd a₂ j)) := by
    funext j
    rw [tensorLegs_new_right]
    rfl
  by_cases h : (fun i => w.1 ((tensorLegs e₁ e₂).symm (Fin.natAdd (P₁ + P₂) i))) = u.1
  · obtain ⟨h₁, h₂⟩ := hspect.mp h
    simp only [h, h₁, h₂, ↓reduceIte, hl, hr]
  · simp only [h, ↓reduceIte]
    by_cases h₁ : (fun i => (w.left).1 (e₁.symm (Fin.natAdd P₁ i))) = (u.left).1
    · have h₂ : ¬ (fun i => (w.right).1 (e₂.symm (Fin.natAdd P₂ i))) = (u.right).1 :=
        fun h₂ => h (hspect.mpr ⟨h₁, h₂⟩)
      simp only [h₂, ↓reduceIte, mul_zero]
    · simp only [h₁, ↓reduceIte, zero_mul]

/-- **Tensor products are realized physically**: the tensor product of the two diagrams, every block
staying with its reference. -/
theorem physHolds_tensor {m m' : ℕ} {s t s' t' : Shape R.letters}
    (M : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) (N : (Fin m' → Fin q) → Matrix ⟦t'⟧ ⟦s'⟧ L.K)
    (hM : PhysHolds PF M) (hN : PhysHolds PF N) :
    PhysHolds PF (s := .prod s s') (t := .prod t t')
      fun u => M (fun i => u (Fin.castAdd m' i)) ⊗ₖ N (fun j => u (Fin.natAdd m j)) := by
  rintro ⟨a₁, a₂⟩
  obtain ⟨b₁, P₁, τ₁, e₁, ρ₁, T₁, F₁, c₁, hc₁, hsort₁, hoff₁, hread₁, hroot₁, hT₁⟩ := hM a₁
  obtain ⟨b₂, P₂, τ₂, e₂, ρ₂, T₂, F₂, c₂, hc₂, hsort₂, hoff₂, hread₂, hroot₂, hT₂⟩ := hN a₂
  have hF₁ := PhysicalFrame.factor_of_read hread₁ hroot₁
  have hF₂ := PhysicalFrame.factor_of_read hread₂ hroot₂
  let ρ : LegReduction (P₁ + P₂) (m + m') :=
    ⟨ρ₁.vars + ρ₂.vars, fun i => Fin.addCases
      (fun i₁ => Sum.map (Fin.castAdd m') (Fin.castAdd ρ₂.vars) (ρ₁.read i₁))
      (fun i₂ => Sum.map (Fin.natAdd m) (Fin.natAdd ρ₁.vars) (ρ₂.read i₂)) i⟩
  let F : Diagram PF.B.Gen (PF.physWord (.prod s s') (a₁, a₂)) (PF.physWord (.prod t t') (b₁, b₂)) :=
    .tensor F₁ F₂
  have hF : PF.opening (.prod t t') (b₁, b₂) * PF.B.read' F =
      ((c₁ * c₂) • PF.withSpectators (s := .prod s s') (t := .prod t t') (tensorLegs e₁ e₂)
        (fun w => T₁ (fun j => w (Fin.castAdd P₂ j)) ⊗ₖ T₂ (fun j => w (Fin.natAdd P₁ j)))) *
        PF.opening (.prod s s') (a₁, a₂) := by
    have hW : (PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁ ⊗ₖ PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂).submatrix (PF.splitRows b₁ b₂)
        (PF.splitRows a₁ a₂) = PF.withSpectators (s := .prod s s') (t := .prod t t') (tensorLegs e₁ e₂)
          (fun w => T₁ (fun j => w (Fin.castAdd P₂ j)) ⊗ₖ T₂ (fun j => w (Fin.natAdd P₁ j))) :=
      Matrix.ext fun y x => (withSpectators_tensor e₁ e₂ T₁ T₂ y x).symm
    have sub : ∀ {α β γ δ : Type} [Fintype β] [Fintype γ] (e : δ → α) (M : Matrix α β ℂ) (N : Matrix β γ ℂ),
        M.submatrix e id * N = (M * N).submatrix e id := fun e M N => by
      rw [Matrix.submatrix_mul M N e id id Function.bijective_id, Matrix.submatrix_id_id]
    have h1 : (PF.opening t b₁ ⊗ₖ PF.opening t' b₂).submatrix (PF.splitRows b₁ b₂) id *
        (PF.B.read' F₁ ⊗ₖ PF.B.read' F₂) =
        (((c₁ • PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁) * PF.opening s a₁) ⊗ₖ
          ((c₂ • PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂) * PF.opening s' a₂)).submatrix (PF.splitRows b₁ b₂) id := by
      rw [sub, ← Matrix.mul_kronecker_mul, hF₁, hF₂]
    have h2 : ((c₁ • PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁) * PF.opening s a₁) ⊗ₖ
        ((c₂ • PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂) * PF.opening s' a₂) =
        (c₁ * c₂) • ((PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁ ⊗ₖ PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂) *
          (PF.opening s a₁ ⊗ₖ PF.opening s' a₂)) := by
      rw [Matrix.mul_kronecker_mul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.smul_mul]
    have h3 : ((PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁ ⊗ₖ PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂) *
        (PF.opening s a₁ ⊗ₖ PF.opening s' a₂)).submatrix (PF.splitRows b₁ b₂) id =
        (PF.withSpectators (σ := Attach.sorts PF a₁) (σ' := Attach.sorts PF b₁) e₁ T₁ ⊗ₖ PF.withSpectators (σ := Attach.sorts PF a₂) (σ' := Attach.sorts PF b₂) e₂ T₂).submatrix (PF.splitRows b₁ b₂)
          (PF.splitRows a₁ a₂) * (PF.opening s a₁ ⊗ₖ PF.opening s' a₂).submatrix (PF.splitRows a₁ a₂) id :=
      (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
    change (PF.opening t b₁ ⊗ₖ PF.opening t' b₂).submatrix (PF.splitRows b₁ b₂) id *
      (PF.B.read' F₁ ⊗ₖ PF.B.read' F₂) = _
    rw [h1, h2, smul_submatrix_mul _ (PF.splitRows a₁ a₂), hW]
    rfl
  refine ⟨(b₁, b₂), P₁ + P₂, Fin.append τ₁ τ₂, tensorLegs e₁ e₂, ρ,
    fun w => T₁ (fun j => w (Fin.castAdd P₂ j)) ⊗ₖ T₂ (fun j => w (Fin.natAdd P₁ j)), F,
    c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_, ?_, (PF.read_of_factor _ _ hF).1, (PF.read_of_factor _ _ hF).2, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := (tensorLegs e₁ e₂).symm.surjective i
    rw [Equiv.apply_symm_apply]
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j'
      · rw [tensorLegs_new_left]
        change Fin.append (Attach.sorts PF b₁) (Attach.sorts PF b₂) (Fin.castAdd _ _) = _
        rw [Fin.append_left, hsort₁, Equiv.apply_symm_apply]
        simp
      · rw [tensorLegs_new_right]
        change Fin.append (Attach.sorts PF b₁) (Attach.sorts PF b₂) (Fin.natAdd _ _) = _
        rw [Fin.append_right, hsort₂, Equiv.apply_symm_apply]
        simp
    · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j'
      · rw [tensorLegs_spect_left]
        change Fin.append (Attach.sorts PF b₁) (Attach.sorts PF b₂) (Fin.castAdd _ _) = _
        rw [Fin.append_left, hsort₁, Equiv.apply_symm_apply]
        simp
      · rw [tensorLegs_spect_right]
        change Fin.append (Attach.sorts PF b₁) (Attach.sorts PF b₂) (Fin.natAdd _ _) = _
        rw [Fin.append_right, hsort₂, Equiv.apply_symm_apply]
        simp
  · intro w hw
    by_cases h₁ : ∀ j, w (Fin.castAdd P₂ j) ∈ PF.legSet (τ₁ j)
    · have h₂ : ¬ ∀ j, w (Fin.natAdd P₁ j) ∈ PF.legSet (τ₂ j) := fun h₂ => hw fun i =>
        Fin.addCases (motive := fun i => w i ∈ PF.legSet (Fin.append τ₁ τ₂ i))
          (fun j => by simpa using h₁ j) (fun j => by simpa using h₂ j) i
      simp only [hoff₂ _ h₂, Matrix.kronecker_zero]
    · simp only [hoff₁ _ h₁, Matrix.zero_kronecker]
  · funext u
    have h₁' := congrFun hT₁ (fun i => u (Fin.castAdd m' i))
    have h₂' := congrFun hT₂ (fun j => u (Fin.natAdd m j))
    have hmap : ∀ (A : Matrix ⟦t⟧ ⟦s⟧ L.K) (B : Matrix ⟦t'⟧ ⟦s'⟧ L.K),
        (A ⊗ₖ B).map L.complexEmbedding = A.map L.complexEmbedding ⊗ₖ B.map L.complexEmbedding :=
      fun A B => by
        ext ⟨i, i'⟩ ⟨j, j'⟩
        simp [Matrix.kroneckerMap_apply]
    rw [hmap, h₁', h₂']
    unfold LegReduction.apply
    rw [← (Fin.appendEquiv ρ₁.vars ρ₂.vars).sum_comp, Fintype.sum_prod_type, sum_kronecker']
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [kronecker_sum']
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    congr 2
    · funext j
      dsimp only [ρ]
      rw [Fin.addCases_left]
      rcases ρ₁.read j with i | i <;> simp [Fin.appendEquiv]
    · funext j
      dsimp only [ρ]
      rw [Fin.addCases_right]
      rcases ρ₂.read j with i | i <;> simp [Fin.appendEquiv]

/-- Physical realization is preserved along equality of the maps. -/
theorem physHolds_congr {m : ℕ} {s t : Shape R.letters} {T T' : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PhysHolds PF T) (e : T = T') : PhysHolds PF T' := e ▸ h

/-- **The identity of a word tensored on the right** is realized: the blocks stay with their
references. -/
theorem physHolds_kron_one {m : ℕ} {s t : Shape R.letters} {w : List (Fin R.letters)}
    (M : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) (hM : PhysHolds PF M) :
    PhysHolds PF (s := .prod s (.word w)) (t := .prod t (.word w))
      fun u => M u ⊗ₖ (1 : Matrix ⟦.word w⟧ ⟦.word w⟧ L.K) := by
  refine physHolds_congr (physHolds_reindex (Fin.cast (Nat.add_zero m))
    (physHolds_tensor M (fun _ : Fin 0 → Fin q => (1 : Matrix ⟦.word w⟧ ⟦.word w⟧ L.K)) hM
      (physHolds_one (.word w)))) (funext fun u => ?_)
  congr 2

/-- **A map without legs tensored on the left** is realized. -/
theorem physHolds_const_kron {m : ℕ} {s t s' t' : Shape R.letters} (M : Matrix ⟦t⟧ ⟦s⟧ L.K)
    (N : (Fin m → Fin q) → Matrix ⟦t'⟧ ⟦s'⟧ L.K) (hM : PhysHolds PF (m := 0) fun _ => M)
    (hN : PhysHolds PF N) :
    PhysHolds PF (s := .prod s s') (t := .prod t t') fun u => M ⊗ₖ N u := by
  refine physHolds_congr (physHolds_reindex (Fin.cast (Nat.zero_add m))
    (physHolds_tensor (fun _ : Fin 0 → Fin q => M) N hM hN)) (funext fun u => ?_)
  congr 2
  funext i
  simp only [Function.comp_apply]
  congr 1
  ext
  simp

end SymPlGH.Evaluation.Odd.Record
