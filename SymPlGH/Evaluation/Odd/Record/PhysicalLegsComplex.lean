module

public import SymPlGH.Evaluation.Odd.Record.PhysicalLegs

/-!
# Physical realization of complex maps with free legs

Lemma 13.19 (opened points), Lemma 15.19.

`PhysHoldsC T` is `PhysHolds` for a map `T` with complex entries: the physical realization asked of `PhysHolds`, with
`T` itself (not its image under the complex embedding) the fixed reduction of the physical map. A map with entries
in the record field is realized iff its image is (`physHolds_iff_C`). Products of realized complex maps are realized
(`physHoldsC_mul`), as are reindexings (`physHoldsC_reindex`); so a product of maps each of which is realized is
realized even when the factors have no entries in the record field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- **Physical realization of a complex map with free legs**: `PhysHolds` with the map itself the reduction of the
physical map. -/
def PhysHoldsC {m : ℕ} {s t : Shape R.letters} (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) : Prop :=
  ∀ a : PF.Attach s, ∃ (b : PF.Attach t) (P : ℕ) (τ : Fin P → PF.LegSort)
    (e : Fin (Attach.legs PF b) ≃ Fin (P + Attach.legs PF a)) (ρ : LegReduction P m)
    (T' : (Fin P → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) (F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b))
    (c : ℂ), c ≠ 0 ∧
    (∀ i, Attach.sorts PF b i = Fin.append τ (Attach.sorts PF a) (e i)) ∧
    (∀ w : Fin P → Fin q, (¬ ∀ j, w j ∈ PF.legSet (τ j)) → T' w = 0) ∧
    PF.opening t b * PF.B.read' F * (PF.opening s a)ᴴ = c • PF.withSpectators e T' ∧
    PF.rangeProj t b * PF.B.read' F * PF.rangeProj s a = PF.rangeProj t b * PF.B.read' F ∧
    T = ρ.apply T'

variable {PF}

/-- Physical realization holds exactly when it holds for the complex images. -/
theorem physHolds_iff_C {m : ℕ} {s t : Shape R.letters} (T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) :
    PhysHolds PF T ↔ PhysHoldsC PF (fun u => (T u).map L.complexEmbedding) :=
  Iff.rfl

/-- Complex physical realization is preserved along equality of the maps. -/
theorem physHoldsC_congr {m : ℕ} {s t : Shape R.letters} {T T' : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ}
    (h : PhysHoldsC PF T) (e : T = T') : PhysHoldsC PF T' :=
  e ▸ h

/-- Complex physical realization is preserved by reindexing the legs. -/
theorem physHoldsC_reindex {m m' : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ}
    (σ : Fin m → Fin m') (h : PhysHoldsC PF T) : PhysHoldsC PF fun u : Fin m' → Fin q => T (u ∘ σ) := by
  intro a
  obtain ⟨b, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, hroot, hT⟩ := h a
  refine ⟨b, P, τ, e, ρ.reindex σ, T', F, c, hc, hsort, hoff, hread, hroot, funext fun u => ?_⟩
  rw [LegReduction.apply_reindex]
  exact congrFun hT (u ∘ σ)

/-- **Products of realized complex maps are realized**: the composite of the two diagrams, the new legs of the
inner factor spectators of the outer one. -/
theorem physHoldsC_mul {m m' : ℕ} {s t r : Shape R.letters} (M : (Fin m → Fin q) → Matrix ⟦r⟧ ⟦t⟧ ℂ)
    (N : (Fin m' → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) (hM : PhysHoldsC PF M) (hN : PhysHoldsC PF N) :
    PhysHoldsC PF fun u => M (fun i => u (Fin.castAdd m' i)) * N (fun j => u (Fin.natAdd m j)) := by
  intro a
  obtain ⟨bN, PN, τN, eN, ρN, TN, FN, cN, hcN, hsortN, hoffN, hreadN, hrootN, hTN⟩ := hN a
  obtain ⟨bM, PM, τM, eM, ρM, TM, FM, cM, hcM, hsortM, hoffM, hreadM, hrootM, hTM⟩ := hM bN
  let ρ : LegReduction (PM + PN) (m + m') :=
    ⟨ρM.vars + ρN.vars, fun i => Fin.addCases
      (fun i₁ => Sum.map (Fin.castAdd m') (Fin.castAdd ρN.vars) (ρM.read i₁))
      (fun i₂ => Sum.map (Fin.natAdd m) (Fin.natAdd ρM.vars) (ρN.read i₂)) i⟩
  refine ⟨bM, PM + PN, Fin.append τM τN, mulLegs eM eN, ρ,
    fun w => TM (fun j => w (Fin.castAdd PN j)) * TN (fun j => w (Fin.natAdd PM j)),
    .comp FN FM, cM * cN, mul_ne_zero hcM hcN, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := (mulLegs eM eN).symm.surjective i
    rw [Equiv.apply_symm_apply]
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · refine Fin.addCases (fun j'' => ?_) (fun j'' => ?_) j'
      · rw [mulLegs_symm_outer, hsortM, Equiv.apply_symm_apply]
        simp
      · rw [mulLegs_symm_inner, hsortM, Equiv.apply_symm_apply, Fin.append_right, hsortN,
          Equiv.apply_symm_apply]
        simp
    · rw [mulLegs_symm_spect, hsortM, Equiv.apply_symm_apply, Fin.append_right, hsortN,
        Equiv.apply_symm_apply]
      simp
  · intro w hw
    by_cases h1 : ∀ j, w (Fin.castAdd PN j) ∈ PF.legSet (τM j)
    · have h2 : ¬ ∀ j, w (Fin.natAdd PM j) ∈ PF.legSet (τN j) := fun h2 => hw fun i =>
        Fin.addCases (motive := fun i => w i ∈ PF.legSet (Fin.append τM τN i))
          (fun j => by simpa using h1 j) (fun j => by simpa using h2 j) i
      simp only [hoffN _ h2, Matrix.mul_zero]
    · simp only [hoffM _ h1, Matrix.zero_mul]
  · change PF.opening r bM * (PF.B.read' FM * PF.B.read' FN) * (PF.opening s a)ᴴ = _
    rw [split_through _ _ _ _ _ (PF.opening_mul_rangeProj r bM) hrootM, hreadM, hreadN,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, withSpectators_mul eM eN hsortM]
  · change PF.rangeProj r bM * (PF.B.read' FM * PF.B.read' FN) * PF.rangeProj s a =
      PF.rangeProj r bM * (PF.B.read' FM * PF.B.read' FN)
    calc PF.rangeProj r bM * (PF.B.read' FM * PF.B.read' FN) * PF.rangeProj s a
        = PF.rangeProj r bM * PF.B.read' FM * PF.rangeProj t bN * PF.B.read' FN * PF.rangeProj s a := by
          rw [hrootM]
          simp only [Matrix.mul_assoc]
      _ = PF.rangeProj r bM * PF.B.read' FM * (PF.rangeProj t bN * PF.B.read' FN * PF.rangeProj s a) := by
          simp only [Matrix.mul_assoc]
      _ = PF.rangeProj r bM * PF.B.read' FM * PF.rangeProj t bN * PF.B.read' FN := by
          rw [hrootN]
          simp only [Matrix.mul_assoc]
      _ = PF.rangeProj r bM * (PF.B.read' FM * PF.B.read' FN) := by
          rw [hrootM]
          simp only [Matrix.mul_assoc]
  · funext u
    have hM' := congrFun hTM (fun i => u (Fin.castAdd m' i))
    have hN' := congrFun hTN (fun j => u (Fin.natAdd m j))
    rw [hM', hN']
    unfold LegReduction.apply
    rw [← (Fin.appendEquiv ρM.vars ρN.vars).sum_comp, Fintype.sum_prod_type, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    congr 2
    · funext j
      dsimp only [ρ]
      rw [Fin.addCases_left]
      rcases ρM.read j with i | i <;> simp [Fin.appendEquiv]
    · funext j
      dsimp only [ρ]
      rw [Fin.addCases_right]
      rcases ρN.read j with i | i <;> simp [Fin.appendEquiv]

/-- The one-leg-first product of realized complex maps, the legs of the second factor the successors. -/
theorem physHoldsC_mul_cons {m : ℕ} {s t r : Shape R.letters} (M : (Fin 1 → Fin q) → Matrix ⟦r⟧ ⟦t⟧ ℂ)
    (N : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) (hM : PhysHoldsC PF M) (hN : PhysHoldsC PF N) :
    PhysHoldsC PF fun u : Fin (m + 1) → Fin q => M (fun _ => u 0) * N (fun j => u j.succ) := by
  have h := physHoldsC_reindex (Fin.cast (Nat.add_comm 1 m)) (physHoldsC_mul M N hM hN)
  refine physHoldsC_congr h (funext fun u => ?_)
  congr 2
  · funext i
    exact congrArg u (Fin.ext (by simp [Fin.fin_one_eq_zero i]))
  · funext j
    exact congrArg u (Fin.ext (by simp))

/-- **The product of one-leg maps along a word of sorts**: the map of the sort of each position read on its leg, in
the order of the word. -/
def legProdC {σ : Type} {r : Shape R.letters} (f : σ → (Fin 1 → Fin q) → Matrix ⟦r⟧ ⟦r⟧ ℂ) :
    (w : List σ) → (Fin w.length → Fin q) → Matrix ⟦r⟧ ⟦r⟧ ℂ
  | [], _ => 1
  | [s], u => f s fun _ => u ⟨0, Nat.zero_lt_one⟩
  | s :: s' :: w, u => f s (fun _ => u ⟨0, Nat.succ_pos _⟩) * legProdC f (s' :: w) fun j => u j.succ

/-- **Products of realized one-leg maps along a word are realized.** -/
theorem physHoldsC_legProd {σ : Type} {r : Shape R.letters} (f : σ → (Fin 1 → Fin q) → Matrix ⟦r⟧ ⟦r⟧ ℂ) :
    ∀ w : List σ, (∀ s ∈ w, PhysHoldsC PF (f s)) → PhysHoldsC PF (legProdC f w)
  | [], _ => by
    have h1 := (physHolds_iff_C (PF := PF) (fun _ : Fin 0 → Fin q => (1 : Matrix ⟦r⟧ ⟦r⟧ L.K))).1
      (physHolds_one r)
    refine physHoldsC_congr h1 (funext fun _ => ?_)
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  | [s], h => by
    refine physHoldsC_congr (h s (List.mem_singleton_self s)) (funext fun u => ?_)
    show f s u = f s fun _ => u ⟨0, Nat.zero_lt_one⟩
    congr 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl
  | s :: s' :: w, h => physHoldsC_mul_cons (f s) (legProdC f (s' :: w)) (h s List.mem_cons_self)
      (physHoldsC_legProd f (s' :: w) fun x hx => h x (List.mem_cons_of_mem s hx))

/-- A product along a word vanishes when one of its factors does. -/
theorem legProdC_eq_zero {σ : Type} {r : Shape R.letters} (f : σ → (Fin 1 → Fin q) → Matrix ⟦r⟧ ⟦r⟧ ℂ) :
    ∀ (w : List σ) (u : Fin w.length → Fin q) (t : Fin w.length), f (w.get t) (fun _ => u t) = 0 →
      legProdC f w u = 0
  | [], _, t, _ => t.elim0
  | [s], u, t, h => by
    rcases t with ⟨_ | n, ht⟩
    · exact h
    · exact absurd ht (by simp)
  | s :: s' :: w, u, t, h => by
    refine Fin.cases (fun h => ?_) (fun t h => ?_) t h
    · show f s _ * _ = 0
      have h' : (f s fun _ => u ⟨0, Nat.succ_pos _⟩) = 0 := h
      rw [h', Matrix.zero_mul]
    · show _ * legProdC f (s' :: w) _ = 0
      rw [legProdC_eq_zero f (s' :: w) (fun j => u j.succ) t h, Matrix.mul_zero]

end SymPlGH.Evaluation.Odd.Record
