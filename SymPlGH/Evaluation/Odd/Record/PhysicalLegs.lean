module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrame

/-!
# Physical realization: openings, reindexing, sums and products

Lemma 13.19 (opened points), Lemma 13.28 (on the free legs code COPY, symmetric exchanges and counit are used,
so that any number of occurrences gives one actual tensor at the boundary of the frame and the remaining free legs,
followed by a fixed linear reading), Lemma 15.19.

* The opening of a product is the Kronecker product of the openings, the typed legs split into the
  two blocks (`opening_prod`); every opening is a coisometry (`opening_coiso`).
* A diagram whose opening factors through the opening of its source (`O_t F = c W O_s`) is
  intertwined with `W` and rooted (`opening_factor`).
* Reindexing and summing legs act on the reduction only (`physHolds_reindex`, `physHolds_sumLast`);
  identities and products of realized maps are realized (`physHolds_one`, `physHolds_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation}

/-! ## Reduction lemmas -/

/-- The reduction after reindexing the legs along `σ`. -/
def LegReduction.reindex {P m m' : ℕ} (ρ : LegReduction P m) (σ : Fin m → Fin m') : LegReduction P m' where
  vars := ρ.vars
  read i := Sum.map σ id (ρ.read i)

/-- Applying a reindexed leg reduction is applying the reduction at the reindexed leg values. -/
theorem LegReduction.apply_reindex {P m m' q : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (ρ : LegReduction P m) (σ : Fin m → Fin m') (T : (Fin P → Fin q) → Matrix α β ℂ) (u : Fin m' → Fin q) :
    (ρ.reindex σ).apply T u = ρ.apply T (u ∘ σ) := by
  unfold LegReduction.apply LegReduction.reindex
  refine Finset.sum_congr rfl fun v _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  funext i
  show Sum.elim u v (Sum.map σ id (ρ.read i)) = Sum.elim (u ∘ σ) v (ρ.read i)
  cases ρ.read i <;> rfl

/-- The reduction after summing the last leg: the last leg becomes the first summed variable. -/
def LegReduction.sumLast {P m : ℕ} (ρ : LegReduction P (m + 1)) : LegReduction P m where
  vars := ρ.vars + 1
  read i := Sum.elim (fun j => Fin.lastCases (Sum.inr 0) (fun j' => Sum.inl j') j)
    (fun k => Sum.inr k.succ) (ρ.read i)

/-- Applying the reduction that sums the last leg is the sum over its values. -/
theorem LegReduction.apply_sumLast {P m q : ℕ} {α β : Type} [Fintype α] [Fintype β]
    (ρ : LegReduction P (m + 1)) (T : (Fin P → Fin q) → Matrix α β ℂ) (u : Fin m → Fin q) :
    ρ.sumLast.apply T u = ∑ c, ρ.apply T (Fin.snoc u c) := by
  unfold LegReduction.apply LegReduction.sumLast
  rw [← (Fin.consEquiv fun _ : Fin (ρ.vars + 1) => Fin q).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun v _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  funext i
  show Sum.elim u ((Fin.consEquiv fun _ : Fin (ρ.vars + 1) => Fin q) (c, v))
    (Sum.elim (fun j => Fin.lastCases (Sum.inr 0) (fun j' => Sum.inl j') j) (fun k => Sum.inr k.succ)
      (ρ.read i)) = Sum.elim (Fin.snoc u c) v (ρ.read i)
  rcases ρ.read i with j | k
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [Fin.consEquiv]
    · simp [Fin.consEquiv]
  · simp [Fin.consEquiv]

/-! ## Typed legs of a concatenation -/

/-- **The typed legs of a concatenated block** are pairs of typed legs of the two blocks. -/
def TypedLegs.appendEquiv {q : ℕ} {S : Type} (legSet : S → Finset (Fin q)) {k l : ℕ} (τ : Fin k → S)
    (τ' : Fin l → S) : TypedLegs legSet (Fin.append τ τ') ≃ TypedLegs legSet τ × TypedLegs legSet τ' where
  toFun u := (u.left, u.right)
  invFun p := ⟨Fin.append p.1.1 p.2.1, fun i => by
    refine Fin.addCases (motive := fun i => Fin.append p.1.1 p.2.1 i ∈ legSet (Fin.append τ τ' i))
      (fun j => ?_) (fun j => ?_) i
    · simpa using p.1.2 j
    · simpa using p.2.2 j⟩
  left_inv u := by
    refine Subtype.ext (funext fun i => ?_)
    refine Fin.addCases (motive := fun i => Fin.append (u.left).1 (u.right).1 i = u.1 i) (fun j => ?_)
      (fun j => ?_) i
    · simp [TypedLegs.left]
    · simp [TypedLegs.right]
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    ext i <;> simp [TypedLegs.left, TypedLegs.right]

/-- The left part of typed legs over `τ ++ τ'` is their first `k` values. -/
theorem TypedLegs.left_val {q : ℕ} {S : Type} {legSet : S → Finset (Fin q)} {k l : ℕ} {τ : Fin k → S}
    {τ' : Fin l → S} (u : TypedLegs legSet (Fin.append τ τ')) (i : Fin k) :
    (u.left).1 i = u.1 (Fin.castAdd l i) := rfl

/-- The right part of typed legs over `τ ++ τ'` is their last `l` values. -/
theorem TypedLegs.right_val {q : ℕ} {S : Type} {legSet : S → Finset (Fin q)} {k l : ℕ} {τ : Fin k → S}
    {τ' : Fin l → S} (u : TypedLegs legSet (Fin.append τ τ')) (i : Fin l) :
    (u.right).1 i = u.1 (Fin.natAdd k i) := rfl

variable {R : RecordDatum L} {q : ℕ} (PF : PhysicalFrame R q)

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

namespace PhysicalFrame

/-- The rows of the opening of a product, split into the rows of the two openings. -/
def splitRows {s t : Shape R.letters} (a : PF.Attach s) (b : PF.Attach t) :
    (⟦s⟧ × ⟦t⟧) × PF.Typed (Fin.append (Attach.sorts PF a) (Attach.sorts PF b)) ≃
      (⟦s⟧ × PF.Typed (Attach.sorts PF a)) × (⟦t⟧ × PF.Typed (Attach.sorts PF b)) :=
  ((Equiv.refl _).prodCongr (TypedLegs.appendEquiv PF.legSet _ _)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- The letters chart of every word is a coisometry. -/
theorem lettersChart_coiso : ∀ w : List (Fin R.letters), PF.lettersChart w * (PF.lettersChart w)ᴴ = 1
  | [] => by
    ext x y
    simp [lettersChart, Matrix.mul_apply]
    exact Fintype.card_unit
  | a :: w => by
    change (PF.letChart a ⊗ₖ PF.lettersChart w) * (PF.letChart a ⊗ₖ PF.lettersChart w)ᴴ = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, PF.letChart_coiso,
      lettersChart_coiso w, Matrix.one_kronecker_one]

/-- **Every opening is a coisometry.** -/
theorem opening_coiso : ∀ (s : Shape R.letters) (a : PF.Attach s), PF.opening s a * (PF.opening s a)ᴴ = 1
  | .ref, a => PF.blockOpen_coiso a.2
  | .word w, _ => by
    ext ⟨x, u⟩ ⟨x', u'⟩
    have hu : u = u' := Subtype.ext (funext fun i => i.elim0)
    have := congrFun (congrFun (PF.lettersChart_coiso w) x) x'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
    simp only [opening, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, hu, and_true]
    exact this
  | .prod s t, (a, b) => by
    show (PF.opening s a ⊗ₖ PF.opening t b).submatrix (PF.splitRows a b) id *
      ((PF.opening s a ⊗ₖ PF.opening t b).submatrix (PF.splitRows a b) id)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, opening_coiso s a, opening_coiso t b,
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The opening of a shape absorbs the range projection. -/
theorem opening_mul_rangeProj (s : Shape R.letters) (a : PF.Attach s) :
    PF.opening s a * PF.rangeProj s a = PF.opening s a := by
  rw [rangeProj, ← Matrix.mul_assoc, PF.opening_coiso, Matrix.one_mul]

/-- The range projection is idempotent. -/
theorem rangeProj_idem (s : Shape R.letters) (a : PF.Attach s) :
    PF.rangeProj s a * PF.rangeProj s a = PF.rangeProj s a := by
  calc PF.rangeProj s a * PF.rangeProj s a
      = (PF.opening s a)ᴴ * (PF.opening s a * (PF.opening s a)ᴴ) * PF.opening s a := by
        simp only [rangeProj, Matrix.mul_assoc]
    _ = PF.rangeProj s a := by rw [PF.opening_coiso, Matrix.mul_one]; rfl

end PhysicalFrame

open PhysicalFrame

/-- **A map whose opening factors through the opening of its source** (`O_t F = W O_s`, `O_s` a
coisometry) is intertwined with `W` and rooted: it maps the range of `O_sᴴ` into the range of
`O_tᴴ`. -/
theorem opening_factor {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β]
    {Ot : Matrix α γ ℂ} {Os : Matrix β δ ℂ} {F : Matrix γ δ ℂ} {W : Matrix α β ℂ}
    (hs : Os * Osᴴ = 1) (h : Ot * F = W * Os) :
    Ot * F * Osᴴ = W ∧ Otᴴ * Ot * F * (Osᴴ * Os) = Otᴴ * Ot * F := by
  refine ⟨by rw [h, Matrix.mul_assoc, hs, Matrix.mul_one], ?_⟩
  calc Otᴴ * Ot * F * (Osᴴ * Os) = Otᴴ * (Ot * F) * Osᴴ * Os := by simp only [Matrix.mul_assoc]
    _ = Otᴴ * W * (Os * Osᴴ) * Os := by rw [h]; simp only [Matrix.mul_assoc]
    _ = Otᴴ * Ot * F := by rw [hs, Matrix.mul_one, Matrix.mul_assoc Otᴴ Ot F, h, Matrix.mul_assoc]

/-- **Realization from a factorization of the opening** (the form in which the frame operations are
checked): a diagram whose opening is `c • W` times the opening of its source satisfies the
intertwining and rootedness clauses of `PhysHolds`. -/
theorem PhysicalFrame.read_of_factor {s t : Shape R.letters} {a : PF.Attach s} {b : PF.Attach t}
    (F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b)) (W : Matrix (⟦t⟧ × PF.Typed (Attach.sorts PF b))
      (⟦s⟧ × PF.Typed (Attach.sorts PF a)) ℂ)
    (h : PF.opening t b * PF.B.read' F = W * PF.opening s a) :
    PF.opening t b * PF.B.read' F * (PF.opening s a)ᴴ = W ∧
      PF.rangeProj t b * PF.B.read' F * PF.rangeProj s a = PF.rangeProj t b * PF.B.read' F := by
  obtain ⟨h1, h2⟩ := opening_factor (PF.opening_coiso s a) h
  refine ⟨h1, ?_⟩
  simpa only [rangeProj, Matrix.mul_assoc] using h2

/-- **A map without legs from a factorization of its opening** (the form of the base fields): for
every attachment of the source, a target attachment with the same legs in the same order of sorts
and a diagram whose opening is a nonzero multiple of the map (the legs passing unchanged) times the
opening of the source. -/
theorem physHolds_const {s t : Shape R.letters} {T : Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : ∀ a : PF.Attach s, ∃ (b : PF.Attach t) (hb : Attach.legs PF b = Attach.legs PF a)
      (F : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b)) (c : ℂ), c ≠ 0 ∧
      (∀ i, Attach.sorts PF b i = Attach.sorts PF a (Fin.cast hb i)) ∧
      PF.opening t b * PF.B.read' F = (c • PF.withSpectators (P := 0)
        (finCongr (hb.trans (Nat.zero_add _).symm)) (fun _ => T.map L.complexEmbedding)) * PF.opening s a) :
    PhysHolds PF (m := 0) fun _ => T := by
  intro a
  obtain ⟨b, hb, F, c, hc, hsort, hF⟩ := h a
  obtain ⟨h1, h2⟩ := PF.read_of_factor F _ hF
  refine ⟨b, 0, Fin.elim0, finCongr (hb.trans (Nat.zero_add _).symm), ⟨0, Fin.elim0⟩,
    fun _ => T.map L.complexEmbedding, F, c, hc, fun i => ?_, fun w hw => absurd (fun j => j.elim0) hw,
    h1, h2, ?_⟩
  · rw [hsort, Fin.elim0_append]
    congr 1
  · funext u
    simp [LegReduction.apply]

/-! ## Reindexing, sums, identities -/

variable {PF}

/-- Physical realization is preserved by reindexing the legs. -/
theorem physHolds_reindex {m m' : ℕ} {s t : Shape R.letters} {T : (Fin m → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K}
    (σ : Fin m → Fin m') (h : PhysHolds PF T) : PhysHolds PF fun u : Fin m' → Fin q => T (u ∘ σ) := by
  intro a
  obtain ⟨b, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, hroot, hT⟩ := h a
  refine ⟨b, P, τ, e, ρ.reindex σ, T', F, c, hc, hsort, hoff, hread, hroot, funext fun u => ?_⟩
  rw [LegReduction.apply_reindex]
  exact congrFun hT (u ∘ σ)

/-- Physical realization is preserved by summing over the last leg. -/
theorem physHolds_sumLast {m : ℕ} {s t : Shape R.letters} {T : (Fin (m + 1) → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K}
    (h : PhysHolds PF T) : PhysHolds PF fun u : Fin m → Fin q => ∑ c, T (Fin.snoc u c) := by
  intro a
  obtain ⟨b, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, hroot, hT⟩ := h a
  refine ⟨b, P, τ, e, ρ.sumLast, T', F, c, hc, hsort, hoff, hread, hroot, funext fun u => ?_⟩
  rw [LegReduction.apply_sumLast]
  simp only [← congrFun hT]
  ext x y
  simp [Matrix.map_apply, Matrix.sum_apply, map_sum]

/-- The identity with spectators is the identity. -/
theorem withSpectators_one {s : Shape R.letters} {k : ℕ} {σ : Fin k → PF.LegSort} :
    PF.withSpectators (s := s) (t := s) (σ := σ) (σ' := σ) (finCongr (Nat.zero_add k).symm)
      (fun _ : Fin 0 → Fin q => 1) = 1 := by
  ext ⟨y, u⟩ ⟨x, u'⟩
  have e : ∀ i : Fin k, (finCongr (Nat.zero_add k).symm).symm (Fin.natAdd 0 i) = i := fun i => by
    ext
    simp
  simp only [withSpectators, Matrix.of_apply, e, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : u = u'
  · subst h
    simp
  · have h' : ¬ u.1 = u'.1 := fun h'' => h (Subtype.ext h'')
    simp [h, h']

/-- The identity of a shape is physically realized. -/
theorem physHolds_one (s : Shape R.letters) : PhysHolds PF (m := 0) (s := s) (t := s) fun _ => 1 := by
  intro a
  refine ⟨a, 0, Fin.elim0, finCongr (Nat.zero_add _).symm, ⟨0, Fin.elim0⟩, fun _ => 1, .id _, 1, one_ne_zero,
    fun i => ?_, fun w hw => absurd (fun j => j.elim0) hw, ?_, ?_, ?_⟩
  · rw [Fin.elim0_append]
    simp
  · change PF.opening s a * 1 * (PF.opening s a)ᴴ = _
    rw [Matrix.mul_one, PF.opening_coiso, one_smul, withSpectators_one]
  · change PF.rangeProj s a * 1 * PF.rangeProj s a = PF.rangeProj s a * 1
    simp only [Matrix.mul_one]
    exact PF.rangeProj_idem s a
  · funext u
    simp [LegReduction.apply, Matrix.map_one]

/-- A product through an intertwined middle factor splits as a product of two sandwiched factors. -/
theorem split_through {α β γ δ ε ζ : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype ε] [Fintype α]
    (A : Matrix α β ℂ) (W : Matrix β γ ℂ) (B : Matrix δ γ ℂ) (Fm : Matrix γ ε ℂ) (E : Matrix ε ζ ℂ)
    (hA : A * (Aᴴ * A) = A) (hW : Aᴴ * A * W * (Bᴴ * B) = Aᴴ * A * W) :
    A * (W * Fm) * E = (A * W * Bᴴ) * (B * Fm * E) := by
  calc A * (W * Fm) * E = A * (Aᴴ * A) * W * Fm * E := by rw [hA]; simp only [Matrix.mul_assoc]
    _ = A * (Aᴴ * A * W * (Bᴴ * B)) * Fm * E := by rw [hW]; simp only [Matrix.mul_assoc]
    _ = A * (Aᴴ * A) * W * Bᴴ * (B * Fm * E) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA]

/-! ## Products -/

/-- The bookkeeping of the legs of a product: the new legs of the outer factor, then those of the inner
factor, then the spectators. -/
def mulLegs {kM PM kN PN k : ℕ} (eM : Fin kM ≃ Fin (PM + kN)) (eN : Fin kN ≃ Fin (PN + k)) :
    Fin kM ≃ Fin ((PM + PN) + k) :=
  (eM.trans ((finSumFinEquiv.symm.trans ((Equiv.refl (Fin PM)).sumCongr eN)).trans finSumFinEquiv)).trans
    (finCongr (Nat.add_assoc PM PN k).symm)

/-- The product leg equivalence sends a shifted leg of the second factor to the shifted leg. -/
theorem mulLegs_apply_natAdd {PM kN PN k : ℕ} (eN : Fin kN ≃ Fin (PN + k))
    (y : Fin kN) : (finSumFinEquiv.symm.trans ((Equiv.refl (Fin PM)).sumCongr eN)).trans finSumFinEquiv
      (Fin.natAdd PM y) = Fin.natAdd PM (eN y) := by
  simp

/-- The product leg equivalence fixes the new legs of the first factor. -/
theorem mulLegs_apply_castAdd {PM kN PN k : ℕ} (eN : Fin kN ≃ Fin (PN + k))
    (j : Fin PM) : (finSumFinEquiv.symm.trans ((Equiv.refl (Fin PM)).sumCongr eN)).trans finSumFinEquiv
      (Fin.castAdd kN j) = Fin.castAdd (PN + k) j := by
  simp

/-- The inverse product leg equivalence on a spectator composes the two inverse leg equivalences. -/
theorem mulLegs_symm_spect {kM PM kN PN k : ℕ} (eM : Fin kM ≃ Fin (PM + kN)) (eN : Fin kN ≃ Fin (PN + k))
    (i : Fin k) : (mulLegs eM eN).symm (Fin.natAdd (PM + PN) i) =
      eM.symm (Fin.natAdd PM (eN.symm (Fin.natAdd PN i))) := by
  rw [Equiv.symm_apply_eq]
  simp only [mulLegs, Equiv.trans_apply, Equiv.apply_symm_apply, mulLegs_apply_natAdd eN]
  ext
  simp [Nat.add_assoc]

/-- The inverse product leg equivalence on an outer new leg is the inverse leg equivalence of the
first factor. -/
theorem mulLegs_symm_outer {kM PM kN PN k : ℕ} (eM : Fin kM ≃ Fin (PM + kN)) (eN : Fin kN ≃ Fin (PN + k))
    (j : Fin PM) : (mulLegs eM eN).symm (Fin.castAdd k (Fin.castAdd PN j)) = eM.symm (Fin.castAdd kN j) := by
  rw [Equiv.symm_apply_eq]
  simp only [mulLegs, Equiv.trans_apply, Equiv.apply_symm_apply, mulLegs_apply_castAdd eN]
  ext
  simp

/-- The inverse product leg equivalence on an inner new leg composes the two inverse leg
equivalences. -/
theorem mulLegs_symm_inner {kM PM kN PN k : ℕ} (eM : Fin kM ≃ Fin (PM + kN)) (eN : Fin kN ≃ Fin (PN + k))
    (j : Fin PN) : (mulLegs eM eN).symm (Fin.castAdd k (Fin.natAdd PM j)) =
      eM.symm (Fin.natAdd PM (eN.symm (Fin.castAdd k j))) := by
  rw [Equiv.symm_apply_eq]
  simp only [mulLegs, Equiv.trans_apply, Equiv.apply_symm_apply, mulLegs_apply_natAdd eN]
  ext
  simp

/-- With spectators, the product of two maps with legs is the product of the maps with the legs
split between them. -/
theorem withSpectators_mul {s t r : Shape R.letters} {kM PM kN PN k : ℕ} {σM : Fin kM → PF.LegSort}
    {σN : Fin kN → PF.LegSort} {σ : Fin k → PF.LegSort} {τM : Fin PM → PF.LegSort}
    (eM : Fin kM ≃ Fin (PM + kN)) (eN : Fin kN ≃ Fin (PN + k))
    (hM : ∀ i, σM i = Fin.append τM σN (eM i))
    (TM : (Fin PM → Fin q) → Matrix ⟦r⟧ ⟦t⟧ ℂ) (TN : (Fin PN → Fin q) → Matrix ⟦t⟧ ⟦s⟧ ℂ) :
    PF.withSpectators (σ := σN) (σ' := σM) eM TM * PF.withSpectators (σ := σ) (σ' := σN) eN TN =
      PF.withSpectators (mulLegs eM eN)
        (fun w => TM (fun j => w (Fin.castAdd PN j)) * TN (fun j => w (Fin.natAdd PM j))) := by
  refine Matrix.ext fun zw xu => ?_
  obtain ⟨z, w⟩ := zw
  obtain ⟨x, u⟩ := xu
  have typed : ∀ i, w.1 (eM.symm (Fin.natAdd PM i)) ∈ PF.legSet (σN i) := fun i => by
    have h := w.2 (eM.symm (Fin.natAdd PM i))
    rwa [hM, Equiv.apply_symm_apply, Fin.append_right] at h
  let y : PF.Typed σN := ⟨fun i => w.1 (eM.symm (Fin.natAdd PM i)), typed⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [withSpectators, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single y
    (fun v _ hv => Finset.sum_eq_zero fun y' _ => by
      have : ¬ (fun i => w.1 (eM.symm (Fin.natAdd PM i))) = v.1 := fun h => hv (Subtype.ext h).symm
      simp [this]) (by simp)]
  simp only [y, ite_true, mul_ite, mul_zero, mulLegs_symm_spect, mulLegs_symm_outer, mulLegs_symm_inner]
  split_ifs with h
  · rw [Matrix.mul_apply]
  · simp

/-- **Products are realized physically**: the composite of the two diagrams, the new legs of the inner
factor spectators of the outer one. -/
theorem physHolds_mul {m m' : ℕ} {s t r : Shape R.letters} (M : (Fin m → Fin q) → Matrix ⟦r⟧ ⟦t⟧ L.K)
    (N : (Fin m' → Fin q) → Matrix ⟦t⟧ ⟦s⟧ L.K) (hM : PhysHolds PF M) (hN : PhysHolds PF N) :
    PhysHolds PF fun u => M (fun i => u (Fin.castAdd m' i)) * N (fun j => u (Fin.natAdd m j)) := by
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
    rw [Matrix.map_mul, hM', hN']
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

end SymPlGH.Evaluation.Odd.Record
