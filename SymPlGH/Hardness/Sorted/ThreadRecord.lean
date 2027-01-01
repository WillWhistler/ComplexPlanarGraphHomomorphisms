module

public import SymPlGH.Hardness.Sorted.ThreadStart
public import SymPlGH.Hardness.Sorted.ThreadMapNet

/-!
# Thread: the threaded map of the run

Theorem 29.2. At the end of the run (no landing dart
left) the final tie and the apex close the map; its vertices, read through
the labels, are the rows and the parts of the last network `H.N h`, and the
map is a `Thread.ThreadedMap` (`exists_threadedMap`).

* The vertex of a dart is read from one dart of the run map below it
  (`baseDart`); a row vertex is its row number, a column vertex the index of
  its part in `VL` (`roleOf`).
* The ports `x_i` of the apex are the corners of the face of the end
  (`omega_end_linked`, `omega_end_separated`), in the order
  `(r₁, ρ₀, ρ_h, r₂)` (linked, `π = swap 2 3`) or `(r₁, ρ₀, r₂, ρ_h)`
  (separated, `π = 1`).
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.ThreadRecord

open SymPlGH.Join SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Source.PermutationSystem
  SymPlGH.Hardness.Sorted.ThreadMap SymPlGH.Hardness.Sorted.ThreadWalk
  SymPlGH.Hardness.Sorted.ThreadParts SymPlGH.Hardness.Sorted.ThreadRun
  SymPlGH.Hardness.Sorted.ThreadExtra SymPlGH.Hardness.Sorted.ThreadFace
  SymPlGH.Hardness.Sorted.ThreadApex SymPlGH.Hardness.Sorted.ThreadClose

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Row numbers -/

/-- Converting a number in range to a row index and back gives the number. -/
alias rowNat_rowOfNat := SymPlGH.Hardness.Sorted.Thread.rowNat_rowOfNat

/-- A number below the base is an old row. -/
theorem rowOfNat_lt {base h n : ℕ} (hn : n < base) : Thread.rowOfNat base h n = .inl ⟨n, hn⟩ := by
  simp [Thread.rowOfNat, hn]

/-- The number `base + k` is the `k`-th new row. -/
theorem rowOfNat_add {base h k : ℕ} (hk : k ≤ h) :
    Thread.rowOfNat base h (base + k) = .inr ⟨k, by omega⟩ := by
  unfold Thread.rowOfNat
  simp only [show ¬ base + k < base by omega, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
  omega

/-! ### Cyclic order -/

/-- The four corners of a cyclic quadruple are distinct. -/
theorem Cyc4.injective {γ : Type} {φ : Equiv.Perm γ} {c : Fin 4 → γ} (h : Cyc4 φ c) :
    Function.Injective c := by
  obtain ⟨n₁, n₂, n₃, h1, h12, h23, e1, e2, e3, hret⟩ := h
  have key : ∀ a b : ℕ, a < b → b ≤ n₃ → (φ ^ a) (c 0) ≠ (φ ^ b) (c 0) := by
    intro a b hab hb e
    apply hret (b - a) (by omega) (by omega)
    apply (φ ^ a).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
    exact e.symm
  let p : Fin 4 → ℕ := ![0, n₁, n₂, n₃]
  have hc : ∀ i, c i = (φ ^ p i) (c 0) := by
    intro i; fin_cases i
    · simp [p]
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
  have hp : ∀ i, p i ≤ n₃ := by
    intro i; fin_cases i <;> simp [p] <;> omega
  have hpi : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> omega
  intro i j hij
  rw [hc i, hc j] at hij
  rcases lt_trichotomy (p i) (p j) with hlt | heq | hgt
  · exact absurd hij (key _ _ hlt (hp j))
  · exact hpi heq
  · exact absurd hij.symm (key _ _ hgt (hp i))

/-! ### Rows along vertices and ties -/

/-- The row index is constant on the vertices of rows. -/
theorem rowIdx_of_sameCycle {T : PermutationSystem D} {row : D → Bool} {rowIdx : D → ℕ}
    (hrow : ∀ z, row (T.left z) = row z) (rconst : ∀ z, row z = true → rowIdx (T.left z) = rowIdx z)
    {x y : D} (hx : row x = true) (h : T.left.SameCycle x y) : rowIdx x = rowIdx y := by
  obtain ⟨n, rfl⟩ := h
  have hp : ∀ m : ℕ, ∀ z, row ((T.left ^ m) z) = row z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro z; rw [pow_succ', Equiv.Perm.mul_apply, hrow, ih]
  have hpow : ∀ m : ℕ, ∀ z, row z = true → rowIdx ((T.left ^ m) z) = rowIdx z := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro z hz
      rw [pow_succ', Equiv.Perm.mul_apply, rconst _ (by rw [hp]; exact hz), ih z hz]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp [hpow m x hx]
  · rw [zpow_neg, zpow_natCast]
    have hr : row ((T.left ^ m)⁻¹ x) = true := by
      rw [← hx, ← hp m ((T.left ^ m)⁻¹ x)]; simp
    have := hpow m ((T.left ^ m)⁻¹ x) hr
    rw [show (T.left ^ m) ((T.left ^ m)⁻¹ x) = x by simp] at this
    rw [← this]

variable {β : Type} [DecidableEq β] {ι κ : Type}

/-- The other end of a tie lies on the same side. -/
theorem row_right_of_notK {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ}
    {nx : ℕ} {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {d : D}
    {R : List D} {base m : ℕ} {ts : ℕ → Thread.Edge} {tieD : ℕ → D}
    (P : PInv T row o vc nx isK sg rowIdx VL d R) (X : XInv base T row vc isK rowIdx VL m ts tieD)
    (hrow : ∀ z, row (T.left z) = row z) (hinv : Function.Involutive T.right) {z : D}
    (hz : isK z = false) : row (T.right z) = row z := by
  cases hr : row z
  · obtain ⟨q, hq, q', hq', -, e, -⟩ := X.tieCol z hz hr
    rw [← row_of_sameCycle hrow ((P.hvc _ _).mpr e), P.repCol q' hq']
  · by_contra hne
    have hr' : row (T.right z) = false := by simpa using hne
    obtain ⟨q, hq, q', hq', -, e, -⟩ := X.tieCol (T.right z) (by rw [P.kR]; exact hz) hr'
    rw [hinv] at e
    have := row_of_sameCycle hrow ((P.hvc _ _).mpr e)
    rw [P.repCol q' hq', hr] at this
    cases this

/-! ### The dart below a dart of the closed map -/

/-- The dart of the run map below a dart after the final tie. -/
def tieDart (b0 d : D) : D ⊕ (Fin 1 × Bool) → D
  | .inl z => z
  | .inr (_, true) => b0
  | .inr (_, false) => d

/-- The dart of the run map below a dart of the closed map (the apex darts
below `x_i`). -/
def baseDart (b0 d : D) (x : Fin 4 → D ⊕ (Fin 1 × Bool)) :
    (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool) → D
  | .inl y => tieDart b0 d y
  | .inr (i, _) => tieDart b0 d (x i)

/-- The darts at the apex. -/
def isApex {α : Type} : α ⊕ (Fin 4 × Bool) → Bool
  | .inr (_, true) => true
  | _ => false

/-- A dart is an apex dart exactly when it is one of the four apex edge darts. -/
theorem isApex_iff {α : Type} (z : α ⊕ (Fin 4 × Bool)) : isApex z = true ↔ ∃ i, z = ed i := by
  rcases z with y | ⟨i, _ | _⟩ <;> simp [isApex, ed]

/-- The tie vertex labelling is the labelling of the tie dart. -/
theorem tieVc_eq (vc : D → ℕ) (b0 d : D) (y : D ⊕ (Fin 1 × Bool)) :
    tieVc vc b0 d y = vc (tieDart b0 d y) := by
  rcases y with _ | ⟨_, _ | _⟩ <;> rfl

/-- Away from the apex, the apex vertex labelling is the labelling of the base dart. -/
theorem apexVc_eq (vc : D → ℕ) (b0 d : D) (x : Fin 4 → D ⊕ (Fin 1 × Bool)) (N : ℕ)
    {z : (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool)} (hz : isApex z = false) :
    apexVc (tieVc vc b0 d) x N z = vc (baseDart b0 d x z) := by
  rcases z with y | ⟨i, _ | _⟩
  · exact tieVc_eq vc b0 d y
  · exact tieVc_eq vc b0 d (x i)
  · simp [isApex] at hz

/-- The apex vertex labelling is `N` at the apex. -/
theorem apexVc_apex (L : D ⊕ (Fin 1 × Bool) → ℕ) (x : Fin 4 → D ⊕ (Fin 1 × Bool)) (N : ℕ)
    {z : (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool)} (hz : isApex z = true) : apexVc L x N z = N := by
  rcases z with y | ⟨i, _ | _⟩ <;> simp_all [isApex, apexVc]

/-! ### Roles of the vertices -/

/-- The role of the vertex of a dart: its row number, or the index of its part. -/
def roleOf (base h : ℕ) (row : D → Bool) (rowIdx vc : D → ℕ) {n : ℕ} (rep : Fin n → D) (y : D) :
    Thread.RowIx base h ⊕ Fin n :=
  if row y then .inl (Thread.rowOfNat base h (rowIdx y))
  else if hy : ∃ i, vc (rep i) = vc y then .inr hy.choose else .inl (Thread.rowOfNat base h 0)

section Role

variable {base h : ℕ} {row : D → Bool} {rowIdx vc : D → ℕ} {n : ℕ} {rep : Fin n → D}

/-- A row dart has the row role of its index. -/
theorem roleOf_row {y : D} (hy : row y = true) :
    roleOf base h row rowIdx vc rep y = .inl (Thread.rowOfNat base h (rowIdx y)) := by
  simp [roleOf, hy]

/-- A column dart has the part role of its representative. -/
theorem roleOf_col (hcov : ∀ y, row y = false → ∃ i, vc (rep i) = vc y)
    (huniq : ∀ i j, vc (rep i) = vc (rep j) → i = j) {y : D} (hy : row y = false) {i : Fin n}
    (hi : vc (rep i) = vc y) : roleOf base h row rowIdx vc rep y = .inr i := by
  simp only [roleOf, hy, Bool.false_eq_true, ↓reduceIte]
  split
  · next hh => exact congrArg Sum.inr (huniq _ _ (hh.choose_spec.trans hi.symm))
  · next hh => exact absurd (hcov y hy) hh

/-- Two darts have the same role exactly when they have the same vertex. -/
theorem roleOf_eq_iff (hrowv : ∀ y y', vc y = vc y' → row y = row y')
    (hridx : ∀ y y', row y = true → vc y = vc y' → rowIdx y = rowIdx y')
    (hrinj : ∀ y y', row y = true → row y' = true → rowIdx y = rowIdx y' → vc y = vc y')
    (hbound : ∀ y, row y = true → rowIdx y < base + h + 1)
    (hcov : ∀ y, row y = false → ∃ i, vc (rep i) = vc y)
    (huniq : ∀ i j, vc (rep i) = vc (rep j) → i = j) (y y' : D) :
    roleOf base h row rowIdx vc rep y = roleOf base h row rowIdx vc rep y' ↔ vc y = vc y' := by
  constructor
  · intro e
    cases hy : row y <;> cases hy' : row y'
    · rw [roleOf_col hcov huniq hy (hcov y hy).choose_spec,
        roleOf_col hcov huniq hy' (hcov y' hy').choose_spec] at e
      have := Sum.inr_injective e
      rw [← (hcov y hy).choose_spec, ← (hcov y' hy').choose_spec, this]
    · rw [roleOf_col hcov huniq hy (hcov y hy).choose_spec, roleOf_row hy'] at e
      cases e
    · rw [roleOf_row hy, roleOf_col hcov huniq hy' (hcov y' hy').choose_spec] at e
      cases e
    · rw [roleOf_row hy, roleOf_row hy'] at e
      have e' := congrArg Thread.rowNat (Sum.inl_injective e)
      rw [rowNat_rowOfNat (hbound y hy), rowNat_rowOfNat (hbound y' hy')] at e'
      exact hrinj y y' hy hy' e'
  · intro e
    have hr := hrowv y y' e
    cases hy : row y
    · have hy' : row y' = false := hr ▸ hy
      rw [roleOf_col hcov huniq hy (hcov y hy).choose_spec,
        roleOf_col hcov huniq hy' ((hcov y hy).choose_spec.trans e)]
    · have hy' : row y' = true := hr ▸ hy
      rw [roleOf_row hy, roleOf_row hy', hridx y y' hy e]

end Role

/-! ### Kinds -/

/-- The kind of a dart of the run map: `K`-edges by the sign at their column
end, ties by their side. -/
def kindD (T : PermutationSystem D) (row isK sg : D → Bool) (y : D) : Fin 5 :=
  if isK y then (if (if row y then sg (T.right y) else sg y) then 0 else 1)
  else if row y then 3 else 2

/-- The kind of a dart of the closed map. -/
def kindOf (T : PermutationSystem D) (row isK sg : D → Bool) :
    (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool) → Fin 5
  | .inl (.inl y) => kindD T row isK sg y
  | .inl (.inr _) => 3
  | .inr _ => 4

/-- A dart has kind zero or one exactly when it is a `K`-dart. -/
theorem kindD_lt_two {T : PermutationSystem D} {row isK sg : D → Bool} {y : D} :
    (kindD T row isK sg y = 0 ∨ kindD T row isK sg y = 1) ↔ isK y = true := by
  unfold kindD
  cases isK y <;> cases row y <;> simp

/-- No dart has the apex kind. -/
theorem kindD_ne_four {T : PermutationSystem D} {row isK sg : D → Bool} (y : D) :
    kindD T row isK sg y ≠ 4 := by
  unfold kindD; split_ifs <;> decide

/-- A dart has kind two exactly when it is neither a `K`-dart nor at a row. -/
theorem kindD_two {T : PermutationSystem D} {row isK sg : D → Bool} {y : D} :
    kindD T row isK sg y = 2 ↔ isK y = false ∧ row y = false := by
  unfold kindD
  cases isK y <;> cases row y <;> simp <;> split_ifs <;> decide

/-- A dart has kind three exactly when it is not a `K`-dart and is at a row. -/
theorem kindD_three {T : PermutationSystem D} {row isK sg : D → Bool} {y : D} :
    kindD T row isK sg y = 3 ↔ isK y = false ∧ row y = true := by
  unfold kindD
  cases isK y <;> cases row y <;> simp <;> split_ifs <;> decide

/-- An equivalence along a relation whose ends are values of a map pulls back
along that map. -/
theorem eqvGen_transfer {α γ : Type} {r : α → α → Prop} {s : γ → γ → Prop} (g : γ → α)
    (hrel : ∀ a a', r a a' → (∃ i, g i = a) ∧ ∃ j, g j = a') (hmap : ∀ i j, r (g i) (g j) → s i j)
    {a a' : α} (h : Relation.EqvGen r a a') :
    (∀ i, g i = a → ∃ j, g j = a' ∧ Relation.EqvGen s i j) ∧
      ∀ j, g j = a' → ∃ i, g i = a ∧ Relation.EqvGen s i j := by
  induction h with
  | rel a a' h =>
    obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hrel a a' h
    refine ⟨fun i hi => ⟨j₀, hj₀, .rel _ _ (hmap _ _ ?_)⟩, fun j hj => ⟨i₀, hi₀, .rel _ _ (hmap _ _ ?_)⟩⟩
    · rw [hi, hj₀]; exact h
    · rw [hi₀, hj]; exact h
  | refl a => exact ⟨fun i hi => ⟨i, hi, .refl _⟩, fun j hj => ⟨j, hj, .refl _⟩⟩
  | symm a a' _ ih =>
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨i', hi', e⟩ := ih.2 i hi; exact ⟨i', hi', e.symm⟩
    · obtain ⟨j', hj', e⟩ := ih.1 j hj; exact ⟨j', hj', e.symm⟩
  | trans a b c _ _ ih₁ ih₂ =>
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · obtain ⟨j, hj, e₁⟩ := ih₁.1 i hi
      obtain ⟨k, hk, e₂⟩ := ih₂.1 j hj
      exact ⟨k, hk, e₁.trans _ _ _ e₂⟩
    · obtain ⟨j, hj, e₂⟩ := ih₂.2 k hk
      obtain ⟨i, hi, e₁⟩ := ih₁.2 j hj
      exact ⟨i, hi, e₁.trans _ _ _ e₂⟩

/-! ### The corners of the end -/

/-- At the end of the run there are four corners on one face, at the canonical rows, in one of the
    two orders. -/
theorem exists_corners {m : ℕ} (O : Thread.OldRows ι)
    {T : PermutationSystem D} {row : D → Bool} {o : D → β} {rowIdx : D → ℕ}
    {b0 d b1 w21 s2 cEnd : D} {Sh : List D} (I : Inv T row o (some b0) d [])
    (Om : OmegaInv T row d b0 b1 w21 s2 cEnd [] Sh)
    (hb0 : rowIdx b0 = O.base + m) (hb1 : rowIdx b1 = O.base) (hw21 : rowIdx w21 = O.r₁)
    (hs2 : rowIdx s2 = O.r₂) (rconst : ∀ z, row z = true → rowIdx (T.left z) = rowIdx z) :
    ∃ (c : Fin 4 → D ⊕ (Fin 1 × Bool)) (π : Fin 4 ≃ Fin 4), Cyc4 (phi (finalTie T b0 d)) c ∧
      (∀ i, row (tieDart b0 d (c i)) = true ∧
        Thread.rowOfNat O.base m (rowIdx (tieDart b0 d (c i))) = Thread.canonRow O m (π i)) ∧
      ((π = Equiv.refl _ ∧ rowIdx d = O.r₁) ∨ (π = Equiv.swap 2 3 ∧ rowIdx d = O.r₂)) := by
  have hrd : row d = true := I.rowL d (by simp)
  have hrb0 : row b0 = true := (I.last b0 rfl).2.1
  have r1 : Thread.rowOfNat O.base m O.r₁ = .inl ⟨O.r₁, O.r₁_lt⟩ := rowOfNat_lt O.r₁_lt
  have r2 : Thread.rowOfNat O.base m O.r₂ = .inl ⟨O.r₂, O.r₂_lt⟩ := rowOfNat_lt O.r₂_lt
  have rb : Thread.rowOfNat O.base m O.base = .inr 0 := by
    have := rowOfNat_add (base := O.base) (h := m) (k := 0) (Nat.zero_le _)
    simpa using this
  have rh : Thread.rowOfNat O.base m (O.base + m) = .inr (Fin.last m) := rowOfNat_add le_rfl
  rcases Om.cEndT with hc | hc
  · -- separated
    have hσd : T.left d = w21 := by have := Om.lastC; simpa [hc] using this
    have C := omega_end_separated I Om hc
    refine ⟨_, Equiv.refl _, C, fun i => ?_, .inl ⟨rfl, by rw [← rconst d hrd, hσd, hw21]⟩⟩
    fin_cases i
    · refine ⟨by simp [tieDart, hσd, Om.rw21], ?_⟩
      simp [tieDart, hσd, hw21, r1, Thread.canonRow]
    · exact ⟨by simp [tieDart, Om.rb1], by simp [tieDart, hb1, rb, Thread.canonRow]⟩
    · exact ⟨by simp [tieDart, Om.rs2], by simp [tieDart, hs2, r2, Thread.canonRow]⟩
    · exact ⟨by simp [tieDart, hrb0], by simp [tieDart, hb0, rh, Thread.canonRow]⟩
  · -- linked
    have hσd : T.left d = s2 := by have := Om.lastC; simpa [hc] using this
    have C := omega_end_linked I Om hc
    refine ⟨_, Equiv.swap 2 3, C, fun i => ?_, .inr ⟨rfl, by rw [← rconst d hrd, hσd, hs2]⟩⟩
    have s0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    fin_cases i
    · exact ⟨by simp [tieDart, Om.rw21], by simp [tieDart, hw21, r1, Thread.canonRow, s0]⟩
    · exact ⟨by simp [tieDart, Om.rb1], by simp [tieDart, hb1, rb, Thread.canonRow, s1]⟩
    · refine ⟨by simp [tieDart, hrb0], ?_⟩
      have : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
      simp [tieDart, hb0, rh, Thread.canonRow, this]
    · refine ⟨by simp [tieDart, hσd, Om.rs2], ?_⟩
      have : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
      simp [tieDart, hσd, hs2, r2, Thread.canonRow, this]

/-! ### The threaded map -/

section Record

variable {k e a : ℕ} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Channel.Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} [Fintype κ] [DecidableEq κ]

/-- The two ends of a non-apex dart are joined in the graph without the
apex. -/
theorem edge_conn {O : Thread.OldRows ι} {Rc : Channel.RatioCube lab ρ K} {π : Fin 4 ≃ Fin 4} {h : ℕ}
    {H : Thread.History κ Rc h O.base}
    (M : Thread.ThreadedMap O H π) {z : M.D} (h4 : M.kind z ≠ 4) {u u' : Fin 4 ⊕ M.W}
    (hu : M.vtx z = some u) (hu' : M.vtx (M.T.right z) = some u') :
    Relation.EqvGen (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') u u' := by
  cases ho : M.orient z
  · have ho' : M.orient (M.T.right z) = true := by rw [M.orient_right, ho]; rfl
    have h4' : M.kind (M.T.right z) ≠ 4 := by rw [M.kind_right]; exact h4
    refine .symm _ _ (.rel _ _ ⟨M.mkEdge _ ho' h4', ?_, ?_⟩)
    · apply Option.some_injective; rw [M.some_src]; exact hu'
    · apply Option.some_injective; rw [M.some_dst]
      show M.vtx (M.T.right (M.T.right z)) = _
      rw [M.inv]; exact hu
  · refine .rel _ _ ⟨M.mkEdge z ho h4, ?_, ?_⟩
    · apply Option.some_injective; rw [M.some_src]; exact hu
    · apply Option.some_injective; rw [M.some_dst]; exact hu'

/-- The canonical rows are injective. -/
theorem canonRow_injective (O : Thread.OldRows ι) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (Thread.canonRow O m) := by
  have r12 := O.r₁_ne
  have hm0 : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  intro i j e
  fin_cases i <;> fin_cases j <;> simp_all [Thread.canonRow]

/-- The computed column of a part is its column. -/
theorem partCol_eq (p : Thread.Part ι κ) : partCol p = p.colOf := by cases p <;> rfl

/-- The computed edges of a part are its edges. -/
theorem partEdges_eq (p : Thread.Part ι κ) : partEdges p = p.edgesOf := by cases p <;> rfl

set_option maxHeartbeats 1600000 in
/-- **The threaded map of the run** (Theorem 29.2 and Lemma 29.4): at the end of the run
the final tie and the apex at the four corners of the face of the end give a
`Thread.ThreadedMap` for the history of the run. -/
theorem exists_threadedMap (O : Thread.OldRows ι) (Rc : Channel.RatioCube lab ρ K) {r0 rEnd : ℕ}
    {T : PermutationSystem D} {row : D → Bool} {o : D → β} {vc : D → ℕ} {nx : ℕ}
    {isK sg : D → Bool} {rowIdx : D → ℕ} {VL : List (D × Thread.Part ι κ)} {b0 d : D} {m : ℕ}
    {Hist : ℕ → List (Thread.Part ι κ)} {fs ts : ℕ → Thread.Edge} {tieD : ℕ → D}
    {b1 w21 s2 cEnd : D} {Sh : List D}
    (W : WInv O.base r0 rEnd T row o vc nx isK sg rowIdx VL (some b0) d [] m Hist fs ts)
    (X : XInv O.base T row vc isK rowIdx VL m ts tieD)
    (Om : OmegaInv T row d b0 b1 w21 s2 cEnd [] Sh)
    (hb1 : rowIdx b1 = O.base) (hw21 : rowIdx w21 = O.r₁) (hs2 : rowIdx s2 = O.r₂)
    (hold : ∀ p ∈ Hist 0, ∀ r ∈ Thread.rowsOf p, r < O.base) (hEnd : rEnd < O.base)
    (hR : ThreadStart.RowsHit O.base row rowIdx) (hK : ThreadConn.Conn T) :
    ∃ H : Thread.History κ Rc m O.base, H.N 0 = Hist 0 ∧ H.hub' 0 = r0 ∧ ∃ π : Fin 4 ≃ Fin 4,
      ((π = Equiv.refl _ ∧ H.hub' m = O.r₁) ∨ (π = Equiv.swap 2 3 ∧ H.hub' m = O.r₂)) ∧
      ∃ M : Thread.ThreadedMap O H π, (∀ v : M.W, ∃ z, M.vtx z = some (.inr v) ∧ M.kind z ≠ 4) ∧
        ∀ v : M.W, ∃ p, Relation.EqvGen
          (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (.inr v) (.inl p) := by
  obtain ⟨H, hN, -, ht, hthr, h0, hh, hcur⟩ := W.history Rc hold hEnd
  refine ⟨H, by rw [hN], h0, ?_⟩
  have I := W.inv
  have P := W.parts
  obtain ⟨hb0n, -, -⟩ := I.last b0 rfl
  have hbd : b0 ≠ d := fun e => hb0n (by simp [e])
  obtain ⟨hb0, hm⟩ := W.thread b0 rfl
  have hrd : row d = true := I.rowL d (by simp)
  have hdE : rowIdx d = rEnd := by simpa using W.lastRow
  obtain ⟨c, π, hc, hcr, hπ⟩ := exists_corners O I Om hb0 hb1 hw21 hs2 W.rconst
  refine ⟨π, ?_, ?_⟩
  · rw [hh, ← hdE]; exact hπ
  -- the map
  set F := finalTie T b0 d with hF
  let x : Fin 4 → D ⊕ (Fin 1 × Bool) := fun i => F.left.symm (c i)
  have hx : Function.Injective x := fun i j e => Cyc4.injective hc (F.left.symm.injective e)
  have hxc : (fun i => F.left (x i)) = c := by funext i; simp [x]
  set A := apexMap F x with hA
  have hFinv : Function.Involutive F.right := by
    rintro (y | ⟨j, s⟩)
    · show Sum.inl (T.right (T.right y)) = _; rw [I.inv]
    · show Sum.inr ((isoEdges (Fin 1)).right ((isoEdges (Fin 1)).right (j, s))) = _
      rw [isoEdges_right_apply, isoEdges_right_apply, Bool.not_not]
  have hFfix : ∀ z, F.right z ≠ z := by
    rintro (y | ⟨j, s⟩)
    · show Sum.inl (T.right y) ≠ _; simpa using I.fix y
    · show Sum.inr ((isoEdges (Fin 1)).right (j, s)) ≠ _; rw [isoEdges_right_apply]; simp
  have hAr1 : ∀ y, A.right (.inl (.inl y)) = .inl (.inl (T.right y)) := fun _ => rfl
  have hAr2 : ∀ (j : Fin 1) (s : Bool), A.right (.inl (.inr (j, s))) = .inl (.inr (j, !s)) := by
    intro j s
    show Sum.inl (Sum.inr ((isoEdges (Fin 1)).right (j, s))) = _
    rw [isoEdges_right_apply]
  have hAr3 : ∀ (i : Fin 4) (s : Bool), A.right (.inr (i, s)) = .inr (i, !s) := by
    intro i s; rw [hA, apexMap_right, sum_right_inr]
  have hAinv : Function.Involutive A.right := by
    rintro ((y | ⟨j, s⟩) | ⟨i, s⟩)
    · rw [hAr1, hAr1, I.inv]
    · rw [hAr2, hAr2, Bool.not_not]
    · rw [hAr3, hAr3, Bool.not_not]
  have hAfix : ∀ z, A.right z ≠ z := by
    rintro ((y | ⟨j, s⟩) | ⟨i, s⟩)
    · rw [hAr1]; simpa using I.fix y
    · rw [hAr2]; simp
    · rw [hAr3]; simp
  have plane : A.planarEulerMeasure = 0 :=
    apex_plane (finalTie_plane I) hFinv hFfix (by rw [hxc]; exact hc)
  -- the parts
  have hlen : (H.N m).length = VL.length := by rw [hcur, List.length_map]
  let rep : Fin (H.N m).length → D := fun i => (VL[i.1]'(hlen ▸ i.2)).1
  have hget : ∀ i : Fin (H.N m).length, (H.N m)[i] = (VL[i.1]'(hlen ▸ i.2)).2 := by
    intro i
    have := List.getElem_of_eq hcur (Fin.is_lt i)
    rw [Fin.getElem_fin, this, List.getElem_map]
  have hmemIdx : ∀ q ∈ VL, ∃ i : Fin (H.N m).length, rep i = q.1 ∧ (H.N m)[i] = q.2 := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hq
    exact ⟨⟨n, hlen ▸ hn⟩, rfl, hget _⟩
  have hrepCol : ∀ i, row (rep i) = false := fun i => P.repCol _ (List.getElem_mem _)
  have huniq : ∀ i j, vc (rep i) = vc (rep j) → i = j := by
    intro i j e
    by_contra hne
    have hp := List.pairwise_iff_getElem.mp P.repDist
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hp _ _ _ _ hlt e
    · exact hp _ _ _ _ hlt e.symm
  have hvc := P.hvc
  have hrowv : ∀ y y', vc y = vc y' → row y = row y' :=
    fun y y' e => row_of_sameCycle I.hrow ((hvc y y').mpr e)
  have hridx : ∀ y y', row y = true → vc y = vc y' → rowIdx y = rowIdx y' :=
    fun y y' hy e => rowIdx_of_sameCycle I.hrow W.rconst hy ((hvc y y').mpr e)
  have hbound : ∀ y, row y = true → rowIdx y < O.base + m + 1 := by
    intro y hy; rcases W.rbound y hy with h | h <;> omega
  have hcov : ∀ y, row y = false → ∃ i, vc (rep i) = vc y := by
    intro y hy
    cases hk : isK y
    · obtain ⟨q, hq, -, -, e, -, -⟩ := X.tieCol y hk hy
      obtain ⟨i, hi, -⟩ := hmemIdx q hq
      exact ⟨i, by rw [hi]; exact e⟩
    · obtain ⟨q, hq, e⟩ := P.cover y hk hy
      obtain ⟨i, hi, -⟩ := hmemIdx q hq
      exact ⟨i, by rw [hi]; exact e⟩
  have hpart : ∀ y, isK y = false → row (T.right y) = row y :=
    fun y hy => row_right_of_notK P X I.hrow I.inv hy
  let rl := roleOf O.base m row rowIdx vc rep
  have hrl : ∀ y y', rl y = rl y' ↔ vc y = vc y' :=
    roleOf_eq_iff hrowv hridx X.rowInj hbound hcov huniq
  have hrep : ∀ i, rl (rep i) = .inr i := fun i => roleOf_col hcov huniq (hrepCol i) rfl
  have hrlrow : ∀ y, row y = true → rl y = .inl (Thread.rowOfNat O.base m (rowIdx y)) :=
    fun y hy => roleOf_row hy
  have hrlcol : ∀ y i, rl y = .inr i → row y = false := by
    intro y i e
    cases hy : row y
    · rfl
    · rw [hrlrow y hy] at e; cases e
  have hrlrow' : ∀ y q, rl y = .inl q → row y = true := by
    intro y q e
    cases hy : row y
    · obtain ⟨i, hi⟩ := hcov y hy
      rw [show rl y = .inr i from roleOf_col hcov huniq hy hi] at e; cases e
    · rfl
  -- the roles
  let f : Fin 4 → Thread.RowIx O.base m ⊕ Fin (H.N m).length :=
    fun p => .inl (Thread.canonRow O m (π p))
  have hcanon := canonRow_injective O hm
  have hfi : Function.Injective f := fun i j e => π.injective (hcanon (Sum.inl_injective e))
  let Wt := ↥(Set.range f)ᶜ
  let role : Fin 4 ⊕ Wt ≃ Thread.RowIx O.base m ⊕ Fin (H.N m).length :=
    (Equiv.sumCongr (Equiv.ofInjective f hfi) (Equiv.refl Wt)).trans
      (Equiv.Set.sumCompl (Set.range f))
  have hrole : ∀ p, role.symm (f p) = .inl p := by
    intro p
    rw [Equiv.symm_apply_eq]
    simp [role]; rfl
  let vtx : (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool) → Option (Fin 4 ⊕ Wt) :=
    fun z => if isApex z then none else some (role.symm (rl (baseDart b0 d x z)))
  have vtx_inl : ∀ y, vtx (.inl (.inl y)) = some (role.symm (rl y)) := fun _ => rfl
  have vtx_tie : ∀ (j : Fin 1) (s : Bool), vtx (.inl (.inr (j, s))) =
      some (role.symm (rl (if s then b0 else d))) := by
    intro j s; cases s <;> rfl
  have vtx_t : ∀ j : Fin 1, vtx (.inl (.inr (j, true))) = some (role.symm (rl b0)) := fun _ => rfl
  have vtx_f : ∀ j : Fin 1, vtx (.inl (.inr (j, false))) = some (role.symm (rl d)) := fun _ => rfl
  have vtx_g : ∀ i, vtx (gd i) = some (role.symm (rl (tieDart b0 d (x i)))) := fun _ => rfl
  have vtx_e : ∀ i, vtx (ed i) = none := fun _ => rfl
  -- the vertices
  have hL := finalTie_sameCycle_iff hvc hbd
  have hNx : ∀ y, tieVc vc b0 d y < nx := fun y => by rw [tieVc_eq]; exact P.hnx _
  have host : ∀ a b, A.left.SameCycle a b ↔ vtx a = vtx b := by
    intro a b
    rw [hA, apexMap_sameCycle_iff hL hNx hx]
    cases ha : isApex a <;> cases hb : isApex b
    · rw [apexVc_eq vc b0 d x nx ha, apexVc_eq vc b0 d x nx hb]
      simp only [vtx, ha, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        role.symm.injective.eq_iff]
      exact (hrl _ _).symm
    · rw [apexVc_eq vc b0 d x nx ha, apexVc_apex _ x nx hb]
      simp only [vtx, ha, hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false]
      exact (P.hnx _).ne
    · rw [apexVc_apex _ x nx ha, apexVc_eq vc b0 d x nx hb]
      simp only [vtx, ha, hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, iff_false]
      exact (P.hnx _).ne'
    · rw [apexVc_apex _ x nx ha, apexVc_apex _ x nx hb]
      simp [vtx, ha, hb]
  have apex_vtx : ∀ z, vtx z = none ↔ ∃ i, z = ed i := by
    intro z
    rw [← isApex_iff]
    simp only [vtx]
    cases isApex z <;> simp
  have hport : ∀ i, rl (tieDart b0 d (x i)) = f i := by
    intro i
    have e1 : tieVc vc b0 d (x i) = tieVc vc b0 d (c i) := by
      rw [← hxc]; exact (hL _ _).mp ⟨1, by rw [zpow_one]⟩
    rw [tieVc_eq, tieVc_eq] at e1
    rw [(hrl _ _).mpr e1, hrlrow _ (hcr i).1, (hcr i).2]
  have apex_dst : ∀ i, vtx (A.right (ed i)) = some (.inl i) := by
    intro i
    rw [hA, apexMap_right_e, vtx_g, hport, hrole]
  -- the kinds
  let kind := kindOf T row isK sg
  have kind_right : ∀ z, kind (A.right z) = kind z := by
    rintro ((y | ⟨j, s⟩) | ⟨i, s⟩)
    · rw [hAr1]
      show kindD T row isK sg (T.right y) = kindD T row isK sg y
      unfold kindD
      rw [P.kR]
      cases hk : isK y
      · simp [hpart y hk]
      · rw [P.kRow y hk, I.inv y]; cases row y <;> simp
    · rw [hAr2]; rfl
    · rw [hAr3]; rfl
  have kind_apex : ∀ z, kind z = 4 ↔ (vtx z = none ∨ vtx (A.right z) = none) := by
    rintro ((y | ⟨j, s⟩) | ⟨i, s⟩)
    · rw [hAr1, vtx_inl, vtx_inl]
      simp only [kind, kindOf, reduceCtorEq, or_self, iff_false]
      exact kindD_ne_four y
    · rw [hAr2, vtx_tie, vtx_tie]
      simp only [kind, kindOf, reduceCtorEq, or_self, iff_false]
      decide
    · rw [hAr3]
      cases s
      · simp [kind, kindOf, vtx, isApex]
      · simp [kind, kindOf, vtx, isApex]
  -- the `K`-darts
  have k_part : ∀ z, (kind z = 0 ∨ kind z = 1) → ∀ i, vtx z = some (role.symm (.inr i)) →
      ∃ q, vtx (A.right z) = some (role.symm (.inl q)) := by
    rintro ((y | ⟨j, s⟩) | ⟨i', s⟩) hk i hz
    · have hK : isK y = true := kindD_lt_two.mp hk
      rw [vtx_inl] at hz
      have hcol := hrlcol y i (role.symm.injective (Option.some_injective _ hz))
      refine ⟨Thread.rowOfNat O.base m (rowIdx (T.right y)), ?_⟩
      rw [hAr1, vtx_inl, hrlrow _ (by rw [P.kRow y hK, hcol]; rfl)]
    · simp [kind, kindOf] at hk
    · simp [kind, kindOf] at hk
  have k_row : ∀ z, (kind z = 0 ∨ kind z = 1) → ∀ q, vtx z = some (role.symm (.inl q)) →
      ∃ i, vtx (A.right z) = some (role.symm (.inr i)) := by
    rintro ((y | ⟨j, s⟩) | ⟨i', s⟩) hk q hz
    · have hK : isK y = true := kindD_lt_two.mp hk
      rw [vtx_inl] at hz
      have hr := hrlrow' y q (role.symm.injective (Option.some_injective _ hz))
      have hr' : row (T.right y) = false := by rw [P.kRow y hK, hr]; rfl
      obtain ⟨i, hi⟩ := hcov _ hr'
      exact ⟨i, by
        rw [hAr1, vtx_inl]; exact congrArg (fun v => some (role.symm v)) (roleOf_col hcov huniq hr' hi)⟩
    · simp [kind, kindOf] at hk
    · simp [kind, kindOf] at hk
  have hE : ∀ i : Fin (H.N m).length, ∃ Lz : List D, Lz.Nodup ∧
      (∀ z, z ∈ Lz ↔ isK z = true ∧ vc z = vc (rep i)) ∧
      (Lz.map (edgeOf T rowIdx sg)).Perm (partEdges (VL[i.1]'(hlen ▸ i.2)).2) :=
    fun i => P.edges _ (List.getElem_mem _)
  choose Lz hLz using hE
  let kDarts : Fin (H.N m).length → List ((D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool)) :=
    fun i => (Lz i).map fun y => .inl (.inl y)
  have kDarts_nodup : ∀ i, (kDarts i).Nodup :=
    fun i => (hLz i).1.map fun a b e => by simpa using e
  have hvtxi : ∀ y i, vtx (.inl (.inl y)) = some (role.symm (.inr i)) ↔ vc y = vc (rep i) := by
    intro y i
    rw [vtx_inl, Option.some.injEq, role.symm.injective.eq_iff, ← hrep i, hrl]
  have kDarts_mem : ∀ i z, z ∈ kDarts i ↔
      (kind z = 0 ∨ kind z = 1) ∧ vtx z = some (role.symm (.inr i)) := by
    rintro i ((y | ⟨j, s⟩) | ⟨i', s⟩)
    · simp only [kDarts, List.mem_map, Sum.inl.injEq, exists_eq_right]
      rw [(hLz i).2.1, hvtxi]
      exact and_congr_left' kindD_lt_two.symm
    · simp [kDarts, kind, kindOf]
    · simp [kDarts, kind, kindOf]
  let kRowOf : (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool) → Thread.RowIx O.base m :=
    fun z => Thread.rowOfNat O.base m (rowIdx (baseDart b0 d x (A.right z)))
  have hLzcol : ∀ i y, y ∈ Lz i → isK y = true ∧ row y = false ∧ row (T.right y) = true := by
    intro i y hy
    obtain ⟨hK, hv⟩ := ((hLz i).2.1 y).mp hy
    have hcol : row y = false := (hrowv _ _ hv).trans (hrepCol i)
    exact ⟨hK, hcol, by rw [P.kRow y hK, hcol]; rfl⟩
  have kRowOf_spec : ∀ i z, z ∈ kDarts i →
      vtx (A.right z) = some (role.symm (.inl (kRowOf z))) := by
    intro i z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨-, -, hrr⟩ := hLzcol i y hy
    rw [hAr1, vtx_inl, hrlrow _ hrr]
    rfl
  have kDarts_edges : ∀ i, ((kDarts i).map fun z =>
      (Thread.rowNat (kRowOf z), decide (kind z = 0))).Perm (H.N m)[i].edgesOf := by
    intro i
    rw [hget i, ← partEdges_eq]
    refine List.Perm.trans (List.Perm.of_eq ?_) (hLz i).2.2
    simp only [kDarts, List.map_map]
    apply List.map_congr_left
    intro y hy
    obtain ⟨hK, hcol, hrr⟩ := hLzcol i y hy
    simp only [Function.comp, kRowOf, hAr1, baseDart, tieDart, edgeOf]
    rw [rowNat_rowOfNat (hbound _ hrr)]
    simp only [kind, kindOf, kindD, hK, hcol, ↓reduceIte, Bool.false_eq_true]
    cases sg y <;> rfl
  -- the ties
  have t_part : ∀ z, kind z = 2 → ∃ i, vtx z = some (role.symm (.inr i)) := by
    rintro ((y | ⟨j, s⟩) | ⟨i', s⟩) hz
    · obtain ⟨-, hr⟩ := kindD_two.mp hz
      obtain ⟨i, hi⟩ := hcov y hr
      exact ⟨i, (hvtxi y i).mpr hi.symm⟩
    · simp [kind, kindOf] at hz
    · simp [kind, kindOf] at hz
  have t_col : ∀ z i j, kind z = 2 → vtx z = some (role.symm (.inr i)) →
      vtx (A.right z) = some (role.symm (.inr j)) → (H.N m)[i].colOf = (H.N m)[j].colOf := by
    rintro ((y | ⟨j', s⟩) | ⟨i', s⟩) i j hz hi hj
    · obtain ⟨hK, hr⟩ := kindD_two.mp hz
      obtain ⟨q, hq, q', hq', e, e', hqq⟩ := X.tieCol y hK hr
      obtain ⟨i₀, hi₀, hq₀⟩ := hmemIdx q hq
      obtain ⟨j₀, hj₀, hq₀'⟩ := hmemIdx q' hq'
      rw [hAr1] at hj
      have h1 : i = i₀ := huniq _ _ (((hvtxi y i).mp hi).symm.trans (by rw [hi₀]; exact e.symm))
      have h2 : j = j₀ := huniq _ _ (((hvtxi _ j).mp hj).symm.trans (by rw [hj₀]; exact e'.symm))
      rw [h1, h2, hq₀, hq₀', ← partCol_eq, ← partCol_eq, hqq]
    · simp [kind, kindOf] at hz
    · simp [kind, kindOf] at hz
  have t_conn : ∀ i j : Fin (H.N m).length, (H.N m)[i].colOf = (H.N m)[j].colOf →
      Relation.EqvGen (fun i j => ∃ z, kind z = 2 ∧ vtx z = some (role.symm (.inr i)) ∧
        vtx (A.right z) = some (role.symm (.inr j))) i j := by
    intro i j hij
    have hc' : partCol (VL[i.1]'(hlen ▸ i.2)).2 = partCol (VL[j.1]'(hlen ▸ j.2)).2 := by
      rw [partCol_eq, partCol_eq, ← hget, ← hget]; exact hij
    have hg := X.tieConn _ (List.getElem_mem _) _ (List.getElem_mem _) hc'
    have tr := eqvGen_transfer (s := fun i j => ∃ z, kind z = 2 ∧
      vtx z = some (role.symm (.inr i)) ∧ vtx (A.right z) = some (role.symm (.inr j)))
      (fun i => vc (rep i)) ?_ ?_ hg
    · obtain ⟨j', hj', e⟩ := tr.1 i rfl
      rwa [huniq _ _ hj'] at e
    · rintro n n' ⟨z, hK, hr, rfl, rfl⟩
      exact ⟨hcov z hr, hcov _ (by rw [hpart z hK]; exact hr)⟩
    · rintro i j ⟨z, hK, hr, ez, ez'⟩
      refine ⟨.inl (.inl z), kindD_two.mpr ⟨hK, hr⟩, (hvtxi z i).mpr ez, ?_⟩
      rw [hAr1]; exact (hvtxi _ j).mpr ez'
  have col_used : ∀ q : κ, ∃ i : Fin (H.N m).length, (H.N m)[i].colOf = q := by
    intro q
    obtain ⟨p, hp, e⟩ := X.colUsed q
    obtain ⟨i, -, hi⟩ := hmemIdx p hp
    exact ⟨i, by rw [hi, ← partCol_eq, e]⟩
  let tD : Fin (m + 1) → (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool) :=
    fun k => if k.1 < m then .inl (.inl (tieD k.1)) else .inl (.inr (0, true))
  have htD1 : ∀ k : Fin (m + 1), k.1 < m → tD k = .inl (.inl (tieD k.1)) := by
    intro k hk; simp only [tD, hk, ↓reduceIte]
  have htD2 : ∀ k : Fin (m + 1), ¬ k.1 < m → tD k = .inl (.inr (0, true)) := by
    intro k hk; simp only [tD, hk, ↓reduceIte]
  have tie_kind : ∀ k, kind (tD k) = 3 := by
    intro k
    by_cases hk : k.1 < m
    · obtain ⟨hK, hr, -, -⟩ := X.tie_spec k hk
      rw [htD1 k hk]
      exact kindD_three.mpr ⟨hK, hr⟩
    · rw [htD2 k hk]; rfl
  have tie_src : ∀ k, vtx (tD k) = some (role.symm (.inl (.inr k))) := by
    intro k
    by_cases hk : k.1 < m
    · obtain ⟨-, hr, hi, -⟩ := X.tie_spec k hk
      rw [htD1 k hk, vtx_inl, hrlrow _ hr, hi, rowOfNat_add hk.le]
    · have hkm : k.1 = m := by omega
      rw [htD2 k hk, vtx_t, hrlrow _ (I.last b0 rfl).2.1, hb0, rowOfNat_add le_rfl]
      congr 4
      exact Fin.ext hkm.symm
  have tie_dst : ∀ k, vtx (A.right (tD k)) =
      some (role.symm (.inl (Thread.rowOfNat O.base m (H.hub' k)))) := by
    intro k
    by_cases hk : k.1 < m
    · obtain ⟨hK, hr, -, hi⟩ := X.tie_spec k hk
      rw [htD1 k hk, hAr1, vtx_inl, hrlrow _ (by rw [hpart _ hK]; exact hr), hi, ← H.hub_t k hk, ht]
    · have hkm : k.1 = m := by omega
      rw [htD2 k hk, hAr2, Bool.not_true, vtx_f, hrlrow _ hrd, hdE, hkm, hh]
  have tie_all : ∀ z, kind z = 3 → ∃ k, z = tD k ∨ z = A.right (tD k) := by
    rintro ((y | ⟨j, s⟩) | ⟨i, s⟩) hz
    · obtain ⟨hK, hr⟩ := kindD_three.mp hz
      obtain ⟨k, hk, e | e⟩ := X.tieAll y hK hr
      · exact ⟨⟨k, by omega⟩, .inl (by rw [htD1 _ hk, e])⟩
      · exact ⟨⟨k, by omega⟩, .inr (by rw [htD1 _ hk, hAr1, e])⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      refine ⟨Fin.last m, ?_⟩
      cases s
      · right; rw [htD2 _ (by simp), hAr2]; rfl
      · left; rw [htD2 _ (by simp)]
    · simp [kind, kindOf] at hz
  -- every private vertex carries a dart
  have hroleW : ∀ v : Wt, role.symm v.1 = .inr v := by
    intro v; rw [Equiv.symm_apply_eq]; simp [role]; rfl
  have incident : ∀ v : Wt, ∃ z, vtx z = some (.inr v) ∧ kind z ≠ 4 := by
    intro v
    rw [← hroleW v]
    rcases hv : v.1 with (q | mm) | i
    · obtain ⟨y, hy, hyr⟩ := hR q q.2
      refine ⟨.inl (.inl y), ?_, kindD_ne_four y⟩
      rw [vtx_inl, hrlrow y hy, hyr, rowOfNat_lt q.2]
    · exact ⟨tD mm, tie_src mm, by rw [tie_kind]; decide⟩
    · exact ⟨.inl (.inl (rep i)), by rw [vtx_inl, hrep], kindD_ne_four _⟩
  let M : Thread.ThreadedMap O H π :=
    { D := (D ⊕ (Fin 1 × Bool)) ⊕ (Fin 4 × Bool)
      T := A
      plane := plane
      inv := hAinv
      fix := hAfix
      W := Wt
      fintypeW := Fintype.ofFinite _
      decEqW := Classical.decEq _
      vtx := vtx
      host := host
      apexDart := ed
      apex_rot := fun i => by rw [hA]; exact apexMap_left_e i
      apex_vtx := apex_vtx
      apex_dst := apex_dst
      kind := kind
      kind_right := kind_right
      kind_apex := kind_apex
      role := role
      role_port := fun p => (congrArg role (hrole p)).symm.trans (role.apply_symm_apply (f p))
      k_part := k_part
      k_row := k_row
      kDarts := kDarts
      kDarts_nodup := kDarts_nodup
      kDarts_mem := kDarts_mem
      kRowOf := kRowOf
      kRowOf_spec := kRowOf_spec
      kDarts_edges := kDarts_edges
      t_part := t_part
      t_col := t_col
      t_conn := t_conn
      col_used := col_used
      tieDart := tD
      tie_kind := tie_kind
      tie_src := tie_src
      tie_dst := tie_dst
      tie_all := tie_all
      threaded := hthr
      stages := hm }
  -- every private vertex reaches a port
  have hFc : ThreadConn.Conn F := ThreadConn.finalTie_connected hbd hK
  let vv : D ⊕ (Fin 1 × Bool) → Fin 4 ⊕ Wt := fun u => role.symm (rl (tieDart b0 d u))
  have hvtxA : ∀ u, M.vtx (.inl u) = some (vv u) := fun _ => rfl
  have hkindA : ∀ u, M.kind (.inl u) ≠ 4 := by
    rintro (y | ⟨j, s⟩)
    · exact kindD_ne_four y
    · show (3 : Fin 5) ≠ 4; decide
  have key : ∀ u u', F.Connected u u' → Relation.EqvGen
      (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (vv u) (vv u') := by
    intro u u' h
    induction h with
    | rel y y' hy =>
      rcases hy with hy | hy
      · have e : vv y' = vv y := by
          show role.symm (rl (tieDart b0 d y')) = role.symm (rl (tieDart b0 d y))
          congr 1
          refine (hrl _ _).mpr ?_
          rw [← tieVc_eq vc b0 d y', ← tieVc_eq vc b0 d y]
          exact ((hL _ _).mp ⟨1, by rw [zpow_one]; exact hy⟩).symm
        rw [e]; exact .refl _
      · exact edge_conn M (hkindA y) (hvtxA y) (by
          show M.vtx (Sum.inl (F.right y)) = _
          rw [show F.right y = y' from hy]; exact hvtxA y')
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have portConn : ∀ v : M.W, ∃ p, Relation.EqvGen
      (fun p p' => ∃ ε, M.graph'.src ε = p ∧ M.graph'.dst ε = p') (.inr v) (.inl p) := by
    intro v
    obtain ⟨z, hz, h4⟩ := incident v
    rcases z with u | ⟨i, s⟩
    · refine ⟨0, ?_⟩
      have e1 : vv u = .inr v := Option.some_injective _ ((hvtxA u).symm.trans hz)
      have e2 : vv (x 0) = .inl 0 := by
        show role.symm (rl (tieDart b0 d (x 0))) = _
        rw [hport, hrole]
      rw [← e1, ← e2]
      exact key u (x 0) (hFc u (x 0))
    · exact absurd rfl h4
  exact ⟨M, incident, portConn⟩

end Record

end SymPlGH.Hardness.Sorted.ThreadRecord
