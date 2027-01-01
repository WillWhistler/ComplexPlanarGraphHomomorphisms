module

public import SymPlGH.Paper.Section14RecordProgramScan

/-!
# The states of a fold after each prefix, with a bound on the states of the run (proof of Lemma 14.21)

The machine of `prefixStatesP` with a cap `A (|j| + 1)^B` on its states (`prefixStatesBP`) computes the states of the
fold after each prefix of the list on every input whose states after the prefixes fit the cap
(`prefixStatesBP_run`). A fold whose states grow at most linearly in the length of the list, from the larger of the
initial state and the entries, fits a cap read off the machines of the list and of the initial state
(`prefixStatesGP`, `prefixStatesGP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Evaluation.Odd.Record.EvenProg (appP appP_run singleProgram singleProgram_run)

section ScanBound

variable {J S E : Type} {eJ : BitEncoding J} {eS : BitEncoding S} {eE : BitEncoding E}

variable (L : Program J (List E) eJ (listBitEncoding eE)) (s₀ : Program J S eJ eS)
  (step : Program (S × E) S (prodBitEncoding eS eE) eS) (A B : ℕ) (reset : S)

/-- The constant of the budget of the bounded scan. -/
def scanBConst : ℕ := 2 * (L.outputSize.choose + 2) * (A + 2)

/-- The exponent of the budget of the bounded scan. -/
def scanBExp : ℕ := L.outputSize.choose_spec.choose + B

/-- **The states of a fold after each prefix of a list read off the input**, with the cap `A (|j| + 1)^B` on the
states. -/
def prefixStatesBP : Program J (List S) eJ (listBitEncoding eS) :=
  let fold := (cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).comp
    (((physicalMonomialBudget eJ (scanBConst L A) (scanBExp L B)).fanout (s₀.fanout (constant eJ _ []))).fanout L)
  appP ((projectSecond eS _).comp ((projectSecond unaryNatBitEncoding (scanBits eS)).comp fold))
    (singleProgram ((projectFirst eS _).comp ((projectSecond unaryNatBitEncoding (scanBits eS)).comp fold)))

theorem prefixStatesBP_run (j : J)
    (hb : ∀ k ≤ (L.run j).length,
      eS.size (stateAfter step.run (s₀.run j) ((L.run j).take k)) ≤ A * (eJ.size j + 1) ^ B) :
    (prefixStatesBP L s₀ step A B reset).run j =
      (List.range ((L.run j).length + 1)).map fun k => stateAfter step.run (s₀.run j) ((L.run j).take k) := by
  set a₁ := L.outputSize.choose
  set b₁ := L.outputSize.choose_spec.choose
  set X := eJ.size j + 1
  have hL : (listBitEncoding eE).size (L.run j) ≤ a₁ * X ^ b₁ := L.outputSize.choose_spec.choose_spec j
  have hX : 1 ≤ X := Nat.le_add_left _ _
  set M := A * X ^ B
  have hlen : (L.run j).length ≤ a₁ * X ^ b₁ := (length_le_listBitEncodingSize eE (L.run j)).trans hL
  have hM : M + 2 ≤ (A + 2) * X ^ B := by
    have h1 : 1 ≤ X ^ B := Nat.one_le_pow _ _ hX
    have : (A + 2) * X ^ B = A * X ^ B + 2 * X ^ B := by ring
    omega
  have hcap : ∀ n, n ≤ (L.run j).length → 2 * (n + 2) * (M + 2) ≤ scanBConst L A * (eJ.size j + 1) ^ scanBExp L B := by
    intro n hn
    have h1 : n + 2 ≤ (a₁ + 2) * X ^ b₁ := by
      have : 1 ≤ X ^ b₁ := Nat.one_le_pow _ _ hX
      have : (a₁ + 2) * X ^ b₁ = a₁ * X ^ b₁ + 2 * X ^ b₁ := by ring
      omega
    calc 2 * (n + 2) * (M + 2) ≤ 2 * ((a₁ + 2) * X ^ b₁) * ((A + 2) * X ^ B) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hM
      _ = scanBConst L A * X ^ scanBExp L B := by
          simp only [scanBConst, scanBExp]; rw [pow_add]; ring
  have hprefix : ∀ consumed remaining, L.run j = consumed ++ remaining →
      (scanBits eS).size (stateAfter (scanStepP step).run (s₀.run j, []) consumed) ≤
        scanBConst L A * (eJ.size j + 1) ^ scanBExp L B := by
    intro consumed remaining h
    have hcl : consumed.length ≤ (L.run j).length := by rw [h]; simp
    have htk : ∀ k ≤ consumed.length, consumed.take k = (L.run j).take k := by
      intro k hk
      rw [h, List.take_append_of_le_length hk]
    rw [stateAfter_scanStep]
    have hcur : eS.size (stateAfter step.run (s₀.run j) consumed) ≤ M := by
      have := hb consumed.length hcl
      rwa [← htk _ le_rfl, List.take_length] at this
    have hl := listBitEncoding_size_le eS
      ([] ++ (List.range consumed.length).map fun k => stateAfter step.run (s₀.run j) (consumed.take k)) M
      fun v hv => by
        simp only [List.nil_append, List.mem_map, List.mem_range] at hv
        obtain ⟨k, hk, rfl⟩ := hv
        rw [htk k hk.le]
        exact hb k (hk.le.trans hcl)
    simp only [List.nil_append, List.length_map, List.length_range] at hl
    rw [prodBitEncoding_size]
    have := hcap consumed.length hcl
    have e2 : 2 * (consumed.length + 2) * (M + 2) = 2 * (consumed.length * (M + 1) + 1) + 2 * M + 1 +
        (2 * consumed.length + 3 + 2 * M + 2) := by ring
    simp only [List.nil_append] at hl ⊢
    omega
  have e : (prefixStatesBP L s₀ step A B reset).run j =
      ((cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).run
        (((physicalMonomialBudget eJ (scanBConst L A) (scanBExp L B)).run j, (s₀.run j, [])), L.run j)).2.2 ++
      [((cappedThreadFold (scanBits eS) eE (scanStepP step) (reset, [])).run
        (((physicalMonomialBudget eJ (scanBConst L A) (scanBExp L B)).run j, (s₀.run j, [])), L.run j)).2.1] := rfl
  rw [e, physicalMonomialBudget_run, cappedThreadFold_run_of_prefixBound _ _ _ _ _ _ _ hprefix]
  simp only [foldWords_eq_stateAfter]
  rw [stateAfter_scanStep]
  simp only [List.nil_append, List.range_succ, List.map_append, List.map_singleton, List.take_length]

end ScanBound

/-! ## Folds of linear growth -/

section Grow

variable {J S E : Type} {eJ : BitEncoding J} {eS : BitEncoding S} {eE : BitEncoding E}

variable (L : Program J (List E) eJ (listBitEncoding eE)) (s₀ : Program J S eJ eS)
  (step : Program (S × E) S (prodBitEncoding eS eE) eS) (c d : ℕ) (reset : S)

/-- The constant of the cap of a fold of linear growth. -/
def growConst : ℕ := d * (s₀.outputSize.choose + L.outputSize.choose * (c + 1) + 1)

/-- The exponent of the cap of a fold of linear growth. -/
def growExp : ℕ := L.outputSize.choose_spec.choose + s₀.outputSize.choose_spec.choose

/-- **The states of a fold of linear growth after each prefix of a list read off the input.** -/
def prefixStatesGP : Program J (List S) eJ (listBitEncoding eS) :=
  prefixStatesBP L s₀ step (growConst L s₀ c d) (growExp L s₀) reset

theorem prefixStatesGP_run
    (hgrow : ∀ (s : S) (l : List E) (m : ℕ), (∀ e ∈ l, eE.size e ≤ m) →
      eS.size (stateAfter step.run s l) ≤ d * (max (eS.size s) m + l.length * c + 1)) (j : J) :
    (prefixStatesGP L s₀ step c d reset).run j =
      (List.range ((L.run j).length + 1)).map fun k => stateAfter step.run (s₀.run j) ((L.run j).take k) := by
  refine prefixStatesBP_run L s₀ step _ _ reset j fun k hk => ?_
  set a₁ := L.outputSize.choose
  set b₁ := L.outputSize.choose_spec.choose
  set a₂ := s₀.outputSize.choose
  set b₂ := s₀.outputSize.choose_spec.choose
  set X := eJ.size j + 1
  have hL : (listBitEncoding eE).size (L.run j) ≤ a₁ * X ^ b₁ := L.outputSize.choose_spec.choose_spec j
  have hs : eS.size (s₀.run j) ≤ a₂ * X ^ b₂ := s₀.outputSize.choose_spec.choose_spec j
  have hX : 1 ≤ X := Nat.le_add_left _ _
  have h1 : 1 ≤ X ^ b₁ := Nat.one_le_pow _ _ hX
  have h2 : 1 ≤ X ^ b₂ := Nat.one_le_pow _ _ hX
  have hlen : ((L.run j).take k).length ≤ a₁ * X ^ b₁ :=
    (by rw [List.length_take]; exact min_le_right _ _ : ((L.run j).take k).length ≤ (L.run j).length).trans
      ((length_le_listBitEncodingSize eE (L.run j)).trans hL)
  have hg := hgrow (s₀.run j) ((L.run j).take k) ((listBitEncoding eE).size (L.run j)) fun e he =>
    bitEncoding_size_le_listBitEncoding_size_of_mem eE _ e (List.mem_of_mem_take he)
  refine hg.trans ?_
  have hmax : max (eS.size (s₀.run j)) ((listBitEncoding eE).size (L.run j)) ≤ a₂ * X ^ b₂ + a₁ * X ^ b₁ :=
    max_le (hs.trans (Nat.le_add_right _ _)) (hL.trans (Nat.le_add_left _ _))
  have hlc : ((L.run j).take k).length * c ≤ a₁ * X ^ b₁ * c := Nat.mul_le_mul_right _ hlen
  have hp1 : X ^ b₁ ≤ X ^ (b₁ + b₂) := Nat.pow_le_pow_right hX (Nat.le_add_right _ _)
  have hp2 : X ^ b₂ ≤ X ^ (b₁ + b₂) := Nat.pow_le_pow_right hX (Nat.le_add_left _ _)
  have hp0 : 1 ≤ X ^ (b₁ + b₂) := Nat.one_le_pow _ _ hX
  show _ ≤ growConst L s₀ c d * X ^ growExp L s₀
  simp only [growConst, growExp]
  calc d * (max (eS.size (s₀.run j)) ((listBitEncoding eE).size (L.run j)) + ((L.run j).take k).length * c + 1)
      ≤ d * (a₂ * X ^ (b₁ + b₂) + a₁ * X ^ (b₁ + b₂) * (c + 1) + X ^ (b₁ + b₂)) := by
        refine Nat.mul_le_mul_left _ ?_
        have e1 : a₂ * X ^ b₂ ≤ a₂ * X ^ (b₁ + b₂) := Nat.mul_le_mul_left _ hp2
        have e2 : a₁ * X ^ b₁ * (c + 1) ≤ a₁ * X ^ (b₁ + b₂) * (c + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp1)
        have e3 : a₁ * X ^ b₁ * (c + 1) = a₁ * X ^ b₁ + a₁ * X ^ b₁ * c := by ring
        omega
    _ = d * (a₂ + a₁ * (c + 1) + 1) * X ^ (b₁ + b₂) := by ring

end Grow

end SymPlGH.Paper.Section14Record
