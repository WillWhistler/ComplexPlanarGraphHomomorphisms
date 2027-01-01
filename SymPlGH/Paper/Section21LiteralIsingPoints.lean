module

public import SymPlGH.Paper.Section21IsingPointsFull
public import SymPlGH.Paper.Section21ClosureFull
public import SymPlGH.Paper.Section21LiteralGadgets

/-!
# Lemmas 21.1 and 21.5 to 21.7 and Theorem 21.8 for the binary gadget values of Section 21

Section 21 takes the binary gadget values of a signature set to be the values of the instances in
which two distinct variables on the outer face are marked as the terminals: the literal values
(`SignatureClosure.LiteralGadget`), whose closure is `SignatureClosure.literalClosure`. The
gadget values of Section 27 (`NoMirror.GenPal`, closure `gadgetClosure`) contain them. Under the
hypothesis on an Ising product the two closures agree (the step "The two notions of gadget value"
of the proof of Lemma 31.7): the Ising product, with all its entries positive, at most `1`, and
equal to `1` exactly on the diagonal, has the identity matrix as a specialization obtained
multiplicatively, so the identity is a limit of literal gadget values by Lemma 21.1, and then
every gadget value is one.

* `gadgetClosure_eq_binaryClosure`: the closure of the gadget values of a palette is the closure
  of the gadget values of the signature set.
* `one_mem_literalClosure_of_ising`, `gadgetClosure_eq_literalClosure`: the two notions of
  gadget value under the hypothesis on an Ising product.
* `theorem_21_isingFamilies_literal`: **Theorem 21.8** for the literal closure.
* `classify_positive_mixedPoint_literal`: **Lemma 21.5**.
* `exists_ties_for_expIsingClosure_literal`: **Lemma 21.6**.
* `all_log_symmetric_of_tied_disagreementPart_literal`: **Lemma 21.7**.
* `SidesClosure.closure_of_sides_gadget_values_literal`: **Lemma 21.1**, situation (b) for the
  literal values.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IsingFamilies

open SymPlGH.IsingProbes SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Structure.Frame
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.Standalone.CSPHard
open SymPlGH.Structure.Tools (IsZeroPreservingSpecialization)
open SymPlGH.Paper.SignatureClosure (LiteralGadget SignatureGadget literalClosure
  ones_mem_literalClosure literalClosure_of_specialization literalClosure_eq_binaryClosure)
open scoped Classical Matrix BigOperators

variable {e : ℕ}

section TwoNotions

theorem eq3_eq_signatureEq3 (l : List (Cube e)) (hl : l.length = 3) :
    eq3 l = SignatureClosure.eq3 l := by
  match l, hl with
  | [a, b, c], _ => simp [eq3, SignatureClosure.eq3]

/-- A gadget of a palette, with scalars from a subfield, is a complex multiple of a gadget of the
signature set on the tuples of its arity. -/
theorem genPal_signatureGadget {S : Subfield ℂ} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)} {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}
    (h : NoMirror.GenPal S pal n f) :
    ∃ (c : ℂ) (g : SymPlGH.Hardness.Sorted.Cycles.Tensor e), SignatureGadget pal n g ∧
      ∀ l : List (Cube e), l.length = n → f l = c * g l := by
  induction h with
  | atom hf => exact ⟨1, _, .atom hf, fun l _ => (one_mul _).symm⟩
  | equality =>
    exact ⟨1, _, .equality, fun l hl => by rw [one_mul]; exact eq3_eq_signatureEq3 l hl⟩
  | congr _ hfg ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c, g, hg, fun l hl => (hfg l hl).symm.trans (hfc l hl)⟩
  | smul c₀ _ _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c₀ * c, g, hg, fun l hl => by dsimp only; rw [hfc l hl, mul_assoc]⟩
  | @juxt m k _ _ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, g₁, hg₁, h₁⟩ := ih₁
    obtain ⟨c₂, g₂, hg₂, h₂⟩ := ih₂
    refine ⟨c₁ * c₂, _, .juxt hg₁ hg₂, fun l hl => ?_⟩
    dsimp only
    rw [h₁ _ (by simp [hl]), h₂ _ (by simp [hl])]
    ring
  | @contract m k _ _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    refine ⟨c, _, .contract hg, fun l hl => ?_⟩
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => hfc _ ?_
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hl]
    omega
  | rotate _ ih =>
    obtain ⟨c, g, hg, hfc⟩ := ih
    exact ⟨c, _, .rotate hg, fun l hl => by dsimp only; exact hfc _ (by simp [hl])⟩

/-- A gadget of the signature set is a gadget of the palette. -/
theorem signatureGadget_genPal {S : Subfield ℂ} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)} {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}
    (h : SignatureGadget pal n f) : NoMirror.GenPal S pal n f := by
  induction h with
  | atom hf => exact .atom hf
  | equality => exact .congr .equality eq3_eq_signatureEq3
  | congr _ hfg ih => exact .congr ih hfg
  | juxt _ _ ih₁ ih₂ => exact .juxt ih₁ ih₂
  | contract _ ih => exact .contract ih
  | rotate _ ih => exact .rotate ih

theorem scaledGadgetMatrices_eq_scaledBinaries (F : PlanarCounting.Statement.ExactFieldPresentation)
    (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)) :
    scaledGadgetMatrices F pal = SignatureClosure.scaledBinaries pal := by
  ext Z
  constructor
  · rintro ⟨s, f, hf, hZ⟩
    obtain ⟨c, g, hg, hfg⟩ := genPal_signatureGadget hf
    exact ⟨s * c, g, hg, fun x y => by rw [hZ, hfg [x, y] rfl, mul_assoc]⟩
  · rintro ⟨s, f, hf, hZ⟩
    exact ⟨s, f, signatureGadget_genPal hf, hZ⟩

/-- The closure of the gadget values of a palette is the closure of the gadget values of the
signature set. -/
theorem gadgetClosure_eq_binaryClosure (F : PlanarCounting.Statement.ExactFieldPresentation)
    (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)) :
    gadgetClosure F pal = SignatureClosure.binaryClosure pal := by
  unfold gadgetClosure SignatureClosure.binaryClosure
  rw [scaledGadgetMatrices_eq_scaledBinaries]

/-- The identity matrix is a specialization of an Ising product with couplings in `(0, 1)`
obtained multiplicatively: the entries are positive, at most `1`, and equal to `1` exactly on
the diagonal, so a monomial in the entries equals `1` exactly when it involves only diagonal
entries. -/
theorem ising_specialization_one (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) :
    IsZeroPreservingSpecialization
      (fun p : Cube e × Cube e =>
        (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) p.1 p.2)
      (fun p => (1 : Matrix (Cube e) (Cube e) ℂ) p.1 p.2) := by
  let r : Cube e × Cube e → ℝ := fun p => ∏ j, if p.1 j = p.2 j then 1 else κ j
  have hA : ∀ p : Cube e × Cube e,
      (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) p.1 p.2 =
        (r p : ℂ) := by
    intro p
    simp only [Matrix.of_apply, r, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have pos : ∀ p, 0 < r p := fun p =>
    Finset.prod_pos fun j _ => by split_ifs; exacts [one_pos, (strict j).1]
  have le1 : ∀ p, r p ≤ 1 := fun p =>
    Finset.prod_le_one₀ (fun j _ => by split_ifs; exacts [zero_le_one, (strict j).1.le])
      (fun j _ => by split_ifs; exacts [le_rfl, (strict j).2.le])
  have diag : ∀ p : Cube e × Cube e, p.1 = p.2 → r p = 1 := fun p hp =>
    Finset.prod_eq_one fun j _ => by rw [if_pos (congrFun hp j)]
  have lt1 : ∀ p : Cube e × Cube e, p.1 ≠ p.2 → r p < 1 := by
    intro p hp
    obtain ⟨j, hj⟩ : ∃ j, p.1 j ≠ p.2 j := by
      by_contra h
      push_neg at h
      exact hp (funext h)
    have split := Finset.mul_prod_erase Finset.univ
      (fun j => if p.1 j = p.2 j then (1 : ℝ) else κ j) (Finset.mem_univ j)
    have rest : ∏ i ∈ Finset.univ.erase j, (if p.1 i = p.2 i then (1 : ℝ) else κ i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => by split_ifs; exacts [zero_le_one, (strict i).1.le])
        (fun i _ => by split_ifs; exacts [le_rfl, (strict i).2.le])
    simp only [if_neg hj] at split
    show (∏ j, if p.1 j = p.2 j then (1 : ℝ) else κ j) < 1
    rw [← split]
    calc κ j * _ ≤ κ j * 1 := mul_le_mul_of_nonneg_left rest (strict j).1.le
      _ < 1 := by linarith [(strict j).2]
  -- a monomial in `r` is `1` exactly when it involves only diagonal entries
  have mono : ∀ m : Cube e × Cube e → ℕ,
      ((∀ p, m p ≠ 0 → p.1 = p.2) → ∏ p, r p ^ m p = 1) ∧
        ((¬ ∀ p, m p ≠ 0 → p.1 = p.2) → ∏ p, r p ^ m p < 1) := by
    intro m
    refine ⟨fun h => Finset.prod_eq_one fun p _ => ?_, fun h => ?_⟩
    · by_cases hm : m p = 0
      · rw [hm, pow_zero]
      · rw [diag p (h p hm), one_pow]
    · push_neg at h
      obtain ⟨p, hm, hp⟩ := h
      rw [← Finset.mul_prod_erase Finset.univ (fun p => r p ^ m p) (Finset.mem_univ p)]
      have rest : ∏ i ∈ Finset.univ.erase p, r i ^ m i ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => pow_nonneg (pos i).le _)
          (fun i _ => pow_le_one₀ (pos i).le (le1 i))
      calc r p ^ m p * _ ≤ r p ^ m p * 1 :=
            mul_le_mul_of_nonneg_left rest (pow_nonneg (pos p).le _)
        _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (pos p).le (lt1 p hp) hm
  -- the same monomial in the identity is `1` or `0`
  have monoI : ∀ m : Cube e × Cube e → ℕ,
      ((∀ p, m p ≠ 0 → p.1 = p.2) →
          ∏ p, ((1 : Matrix (Cube e) (Cube e) ℂ) p.1 p.2) ^ m p = 1) ∧
        ((¬ ∀ p, m p ≠ 0 → p.1 = p.2) →
          ∏ p, ((1 : Matrix (Cube e) (Cube e) ℂ) p.1 p.2) ^ m p = 0) := by
    intro m
    refine ⟨fun h => Finset.prod_eq_one fun p _ => ?_, fun h => ?_⟩
    · by_cases hm : m p = 0
      · rw [hm, pow_zero]
      · rw [Matrix.one_apply, if_pos (h p hm), one_pow]
    · push_neg at h
      obtain ⟨p, hm, hp⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ p)
        (by rw [Matrix.one_apply, if_neg hp, zero_pow hm])
  have prodA : ∀ m : Cube e × Cube e → ℕ,
      ∏ p, ((Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ))
        p.1 p.2) ^ m p = ((∏ p, r p ^ m p : ℝ) : ℂ) := by
    intro m
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [hA, Complex.ofReal_pow]
  refine ⟨fun p h => ?_, fun m n _ same => ?_⟩
  · exfalso
    beta_reduce at h
    rw [hA p] at h
    exact (pos p).ne' (by exact_mod_cast h)
  beta_reduce at same ⊢
  rw [prodA, prodA] at same
  have same' : ∏ p, r p ^ m p = ∏ p, r p ^ n p := by exact_mod_cast same
  by_cases hm : ∀ p, m p ≠ 0 → p.1 = p.2 <;> by_cases hn : ∀ p, n p ≠ 0 → p.1 = p.2
  · rw [(monoI m).1 hm, (monoI n).1 hn]
  · have := (mono n).2 hn
    rw [← same', (mono m).1 hm] at this
    exact absurd this (lt_irrefl _)
  · have := (mono m).2 hm
    rw [same', (mono n).1 hn] at this
    exact absurd this (lt_irrefl _)
  · rw [(monoI m).2 hm, (monoI n).2 hn]

/-- Under the hypothesis on an Ising product, the identity matrix is a limit of literal binary
gadget values (Lemma 21.1, second assertion). -/
theorem one_mem_literalClosure_of_ising (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)) (κ : Fin e → ℝ)
    (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure pal) :
    (1 : Matrix (Cube e) (Cube e) ℂ) ∈ literalClosure pal :=
  literalClosure_of_specialization member (ising_specialization_one κ strict)

/-- **The two notions of gadget value** (Section 27 and the proof of Lemma 31.7): under the
hypothesis on an Ising product with couplings in `(0, 1)` among the limits of the binary gadget
values of Section 21, the closure of these literal values is the closure of the gadget values of
Section 27. -/
theorem gadgetClosure_eq_literalClosure (F : PlanarCounting.Statement.ExactFieldPresentation)
    (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)) (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1)
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure pal) :
    gadgetClosure F pal = literalClosure pal := by
  rw [gadgetClosure_eq_binaryClosure]
  exact (literalClosure_eq_binaryClosure (one_mem_literalClosure_of_ising pal κ strict member)).symm

end TwoNotions

/-- **Theorem 21.8** (Ising families on `𝔽₂ᵉ`), for the binary gadget values of Section 21 (the
values of the instances with two distinct marked variables on the outer face) and an Ising
product with algebraic couplings. Let `atoms` be a signature set on `𝔽₂ᵉ` over an exact field
whose planar `#CSP` is not `#P`-hard, and let the closure `𝓑ᶜˡ` of its binary gadget values
contain the Ising product `∏ⱼ κⱼ^[xⱼ ≠ yⱼ]` with algebraic numbers `0 < κⱼ < 1`. Then there are
groups of the bits such that the component `𝒴` of `𝓑ᶜˡ` through the all-ones matrix is the tied
Ising family of the groups; every member of `𝓑ᶜˡ` with nonzero trace lies in `𝒴`; every member
of `𝒴` is symmetric; and the couplings are equal on each group. -/
theorem theorem_21_isingFamilies_literal (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure (atomTensors F cube atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (literalClosure (atomTensors F cube atoms)) ones_mem_literalClosure =
        tiedIsingFamily grp ∧
      (∀ Z ∈ literalClosure (atomTensors F cube atoms), Z.trace ≠ 0 →
        Z ∈ matrixAllOnesComponent (literalClosure (atomTensors F cube atoms))
          ones_mem_literalClosure) ∧
      (∀ Z ∈ matrixAllOnesComponent (literalClosure (atomTensors F cube atoms))
          ones_mem_literalClosure, Zᵀ = Z) ∧
      (∀ i j, grp i = grp j → κ i = κ j) := by
  have hcl := gadgetClosure_eq_literalClosure F (atomTensors F cube atoms) κ strict member
  have comp := matrixAllOnesComponent_congr hcl gadgetClosure_ones ones_mem_literalClosure
  obtain ⟨m, grp, onto, eq, absorb, symm, ties⟩ :=
    theorem_21_isingFamilies_algebraic F cube atoms notHard κ strict alg (hcl ▸ member)
  rw [comp] at eq absorb symm
  rw [hcl] at absorb
  exact ⟨m, grp, onto, eq, absorb, symm, ties⟩

/-- **Theorem 21.8 (Ising families on bitspace).** The printed statement: `theorem_21_isingFamilies_literal`. -/
alias theorem_21_isingFamilies_complex := theorem_21_isingFamilies_literal

/-- The consequences of Theorem 21.8 used below, for the literal closure. -/
theorem literal_component_eq_tiedIsingFamily (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure (atomTensors F cube atoms)) :
    ∃ (m : ℕ) (grp : Fin e → Fin m), Function.Surjective grp ∧
      matrixAllOnesComponent (literalClosure (atomTensors F cube atoms)) ones_mem_literalClosure =
        tiedIsingFamily grp := by
  obtain ⟨m, grp, onto, eq, -⟩ :=
    theorem_21_isingFamilies_literal F cube atoms notHard κ strict alg member
  exact ⟨m, grp, onto, eq⟩

/-- **Lemma 21.5 (symmetric positive points)**, for the binary gadget values of Section 21.
Under the hypothesis on an Ising product (a signature set on `𝔽₂ᵉ` over an exact field whose
planar `#CSP` is not `#P`-hard, the closure of whose binary gadget values contains the Ising
product `∏ⱼ κⱼ^{δⱼ}` with algebraic `0 < κⱼ < 1`), a symmetric positive algebraic point `A` of
`𝒴` is an Ising product in the given bits: `A = c ∏ⱼ ηⱼ^{δⱼ}` with positive `c` and `ηⱼ`. -/
theorem classify_positive_mixedPoint_literal (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure (atomTensors F cube atoms)) :
    ∀ A ∈ matrixAllOnesComponent (literalClosure (atomTensors F cube atoms))
        ones_mem_literalClosure,
      Aᵀ = A → IsPositiveMatrix A → (∀ x y, IsAlgebraic ℚ (A x y)) →
      ∃ c : ℝ, 0 < c ∧ ∃ η : Fin e → ℝ, (∀ j, 0 < η j) ∧ A = isingProductMatrix c η := by
  intro A hA _ pos _
  obtain ⟨m, grp, _, eq⟩ :=
    literal_component_eq_tiedIsingFamily F cube atoms notHard κ strict alg member
  rw [eq] at hA
  obtain ⟨c, hc, η, hη, -, rfl⟩ := positive_form hA pos
  exact ⟨c, hc, η, hη, rfl⟩

/-- **Lemma 21.5 (symmetric positive points).** The printed statement: `SymPlGH.Paper.IsingFamilies.classify_positive_mixedPoint_literal`. -/
alias _root_.SymPlGH.Structure.Frame.classify_positive_mixedPoint := SymPlGH.Paper.IsingFamilies.classify_positive_mixedPoint_literal

/-- **Lemma 21.6 (ties)**, for the binary gadget values of Section 21. Under the hypothesis on
an Ising product, the symmetric positive real points of `𝒴` are the matrices `c ∏ⱼ ηⱼ^{δⱼ}` with
`c > 0` and positive numbers `ηⱼ` that are equal on each group (two bits are tied, `BitsTied`, if
`βᵢ = βⱼ` for all `β` in the set `𝒞_ℝ` of the vectors occurring in the symmetric logarithms
`c + ∑ⱼ βⱼ δⱼ` of positive points of `𝒴`); in particular `∏ⱼ (1/2)^{δⱼ} ∈ 𝒴`. Moreover `𝒞_ℝ`
is the set of all vectors that are constant on each group. -/
theorem exists_ties_for_expIsingClosure_literal
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure (atomTensors F cube atoms)) :
    let Y := matrixAllOnesComponent (literalClosure (atomTensors F cube atoms))
      ones_mem_literalClosure
    (∀ A : Matrix (Cube e) (Cube e) ℂ, (A ∈ Y ∧ Aᵀ = A ∧ IsPositiveMatrix A) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ η : Fin e → ℝ, (∀ j, 0 < η j) ∧ (∀ i j, BitsTied Y i j → η i = η j) ∧
        A = isingProductMatrix c η) ∧
    isingProductMatrix 1 (fun _ => 1 / 2) ∈ Y ∧
    tieVectors Y = {β | ∀ i j, BitsTied Y i j → β i = β j} := by
  intro Y
  obtain ⟨m, grp, onto, eq⟩ :=
    literal_component_eq_tiedIsingFamily F cube atoms notHard κ strict alg member
  have hY : Y = tiedIsingFamily grp := eq
  have tied : ∀ i j, BitsTied Y i j ↔ grp i = grp j := fun i j => by
    rw [hY]
    exact bitsTied_iff onto i j
  refine ⟨fun A => ⟨fun ⟨hA, _, pos⟩ => ?_, fun ⟨c, hc, η, hη, const, hA⟩ => ?_⟩, ?_, ?_⟩
  · rw [hY] at hA
    obtain ⟨c, hc, η, hη, const, rfl⟩ := positive_form hA pos
    exact ⟨c, hc, η, hη, fun i j t => const i j ((tied i j).mp t), rfl⟩
  · subst hA
    refine ⟨?_, isingProductMatrix_transpose c η, isingProductMatrix_positive hc hη⟩
    rw [hY]
    exact mem_tiedIsingFamily_of_const onto c η fun i j same => const i j ((tied i j).mpr same)
  · rw [hY]
    exact mem_tiedIsingFamily_of_const onto 1 _ fun _ _ _ => rfl
  · ext β
    refine ⟨fun hβ i j t => t β hβ, fun const => ⟨0, ?_⟩⟩
    rw [hY, expIsingMatrix_eq]
    apply mem_tiedIsingFamily_of_const onto
    intro i j same
    rw [const i j ((tied i j).mpr same)]

/-- **Lemma 21.6 (ties).** The printed statement: `SymPlGH.Paper.IsingFamilies.exists_ties_for_expIsingClosure_literal`. -/
alias _root_.SymPlGH.TwoSorted.exists_ties_for_expIsingClosure := SymPlGH.Paper.IsingFamilies.exists_ties_for_expIsingClosure_literal

/-- **Lemma 21.7 (no skew part)**, for the binary gadget values of Section 21. Under the
hypothesis on an Ising product, every positive point of `𝒴` is symmetric. -/
theorem all_log_symmetric_of_tied_disagreementPart_literal
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    {d : ℕ} (cube : Fin d ≃ Cube e) (atoms : List (SymPlGH.Statement.Signature F.K d))
    (notHard : ¬ SymPlGH.Statement.IsTuringHard (cspPresentation F atoms))
    (κ : Fin e → ℝ) (strict : ∀ j, 0 < κ j ∧ κ j < 1) (alg : ∀ j, IsAlgebraic ℚ (κ j))
    (member : (Matrix.of fun x y : Cube e => ∏ j, if x j = y j then (1 : ℂ) else (κ j : ℂ)) ∈
      literalClosure (atomTensors F cube atoms)) :
    ∀ A ∈ matrixAllOnesComponent (literalClosure (atomTensors F cube atoms))
        ones_mem_literalClosure,
      IsPositiveMatrix A → Aᵀ = A := by
  intro A hA _
  obtain ⟨m, grp, onto, eq, -, symm, -⟩ :=
    theorem_21_isingFamilies_literal F cube atoms notHard κ strict alg member
  exact symm A hA

/-- **Lemma 21.7 (no skew part).** The printed statement: `SymPlGH.Paper.IsingFamilies.all_log_symmetric_of_tied_disagreementPart_literal`. -/
alias _root_.SymPlGH.GHStatement.all_log_symmetric_of_tied_disagreementPart := SymPlGH.Paper.IsingFamilies.all_log_symmetric_of_tied_disagreementPart_literal

end SymPlGH.Paper.IsingFamilies

namespace SymPlGH.Paper.SidesClosure

open PlanarCounting.Statement SymPlGH.TwoSorted
open SymPlGH MvPolynomial PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped BigOperators Classical

/-- **Lemma 21.1 (the closure of the gadget values)**, as printed, for both collections of
binaries, with the binary gadget values of Section 21 in situation (b): (a) for the gadget values
between the two sides of a block, as in `closure_of_sides_gadget_values_full`; (b) for a
signature set `sig` on a finite set `Ω`, with the values of the instances with distinct marked
variables on the outer face (`SignatureClosure.closure_of_literal_gadget_values`): the instances
of `sig` with any number of terminals, with two (the closure `𝓑ᶜˡ` of the binary gadget values)
and with one, and the multiplicative clause for binaries and unaries. -/
theorem closure_of_sides_gadget_values_literal :
    (∀ {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
      {K : Type} [Field K] (σ : Qbar →+* K),
      type_of% (closure_of_sides_gadget_values_core D σ) ∧
      (∀ {s : Fin 2} {V E : Type} [Fintype V] [Fintype E] (G : TwoTerminal V E),
        PlanarEdgeGadget G → ∀ (tag : V → Fin 2)
        (w : ∀ e, crossDomains l r (extend s (1 - s) tag (G.src e)) ×
          crossDomains l r (extend s (1 - s) tag (G.dst e)) → K),
        (∀ e, w e ∈ polynomialClosure
          (gadgetCone D σ (extend s (1 - s) tag (G.src e)) (extend s (1 - s) tag (G.dst e)))) →
        ∀ ω : ∀ u, crossDomains l r (extend s (1 - s) tag u) → K,
        (∀ u, ω u ∈ polynomialClosure (unaryCone D σ (extend s (1 - s) tag u))) →
        sidesValueOne G tag w ω ∈ polynomialClosure (unaryCone D σ s))) ∧
    (∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] (sig : ℕ → Set (SignatureClosure.Tensor Ω)),
      type_of% (SignatureClosure.closure_of_literal_gadget_values (sig := sig))) :=
  ⟨closure_of_sides_gadget_values_full.1,
    fun _ => SignatureClosure.closure_of_literal_gadget_values⟩

/-- **Lemma 21.1 (the closure of the gadget values).** The printed statement: `closure_of_sides_gadget_values_literal`. -/
alias closure_of_sides_gadget_values := closure_of_sides_gadget_values_literal

end SymPlGH.Paper.SidesClosure
