module

public import SymPlGH.Problem.CertifiedOrdinaryRoster
public import SymPlGH.Problem.Native.NativeOrdinaryAdjacentGram

/-!
# Scalar components of fixed ordinary coupon diagrams

Disjoint zero-port diagrams multiply. A loop without a coupon
has the value obtained by closing a two-port COPY on its sort.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}
  {roster : Finset (OrderedCoupon C K)} {copies : Finset (Finset C)}
  {one : Set (Matrix (Fin 1 → C) (Fin 1 → C) K)}
  {two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)}

local notation "Assembly" => CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies one two

/-- Juxtapose the closed components. The empty product uses the
specified zero-port unit of the roster. -/
theorem disconnectedScalarProduct {I : Type} (indices : Finset I) (value : I → K)
    (empty : Assembly 0 Fin.elim0 (fun _ => 1))
    (components : ∀ i ∈ indices, Assembly 0 Fin.elim0 (fun _ => value i)) :
    Assembly 0 Fin.elim0 (fun _ => ∏ i ∈ indices, value i) := by
  induction indices using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using empty
  | @insert i tail outside ih =>
    have product : Assembly 0 Fin.elim0 (fun _ => ∏ j ∈ tail, value j) :=
      ih (fun j mem => components j (Finset.mem_insert_of_mem mem))
    have joined := CertifiedOrdinaryRosterAssembly.juxtapose
      (components i (Finset.mem_insert_self _ _)) product
    have word : Fin.append (Fin.elim0 : Fin 0 → S) Fin.elim0 = Fin.elim0 :=
      funext fun j => Fin.elim0 j
    have scalar : juxtaposeBoundaryTensors (fun _ : Fin 0 → C => value i)
        (fun _ : Fin 0 → C => ∏ j ∈ tail, value j) =
        fun _ => value i * ∏ j ∈ tail, value j := rfl
    rwa [word,scalar,← Finset.prod_insert outside] at joined

/-- A capped structural COPY has one summand for each colour in
its sort's support, including the case of empty support. -/
theorem couponFreeLoop_of_copy [∀ s, Fintype (Code s)]
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (real : ∀ s p i, star (chart s p i) = chart s p i) (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)
    (site : S) (support : Finset C) (listed : support ∈ copies)
    (placed : Nonempty (NativeOrdinaryWordPlacement D shore coordinates chart embed
      (fun _ : Fin 2 => site) (positiveCopyTensor support 1))) :
    CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      (D.ordinaryTypedSiteGrams shore chart embed (fun s => coordinates s))
      (D.ordinaryTypedAdjacentGrams shore chart embed (fun s => coordinates s))
      0 Fin.elim0 (fun _ => (support.card : K)) := by
  obtain ⟨G⟩ := placed
  have pair : Fin.append (fun _ : Fin 1 => site) (fun _ : Fin 1 => site) = (fun _ : Fin 2 => site) := by
    funext i
    fin_cases i <;> rfl
  have word {X : Type} (c : X) (pins : Fin 0 → X) : Fin.append (fun _ : Fin 2 => c) pins = fun _ => c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    exact Fin.append_left _ _ j
  have exactCut : NativeOrdinaryWordPlacement D shore coordinates chart embed
      (Fin.append (Fin.append (fun _ : Fin 1 => site) (fun _ : Fin 1 => site)) Fin.elim0)
      (positiveCopyTensor support 1) := by
    simpa only [pair,word] using G
  have gram := exactCut.initialPairGram_mem compatible real unit period positive periodic
    site site Fin.elim0 (positiveCopyTensor support 1)
  have certified : CertifiedOrdinaryRosterAssembly D shore coordinates chart embed conjugate roster copies
      (D.ordinaryTypedSiteGrams shore chart embed (fun s => coordinates s))
      (D.ordinaryTypedAdjacentGrams shore chart embed (fun s => coordinates s))
      (2+0) (Fin.append (fun _ : Fin 2 => site) Fin.elim0) (positiveCopyTensor support 1) := by
    rw [word]
    exact .copy listed 1 ⟨G⟩
  have loop := CertifiedOrdinaryRosterAssembly.cap site gram certified
  have scalar : capInitialTensor (b := 0) (positiveCopyTensor support 1) = fun _ => (support.card : K) := by
    funext pins
    simp only [capInitialTensor,word,positiveCopyTensor,forall_const,and_true]
    simp
  rwa [scalar] at loop

end SymPlGH.TwoSorted.CertifiedOrdinaryRosterAssembly
