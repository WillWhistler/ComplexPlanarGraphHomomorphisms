module

public import SymPlGH.Paper.PrintedFirstPFD2b
public import SymPlGH.Paper.PartsPrinted
public import SymPlGH.Hardness.Sorted.CyclesEven
public import SymPlGH.Hardness.Sorted.CyclesSlices
public import SymPlGH.Hardness.Sorted.CyclesTwoLeg
public import SymPlGH.Hardness.Sorted.CyclesNormalFn
public import SymPlGH.Paper.Section27TiedFamilyFrame

/-!
# Lemmas 27.2 to 27.8 at the extended gadget values of a signature set

The setting of Section 27: a signature set `atoms` on the bit vectors `𝔽₂ᵉ`, over a number field
closed under complex conjugation (`hS`), closed under conjugate mirror images (`mirror`), with a
tied Ising family: the component `𝒴` of the closure of the binary gadget values through the
all-ones matrix (complex matrices, as in Section 21) is the tied Ising family of the groups `grp`
(`hY`). Over the number field this gives a tied binary frame on the closure of the binary gadget
values (`exists_frame_of_tiedIsingFamily`). The extended gadget values are the gadget values of
the members of the set and of the members of `𝒴` with eigenvalues in the field
(`extendedGadgetValues`). Absorption holds for them (`PlaneClass.ofFrame`), and so do the cut
binaries (`cut_binaries`). In Theorem 27.6 and Lemmas 27.7 and 27.8 the constraints are the Walsh
transforms of extended gadget values in general position: `Ŵ Q(0, …, 0) = 1` and, at tied labels,
`Ŵ Q` is nonzero exactly at the even tuples; the two-leg form of Lemma 27.5 follows.

* `exists_const_walsh_full`: Lemma 27.2 (a nonzero Walsh entry at tied labels).
* `leg_unique_full`: Lemma 27.3 (pins).
* `normalize_full`: Lemma 27.4 (general position).
* `twoLeg_full`: Lemma 27.5 (two legs).
* `factorization_full`: Theorem 27.6 (the network polynomial factors).
* `lemma_27_7_printed_full`: Lemma 27.7 (one edge; a criterion; a simple cycle).
* `lemma_27_8_printed_full`: Lemma 27.8 (the augmented network).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section27PrintedClass

open MvPolynomial PlanarHom.Boolean SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.Core
open PlanarHom.Boolean (Cube)
open SymPlGH.Paper.Standalone SymPlGH.Paper.Standalone.CSPHard
open SymPlGH.TwoSorted SymPlGH.Paper.IsingFamilies SymPlGH.Paper.Section27TiedFamily
open scoped ComplexConjugate Classical

variable {e d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
  (atoms : List (SymPlGH.Statement.Signature F.K d))
  (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
  (mirror : MirrorClosed F cube atoms)
  {m : ℕ} (grp : Fin e → Fin m)
  (hY : matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones =
    tiedIsingFamily grp)

/-- **The extended gadget values** of the signature set `atoms` (Section 27): the gadget values of
the members of the set and of the tied edges with eigenvalues in the field, for the tied Ising
family `𝒴` of the set with the groups `grp`. -/
def extendedGadgetValues : PlaneClass grp :=
  PlaneClass.ofFrame F (atomTensors F cube atoms) hS (fun hf => atomTensors_val F cube atoms hf)
    (exists_frame_of_tiedIsingFamily F cube atoms mirror grp hY).choose
    (exists_frame_of_tiedIsingFamily F cube atoms mirror grp hY).choose_spec

/-- **Lemma 27.2 (a nonzero Walsh entry at tied labels)**, at the extended gadget values of a
signature set with a tied Ising family: every nonzero extended gadget value with `n + 1` legs has
a nonzero Walsh entry at tied labels. -/
theorem exists_const_walsh_full (n : ℕ) {f : Cycles.Tensor e}
    (hf : f ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ∃ bits : Fin (n + 1) → Fin m → Bool,
      Cycles.walsh (n + 1) f (fun j => PlaneClass.constLabel grp (bits j)) ≠ 0 :=
  (extendedGadgetValues F cube atoms hS mirror grp hY).exists_const_walsh_core n hf hnz

/-- **Lemma 27.2 (a nonzero Walsh entry at tied labels).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.exists_const_walsh_full`. -/
alias _root_.SymPlGH.Hardness.Sorted.Cycles.PlaneClass.exists_const_walsh := SymPlGH.Paper.Section27PrintedClass.exists_const_walsh_full

/-- **Lemma 27.3 (pins)**, at the extended gadget values of a signature set with a tied Ising
family: if all legs of an extended gadget value but one are held at tied labels, its Walsh
transform vanishes at every label of the remaining leg except at most one, and that one is
tied. -/
theorem leg_unique_full (pre post : List (Cube e)) {f : Cycles.Tensor e}
    (hf : f ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem
      (pre.length + 1 + post.length))
    (hc : ∀ c ∈ pre ++ post, IsConst grp c) :
    ∃ a0, IsConst grp a0 ∧ ∀ a, walshL (pre ++ a :: post) f ≠ 0 → a = a0 :=
  (extendedGadgetValues F cube atoms hS mirror grp hY).leg_unique_core pre post hf hc

/-- **Lemma 27.3 (pins).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.leg_unique_full`. -/
alias _root_.SymPlGH.Hardness.Sorted.Cycles.PlaneClass.leg_unique := SymPlGH.Paper.Section27PrintedClass.leg_unique_full

/-- **Lemma 27.4 (general position)**, at the extended gadget values of a signature set with a
tied Ising family: for every nonzero extended gadget value `f` with `n + 1` legs there are an
extended gadget value `Q` in general position, a tied label `p`, a number `κ ≠ 0` and finitely
many pair operations with parameters different from `±1` with
`Ŵ Q = κ O_k ⋯ O_1 F`, `F(α₁, …) = Ŵ f(α₁ + p, …)`. -/
theorem normalize_full (n : ℕ) {f : Cycles.Tensor e}
    (hf : f ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (n + 1),
      (∀ as : List (Cube e), as.length = n + 1 → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (n + 1) cube0) Q = 1 ∧
      ∃ (p : Cube e) (ops : List (Fin m × ℕ × ℂ)) (κ : ℂ), IsConst grp p ∧ κ ≠ 0 ∧
        (∀ op ∈ ops, op.2.1 + 2 ≤ n + 1 ∧ op.2.2 ≠ 1 ∧ op.2.2 ≠ -1) ∧
        ∀ as : List (Cube e), as.length = n + 1 →
          walshL as Q = κ * applyOpsW grp ops (fun bs => walshL (shiftFirst p bs) f) as :=
  (extendedGadgetValues F cube atoms hS mirror grp hY).normalize_core n hf hnz

/-- **Lemma 27.4 (general position).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.normalize_full`. -/
alias _root_.SymPlGH.Hardness.Sorted.Cycles.PlaneClass.normalize := SymPlGH.Paper.Section27PrintedClass.normalize_full

/-- **Lemma 27.5 (two legs)**, at the extended gadget values of a signature set with a tied Ising
family: for an extended gadget value `Q` whose Walsh transform at tied labels is nonzero exactly
at the even tuples, with two legs chosen and the others held at tied labels of sum `d`, there are
`κ ≠ 0` and functions `w_g` without zero value with `Ŵ Q = κ ∏ᵢ w_{g(i)}(aᵢ)` if `b = a + d` and
`0` otherwise. -/
theorem twoLeg_full {N : ℕ} {Q : Cycles.Tensor e}
    (hQ : Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem N)
    (hev : ∀ as : List (Cube e), as.length = N → (∀ x ∈ as, IsConst grp x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    (pre mid post : List (Cube e)) (hlen : pre.length + 1 + mid.length + 1 + post.length = N)
    (hc : ∀ x ∈ pre ++ mid ++ post, IsConst grp x) :
    ∃ (κ : ℂ) (w : Fin m → Bool → ℂ), κ ≠ 0 ∧ (∀ i β, w (grp i) β ≠ 0) ∧
      ∀ a b : Cube e, walshL (pre ++ a :: mid ++ b :: post) Q =
        if b = cadd a (listSum (pre ++ mid ++ post)) then κ * ∏ i, w (grp i) (a i) else 0 :=
  (extendedGadgetValues F cube atoms hS mirror grp hY).twoLeg_core hQ hev pre mid post hlen hc

/-- **Lemma 27.5 (two legs).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.twoLeg_full`. -/
alias _root_.SymPlGH.Hardness.Sorted.Cycles.PlaneClass.twoLeg := SymPlGH.Paper.Section27PrintedClass.twoLeg_full

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk]

omit [Fintype Lk] [Fintype Cn] [Fintype V] [DecidableEq Lk] in
/-- Constraints in general position are normalized: the two-leg form of Lemma 27.5 holds for
them. -/
theorem normalFn_of_generalPosition (N : Net Lk Cn V)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (N.ar c),
      (∀ as : List (Cube e), as.length = N.ar c → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (N.ar c) cube0) Q = 1 ∧
      A c = fun α => walshL (List.ofFn α) Q) :
    (∀ c, ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (N.ar c),
      A c = fun α => walshL (List.ofFn α) Q) ∧ ∀ c, NormalFn grp (N.ar c) (A c) := by
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨Q, hm, -, -, hAc⟩ := hQ c
    exact ⟨Q, hm, hAc⟩
  · obtain ⟨Q, hm, hev, hone, hAc⟩ := hQ c
    rw [hAc]
    exact (extendedGadgetValues F cube atoms hS mirror grp hY).normalFn hm hev hone

/-- **Theorem 27.6 (the network polynomial factors)**, at the extended gadget values of a
signature set with a tied Ising family, `e ≥ 1`: the polynomial of every plane network whose
constraints are the Walsh transforms of extended gadget values in general position factors as
`∏_g L_g ^ e_g`, with `L_g` of constant term `1`, of degree at most one in each indeterminate of
the group `g` and free of the indeterminates of the other groups. -/
theorem factorization_full (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (N.ar c),
      (∀ as : List (Cube e), as.length = N.ar c → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (N.ar c) cube0) Q = 1 ∧
      A c = fun α => walshL (List.ofFn α) Q) :
    Nonempty (N.Factorization grp A) :=
  SymPlGH.Paper.NetworkFactors.factorization_core he N P A
    (normalFn_of_generalPosition F cube atoms hS mirror grp hY N A hQ).1
    (normalFn_of_generalPosition F cube atoms hS mirror grp hY N A hQ).2

/-- **Theorem 27.6 (the network polynomial factors).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.factorization_full`. -/
alias _root_.SymPlGH.Paper.NetworkFactors.factorization := SymPlGH.Paper.Section27PrintedClass.factorization_full

/-- **Lemma 27.7 (one edge; a criterion; a simple cycle)**, at the extended gadget values of a
signature set with a tied Ising family, `e ≥ 1`. Let `Z` be the polynomial of a plane network `N`
whose constraints are the Walsh transforms of extended gadget values in general position.
(i) For each edge `a` there are polynomials `d ≠ 0`, `c`, `Y_g`, `Y'_g` in the indeterminates of
the other edges with `d Z = c ∏_g (Y_g + Y'_g z_{a g})^{e_g}`; hence a prime factor of `Z` that
involves `z_{a g}` has degree one in it, involves no other indeterminate of `a`, has multiplicity
`e_g` in `Z`, and is the only prime factor that involves `z_{a g}` (up to associates).
(ii) For a polynomial `P` and two of its indeterminates `u ≠ v`: if some substitution of numbers
for the other indeterminates turns `P` into `c (a + b u v)^k` with `c, a, b ≠ 0` and `k ≥ 1`,
then one prime factor of `P` involves both `u` and `v`.
(iii) For a simple cycle `Y` of the network and a variable `x₀` on it there are nonzero numbers
`μ_g` with `Z(s) = Z(s') ∏_i (1 + μ_{g(i)} ∏_{ε ∈ Y} s_{ε, g(i)})` for all `s` vanishing at the
edges off `Y` that meet a vertex of `Y` other than `x₀`, where `s'` is `s` with the value `0` at
the edges of `Y`; hence for two distinct edges of one simple cycle and every group `g` one prime
factor of `Z` involves `z_{ε g}` and `z_{ε' g}`. -/
theorem lemma_27_7_printed_full (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (N.ar c),
      (∀ as : List (Cube e), as.length = N.ar c → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (N.ar c) cube0) Q = 1 ∧
      A c = fun α => walshL (List.ofFn α) Q) :
    -- (i)
    (∀ a : Lk,
      OneEdgeForm (fiberCount grp) (N.Z grp A) a ∧
        ∀ {F' : MvPolynomial (Lk × Fin m) ℂ}, Prime F' → F' ∣ N.Z grp A →
          ∀ {g : Fin m}, degreeOf (a, g) F' ≠ 0 →
            degreeOf (a, g) F' = 1 ∧ (∀ g', g' ≠ g → degreeOf (a, g') F' = 0) ∧
              F' ^ fiberCount grp g ∣ N.Z grp A ∧
              ¬ F' ^ (fiberCount grp g + 1) ∣ N.Z grp A ∧
              ∀ F'', Prime F'' → F'' ∣ N.Z grp A → degreeOf (a, g) F'' ≠ 0 →
                Associated F' F'') ∧
    -- (ii)
    (∀ {σ K : Type} [Field K] [DecidableEq σ] {Z : MvPolynomial σ K} {u v : σ}, u ≠ v →
      ∀ (s : σ → K) {c A B : K} {k : ℕ}, 0 < k → c ≠ 0 → A ≠ 0 → B ≠ 0 →
        (∀ x y : K,
          eval (Function.update (Function.update s u x) v y) Z = c * (A + B * x * y) ^ k) →
        ∃ P, Prime P ∧ P ∣ Z ∧ degreeOf u P ≠ 0 ∧ degreeOf v P ≠ 0) ∧
    -- (iii)
    (∀ (Y : N.Cycle),
        (∀ {t0 : Fin Y.k} {v0 : V}, Y.vtx t0 = .inr v0 →
          ∃ lam : Fin m → ℂ, (∀ g, lam g ≠ 0) ∧ ∀ s : Lk × Fin m → ℂ,
            (∀ d, Y.Touch t0 d → ∀ h, s (d, h) = 0) →
            eval s (N.Z grp A) =
              eval (fun w => if w.1 ∈ Y.links then 0 else s w) (N.Z grp A) *
                ∏ i, (1 + lam (grp i) * ∏ t, s (Y.lnk t, grp i))) ∧
        ∀ {t1 t2 : Fin Y.k}, t1 ≠ t2 → ∀ {g : Fin m}, (∃ i, grp i = g) →
          Linked (N.Z grp A) g (Y.lnk t1) (Y.lnk t2)) := by
  obtain ⟨hQ', hA⟩ := normalFn_of_generalPosition F cube atoms hS mirror grp hY N A hQ
  obtain ⟨h1, h2, h3⟩ := SymPlGH.Paper.PrintedFirstPFD2.lemma_27_7_printed_core
  refine ⟨fun a => ?_, h2, ?_⟩
  · convert h1 he N P A hQ' hA a
  · convert h3 hA

/-- **Lemma 27.7 (one edge; a criterion; a simple cycle).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.lemma_27_7_printed_full`. -/
alias _root_.SymPlGH.Paper.PrintedFirstPFD2.lemma_27_7_printed := SymPlGH.Paper.Section27PrintedClass.lemma_27_7_printed_full

/-- **Lemma 27.8 (the augmented network)**, at the extended gadget values of a signature set with
a tied Ising family, `e ≥ 1`. Let `N` be a plane network whose constraints are the Walsh
transforms of extended gadget values in general position, and `N'` its augmented network
(`Aug.aug N P`). (i) The polynomial of `N` is obtained from that of `N'` by substituting `z_{εg}`
for the indeterminates of one half of each edge, `1` for those of the other half and `0` for
those of the spokes. (ii) A pendant edge of `N'` has the label zero in every labelling of nonzero
weight, so its indeterminates do not occur in the polynomial of `N'`. (iii) No prime factor of
the polynomial of `N'` involves indeterminates of two groups. -/
theorem lemma_27_8_printed_full (he : 0 < e) (N : Net Lk Cn V) (P : PlaneNet N)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ (extendedGadgetValues F cube atoms hS mirror grp hY).mem (N.ar c),
      (∀ as : List (Cube e), as.length = N.ar c → (∀ x ∈ as, IsConst grp x) →
        (walshL as Q ≠ 0 ↔ listSum as = cube0)) ∧
      walshL (List.replicate (N.ar c) cube0) Q = 1 ∧
      A c = fun α => walshL (List.ofFn α) Q) :
    -- (i)
    N.Z grp A = aeval (Aug.sub (G := Fin m)) ((Aug.aug N P).Z grp A) ∧
    -- (ii)
    ((∀ η, (Aug.aug N P).wt A η ≠ 0 → ∀ ℓ, Aug.Exc N P ℓ → η ℓ = cube0) ∧
      ∀ ℓ, Aug.Exc N P ℓ → ∀ g : Fin m, degreeOf (ℓ, g) ((Aug.aug N P).Z grp A) = 0) ∧
    -- (iii)
    NoMixedPrime ((Aug.aug N P).Z grp A) :=
  SymPlGH.Paper.PartsPrinted.lemma_27_8_printed_core N P
    (cut_binaries (extendedGadgetValues F cube atoms hS mirror grp hY)) he A
    (normalFn_of_generalPosition F cube atoms hS mirror grp hY N A hQ).1
    (normalFn_of_generalPosition F cube atoms hS mirror grp hY N A hQ).2

/-- **Lemma 27.8 (the augmented network).** The printed statement: `SymPlGH.Paper.Section27PrintedClass.lemma_27_8_printed_full`. -/
alias _root_.SymPlGH.Paper.PartsPrinted.lemma_27_8_printed := SymPlGH.Paper.Section27PrintedClass.lemma_27_8_printed_full

end SymPlGH.Paper.Section27PrintedClass
