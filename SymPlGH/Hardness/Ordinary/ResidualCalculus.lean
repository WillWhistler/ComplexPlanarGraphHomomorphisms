module

public import SymPlGH.Hardness.Ordinary.ResidualCaps
public import SymPlGH.Hardness.Ordinary.ChartData

/-!
# The residual calculus of the separated chart (Section 36)

See Section 36.

* `PlaneGen Gen`: the plane closure of a family of tensors on words over a
  finite alphabet (disjoint products on consecutive arcs, adjacent caps,
  rotation, conjugate reflection, the three-slot equality), as a
  `Residual.PlaneCalculus` (`planeClosure`).
* `ApproxEven C n`: the approximable even class tensors at `n` marks, the
  pointwise limits, up to scalars, of graded actual tensors with even marks.
  It contains the fixed code maps of 3.8, which are normalised power limits.
* `compressF C T`: the reading of a class tensor on `F`-code labels, summing
  the colours of each `F`-class (the inclusion `J_F` up to its positive
  normalisation).
* `residualCalculus C ι`: the plane closure of the `F`-readings of the
  approximable even tensors with values in the image of `ι`. An `O`-port is
  an `F`-port with the outer averaging `L L^*`, which is the reading of `P_O`.
* `residualCalculus_finiteRays`: if no real binary of it is a pump and every
  unary has torsion ratios, the members have finitely many rays at every
  word (`finiteRays_of_planeCalculus`, Lemma 26.4). The values lie in the
  number field automatically when its image is closed under conjugation
  (`residualCalculus_vals`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open scoped BigOperators ComplexConjugate Classical

namespace Residual

variable {A : Type} [Fintype A]

/-- **The plane closure** of a family of tensors on words. -/
inductive PlaneGen (Gen : ℕ → Set (List A → ℂ)) : ℕ → (List A → ℂ) → Prop
  | gen {n : ℕ} {f : List A → ℂ} : f ∈ Gen n → PlaneGen Gen n f
  | congr {n : ℕ} {f g : List A → ℂ} : PlaneGen Gen n f →
      (∀ l : List A, l.length = n → f l = g l) → PlaneGen Gen n g
  | juxt {m n : ℕ} {f g : List A → ℂ} : PlaneGen Gen m f → PlaneGen Gen n g →
      PlaneGen Gen (m + n) (fun l => f (l.take m) * g (l.drop m))
  | contract {m k : ℕ} {f : List A → ℂ} : PlaneGen Gen (m + 2 + k) f →
      PlaneGen Gen (m + k) (fun l => ∑ z : A, f (l.take m ++ z :: z :: l.drop m))
  | rotate {n : ℕ} {f : List A → ℂ} : PlaneGen Gen n f → PlaneGen Gen n (fun l => f (l.rotate 1))
  | mirror {n : ℕ} {f : List A → ℂ} : PlaneGen Gen n f →
      PlaneGen Gen n (fun l => conj (f l.reverse))
  | equality : PlaneGen Gen 3 eqThree

/-- The plane closure as a plane calculus. -/
def planeClosure (Gen : ℕ → Set (List A → ℂ)) : PlaneCalculus A where
  mem n := {f | PlaneGen Gen n f}
  congr hf h := PlaneGen.congr hf h
  juxt hf hg := PlaneGen.juxt hf hg
  contract hf := PlaneGen.contract hf
  rotate hf := PlaneGen.rotate hf
  mirror hf := PlaneGen.mirror hf
  equality := PlaneGen.equality

/-- Every member of the plane closure takes values in a subring closed
under conjugation that contains the values of the generators and the
integers. -/
theorem planeGen_values (Gen : ℕ → Set (List A → ℂ)) (S : Subring ℂ)
    (conjS : ∀ z ∈ S, conj z ∈ S) (genS : ∀ n, ∀ f ∈ Gen n, ∀ l, f l ∈ S) :
    ∀ {n : ℕ} {f : List A → ℂ}, PlaneGen Gen n f → ∀ l, l.length = n → f l ∈ S := by
  intro n f hf
  induction hf with
  | gen h => exact fun l _ => genS _ _ h l
  | congr _ h ih => intro l hl; rw [← h l hl]; exact ih l hl
  | @juxt m n f g _ _ ihf ihg =>
    intro l hl
    refine S.mul_mem (ihf _ ?_) (ihg _ ?_)
    · simp [List.length_take, hl]
    · simp [List.length_drop, hl]
  | @contract m k f _ ih =>
    intro l hl
    refine S.sum_mem fun z _ => ih _ ?_
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hl]
    omega
  | rotate _ ih => intro l hl; exact ih _ (by simp [hl])
  | mirror _ ih => intro l hl; exact conjS _ (ih _ (by simp [hl]))
  | equality =>
    intro l hl
    match l, hl with
    | [a, b, c], _ =>
      simp only [eqThree]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem

end Residual

open Residual

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Approximable even class tensors** at `n` marks: pointwise limits, up to
scalars, of graded actual tensors with all marks even (a graded actual
tensor is its own constant approximation). -/
def ApproxEven (P : Presentation q) (L : OrdLift P) (n : ℕ) : Set ((Fin n → Fin L.order) → ℂ) :=
  {T | ∃ (A : ℕ → (Fin n → Fin L.order) → ℂ) (c : ℕ → ℂ),
    (∀ j, ∃ f ∈ ordinaryMarkedTensors (edge P) n, ∃ c' : ℂ, c' ≠ 0 ∧ ∀ x : Fin n → Fin q,
      P.field.complexEmbedding (f x) = c' * A j (fun i => L.rowClass (x i))) ∧
    ∀ x, Filter.Tendsto (fun j => c j * A j x) Filter.atTop (nhds (T x))}

/-- The `F`-class of a colour. -/
def fClass (C : SeparatedChart P L X) (u : Fin L.order) : Fin C.h × Fin C.s :=
  ((C.label u).1, (C.label u).2.1)

/-- **The `F`-reading** of a class tensor on words of `F`-labels (zero off
the length `n`). -/
def compressF (C : SeparatedChart P L X) {n : ℕ} (T : (Fin n → Fin L.order) → ℂ) :
    List (Fin C.h × Fin C.s) → ℂ := fun l =>
  if h : l.length = n then
    ∑ u : Fin n → Fin L.order, (∏ j, if fClass C (u j) = l.get (Fin.cast h.symm j) then (1 : ℂ) else 0) * T u
  else 0

/-- **The residual calculus** `Σ` of the chart over the number field `ι`:
the plane closure of the `F`-readings of the approximable even tensors with
values in the image of `ι`. -/
def residualCalculus (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) :
    PlaneCalculus (Fin C.h × Fin C.s) :=
  planeClosure fun n => compressF C '' {T ∈ ApproxEven P L n | ∀ x, T x ∈ Set.range ι}

/-- No real binary of `Σ` is a pump (Section 36). -/
def ResidualNoPump (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) : Prop :=
  ∀ f ∈ (residualCalculus C ι).mem 2, ∀ Q : Matrix (Fin C.h × Fin C.s) (Fin C.h × Fin C.s) ℝ,
    (∀ x y, f [x, y] = (Q x y : ℂ)) → ¬ IsPump Q

/-- Every unary of `Σ` has torsion ratios Lemma 36.2. -/
def ResidualTorsion (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ) : Prop :=
  ∀ u ∈ (residualCalculus C ι).mem 1, HasTorsionRatios (fun x => u [x])

/-- The values of `Σ` lie in the image of `ι` when that image is closed
under conjugation. -/
theorem residualCalculus_vals (C : SeparatedChart P L X) {K : Type} [Field K] (ι : K →+* ℂ)
    (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) :
    ∀ n, ∀ f ∈ (residualCalculus C ι).mem n, ∀ l, l.length = n → f l ∈ Set.range ι := by
  intro n f hf l hl
  have hS : ∀ z ∈ ι.range, conj z ∈ ι.range := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', hz'⟩ := conjι z
    exact ⟨z', hz'⟩
  have hgen : ∀ n, ∀ g ∈ (fun n => compressF C '' {T ∈ ApproxEven P L n | ∀ x, T x ∈ Set.range ι}) n,
      ∀ l, g l ∈ ι.range := by
    rintro n _ ⟨T, ⟨-, hT⟩, rfl⟩ l
    unfold compressF
    split_ifs
    · refine ι.range.sum_mem fun u _ => ι.range.mul_mem (ι.range.prod_mem fun j _ => ?_) ?_
      · split_ifs
        · exact ι.range.one_mem
        · exact ι.range.zero_mem
      · obtain ⟨z, hz⟩ := hT u
        exact ⟨z, hz⟩
    · exact ι.range.zero_mem
  have := planeGen_values _ ι.range hS hgen hf l hl
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

/-- **Residual finite type** (Theorem 36.5): with no pump among the real
binaries and torsion ratios of the unaries, the members of `Σ` have finitely
many rays at every word. -/
theorem residualCalculus_finiteRays (C : SeparatedChart P L X) {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z))
    (noPump : ResidualNoPump C ι) (torsion : ResidualTorsion C ι) (w : ℕ) :
    (projectiveRay ℂ '' {F : (Fin w → Fin C.h × Fin C.s) → ℂ |
      ∃ f ∈ (residualCalculus C ι).mem w, ∀ a, F a = f (List.ofFn a)}).Finite :=
  finiteRays_of_planeCalculus (residualCalculus C ι) ι
    (fun f hf x y => residualCalculus_vals C ι conjι 2 f hf [x, y] rfl) noPump torsion w

end SymPlGH.Hardness.Ordinary
