module

public import SymPlGH.Paper.ConditionF
public import SymPlGH.Paper.JoinPrimesPrinted
public import SymPlGH.Problem.Actual.ActualSecondStarReadout
public import SymPlGH.Problem.SecondStarReadoutPositive
public import SymPlGH.Problem.SecondStarReadoutValue
public import SymPlGH.Problem.StarCubeChartClosure
public import SymPlGH.Problem.SubgroupStarCubeExclusion

/-!
# The wheel, the cube, the spectrum and the ring (Lemmas 9.11, 9.14, 9.15(a), 9.17),
with Condition F′ as printed

The matrix `H₀` has entries in the algebraic numbers, and `H = H₀` read in `ℂ`
(`SymPlGH.Bridge.qbarComplexEmbedding`) is the matrix of the reflection stars,
boxes and spectra of Section 9. Condition F′ at the period `N` is
`ConditionFAt (Matrix.of H₀) N 0`: the values of the gadgets of `H₀` with two
row terminals and neutral inner vertices lie on finitely many lines.

* `exists_rays_of_conditionFAt_rows`: Condition F′ gives a presentation of `H₀`
  over an exact field whose library gadgets with two row terminals have finitely
  many rays.
* `wheel_of_conditionF'`: Lemma 9.11.
* `mixedPeriodic_of_conditionF'`: Lemma 9.14.
* `closesWithPhase_of_conditionF'`: Lemma 9.15(a).
* `not_conditionF'_of_subgroupSides`: Lemma 9.17.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped BigOperators Classical Matrix ComplexOrder

/-- `H₀` read in the complex numbers. -/
abbrev complexMatrix {q : ℕ} (H₀ : Fin q → Fin q → Qbar) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => SymPlGH.Bridge.qbarComplexEmbedding (H₀ i j)

/-- **Condition F′ in the library reading.** A matrix over the algebraic numbers
is the image of a block `B` over an exact field `F`; if it satisfies Condition F′
at the period `N`, the library gadgets of the period palette of `B` with two row
terminals have finitely many rays. -/
theorem exists_rays_of_conditionFAt_rows {q N : ℕ} (H₀ : Fin q → Fin q → Qbar) (hN : 0 < N)
    (hF : ConditionFAt (Matrix.of H₀) N 0) :
    ∃ (F : ExactFieldPresentation) (B : Fin q → Fin q → F.K),
      (∀ i j, F.complexEmbedding (B i j) = complexMatrix H₀ i j) ∧
      (ResidueBoundaryGadget.rays (periodPalette F B hN) (fun _ : Fin 2 => false)).Finite := by
  obtain ⟨F, B, read⟩ := exists_exactField H₀
  have eqH : (Matrix.of fun x y => F.intoQbar (B x y)) = Matrix.of H₀ := by
    ext x y; exact read x y
  refine ⟨F, B, fun i j => ?_, finite_rays_of_conditionFAt F B hN false (by rw [eqH]; exact hF)⟩
  show SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B i j)) = _
  rw [read]

/-- **Lemma 9.11, the wheel.** Let `H₀` have `N`th roots of unity as entries
(`N ≥ 2`), with `H = H₀` read in `ℂ` complex Hadamard. The wheel is a gadget of
`H₀` with two row terminals whose value at the rows `a, b` is `m^8 Y(a, b)`, with
`Y` the second star readout of `H`, and `Y` is positive definite. Under
Condition F′ at the period `N`, `Y` is diagonal. -/
theorem wheel_of_conditionF' {q N : ℕ} (H₀ : Fin q → Fin q → Qbar) (large : 2 ≤ N)
    (root : ∀ i j, H₀ i j ^ N = 1) (hadamard : (complexMatrix H₀).IsHadamard) :
    (∃ f ∈ neutralGadgetValues (Matrix.of H₀) N (fun _ : Fin 2 => 0), ∀ a b : Fin q,
      SymPlGH.Bridge.qbarComplexEmbedding (f fun i => Sum.inl ((![a, b] : Fin 2 → Fin q) i)) =
        (q : ℂ) ^ 8 * secondStarReadout (complexMatrix H₀) a b) ∧
    (secondStarReadout (complexMatrix H₀)).PosDef ∧
    (ConditionFAt (Matrix.of H₀) N 0 →
      ∀ c d, c ≠ d → secondStarReadout (complexMatrix H₀) c d = 0) := by
  have hN : 0 < N := by omega
  have torsion (i j : Fin q) : complexMatrix H₀ i j ^ N = 1 := by
    rw [← map_pow, root, map_one]
  refine ⟨?_, secondStarReadout_posDef _ hadamard, fun hF => ?_⟩
  · obtain ⟨F, B, read⟩ := exists_exactField H₀
    let R := periodPalette F B hN
    let G := SecondStarReadout.residueGadget R N large dvd_rfl dvd_rfl
    have entry (i j : Fin q) : F.complexEmbedding ((noFieldsPresentation F B).block i j) =
        complexMatrix H₀ i j := by
      show SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar (B i j)) = _
      rw [read]
    have eqH : (Matrix.of fun x y => F.intoQbar (B x y)) = Matrix.of H₀ := by
      ext x y; exact read x y
    have mem := tensor_mem_neutralGadgetValues G
    rw [eqH] at mem
    refine ⟨_, mem, fun a b => ?_⟩
    exact SecondStarReadout.embed_tensor_eq_secondStarReadout R F.complexEmbedding _ entry N large
      dvd_rfl dvd_rfl torsion a b
  · intro c d hcd
    obtain ⟨F, B, entry, finite⟩ := exists_rays_of_conditionFAt_rows H₀ hN hF
    let R := periodPalette F B hN
    let G := SecondStarReadout.residueGadget R N large dvd_rfl dvd_rfl
    exact secondStarReadout_diagonal_of_actual_finite_rays hadamard F.complexEmbedding G
      (fun _ => rfl) (fun _ => rfl) ((q : ℂ) ^ 8) (pow_ne_zero _ (Nat.cast_ne_zero.mpr
        c.pos.ne'))
      (SecondStarReadout.embed_tensor_eq_secondStarReadout R F.complexEmbedding _ entry N large
        dvd_rfl dvd_rfl torsion) finite c d hcd

section Cube

open SymPlGH.TwoSorted.StarCube

variable {A : Type*} [AddCommGroup A] [Fintype A] {side₁ side₂ side₃ : AddSubgroup A}

/-- **Lemma 9.14, the radial graph of a cube; third differences.** Let `H₀` have
`N`th roots of unity as entries and satisfy Condition F′ at the period `N`, and
let `H = H₀` read in `ℂ` have the anchor `g` of its reflection stars and a box
with sides the cosets `row₁, row₂, row₃` of the subgroups `side₁, side₂, side₃`
of `A` whose function is `w` (the values of the reflection stars on the box are
`scale · w(2b − a − c)`). Then the third differences of `w` vanish: the mixed
second difference of `w` along `α ∈ side₁` and `β ∈ side₂` is invariant under
translation by `side₃`. -/
theorem mixedPeriodic_of_conditionF' {q N : ℕ} (H₀ : Fin q → Fin q → Qbar) (positive : 0 < N)
    (root : ∀ i j, H₀ i j ^ N = 1) (anchor : Fin q)
    (anchor₁ : ∀ z, universalStar (complexMatrix H₀) anchor anchor z = if z = anchor then 1 else 0)
    (anchor₂ : ∀ u, universalStar (complexMatrix H₀) u anchor anchor = if u = anchor then 1 else 0)
    (anchor₃ : ∀ v, universalStar (complexMatrix H₀) anchor v anchor = if v = anchor then 1 else 0)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : CubeStarSupport (universalStar (complexMatrix H₀)) row₁ row₂ row₃) (w : A → ℂ)
    (scale : ℝ) (scaleSq : scale ^ 2 = (Fintype.card side₃ : ℝ)⁻¹)
    (values : ∀ a b c, universalStar (complexMatrix H₀) (row₁ a) (row₂ b) (row₃ c) =
      (scale : ℂ) * w (2 • b.val - a.val - c.val))
    (unit : ∀ u, ‖w u‖ = 1) (card₁ : Fintype.card side₁ = Fintype.card side₃)
    (card₂ : Fintype.card side₂ = Fintype.card side₃) (odd₂ : Odd (Nat.card side₂))
    (coverage : ∀ x : A, ∃ (a : side₁) (b : side₂) (c : side₃), x = 2 • b.val - a.val - c.val)
    (hF : ConditionFAt (Matrix.of H₀) N 0) :
    ∀ (α : side₁) (β : side₂) (x : A) (h : side₃),
      mixedDifference w α.val β.val (x + h.val) = mixedDifference w α.val β.val x := by
  obtain ⟨F, B, entry, finite⟩ := exists_rays_of_conditionFAt_rows H₀ positive hF
  exact mixedPeriodic_of_finite_rays (periodPalette F B positive) F.complexEmbedding _ entry N
    positive dvd_rfl dvd_rfl (fun i j => by rw [← map_pow, root, map_one]) anchor anchor₁ anchor₂
    anchor₃ row₁ row₂ row₃ support w scale scaleSq values unit card₁ card₂ odd₂ coverage finite

variable {I : Type*} [Fintype I] {spectrum : I ↪ AddChar A ℂ}

/-- **Lemma 9.15(a), translations of the spectrum.** Under Condition F′ at the
period `N` for `H₀` with `N`th roots of unity as entries, the spectrum of a box of
the reflection stars of `H = H₀` read in `ℂ` whose sides are cosets of the
subgroups `side₁, side₂, side₃` (spanning `A`, the middle one of odd order) has
the closing property for the three pairs of charts. -/
theorem closesWithPhase_of_conditionF' {q N : ℕ} (H₀ : Fin q → Fin q → Qbar) (positive : 0 < N)
    (root : ∀ i j, H₀ i j ^ N = 1) (anchor : Fin q)
    (anchor₁ : ∀ z, universalStar (complexMatrix H₀) anchor anchor z = if z = anchor then 1 else 0)
    (anchor₂ : ∀ u, universalStar (complexMatrix H₀) u anchor anchor = if u = anchor then 1 else 0)
    (anchor₃ : ∀ v, universalStar (complexMatrix H₀) anchor v anchor = if v = anchor then 1 else 0)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : CubeStarSupport (universalStar (complexMatrix H₀)) row₁ row₂ row₃) (phase : I → ℂ)
    (values : ∀ a b c, universalStar (complexMatrix H₀) (row₁ a) (row₂ b) (row₃ c) =
      spectrumAverage spectrum phase (2 • b.val - a.val - c.val))
    (phaseUnit : ∀ t, ‖phase t‖ = 1)
    (bent : ∀ x, ‖spectrumSum spectrum phase x‖ ^ 2 = (Fintype.card I : ℝ))
    (first : SpectrumChart spectrum (AddChar side₁ ℂ))
    (second : SpectrumChart spectrum (AddChar side₂ ℂ))
    (third : SpectrumChart spectrum (AddChar side₃ ℂ))
    (restrict₁ : ∀ ψ, first.read ψ = ψ.compAddMonoidHom side₁.subtype)
    (restrict₂ : ∀ ψ, second.read ψ = ψ.compAddMonoidHom side₂.subtype)
    (restrict₃ : ∀ ψ, third.read ψ = ψ.compAddMonoidHom side₃.subtype)
    (odd₂ : Odd (Nat.card side₂)) (span : side₁ ⊔ side₂ ⊔ side₃ = ⊤)
    (hF : ConditionFAt (Matrix.of H₀) N 0) :
    first.ClosesWithPhase second third phase ∧ first.ClosesWithPhase third second phase ∧
      second.ClosesWithPhase third first phase := by
  obtain ⟨F, B, entry, finite⟩ := exists_rays_of_conditionFAt_rows H₀ positive hF
  exact closesWithPhase_of_finite_rays (periodPalette F B positive) F.complexEmbedding _ entry N
    positive dvd_rfl dvd_rfl (fun i j => by rw [← map_pow, root, map_one]) anchor anchor₁ anchor₂
    anchor₃ row₁ row₂ row₃ support phase values phaseUnit bent first second third restrict₁
    restrict₂ restrict₃ odd₂ span finite

end Cube

section Ring

open SymPlGH.TwoSorted.FlatStarCube

/-- **Lemma 9.17, the six-column ring.** Let `p` be an odd prime and let `H₀`
have `p^e`th roots of unity as entries, with `H = H₀` read in `ℂ` complex
Hadamard and the character table of a group `G` of exponent dividing `p^e`
(rows `coord`, columns `column`). If the reflection stars of `H` have a box `Q`
of size greater than one whose three sides are cosets of subgroups, then the
values of the gadgets of `H₀` with two row terminals lie on infinitely many lines:
Condition F′ fails. -/
theorem not_conditionF'_of_subgroupSides {q p k : ℕ} [Fact p.Prime] (oddPrime : Odd p)
    {G : Type*} [AddCommGroup G] [Finite G] (H₀ : Fin q → Fin q → Qbar)
    {Q : FlatStarCube (complexMatrix H₀)} {coord : Fin q ↪ G}
    (hadamard : (complexMatrix H₀).IsHadamard) (root : ∀ i j, H₀ i j ^ (p ^ (k + 1)) = 1)
    (column : Fin q → AddChar G ℂ) (rows : ∀ i j, complexMatrix H₀ i j = column j (coord i))
    (ambientPeriod : ∀ g : G, (p ^ (k + 1)) • g = 0)
    (first : SubgroupSide coord Q.first) (mid : SubgroupSide coord Q.middle)
    (last : SubgroupSide coord Q.last) :
    ¬ ConditionFAt (Matrix.of H₀) (p ^ (k + 1)) 0 := by
  intro hF
  have positive : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos _
  obtain ⟨F, B, entry, finite⟩ := exists_rays_of_conditionFAt_rows H₀ positive hF
  exact not_finite_rays_of_subgroupSides (periodPalette F B positive) oddPrime dvd_rfl dvd_rfl
    F.complexEmbedding hadamard entry (fun i j => by rw [← map_pow, root, map_one]) column rows
    ambientPeriod first mid last finite

end Ring

end SymPlGH.Paper
