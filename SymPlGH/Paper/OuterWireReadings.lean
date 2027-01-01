module

public import SymPlGH.Hardness.Ordinary.ResidualNoPumpExact
public import SymPlGH.Hardness.Ordinary.ResidualOCodeInstance
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed

/-!
# Readings with outer wires (Theorem 36.5)

Theorem 36.5 (`residualCalculus_finiteRays`) says that the readings on component wires of limits
of even gadget values with entries in a number field lie on finitely many lines, for each number
of legs. The same holds for readings on wires some of which are outer wires, for each number of
legs and each choice of the kinds of the wires (`wireReadings_finiteRays`).

A wire of the component kind reads an index by its component `(g, p)` (outer and residual
label); a wire of the outer kind reads it by its outer label `g` only. For a choice of kinds
`κ : Fin w → Bool` (`true` for an outer wire) the reading of a tensor `T` is the function
`wireReading C κ T` on the labels of the wires.

The proof attaches at every leg the indicator of the code of its kind (`fIndicator` for a
component wire, `oInd` for an outer wire), which keeps the tensor a limit of even gadget values;
the component reading of the result is a constant times the reading with outer wires pulled back
to components, and the pullback is linear and injective.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.OuterWires

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.NoPump
open scoped BigOperators ComplexConjugate Matrix Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The labels read by a wire of a given kind: outer labels for an outer wire (`true`),
components (outer and residual label) for a component wire (`false`). -/
def WireLabel (C : SeparatedChart P L X) : Bool → Type
  | true => Fin C.h
  | false => Fin C.h × Fin C.s

/-- The label that a wire of a given kind reads from a component. -/
def toWire (C : SeparatedChart P L X) : (k : Bool) → Fin C.h × Fin C.s → WireLabel C k
  | true => fun b => b.1
  | false => fun b => b

theorem toWire_surjective (C : SeparatedChart P L X) (k : Bool) : Function.Surjective (toWire C k) := by
  cases k
  · exact fun b => ⟨b, rfl⟩
  · exact fun g => ⟨(g, ⟨0, C.s_pos⟩), rfl⟩

/-- The label that a wire of a given kind reads from an index. -/
def onWire (C : SeparatedChart P L X) (k : Bool) (u : Fin L.order) : WireLabel C k :=
  toWire C k (fClass C u)

/-- **The reading on wires of the kinds `κ`**: the sum of `T` over the indices of the parts
named by the labels of the wires. -/
def wireReading (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool)
    (T : (Fin w → Fin L.order) → ℂ) (l : (j : Fin w) → WireLabel C (κ j)) : ℂ :=
  ∑ u : Fin w → Fin L.order, (∏ j, if onWire C (κ j) (u j) = l j then (1 : ℂ) else 0) * T u

/-- The binary attached at the leg `i`: the code indicator of the kind of the leg. -/
def kindBin (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) (i : ℕ) :
    Fin L.order → Fin L.order → ℂ :=
  if h : i < w then (if κ ⟨i, h⟩ then oInd C else fIndicator C) else fIndicator C

theorem kindBin_eq (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) (j : Fin w)
    (a b : Fin L.order) :
    kindBin C κ (j : ℕ) a b = if onWire C (κ j) a = onWire C (κ j) b then 1 else 0 := by
  unfold kindBin
  rw [dite_eq_left j.isLt]
  simp only [Fin.eta]
  cases hk : κ j
  · simp only [Bool.false_eq_true, ↓reduceIte, fIndicator, onWire, toWire]
    congr
  · simp only [↓reduceIte, oInd, onWire, toWire, fClass]
    congr

theorem kindBin_approxEven (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) (i : ℕ) :
    (fun x : Fin 2 → Fin L.order => kindBin C κ i (x 0) (x 1)) ∈ ApproxEven P L 2 := by
  have _ := hdiag
  unfold kindBin
  split_ifs
  · exact approxEven_oInd hX C
  · exact approxEven_fIndicator nh hX C
  · exact approxEven_fIndicator nh hX C

theorem kindBin_symm (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) (i : ℕ)
    (a b : Fin L.order) : kindBin C κ i a b = kindBin C κ i b a := by
  unfold kindBin
  split_ifs
  · exact oInd_symm C a b
  · exact fIndicator_symm C a b
  · exact fIndicator_symm C a b

theorem kindBin_mem (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) (i : ℕ)
    {K : Type} [Field K] (ι : K →+* ℂ) (a b : Fin L.order) : kindBin C κ i a b ∈ ι.range := by
  unfold kindBin
  split_ifs
  · unfold oInd; split_ifs
    · exact ι.range.one_mem
    · exact ι.range.zero_mem
  · unfold fIndicator; split_ifs
    · exact ι.range.one_mem
    · exact ι.range.zero_mem
  · unfold fIndicator; split_ifs
    · exact ι.range.one_mem
    · exact ι.range.zero_mem

/-- The pullback of a function on wire labels to components. -/
def pullWire (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) :
    (((j : Fin w) → WireLabel C (κ j)) → ℂ) →ₗ[ℂ] ((Fin w → Fin C.h × Fin C.s) → ℂ) where
  toFun G b := G (fun j => toWire C (κ j) (b j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullWire_injective (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool) :
    Function.Injective (pullWire C κ) := by
  intro G G' h
  funext l
  have hs : ∀ j, ∃ b, toWire C (κ j) b = l j := fun j => toWire_surjective C (κ j) (l j)
  choose b hb using hs
  have := congrFun h b
  simp only [pullWire, LinearMap.coe_mk, AddHom.coe_mk] at this
  have e : (fun j => toWire C (κ j) (b j)) = l := funext hb
  rwa [e] at this

/-- The tensor with the code indicators of the kinds attached is the reading with outer wires,
pulled back to components. -/
theorem attached_eq (C : SeparatedChart P L X) {w : ℕ} (κ : Fin w → Bool)
    (T : (Fin w → Fin L.order) → ℂ) (x : Fin w → Fin L.order) :
    ∑ s : Fin w → Fin L.order, (∏ i : Fin w, kindBin C κ (i : ℕ) (s i) (x i)) * T s =
      pullWire C κ (wireReading C κ T) (fun j => fClass C (x j)) := by
  simp only [pullWire, LinearMap.coe_mk, AddHom.coe_mk, wireReading]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [kindBin_eq]
  rfl

/-- **Readings with outer wires lie on finitely many lines** (Theorem 36.5, last step): at a
sheet that is not hard, with unit diagonal of the core, for an extremal pump with its separated
chart and a number field `K` closed under conjugation (through `ι`), the readings on wires of the
kinds `κ` of the limits of even gadget values with entries in `K` lie on finitely many lines, for
every number of legs `w` and every choice of kinds `κ`. -/
theorem wireReadings_finiteRays (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) {K : Type} [Field K] [NumberField K]
    (ι : K →+* ℂ) (conjι : ∀ z : K, ∃ z' : K, ι z' = conj (ι z)) {w : ℕ} (κ : Fin w → Bool) :
    (projectiveRay ℂ '' {G : ((j : Fin w) → WireLabel C (κ j)) → ℂ |
      ∃ T ∈ ApproxEven P L w, (∀ x, T x ∈ Set.range ι) ∧ G = wireReading C κ T}).Finite := by
  have fin := residualCalculus_finiteRays_of Chart.actual_nonnegative_class_theorem hdiag nh hX C ι
    conjι (exact_o_crossed_test nh hX C) w
  let Pc := residualCalculus C ι
  let S : Set ((Fin w → Fin C.h × Fin C.s) → ℂ) :=
    {F | ∃ f ∈ Pc.mem w, ∀ a, F a = f (List.ofFn a)}
  let T0 : Set ((Fin w → Fin C.h × Fin C.s) → ℂ) := {G | ∃ F ∈ S, ∃ c : ℂ, c ≠ 0 ∧ G = c • F}
  have finT : (projectiveRay ℂ '' T0).Finite := by
    refine fin.subset ?_
    rintro _ ⟨_, ⟨F, hF, c, hc, rfl⟩, rfl⟩
    exact ⟨F, hF, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) F).symm⟩
  refine Residual.finite_rays_of_injective (pullWire C κ) (pullWire_injective C κ) _ T0 ?_ finT
  rintro _ ⟨T, hT, hTι, rfl⟩
  set T' : (Fin w → Fin L.order) → ℂ := fun x =>
    ∑ s : Fin w → Fin L.order, (∏ i : Fin w, kindBin C κ (i : ℕ) (s i) (x i)) * T s with hT'def
  have hT' : T' ∈ ApproxEven P L w :=
    ApproxEven.attach (kindBin_approxEven hdiag nh hX C κ) (kindBin_symm C κ) hT
  have hT'ι : ∀ x, T' x ∈ Set.range ι := by
    intro x
    have : T' x ∈ ι.range := ι.range.sum_mem fun s _ =>
      ι.range.mul_mem (ι.range.prod_mem fun i _ => kindBin_mem C κ _ ι _ _) (by
        obtain ⟨z, hz⟩ := hTι s; exact ⟨z, hz⟩)
    obtain ⟨z, hz⟩ := this
    exact ⟨z, hz⟩
  have hmem : compressF C T' ∈ Pc.mem w := Residual.PlaneGen.gen ⟨T', ⟨hT', hT'ι⟩, rfl⟩
  have hκ : (((C.h * 2 ^ C.e : ℕ) : ℂ) ^ w) ≠ 0 := by
    have : 0 < C.h := by have := C.two_le_h; omega
    exact pow_ne_zero _ (by exact_mod_cast (Nat.mul_pos this (pow_pos two_pos _)).ne')
  refine ⟨fun a => compressF C T' (List.ofFn a), ⟨_, hmem, fun _ => rfl⟩,
    (((C.h * 2 ^ C.e : ℕ) : ℂ) ^ w)⁻¹, inv_ne_zero hκ, ?_⟩
  funext b
  have hc := compressF_of_fClass C (pullWire C κ (wireReading C κ T)) T'
    (fun x => attached_eq C κ T x) (List.ofFn b) (by simp)
  simp only [Pi.smul_apply, smul_eq_mul, hc]
  rw [← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
  refine congrArg _ (funext fun j => ?_)
  simp

end SymPlGH.Paper.OuterWires
