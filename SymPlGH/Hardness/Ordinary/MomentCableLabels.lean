module

public import SymPlGH.Hardness.Ordinary.MomentFormAssembly
public import SymPlGH.Hardness.Ordinary.DrawnFrameAccess
public import SymPlGH.Hardness.Ordinary.ResidualNoPumpExact
public import SymPlGH.Hardness.Ordinary.ResidualTorsionProof
public import SymPlGH.Hardness.Ordinary.Channel.UniversalBaseAccess
public import SymPlGH.Problem.DrawnGadget

/-!
# The core block palette of a cable and the four-star

See Lemmas 37.2, 37.4 and 21.5.
On a cable `b = (i, p, k)` the block palette (`blockPalette C n b w₀`) without
its isotropic binary is `blockPaletteCore`: the restricted unary `|d_b|²`, the
active block `T_i`, the four-root tensor and its conjugate mirror.

The four-root tensor of Lemma 37.5 is the value of the four-star
(`fourTensor_star`): a centre joined to the roots `0, 1, 2, 3` (in this boundary
order) by the matching factors `G, G, conj G, conj G`, `G(x, y) = i^{|x + y|}`,
with the two-root factors
`L₀₁(x, y) = 2^{-e} δ(x) conj δ(y) i^{-|x|} i^{-|y|} G(x, y)^ε` on the roots
`0, 1` and `L₂₃(x, y) = δ(x) conj δ(y) i^{|x|} i^{|y|} G(x, y)^ε` on the roots
`2, 3`, where `δ = d_b α_{i, inv_i k}` is the root coefficient and
`ε = 1 - n mod 2`. The centre gives
`2^e [x₀ + x₁ + x₂ + x₃ = 0] i^{|x₀|+|x₁|-|x₂|-|x₃|}` (`centre_sum`), which the
two-root factors turn into
`δ(x₀) conj δ(x₁) δ(x₂) conj δ(x₃) (G(x₀, x₁) G(x₂, x₃))^ε`. The conjugate mirror
of the four-root tensor is the tensor itself (`mirror_fourTensor`): on the
support `x₂ + x₃ = x₀ + x₁`, so `G(x₀, x₁) G(x₂, x₃) = G(x₀, x₁)²` is real.
The spokes carry the charges `1, 1, -1, -1` and the two-root factors `-1` and
`1`, so the star is balanced as a whole: it is drawn as one atom of arity four.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom PlanarHom.MultiGraph SymPlGH.HolantNetwork PlanarHom.FiniteLanguageAliases
open scoped BigOperators ComplexConjugate Classical

/-! ### The matching factor on the support of the four-root tensor -/

/-- The match phase is symmetric. -/
theorem matchPhase_comm {e : ℕ} (x y : Cube e) : matchPhase x y = matchPhase y x := by
  unfold matchPhase; rw [add_comm]

/-- The square of a match phase is real. -/
theorem conj_matchPhase_sq {e : ℕ} (x y : Cube e) : conj (matchPhase x y ^ 2) = matchPhase x y ^ 2 := by
  unfold matchPhase
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  simp

/-- On the support `x₀ + x₁ + x₂ + x₃ = 0`, `x₂ + x₃ = x₀ + x₁`. -/
theorem add_eq_of_sum {e : ℕ} {x : Fin 4 → Cube e} (h : x 0 + x 1 + x 2 + x 3 = 0) :
    x 2 + x 3 = x 0 + x 1 := by
  funext c
  have hc := congrFun h c
  simp only [Pi.add_apply, Pi.zero_apply] at hc ⊢
  rcases zmod2_cases (x 0 c) with h0 | h0 <;> rcases zmod2_cases (x 1 c) with h1 | h1 <;>
    rcases zmod2_cases (x 2 c) with h2 | h2 <;> rcases zmod2_cases (x 3 c) with h3 | h3 <;>
    rw [h0, h1, h2, h3] at hc ⊢ <;> revert hc <;> decide

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  (C : SeparatedChart P L X)

/-- **The four-root tensor in normal form**: the matching factors are
`G(x₀, x₁)²` on the support. -/
theorem fourStar_normal (n : ℕ) (b : Cable C) (x : Fin 4 → Cube C.e) :
    fourStar C n b x = if x 0 + x 1 + x 2 + x 3 = 0 then
      rootCoeff C n b (x 0) * conj (rootCoeff C n b (x 1)) * rootCoeff C n b (x 2) *
        conj (rootCoeff C n b (x 3)) * (matchPhase (x 0) (x 1) ^ 2) ^ (1 - n % 2) else 0 := by
  unfold fourStar
  split_ifs with h
  · rw [show matchPhase (x 2) (x 3) = matchPhase (x 0) (x 1) by
      unfold matchPhase; rw [add_eq_of_sum h], ← sq]
  · rfl

/-- **The conjugate mirror of the four-root tensor is the tensor itself.** -/
theorem mirror_fourStar (n : ℕ) (b : Cable C) (x : Fin 4 → Cube C.e) :
    conj (fourStar C n b ![x 3, x 2, x 1, x 0]) = fourStar C n b x := by
  rw [fourStar_normal, fourStar_normal]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hs : x 3 + x 2 + x 1 + x 0 = x 0 + x 1 + x 2 + x 3 := by abel
  rw [hs]
  split_ifs with h
  · rw [matchPhase_comm (x 3) (x 2)]
    have h23 : matchPhase (x 2) (x 3) = matchPhase (x 0) (x 1) := by
      unfold matchPhase; rw [add_eq_of_sum h]
    rw [h23]
    have hc : conj ((matchPhase (x 0) (x 1) ^ 2) ^ (1 - n % 2)) = (matchPhase (x 0) (x 1) ^ 2) ^ (1 - n % 2) := by
      rw [map_pow, conj_matchPhase_sq]
    simp only [map_mul, Complex.conj_conj, hc]
    ring
  · simp

/-! ### The factors of the four-star -/

/-- The root coefficient on the Boolean cube. -/
def rootB (n : ℕ) (b : Cable C) (x : PlanarHom.Boolean.Cube C.e) : ℂ := rootCoeff C n b (toZ x)

/-- The block palette without its isotropic binary. -/
def blockPaletteCore (n : ℕ) (b : Cable C) : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor C.e) :=
  fun k => if k = 1 then {unaryTensor C n b}
    else if k = 2 then {isingTensor C b.1}
    else if k = 4 then {fourTensor C n b, fun l => conj (fourTensor C n b l.reverse)}
    else ∅

/-! ### The character sum of the centre -/

private theorem coord_sum (a₀ a₁ a₂ a₃ : Bool) :
    (∑ t : Bool, ((if a₀ then (if t then (-1 : ℂ) else 1) else 1) *
      (if a₁ then (if t then (-1 : ℂ) else 1) else 1) *
      (if a₂ then (if t then (-1 : ℂ) else 1) else 1) *
      (if a₃ then (if t then (-1 : ℂ) else 1) else 1))) =
      if ((if a₀ then 1 else 0) + (if a₁ then 1 else 0) + (if a₂ then 1 else 0) +
        (if a₃ then 1 else 0) : ZMod 2) = 0 then 2 else 0 := by
  cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;> simp <;> norm_num <;> decide

/-! ### The matching factor through characters -/

/-- The four-star tensor of a cable is equal to its mirror. -/
theorem mirror_fourTensor (n : ℕ) (b : Cable C) (l : List (PlanarHom.Boolean.Cube C.e)) (hl : l.length = 4) :
    mirrorT (fourTensor C n b) l = fourTensor C n b l := by
  match l, hl with
  | [y₀, y₁, y₂, y₃], _ =>
    have := mirror_fourStar C n b ![toZ y₀, toZ y₁, toZ y₂, toZ y₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] at this
    have e1 : (fun j : Fin 4 => toZ ([y₃, y₂, y₁, y₀].getD j cube0)) = ![toZ y₃, toZ y₂, toZ y₁, toZ y₀] := by
      funext j; fin_cases j <;> rfl
    have e2 : (fun j : Fin 4 => toZ ([y₀, y₁, y₂, y₃].getD j cube0)) = ![toZ y₀, toZ y₁, toZ y₂, toZ y₃] := by
      funext j; fin_cases j <;> rfl
    simp only [mirrorT, fourTensor, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    rw [e1, e2]
    exact this

/-! ### Exact drawings -/

/-- A tensor read exactly as a member of an ordered tensor library. -/
def ExactDrawnIn {e : ℕ} (F : ExactFieldPresentation)
    (Lib : OrderedTensorLibrary (PlanarHom.Boolean.Cube e) F.K) (m : ℕ)
    (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e) : Prop :=
  ∃ T ∈ Lib.values m, ∀ p : Fin m → PlanarHom.Boolean.Cube e, f (List.ofFn p) = F.complexEmbedding (T p)

namespace ExactDrawnIn

variable {e : ℕ} {F : ExactFieldPresentation} {Lib : OrderedTensorLibrary (PlanarHom.Boolean.Cube e) F.K}

/-- An exactly drawn tensor is drawn after the complex embedding. -/
theorem drawn {m : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (h : ExactDrawnIn F Lib m f) :
    Drawn F.complexEmbedding Lib m f := by
  obtain ⟨T, hT, read⟩ := h
  exact ⟨1, T, hT, fun p => by rw [read, map_one, one_mul]⟩

/-- A tensor agreeing on lists of length `m` with an exactly drawn tensor is exactly drawn. -/
theorem congr {m : ℕ} {f g : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (h : ExactDrawnIn F Lib m f)
    (same : ∀ l : List (PlanarHom.Boolean.Cube e), l.length = m → f l = g l) : ExactDrawnIn F Lib m g := by
  obtain ⟨T, hT, read⟩ := h
  exact ⟨T, hT, fun p => by rw [← same _ (List.length_ofFn), read]⟩

/-- Every value of an exactly drawn tensor lies in the coefficient field. -/
theorem mem_coeffField {m : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (h : ExactDrawnIn F Lib m f)
    (l : List (PlanarHom.Boolean.Cube e)) (hl : l.length = m) : f l ∈ coeffField F := by
  obtain ⟨T, -, read⟩ := h
  obtain ⟨p, rfl⟩ := list_eq_ofFn_of_length hl
  rw [read]
  exact ⟨T p, rfl⟩

end ExactDrawnIn

/-- The unary tensor of a cable is equal to its mirror. -/
theorem mirror_unary (n : ℕ) (b : Cable C) (l : List (PlanarHom.Boolean.Cube C.e)) (hl : l.length = 1) :
    mirrorT (unaryTensor C n b) l = unaryTensor C n b l := by
  match l, hl with
  | [y], _ => simp [mirrorT, unaryTensor]

/-- The Ising tensor of an outer class is equal to its mirror. -/
theorem mirror_ising (i : Fin C.h) (l : List (PlanarHom.Boolean.Cube C.e)) (hl : l.length = 2) :
    mirrorT (isingTensor C i) l = isingTensor C i l := by
  match l, hl with
  | [x, y], _ =>
    simp only [mirrorT, isingTensor, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal]
    rw [ising_toZ, ising_toZ, PlanarHom.Boolean.tensor_symm]

end SymPlGH.Hardness.Ordinary.Moments
