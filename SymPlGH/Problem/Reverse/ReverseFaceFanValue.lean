module

public import SymPlGH.Problem.Projecting.ProjectingHalfTriangleSlice
public import SymPlGH.Core.OrdinaryReducedGramCoefficientRead
public import SymPlGH.Problem.Binary.BinaryFrameCoefficientEmbedding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import SymPlGH.Core.ChannelReadoutProjection
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.ColoredSeriesComposition
public import PlanarHom.PlanarFaces
public import PlanarHom.TwoTerminalSeriesDegree
public import PlanarHom.TwoTerminalSeriesStrip
public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular

/-!
# The paid fan of an original black face word

Each triangle and its side correction use the issued block and its
grouped conjugate bundle. The list is indexed by original corner visits,
so the value proof permits several visits to the same original variable.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarHom Matrix
open scoped Classical BigOperators

variable {q : ℕ} {A : Type}

/-- One actual three-arm column, in marked corner order. -/
structure ReverseFaceStar (A : Type) where
  flipped : Bool
  corner : Fin 3 → A

/-- Whether the `j`-th arm of a star is conjugated: the first arm exactly when the star is flipped,
    the others when it is not. -/
def ReverseFaceStar.conjugated (s : ReverseFaceStar A) (j : Fin 3) : Bool :=
  if j = 0 then s.flipped else !s.flipped

/-- The number of conjugated arms of a star. -/
def ReverseFaceStar.conjugateCount (s : ReverseFaceStar A) : ℕ := if s.flipped then 1 else 2

/-- The number of parallel copies of the `j`-th arm: `period - 1` for a conjugated arm and one
    otherwise. -/
def ReverseFaceStar.copies (period : ℕ) (s : ReverseFaceStar A) (j : Fin 3) : ℕ :=
  if s.conjugated j then period-1 else 1

/-- The actual all-forward signed-star edge multiplicities with their
private column summed. -/
def ReverseFaceStar.bundledValue (F : Matrix (Fin q) (Fin q) ℂ) (period : ℕ)
    (pin : A → Fin q) (s : ReverseFaceStar A) : ℂ :=
  ∑ r, ∏ j, F (pin (s.corner j)) r ^ s.copies period j

/-- The signed value of a star: the sum over the centre colour of the product of its arm entries,
    conjugated on the conjugated arms. -/
def ReverseFaceStar.signedValue (F : Matrix (Fin q) (Fin q) ℂ)
    (pin : A → Fin q) (s : ReverseFaceStar A) : ℂ :=
  ∑ r, ∏ j, if s.conjugated j then star (F (pin (s.corner j)) r) else F (pin (s.corner j)) r

/-- Apply the supplied exact conjugate bundle to all marked arms, keeping
one scalar for each replaced occurrence. -/
theorem ReverseFaceStar.signedValue_eq_bundle (F : Matrix (Fin q) (Fin q) ℂ)
    (period : ℕ) (payment : ℂ)
    (bundle : ∀ i j, star (F i j) = payment * F i j ^ (period-1))
    (pin : A → Fin q) (s : ReverseFaceStar A) :
    s.signedValue F pin = payment ^ s.conjugateCount * s.bundledValue F period pin := by
  rw [ReverseFaceStar.signedValue,ReverseFaceStar.bundledValue,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have middle : (1 : Fin 3) ≠ 0 := by decide
  have last : (2 : Fin 3) ≠ 0 := by decide
  cases pol : s.flipped <;>
    simp only [Fin.prod_univ_three,ReverseFaceStar.copies,ReverseFaceStar.conjugated,middle,last,
      ite_true,ite_false,pol,Bool.not_true,Bool.not_false,ReverseFaceStar.conjugateCount,
      Bool.false_eq_true,pow_one,bundle] <;> ring

/-- The chosen first corner of each triangle uses the nonconjugated
star. The two repeated arms supply the square on a fan side. -/
def reverseFaceFan (root : A) : List A → List (ReverseFaceStar A)
  | [] => []
  | [a] => [⟨true,![root,a,a]⟩]
  | a :: b :: tail => ⟨false,![root,a,b]⟩ :: ⟨true,![root,a,a]⟩ :: reverseFaceFan root (b :: tail)

/-- The weight of a walk through a list of vertices closed at a final vertex: the product of the
    entries of `H` along it. -/
def closingWalkWeight (H : Matrix (Fin q) (Fin q) ℂ) (pin : A → Fin q) :
    A → List A → A → ℂ
  | a, [], close => H (pin a) (pin close)
  | a, b :: tail, close => H (pin a) (pin b) * closingWalkWeight H pin b tail close

variable (P : ProjectingHalf q)

private theorem reverseFaceStar_positive (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (pin : A → Fin q) (c a b : A) :
    P.scale⁻¹ * (⟨false,![c,a,b]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
      star (P.H (pin c) (pin a)) * star (P.H (pin c) (pin b)) * P.H (pin a) (pin b) := by
  have signed := congrArg star (triangle (pin c) (pin a) (pin b))
  simp only [physicalTriangle,star_mul,star_star,star_natCast,star_sum] at signed
  have weight :
      (⟨false,![c,a,b]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
        P.scale ^ 3 * (∑ r, G (pin c) r * star (G (pin a) r) * star (G (pin b) r)) := by
    rw [ReverseFaceStar.signedValue,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp [Fin.prod_univ_three,ReverseFaceStar.conjugated,Matrix.smul_apply,smul_eq_mul,star_mul,P.scale_real]
    ring
  have rescale : P.scale⁻¹ * P.scale ^ 3 = (q : ℂ) := by
    rw [← P.scale_sq]
    field_simp [P.scale_ne_zero]
  first | rw [weight,← mul_assoc,rescale] | (rw [weight]; dsimp only; rw [← mul_assoc, rescale])
  simpa only [mul_comm,mul_left_comm,mul_assoc] using signed.symm

private theorem reverseFaceStar_square (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (pin : A → Fin q) (c a : A) :
    P.scale⁻¹ * (⟨true,![c,a,a]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
      (P.H (pin c) (pin a))^2 := by
  have weight :
      (⟨true,![c,a,a]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
        P.scale ^ 3 * (∑ r, star (G (pin c) r) * G (pin a) r * G (pin a) r) := by
    rw [ReverseFaceStar.signedValue,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp [Fin.prod_univ_three,ReverseFaceStar.conjugated,Matrix.smul_apply,smul_eq_mul,star_mul,P.scale_real]
    ring
  have rescale : P.scale⁻¹ * P.scale ^ 3 = (q : ℂ) := by
    rw [← P.scale_sq]
    field_simp [P.scale_ne_zero]
  first | rw [weight,← mul_assoc,rescale,← triangle (pin c) (pin a) (pin a)] | (rw [weight]; dsimp only; rw [← mul_assoc, rescale, ← triangle (pin c) (pin a) (pin a)])
  simp [physicalTriangle,P.diagonal_one,pow_two]

/-- The normalized column product is the original cyclic word. The same
recursion includes a deleted unit loop and a two-side digon. -/
theorem closingWalkWeight_eq_reverseFaceFan (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (pin : A → Fin q) (c : A) (tail : List A) :
    closingWalkWeight P.H pin c tail c =
      ((reverseFaceFan c tail).map (fun s => P.scale⁻¹ * s.signedValue (P.scale • G) pin)).prod := by
  induction tail with
  | nil => exact P.diagonal_one (pin c)
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [reverseFaceFan,closingWalkWeight,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rw [reverseFaceStar_square P G triangle pin c a,P.symmetric (pin a) (pin c),pow_two]
    | cons b rest =>
      simp only [reverseFaceFan,List.map_cons,List.prod_cons]
      rw [← ih,reverseFaceStar_positive P G triangle pin c a b,reverseFaceStar_square P G triangle pin c a]
      simp only [closingWalkWeight]
      let x := P.H (pin c) (pin a)
      let y := P.H (pin c) (pin b)
      let z := P.H (pin a) (pin b)
      let endWeight := closingWalkWeight P.H pin b rest c
      change x*(z*endWeight) = (star x*star y*z)*(x^2*(y*endWeight))
      calc
        _ = (x*star x)*(y*star y)*(x*(z*endWeight)) := by
          rw [P.entry_unit,P.entry_unit,one_mul,one_mul]
        _ = _ := by ring

/-- The old signed edge, read pointwise on the original row colours. -/
def faceEdgeSign (negative : Bool) (entry : ℂ) : ℂ :=
  if negative then star entry else entry

/-- Under the triangle law, the scaled signed value of a triangle star is the product of the three
    signed edge factors. -/
theorem reverse_face_signed_triangle (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (pin : A → Fin q) (c a b : A) (negative : Bool) :
    P.scale⁻¹ * (⟨negative,![c,a,b]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
      faceEdgeSign (!negative) (P.H (pin c) (pin a)) * faceEdgeSign (!negative) (P.H (pin c) (pin b)) *
        faceEdgeSign negative (P.H (pin a) (pin b)) := by
  cases negative
  · exact reverseFaceStar_positive P G triangle pin c a b
  · have signed := congrArg star (reverseFaceStar_positive P G triangle pin c a b)
    simp only [star_mul,star_inv₀,P.scale_real,star_star] at signed
    have value : (⟨true,![c,a,b]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
        star ((⟨false,![c,a,b]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin) := by
      simp only [ReverseFaceStar.signedValue,star_sum,star_prod]
      apply Finset.sum_congr rfl
      intro r _
      simp [Fin.prod_univ_three,ReverseFaceStar.conjugated,star_mul]
      try ring
    rw [value]
    simpa only [faceEdgeSign,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
      mul_comm,mul_left_comm,mul_assoc] using signed

/-- Under the triangle law, the scaled signed value of a degenerate star is the square of a signed
    edge factor. -/
theorem reverse_face_signed_square (G : Matrix (Fin q) (Fin q) ℂ)
    (triangle : TriangleLaw P.H G) (pin : A → Fin q) (c a : A) (negative : Bool) :
    P.scale⁻¹ * (⟨!negative,![c,a,a]⟩ : ReverseFaceStar A).signedValue (P.scale • G) pin =
      (faceEdgeSign negative (P.H (pin c) (pin a)))^2 := by
  rw [reverse_face_signed_triangle P G triangle pin c a a, P.diagonal_one]
  cases negative <;> simp [faceEdgeSign,pow_two]

/-- The signed edge factors of opposite signs multiply to 1. -/
theorem signed_face_edge_mul (c a : Fin q) (negative : Bool) :
    faceEdgeSign (!negative) (P.H c a) * faceEdgeSign negative (P.H c a) = 1 := by
  cases negative
  · simpa only [faceEdgeSign,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,mul_comm] using P.entry_unit c a
  · exact P.entry_unit c a

end SymPlGH.ProjectingSpider
