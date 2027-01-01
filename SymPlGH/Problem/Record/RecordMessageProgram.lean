module

public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Complexity.Structured.FinitePiGet
public import SymPlGH.Complexity.Structured.FinitePiPermutation
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Exact field programs for record messages

A fixed binary node uses one bilinear map for each local choice. The
program reads its two coordinate vectors and evaluates the corresponding
bilinear contraction in the presented field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement
open scoped BigOperators

/-- Record vectors use the finite table of exact field coordinate words. -/
abbrev messageBits (F : ExactFieldPresentation) (width : ℕ) :
    BitEncoding (Fin width → F.K) :=
  homogeneousFinitePiEncoding F.toValueCodecPresentation.bitEncoding width

private theorem bilinear_apply_eq_sum {K : Type} [Field K] {l r h : ℕ}
    (f : (Fin l → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin h → K))
    (left : Fin l → K) (right : Fin r → K) (k : Fin h) :
    f left right k = ∑ p : Fin l × Fin r,
      left p.1 * (right p.2 * f (Pi.single p.1 1) (Pi.single p.2 1) k) := by
  have leftExpansion : (∑ i, left i • Pi.single i (1 : K)) = left := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single left
  have rightExpansion : (∑ j, right j • Pi.single j (1 : K)) = right := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single right
  conv_lhs => rw [← leftExpansion, ← rightExpansion]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

variable (F : ExactFieldPresentation) {Local : Type} [Fintype Local]
variable (localBits : BitEncoding Local) {l r h : ℕ}
variable (node : Local → (Fin l → F.K) →ₗ[F.K] (Fin r → F.K) →ₗ[F.K] (Fin h → F.K))

abbrev messageInputs (F : ExactFieldPresentation) {Local : Type}
    (localBits : BitEncoding Local) (l r : ℕ) :=
  prodBitEncoding localBits (prodBitEncoding (messageBits F l) (messageBits F r))

def binaryCoordinateTerm (k : Fin h) (p : Fin l × Fin r) :
    Program (Local × ((Fin l → F.K) × (Fin r → F.K))) F.toValueCodecPresentation.K
      (messageInputs F localBits l r) F.toValueCodecPresentation.bitEncoding := by
  let P := F.toValueCodecPresentation
  let V := prodBitEncoding (messageBits F l) (messageBits F r)
  let readChoice := projectFirst localBits V
  let readVectors := projectSecond localBits V
  let readLeft := (finitePiGet (fun _ => P.bitEncoding) p.1).comp
    ((projectFirst (messageBits F l) (messageBits F r)).comp readVectors)
  let readRight := (finitePiGet (fun _ => P.bitEncoding) p.2).comp
    ((projectSecond (messageBits F l) (messageBits F r)).comp readVectors)
  let coefficient := (ofFiniteDomain localBits P.bitEncoding
    (fun u => node u (Pi.single p.1 1) (Pi.single p.2 1) k)).comp readChoice
  exact P.multiplicationProgram.comp
    (readLeft.fanout (P.multiplicationProgram.comp (readRight.fanout coefficient)))

def binaryCoordinateProgram (k : Fin h) :
    Program (Local × ((Fin l → F.K) × (Fin r → F.K))) F.toValueCodecPresentation.K
      (messageInputs F localBits l r) F.toValueCodecPresentation.bitEncoding :=
  F.toValueCodecPresentation.fieldListSum.comp
    (listFixedPrograms (messageInputs F localBits l r) F.toValueCodecPresentation.bitEncoding
      ((Finset.univ : Finset (Fin l × Fin r)).toList.map
        (binaryCoordinateTerm F localBits node k)))

theorem binaryCoordinateProgram_run (k : Fin h)
    (u : Local) (left : Fin l → F.K) (right : Fin r → F.K) :
    (binaryCoordinateProgram F localBits node k).run (u, left, right) = node u left right k := by
  rw [bilinear_apply_eq_sum (node u) left right k]
  simp only [binaryCoordinateProgram, Program.comp_run,
    SymPlGH.Statement.Presentation.fieldListSum_run, listFixedPrograms_run, List.map_map,
    Finset.sum_map_toList]
  rfl

/-- Evaluate the exact bilinear node at an admitted choice and two messages. -/
def binaryMessageProgram :
    Program (Local × ((Fin l → F.K) × (Fin r → F.K))) (Fin h → F.K)
      (messageInputs F localBits l r) (messageBits F h) := by
  let I := messageInputs F localBits l r
  let raw := listFixedPrograms I F.toValueCodecPresentation.bitEncoding
    (List.ofFn (binaryCoordinateProgram F localBits node))
  have rawExact (u : Local) (left : Fin l → F.K) (right : Fin r → F.K) :
      raw.run (u, left, right) = List.ofFn
        (fun k => (node u left right k : F.toValueCodecPresentation.K)) := by
    rw [show raw = _ from rfl, listFixedPrograms_run, List.map_ofFn]
    congr 1
    funext k
    exact binaryCoordinateProgram_run F localBits node k u left right
  exact Program.ofPolytime I (messageBits F h) (fun input => node input.1 input.2.1 input.2.2)
    (PolytimeComputable.transport_encoding id _ (fun _ => rfl) (by
      rintro ⟨u, left, right⟩
      change (listBitEncoding F.toValueCodecPresentation.bitEncoding).encode
        (raw.run (u, left, right)) = (messageBits F h).encode (node u left right)
      rw [rawExact]
      exact (homogeneousFinitePi_encode_eq_list _ _).symm) raw.polytime)

/-- Running `binaryMessageProgram` on `(u, left, right)` returns `node u left right`. -/
@[simp] theorem binaryMessageProgram_run (u : Local) (left : Fin l → F.K) (right : Fin r → F.K) :
    (binaryMessageProgram F localBits node).run (u, left, right) = node u left right := rfl

end SymPlGH.Record
