module

public import SymPlGH.Problem.Marked.MarkedMixedChannelChoi

/-!
# One shared class chart for a reflected cut

The prefix contraction uses the common isometric head chart.
The next two retained ports remain in their real site chart, and
the discarded interval uses the corresponding bent product chart.
The two placement scales combine by the reflected pairing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical BigOperators

variable {b : ℕ} {C I Z Q H : Type}

/-- The ordered tail chart with its first site separated. -/
def prependSiteChart (site : Matrix (Fin 1 → C) I ℂ) (tail : Matrix (Fin b → C) Z ℂ) :
    Matrix (Fin (b+1) → C) (I × Z) ℂ :=
  Matrix.of fun pins label => site (fun _ => pins 0) label.1 * tail (Fin.tail pins) label.2

variable [Fintype I] [Fintype Z]

/-- The exact factor at the next pair, with the remaining
left and right indices in its discarded column. -/
def reflectedPairCutFactor (product : Matrix (I × Z) (I × Z) ℂ) : Matrix (I × I) (Z × Z) ℂ :=
  Matrix.of fun pair tail => product (pair.2,tail.2) (pair.1,tail.1)

private theorem sandwich_read_sum {X Y V W : Type} [Fintype X] [Fintype Y]
    (left : Matrix V X ℂ) (right : Matrix W Y ℂ) (A : Matrix Y X ℂ) (out : W) (input : V) :
    (right * A * leftᴴ) out input =
      ∑ p : X × Y, right out p.2 * A p.2 p.1 * star (left input p.1) := by
  simp only [Matrix.mul_apply,Finset.sum_mul,Fintype.sum_prod_type,Matrix.conjTranspose_apply]

omit [Fintype I] [Fintype Z] in
private theorem prependSiteChart_eval
    (site : Matrix (Fin 1 → C) I ℂ) (tail : Matrix (Fin b → C) Z ℂ)
    (a : C) (x : Fin b → C) (i : I) (z : Z) :
    prependSiteChart site tail (Fin.cons a x) (i,z) = site (fun _ => a) i * tail x z := by
  simp only [prependSiteChart,Matrix.of_apply,Fin.cons_zero,Fin.tail_cons]

private theorem reflectedPairCutFactor_read
    (site : Matrix (Fin 1 → C) I ℂ) (tail : Matrix (Fin b → C) Z ℂ)
    (real : ∀ pins i, star (site pins i) = site pins i)
    (A : Matrix (I × Z) (I × Z) ℂ) (a c : C) (x y : Fin b → C) :
    (prependSiteChart site tail * A * (prependSiteChart site tail)ᴴ) (Fin.cons c y) (Fin.cons a x) =
      (adjacentCodeInclusion site site * reflectedPairCutFactor A * (bentCupInclusion tail)ᴴ)
        ![a,c] (Fin.append x (y ∘ Fin.rev)) := by
  rw [sandwich_read_sum,sandwich_read_sum]
  let order := (Equiv.prodProdProdComm I Z I Z).trans (Equiv.prodComm (I × I) (Z × Z))
  apply Fintype.sum_equiv order
  rintro ⟨⟨i,z⟩,⟨j,w⟩⟩
  change prependSiteChart site tail (Fin.cons c y) (j,w) * A (j,w) (i,z) *
      star (prependSiteChart site tail (Fin.cons a x) (i,z)) =
    adjacentCodeInclusion site site ![a,c] (i,j) * reflectedPairCutFactor A (i,j) (z,w) *
      star (bentCupInclusion tail (Fin.append x (y ∘ Fin.rev)) (z,w))
  have chart : adjacentCodeInclusion site site ![a,c] (i,j) = site (fun _ => a) i * site (fun _ => c) j := rfl
  first | rw [chart,bentCupInclusion_apply,prependSiteChart_eval,prependSiteChart_eval] | (rw [chart]; dsimp only; rw [bentCupInclusion_apply, prependSiteChart_eval, prependSiteChart_eval])
  simp only [star_mul,star_star,real,reflectedPairCutFactor,Matrix.of_apply]
  ring

variable [Fintype Q] [Fintype H]

/-- Pairing two physical prefix cuts in their common isometric
head chart gives the exact next retained pair. It carries only
the two original scale factors. -/
theorem sharedChart_reflectedPairCut
    (site : Matrix (Fin 1 → C) I ℂ) (tail : Matrix (Fin b → C) Z ℂ)
    (real : ∀ pins i, star (site pins i) = site pins i)
    (head : Matrix Q H ℂ) (headUnit : headᴴ * head = 1)
    (F G : Matrix (Fin (b+1) → C) Q ℂ) (A B : Matrix (I × Z) H ℂ)
    (leftScale rightScale : ℂ)
    (left : F = leftScale • (prependSiteChart site tail * A * headᴴ))
    (right : G = rightScale • (prependSiteChart site tail * B * headᴴ))
    (a c : C) (x y : Fin b → C) :
    (∑ z : Q, star (F (Fin.cons a x) z) * G (Fin.cons c y) z) =
      (rightScale * star leftScale) *
        (adjacentCodeInclusion site site * reflectedPairCutFactor (B * Aᴴ) * (bentCupInclusion tail)ᴴ)
          ![a,c] (Fin.append x (y ∘ Fin.rev)) := by
  have pair : G * Fᴴ = (rightScale * star leftScale) •
      (prependSiteChart site tail * (B * Aᴴ) * (prependSiteChart site tail)ᴴ) := by
    rw [left,right,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    congr 1
    calc
      _ = prependSiteChart site tail * (B * ((headᴴ * head) * Aᴴ)) * (prependSiteChart site tail)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [headUnit,Matrix.one_mul]
  calc
    _ = (G * Fᴴ) (Fin.cons c y) (Fin.cons a x) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = _ := by
      rw [pair,Matrix.smul_apply,smul_eq_mul,reflectedPairCutFactor_read site tail real]

end SymPlGH.TwoSorted
