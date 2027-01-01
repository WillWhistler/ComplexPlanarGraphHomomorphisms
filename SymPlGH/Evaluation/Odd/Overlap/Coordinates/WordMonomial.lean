module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded

/-!
# Graded products of basis elements are word monomials

See Section 15.

In the new bases every graded product of basis elements over a word is a word monomial: a shift
in the coordinate group of the word, a scalar of modulus one and a character `ζ^{L(·)}`
(`exists_wordMonomials`). The shift determines the total degree, and the shift together with the
character on the coordinate group determines the tuple of basis elements.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList)
open Structure

variable {S : SiteAlphabet} {G : ∀ t, GroupBasis S t} {M : ℕ} [NeZero M]
  (C : ∀ t, SiteCoords (G t).u (sitePar S t) (G t).deg M)

/-- The graded product of a tuple of basis elements in the new bases. -/
def wordMat (w : List (Fin S.types)) (g : WordIdx G w) : Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  (wordB C w)ᴴ * wordProd w g * wordB C w

/-- The data of the monomials of a word. -/
structure WordMonomials (w : List (Fin S.types)) where
  shift : WordIdx G w → ℕ → ZMod M
  κ : WordIdx G w → ℂ
  L : WordIdx G w → (ℕ → ZMod M) →+ ZMod M
  td : WordIdx G w → ZMod 2
  shift_mem : ∀ g, shift g ∈ wordH C w
  κ_norm : ∀ g, star (κ g) * κ g = 1
  mon : ∀ g, WMon C w (wordMat C w g) (shift g) (κ g) (L g)
  td_eq : ∀ g, td g = ∑ p, (G w[p]).deg (g p)
  td_shift : ∀ g h, shift g = shift h → td g = td h
  determined : ∀ g h, shift g = shift h →
    (∀ z ∈ wordH C w, ex M (L g z) = ex M (L h z)) → g = h

/-- The word matrix of the empty word is the identity. -/
theorem wordMat_nil (g : WordIdx G []) : wordMat C [] g = 1 := by
  simp [wordMat, wordProd, wordB]

/-- The word matrix of `t :: w` is the conjugated graded basis element of `t` tensored with the
    word matrix of `w`. -/
theorem wordMat_cons (t : Fin S.types) (w : List (Fin S.types)) (g : WordIdx G (t :: w)) :
    wordMat C (t :: w) g =
      ((C t).matᴴ * ((G t).u (g 0) * gradPow t (∑ p : Fin w.length, (G w[p]).deg (g p.succ))) *
        (C t).mat) ⊗ₖ wordMat C w (fun p => g p.succ) := by
  unfold wordMat
  rw [wordProd_cons]
  change ((C t).mat ⊗ₖ wordB C w)ᴴ * (_ ⊗ₖ _) * ((C t).mat ⊗ₖ wordB C w) = _
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- **Every graded product of basis elements is a word monomial** in the new bases. -/
theorem exists_wordMonomials (hM : 2 ∣ M) :
    ∀ w : List (Fin S.types), Nonempty (WordMonomials C w)
  | [] => ⟨{
      shift := fun _ => 0
      κ := fun _ => 1
      L := fun _ => 0
      td := fun _ => 0
      shift_mem := fun _ => (wordH C []).zero_mem
      κ_norm := fun _ => by simp
      mon := fun g => by rw [wordMat_nil]; exact wmon_nil C
      td_eq := fun _ => by simp
      td_shift := fun _ _ _ => rfl
      determined := fun g h _ _ => funext fun p => Fin.elim0 p }⟩
  | t :: w => by
    obtain ⟨W⟩ := exists_wordMonomials hM w
    have : Nonempty (Fin (S.spin t)) := by
      have := Fintype.card_pos (α := (G t).D)
      rw [(G t).card] at this
      exact ⟨⟨0, Nat.pos_of_ne_zero fun h => by rw [h] at this; simp at this⟩⟩
    let tl : WordIdx G (t :: w) → WordIdx G w := fun g p => g p.succ
    let δ : WordIdx G (t :: w) → ZMod 2 := fun g => W.td (tl g)
    have hδ : ∀ g, δ g = ∑ p : Fin w.length, (G w[p]).deg (g p.succ) := fun g => W.td_eq (tl g)
    let ℓ : WordIdx G (t :: w) → Fin (C t).rank → ZMod M := fun g =>
      (C t).form (g 0) + (δ g).val • (C t).signE
    let κs : WordIdx G (t :: w) → ℂ := fun g =>
      (C t).κ (g 0) * ex M ((δ g).val • (C t).signC) * ex M (dotM ((C t).form (g 0)) 0)
    -- the site factor is a monomial
    have site : ∀ g, SMon (C t) ((C t).matᴴ * ((G t).u (g 0) * gradPow t (δ g)) * (C t).mat)
        ((C t).shift (g 0) + 0) (κs g) (ℓ g) := by
      intro g
      have hB : (C t).mat * (C t).matᴴ = 1 := mul_eq_one_comm.mp (C t).unitary
      have split : (C t).matᴴ * ((G t).u (g 0) * gradPow t (δ g)) * (C t).mat =
          ((C t).matᴴ * (G t).u (g 0) * (C t).mat) *
            ((C t).matᴴ * gradPow t (δ g) * (C t).mat) := by
        calc (C t).matᴴ * ((G t).u (g 0) * gradPow t (δ g)) * (C t).mat
            = (C t).matᴴ * (G t).u (g 0) * ((C t).mat * (C t).matᴴ) * gradPow t (δ g) *
                (C t).mat := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have grad : (C t).matᴴ * gradPow t (δ g) * (C t).mat =
          diagonal fun k => Algebra.Super.sgn (δ g * (C t).par' k) :=
        (C t).grading_conj (δ g)
      rw [split, grad]
      exact (smon_basis (C t) (g 0)).mul (C t) (smon_grading (C t) hM (δ g)) (C t).H.zero_mem
    refine ⟨{
      shift := fun g => joinG (C t).rank ((C t).shift (g 0) + 0) (W.shift (tl g))
      κ := fun g => κs g * W.κ (tl g)
      L := fun g => consForm (C t).rank (ℓ g) (W.L (tl g))
      td := fun g => (G t).deg (g 0) + W.td (tl g)
      shift_mem := ?_
      κ_norm := ?_
      mon := ?_
      td_eq := ?_
      td_shift := ?_
      determined := ?_ }⟩
    · intro g
      exact AddSubgroup.mem_map.mpr ⟨(_, _), ⟨(C t).H.add_mem ((C t).shift_mem _)
        (C t).H.zero_mem, W.shift_mem _⟩, rfl⟩
    · intro g
      have h1 := (C t).κ_norm (g 0) ((G t).basis.unitary (g 0))
      have h2 := star_ex_mul_ex (M := M) ((δ g).val • (C t).signC)
      have h3 := star_ex_mul_ex (M := M) (dotM ((C t).form (g 0)) 0)
      have h4 := W.κ_norm (tl g)
      simp only [κs, star_mul]
      linear_combination (star (ex M ((δ g).val • (C t).signC)) *
          ex M ((δ g).val • (C t).signC) * star (ex M (dotM ((C t).form (g 0)) 0)) *
          ex M (dotM ((C t).form (g 0)) 0) * star (W.κ (tl g)) * W.κ (tl g)) * h1 +
        (star (ex M (dotM ((C t).form (g 0)) 0)) * ex M (dotM ((C t).form (g 0)) 0) *
          star (W.κ (tl g)) * W.κ (tl g)) * h2 +
        (star (W.κ (tl g)) * W.κ (tl g)) * h3 + h4
    · intro g
      have e := wordMat_cons C t w g
      rw [← hδ g] at e
      rw [e]
      exact wmon_cons C (site g) (W.mon (tl g))
    · intro g
      rw [W.td_eq]
      exact (Fin.sum_univ_succ (n := w.length) (fun p => (G (t :: w)[p]).deg (g p))).symm
    · intro g h hs
      obtain ⟨h1, h2⟩ := joinG_inj hs
      rw [add_zero, add_zero] at h1
      show (G t).deg (g 0) + W.td (tl g) = (G t).deg (h 0) + W.td (tl h)
      rw [(C t).deg_eq _ _ h1, W.td_shift _ _ h2]
    · intro g h hs hL
      obtain ⟨h1, h2⟩ := joinG_inj hs
      rw [add_zero, add_zero] at h1
      have hδe : δ g = δ h := W.td_shift _ _ h2
      have head : g 0 = h 0 := by
        apply (C t).determined _ _ h1
        intro x hx
        have hz : joinG (C t).rank x 0 ∈ wordH C (t :: w) :=
          AddSubgroup.mem_map.mpr ⟨(x, 0), ⟨hx, (wordH C w).zero_mem⟩, rfl⟩
        have e := hL _ hz
        simp only [consForm_joinG, map_zero, add_zero, ℓ, dotM_add_left, ex_add, hδe] at e
        exact mul_right_cancel₀ (ex_ne_zero _) e
      have tail : tl g = tl h := by
        apply W.determined _ _ h2
        intro y hy
        have hz : joinG (C t).rank 0 y ∈ wordH C (t :: w) :=
          AddSubgroup.mem_map.mpr ⟨(0, y), ⟨(C t).H.zero_mem, hy⟩, rfl⟩
        have e := hL _ hz
        simp only [consForm_joinG, dotM_zero_right, zero_add] at e
        exact e
      funext p
      refine Fin.cases ?_ (fun q => ?_) p
      · exact head
      · exact congrFun tail q

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
