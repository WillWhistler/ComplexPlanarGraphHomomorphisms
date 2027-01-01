module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairPeel
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.WordExpect
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic

/-!
# Operators of one slot read on a word

Theorem 15.22.

For a site type `f` equal to the type at the position `p` of a word, an operator `X` of `f` is placed
at `p` by its graded embedding (`Erg`), the graded embedding read through the equality of the types.
It is a graded unital `*`-algebra embedding (`Erg_mul`, `Erg_conjTranspose`, `Erg_injective`, …),
preserves the normalised trace (`ntr_Erg`), and the entries of `X` are recovered as traces against
graded embeddings of matrix units (`entry_of_Erg`), so `X` has algebraic entries when its embedding
has (`algMat_of_Erg`). The operators `slotEmbed w p f y` of the site split are `Erg` of the operator
read from `y` (`slotEmbed_eq_Erg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open scoped Kronecker
open GradedDensity (SpinIdx idxList tot)
open ShiftClock (gradPow AlgMat algNum)
open Algebra.Super (IsHom evenPart oddPart gradingOp)

variable {S : SiteAlphabet}

/-- An operator of the site type `f` read as an operator of the type at `p`. -/
def castMat {f f' : Fin S.types} (h : f = f') (X : SiteMat S f) : SiteMat S f' := h ▸ X

/-- The graded embedding at the position `p` of an operator of a site type `f`. -/
def Erg (w : List (Fin S.types)) (p : Fin w.length) (f : Fin S.types) (X : SiteMat S f) :
    Matrix (SpinIdx S w) (SpinIdx S w) ℂ :=
  embedH w p 0 (natMat (evenPart (sitePar S f) X)) + embedH w p 1 (natMat (oddPart (sitePar S f) X))

/-- The slot reading is the embedding of the cast operator. -/
theorem Erg_eq {w : List (Fin S.types)} {p : Fin w.length} {f : Fin S.types} (h : w[p] = f)
    (X : SiteMat S f) : Erg w p f X = embedAt w p (castMat h.symm X) := by
  subst h; rfl

/-- Casting site matrices is multiplicative. -/
theorem castMat_mul {f f' : Fin S.types} (h : f = f') (X Y : SiteMat S f) :
    castMat h (X * Y) = castMat h X * castMat h Y := by subst h; rfl

/-- Casting site matrices is additive. -/
theorem castMat_add {f f' : Fin S.types} (h : f = f') (X Y : SiteMat S f) :
    castMat h (X + Y) = castMat h X + castMat h Y := by subst h; rfl

/-- Casting site matrices is homogeneous. -/
theorem castMat_smul {f f' : Fin S.types} (h : f = f') (c : ℂ) (X : SiteMat S f) :
    castMat h (c • X) = c • castMat h X := by subst h; rfl

/-- Casting fixes the identity. -/
theorem castMat_one {f f' : Fin S.types} (h : f = f') : castMat h (1 : SiteMat S f) = 1 := by
  subst h; rfl

/-- Casting commutes with adjoints. -/
theorem castMat_conjTranspose {f f' : Fin S.types} (h : f = f') (X : SiteMat S f) :
    castMat h Xᴴ = (castMat h X)ᴴ := by subst h; rfl

/-- Casting fixes zero. -/
theorem castMat_zero {f f' : Fin S.types} (h : f = f') : castMat h (0 : SiteMat S f) = 0 := by
  subst h; rfl

variable {w : List (Fin S.types)} {p : Fin w.length} {f : Fin S.types}

/-- The slot reading is multiplicative. -/
theorem Erg_mul (h : w[p] = f) (X Y : SiteMat S f) : Erg w p f (X * Y) = Erg w p f X * Erg w p f Y := by
  subst h; exact PairWord.embedAt_mul w p X Y

/-- The slot reading is additive. -/
theorem Erg_add (h : w[p] = f) (X Y : SiteMat S f) : Erg w p f (X + Y) = Erg w p f X + Erg w p f Y := by
  subst h; exact PairWord.embedAt_add w p X Y

/-- The slot reading is homogeneous. -/
theorem Erg_smul (h : w[p] = f) (c : ℂ) (X : SiteMat S f) : Erg w p f (c • X) = c • Erg w p f X := by
  subst h; exact PairWord.embedAt_smul w p c X

/-- The slot reading fixes the identity. -/
theorem Erg_one (h : w[p] = f) : Erg w p f 1 = 1 := by
  subst h; exact LabelledProd.embedAt_one w p

/-- The slot reading commutes with adjoints. -/
theorem Erg_conjTranspose (h : w[p] = f) (X : SiteMat S f) : (Erg w p f X)ᴴ = Erg w p f Xᴴ := by
  subst h; exact PairWord.embedAt_conjTranspose w p X

/-- The slot reading into a nonempty word is injective. -/
theorem Erg_injective [Nonempty (SpinIdx S w)] (h : w[p] = f) {X Y : SiteMat S f}
    (e : Erg w p f X = Erg w p f Y) : X = Y := by
  subst h
  have h1 : embedAt w p (X - Y) = 0 := by
    rw [sub_eq_add_neg, PairWord.embedAt_add, show -Y = (-1 : ℂ) • Y by simp, PairWord.embedAt_smul]
    change Erg w p w[p] X + (-1 : ℂ) • Erg w p w[p] Y = 0
    rw [e]; simp
  exact sub_eq_zero.mp (PairWord.embedAt_injective w p _ h1)

/-- The slot reading preserves degree. -/
theorem Erg_isHom (h : w[p] = f) {d : ZMod 2} {X : SiteMat S f} (hX : IsHom (sitePar S f) d X) :
    IsHom (PairWord.wpar w) d (Erg w p f X) := by
  subst h; exact PairWord.embedAt_isHom' w p hX

/-- The slot reading intertwines the gradings. -/
theorem Erg_grading (h : w[p] = f) (X : SiteMat S f) :
    PairWord.wgr w * Erg w p f X * PairWord.wgr w =
      Erg w p f (gradingOp (sitePar S f) * X * gradingOp (sitePar S f)) := by
  subst h; exact PairWord.embedAt_grading w p X

/-- The slot reading preserves the normalized trace. -/
theorem ntr_Erg [Nonempty (SpinIdx S w)] (h : w[p] = f) (X : SiteMat S f) :
    Algebra.Super.ntr (Erg w p f X) = Algebra.Super.ntr X := by
  subst h; exact PairWord.ntr_embedAt w p X

/-- The trace of `X` times a matrix unit is an entry of `X`. -/
theorem trace_mul_single (X : SiteMat S f) (i j : Fin (S.spin f)) : trace (X * single j i 1) = X i j := by
  rw [trace, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, single_apply]
  · intro a _ ha; simp [Matrix.mul_apply, Ne.symm ha]
  · simp

/-- **The entries of an operator from traces of its embedding.** -/
theorem entry_of_Erg [Nonempty (SpinIdx S w)] (h : w[p] = f) (X : SiteMat S f) (i j : Fin (S.spin f)) :
    X i j = (S.spin f : ℂ) / Fintype.card (SpinIdx S w) *
      trace (Erg w p f X * Erg w p f (single j i 1)) := by
  have hn := ntr_Erg (w := w) h (X * single j i 1)
  rw [Erg_mul h] at hn
  unfold Algebra.Super.ntr at hn
  rw [trace_mul_single, Fintype.card_fin] at hn
  have hc : (Fintype.card (SpinIdx S w) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hf : (S.spin f : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  field_simp at hn ⊢
  linear_combination -hn

/-- The graded embedding of algebraic coefficients has algebraic entries. -/
theorem algMat_embedH {e : ZMod 2} {x : ℕ → ℕ → ℂ} :
    ∀ (u : List (Fin S.types)) (k : ℕ) (hk : k < u.length),
      (∀ a b : Fin (S.spin u[k]), x a b ∈ algNum) → AlgMat (embedH u k e x)
  | [], _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | g :: u, 0, _, hx => by
    rw [embedH_cons_zero']
    intro a b
    rw [kronecker_apply, Matrix.one_apply]
    refine mul_mem (hx a.1 b.1) ?_
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | g :: u, k + 1, hk, hx => by
    rw [embedH_cons_succ']
    have ih := algMat_embedH (e := e) u k (by simpa using hk) hx
    intro a b
    rw [kronecker_apply]
    refine mul_mem ?_ (ih a.2 b.2)
    simp only [gradPow, diagonal_apply]
    split_ifs
    · unfold Algebra.Super.sgn; split_ifs
      · exact one_mem _
      · exact neg_mem (one_mem _)
    · exact zero_mem _

/-- The embedding `Erg` of a matrix with algebraic entries has algebraic entries. -/
theorem algMat_Erg {X : SiteMat S f} (hX : AlgMat X) : AlgMat (Erg w p f X) := by
  have hpart : ∀ (q : ZMod 2) (Y : SiteMat S f), AlgMat Y → ∀ a b : Fin (S.spin w[p]),
      natMat Y a b ∈ algNum := by
    intro q Y hY a b
    unfold natMat
    split_ifs with hab
    · exact hY _ _
    · exact zero_mem _
  have he : AlgMat (evenPart (sitePar S f) X) := by
    intro a b; rw [Algebra.Super.evenPart_apply]; split_ifs
    · exact hX a b
    · exact zero_mem _
  have ho : AlgMat (oddPart (sitePar S f) X) := by
    intro a b; rw [Algebra.Super.oddPart_apply]; split_ifs
    · exact zero_mem _
    · exact hX a b
  exact (algMat_embedH w p p.isLt (hpart 0 _ he)).add (algMat_embedH w p p.isLt (hpart 1 _ ho))

/-- Matrix units have algebraic entries. -/
theorem algMat_single (i j : Fin (S.spin f)) : AlgMat (single i j (1 : ℂ)) := by
  intro a b; rw [single_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- An operator has algebraic entries when its graded embedding has. -/
theorem algMat_of_Erg [Nonempty (SpinIdx S w)] (h : w[p] = f) {X : SiteMat S f}
    (hX : AlgMat (Erg w p f X)) : AlgMat X := by
  intro i j
  rw [entry_of_Erg h X i j]
  refine mul_mem ?_ ?_
  · exact div_mem (natCast_mem _ _) (natCast_mem _ _)
  · exact sum_mem fun a _ => (hX.mul (algMat_Erg (w := w) (p := p) (algMat_single j i))) a a

/-- The operators of the site split at a slot are graded embeddings. -/
theorem slotEmbed_eq_Erg (h : w[p] = f) (y : ℕ → ℕ → ℂ) :
    slotEmbed w p f y = Erg w p f (sm f y) := by
  unfold slotEmbed Erg
  congr 1
  · apply embedH_congr w p p.isLt
    ext a b
    have ha : a.val < S.spin f := by rw [← h]; exact a.isLt
    have hb : b.val < S.spin f := by rw [← h]; exact b.isLt
    simp only [sm, natMat, ha, hb, and_self, ↓reduceDIte, Algebra.Super.evenPart_apply, sitePar,
      of_apply]
    by_cases e : S.parity f ↑a + S.parity f ↑b = 0 <;> simp [e]
  · apply embedH_congr w p p.isLt
    ext a b
    have ha : a.val < S.spin f := by rw [← h]; exact a.isLt
    have hb : b.val < S.spin f := by rw [← h]; exact b.isLt
    simp only [sm, natMat, ha, hb, and_self, ↓reduceDIte, Algebra.Super.oddPart_apply, sitePar,
      of_apply]
    rcases Algebra.Super.zmod2_cases (S.parity f a + S.parity f b) with e | e <;> simp [e]

/-- `X` is homogeneous of parity `d` when the grading conjugates it by `(-1)^d`. -/
theorem isHom_of_conj {n : Type} [Fintype n] [DecidableEq n] {par : n → ZMod 2} {d : ZMod 2}
    {X : Matrix n n ℂ} (h : gradingOp par * X * gradingOp par = Algebra.Super.sgn d • X) :
    IsHom par d X := by
  intro a b hab
  have := congrFun (congrFun h a) b
  rw [Algebra.Super.gradingOp_conj_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact sgn_injective (mul_right_cancel₀ hab this)

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
