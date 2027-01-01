module

public import SymPlGH.Evaluation.Odd.Fine.SlotSwapLocal
public import SymPlGH.Evaluation.Odd.Fine.Notation

/-!
# A second slot pair in the frame of a cell (Lemma 15.17)

Lemmas 15.16 and 15.17 (`K:= A ⊗ B` with the old symmetry ordering the factors: the second slot
pair `b₁ b₂` is reached from the cell by the exchanges `S₁`, `S₂`).

For a frame of two codes whose last two slots carry one point of each code, take a slot `P₀` of the first code and a
slot `P₁` of the second whose slots up to the cell have the other code (`SecondPair`); `Pᵢ` is the slot of the cell of
its code when that code has one point. Fix the points `ρ` of the other slots. The tuples placing a pair of points `a₁`
at `P₀ P₁` and a pair `a₂` at the cell (`SecondPair.pt`) embed the matrices of two pairs of points into the frame
(`SecondPair.frameEmb`), and every matrix built from matrices opened by the slots before the cell and the exchanges of
`P₀`, `P₁` with the cell restricts to that embedding:

* a matrix opened by the slots before the cell with the matrix `f` of the cell is `a₁`-diagonal with `f` on `a₂`
  (`SecondPair.pairOpened_frameEmb`);
* the exchange of `Pᵢ` with the cell is the self-crossing of the code `i` between the points of the two pairs
  (`SecondPair.swapExchange₀_frameEmb`, `SecondPair.swapExchange₁_frameEmb`), since the slots between pass literally
  (`swapExchange_apply_local`).

Hence a vanishing expression in the frame gives the vanishing of the same expression on the two pairs
(`SecondPair.eq_zero_of_frameEmb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames Equiv
open scoped Kronecker

section Embed

variable {I J I' J' : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype I'] [DecidableEq I']
  [Fintype J'] [DecidableEq J']

/-- **The embedding of coordinates along a map**: the identity read on the image. -/
def embMat (e : J → I) : Matrix I J ℂ := (1 : Matrix I I ℂ).submatrix id e

/-- Multiplying by the embedding matrix of `e` restricts the columns along `e`. -/
theorem mul_embMat (M : Matrix I' I ℂ) (e : J → I) : M * embMat e = M.submatrix id e := by
  ext i j
  simp [embMat, Matrix.mul_apply, Matrix.one_apply]

/-- The embedding matrix of an injective map is an isometry. -/
theorem embMat_adj_mul (e : J → I) (he : Function.Injective e) : (embMat e)ᴴ * embMat e = 1 := by
  ext j j'
  simp [embMat, Matrix.mul_apply, Matrix.one_apply, he.eq_iff]

/-- **A matrix restricts to the embedding** when its entries between image points are those of `L` and it vanishes
from the image to points outside the image. -/
theorem mul_embMat_eq {M : Matrix I' I ℂ} {L : Matrix J' J ℂ} {e : J → I} {e' : J' → I'}
    (he' : Function.Injective e') (h : ∀ j' j, M (e' j') (e j) = L j' j)
    (h0 : ∀ i j, (∀ j', i ≠ e' j') → M i (e j) = 0) : M * embMat e = embMat e' * L := by
  rw [mul_embMat]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.mul_apply]
  by_cases hi : ∃ j', i = e' j'
  · obtain ⟨j', rfl⟩ := hi
    rw [Finset.sum_eq_single j']
    · rw [embMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, one_mul]
      exact h j' j
    · intro k _ hk
      simp [embMat, he'.eq_iff, Ne.symm hk]
    · simp
  · push Not at hi
    rw [id, h0 i j hi]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp [embMat, hi k]

/-- Intertwining relations compose. -/
theorem intertwine_mul {K₁ K₂ K₃ L₁ L₂ L₃ : Type} [Fintype K₁] [Fintype K₂] [Fintype L₂] [Fintype L₃]
    {M : Matrix K₃ K₂ ℂ} {N : Matrix K₂ K₁ ℂ} {Θ₁ : Matrix K₁ L₁ ℂ} {Θ₂ : Matrix K₂ L₂ ℂ}
    {Θ₃ : Matrix K₃ L₃ ℂ} {A : Matrix L₃ L₂ ℂ} {B : Matrix L₂ L₁ ℂ} (hM : M * Θ₂ = Θ₃ * A) (hN : N * Θ₁ = Θ₂ * B) :
    M * N * Θ₁ = Θ₃ * (A * B) := by
  rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hM, Matrix.mul_assoc]

/-- Intertwining relations are closed under differences. -/
theorem intertwine_sub {K₁ K₂ L₁ L₂ : Type} [Fintype K₁] [Fintype L₂] {M N : Matrix K₂ K₁ ℂ}
    {Θ₁ : Matrix K₁ L₁ ℂ} {Θ₂ : Matrix K₂ L₂ ℂ} {A B : Matrix L₂ L₁ ℂ} (hM : M * Θ₁ = Θ₂ * A)
    (hN : N * Θ₁ = Θ₂ * B) : (M - N) * Θ₁ = Θ₂ * (A - B) := by
  rw [Matrix.sub_mul, hM, hN, Matrix.mul_sub]

/-- **A vanishing matrix restricting to an isometric embedding vanishes on the embedded coordinates.** -/
theorem eq_zero_of_intertwine {K₁ K₂ L₁ L₂ : Type} [Fintype K₁] [Fintype K₂] [Fintype L₂] [DecidableEq L₂]
    {M : Matrix K₂ K₁ ℂ} {Θ₁ : Matrix K₁ L₁ ℂ} {Θ₂ : Matrix K₂ L₂ ℂ} {A : Matrix L₂ L₁ ℂ}
    (hiso : Θ₂ᴴ * Θ₂ = 1) (h : M * Θ₁ = Θ₂ * A) (hM : M = 0) : A = 0 := by
  rw [← Matrix.one_mul A, ← hiso, Matrix.mul_assoc, ← h, hM, Matrix.zero_mul, Matrix.mul_zero]

end Embed

section SecondPair

variable {F : CodeFamily Bool}

/-- A point of the code `b` at a slot of sort `b`. -/
def slotPt {N : ℕ} {w : Fin N → Bool} {p : Fin N} {b : Bool} (h : w p = b) (x : F.X b) : F.X (w p) :=
  cast (congrArg F.X h.symm) x

/-- A slot point of sort `b` gives the point `⟨b, x⟩`. -/
theorem sigma_slotPt {N : ℕ} {w : Fin N → Bool} {p : Fin N} {b : Bool} (h : w p = b) (x : F.X b) :
    (⟨w p, slotPt h x⟩ : F.Pt) = ⟨b, x⟩ :=
  Sigma.ext h (cast_heq _ _)

/-- **The self-crossing of a code with one point is the identity.** -/
theorem cross_self_subsingleton (s : Bool) [Subsingleton (F.X s)] (y a b z : F.X s) :
    F.cross s s (y, a) (b, z) = 1 := by
  have h := congrFun (F.unitFlip s s a b) y
  have hab : a = b := Subsingleton.elim _ _
  simp only [hab, ite_true, Matrix.mulVec, dotProduct, mul_one] at h
  rw [Fintype.sum_eq_single z (fun z' hz' => absurd (Subsingleton.elim z' z) hz')] at h
  rw [hab]
  exact h

/-- The pairs of points of the two codes at two slot pairs. -/
abbrev PairPts (F : CodeFamily Bool) : Type := (F.X false × F.X true) × (F.X false × F.X true)

/-- **A second slot pair in a frame whose cell carries the two codes**: a slot of each code before the cell whose
slots up to the cell have the other code, or the slot of the cell of that code when the code has one point. -/
structure SecondPair {m : ℕ} (w : Fin (m + 2) → Bool) where
  /-- The slot of the first code. -/
  P₀ : Fin (m + 2)
  /-- The slot of the second code. -/
  P₁ : Fin (m + 2)
  hC₀ : w (Fin.natAdd m (0 : Fin 2)) = false
  hC₁ : w (Fin.natAdd m (1 : Fin 2)) = true
  hP₀ : w P₀ = false
  hP₁ : w P₁ = true
  le₀ : P₀ ≤ Fin.natAdd m (0 : Fin 2)
  le₁ : P₁ ≤ Fin.natAdd m (1 : Fin 2)
  between₀ : ∀ p : Fin (m + 2), P₀ < p → p < Fin.natAdd m (0 : Fin 2) → w p ≠ w P₀
  between₁ : ∀ p : Fin (m + 2), P₁ < p → p < Fin.natAdd m (1 : Fin 2) → w p ≠ w P₁
  single₀ : P₀ = Fin.natAdd m (0 : Fin 2) → Subsingleton (F.X false)
  single₁ : P₁ = Fin.natAdd m (1 : Fin 2) → Subsingleton (F.X true)

namespace SecondPair

variable {m : ℕ} {w : Fin (m + 2) → Bool} (D : SecondPair (F := F) w) (ρ : F.Tup w)

open scoped Notation.C₀_C₁

/-- The two cut slots are distinct. -/
theorem C₀_ne_C₁ : (C₀ : Fin (m + 2)) ≠ C₁ := Fin.ne_of_val_ne (by simp)

/-- The second slot pair differs from the first. -/
theorem P₁_ne_C₀ : D.P₁ ≠ C₀ := fun h => by have := D.hP₁; rw [h, D.hC₀] at this; exact absurd this (by decide)

/-- The first pair slot is distinct from the second cut slot. -/
theorem P₀_ne_C₁ : D.P₀ ≠ C₁ := fun h => by have := D.hP₀; rw [h, D.hC₁] at this; exact absurd this (by decide)

/-- The two pair slots are distinct. -/
theorem P₀_ne_P₁ : D.P₀ ≠ D.P₁ := fun h => by have := D.hP₀; rw [h, D.hP₁] at this; exact absurd this (by decide)

/-- **The tuple of two pairs of points**: the first pair at `P₀ P₁`, the second at the cell, `ρ` elsewhere. -/
def pt (a : PairPts F) : F.Tup w := fun p =>
  if h : p = C₀ then slotPt ((congrArg w h).trans D.hC₀) a.2.1
  else if h : p = C₁ then slotPt ((congrArg w h).trans D.hC₁) a.2.2
  else if h : p = D.P₀ then slotPt ((congrArg w h).trans D.hP₀) a.1.1
  else if h : p = D.P₁ then slotPt ((congrArg w h).trans D.hP₁) a.1.2
  else ρ p

variable (a b : PairPts F)

/-- At the first cut slot the frame point is the first cut coordinate of `a`. -/
theorem sig_C₀ : (⟨w C₀, D.pt ρ a C₀⟩ : F.Pt) = ⟨false, a.2.1⟩ := by
  unfold pt
  rw [dite_eq_left rfl]
  exact sigma_slotPt _ _

/-- At the second cut slot the frame point is the second cut coordinate of `a`. -/
theorem sig_C₁ : (⟨w C₁, D.pt ρ a C₁⟩ : F.Pt) = ⟨true, a.2.2⟩ := by
  unfold pt
  rw [dite_eq_right (C₀_ne_C₁ (m := m)).symm, dite_eq_left rfl]
  exact sigma_slotPt _ _

/-- At the first pair slot, when it is not the first cut slot, the frame point is the first pair
    coordinate of `a`. -/
theorem sig_P₀ (h : D.P₀ ≠ C₀) : (⟨w D.P₀, D.pt ρ a D.P₀⟩ : F.Pt) = ⟨false, a.1.1⟩ := by
  unfold pt
  rw [dite_eq_right h, dite_eq_right D.P₀_ne_C₁, dite_eq_left rfl]
  exact sigma_slotPt _ _

/-- At the second pair slot, when it is not the second cut slot, the frame point is the second pair
    coordinate of `a`. -/
theorem sig_P₁ (h : D.P₁ ≠ C₁) : (⟨w D.P₁, D.pt ρ a D.P₁⟩ : F.Pt) = ⟨true, a.1.2⟩ := by
  unfold pt
  rw [dite_eq_right D.P₁_ne_C₀, dite_eq_right h, dite_eq_right D.P₀_ne_P₁.symm, dite_eq_left rfl]
  exact sigma_slotPt _ _

/-- Away from the cut and pair slots, the frame point is the background tuple `ρ`. -/
theorem pt_off {p : Fin (m + 2)} (h0 : p ≠ C₀) (h1 : p ≠ C₁) (hp0 : p ≠ D.P₀) (hp1 : p ≠ D.P₁) :
    D.pt ρ a p = ρ p := by
  unfold pt
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hp0, dite_eq_right hp1]

/-- The points off the cell depend only on the first pair. -/
theorem pt_prefix {p : Fin (m + 2)} (h0 : p ≠ C₀) (h1 : p ≠ C₁) (hab : a.1 = b.1) : D.pt ρ a p = D.pt ρ b p := by
  unfold pt
  rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h0, dite_eq_right h1, hab]

/-- A tuple that agrees with the background and has the prescribed points at the cut and pair slots
    is the frame point of `a`. -/
theorem pt_eq_of_sig (x : F.Tup w) (h0 : (⟨w C₀, x C₀⟩ : F.Pt) = ⟨false, a.2.1⟩)
    (h1 : (⟨w C₁, x C₁⟩ : F.Pt) = ⟨true, a.2.2⟩) (hp0 : D.P₀ ≠ C₀ → (⟨w D.P₀, x D.P₀⟩ : F.Pt) = ⟨false, a.1.1⟩)
    (hp1 : D.P₁ ≠ C₁ → (⟨w D.P₁, x D.P₁⟩ : F.Pt) = ⟨true, a.1.2⟩)
    (hρ : ∀ p, p ≠ C₀ → p ≠ C₁ → p ≠ D.P₀ → p ≠ D.P₁ → x p = ρ p) : x = D.pt ρ a := by
  apply F.sectorEmb_injective w
  funext p
  change (⟨w p, x p⟩ : F.Pt) = ⟨w p, D.pt ρ a p⟩
  by_cases e0 : p = C₀
  · subst e0; rw [h0, sig_C₀]
  by_cases e1 : p = C₁
  · subst e1; rw [h1, sig_C₁]
  by_cases e2 : p = D.P₀
  · subst e2; rw [hp0 e0, sig_P₀ D ρ a e0]
  by_cases e3 : p = D.P₁
  · subst e3; rw [hp1 e1, sig_P₁ D ρ a e1]
  rw [hρ p e0 e1 e2 e3, D.pt_off ρ a e0 e1 e2 e3]

/-- Two points of the same sort are equal exactly when their coordinates are. -/
theorem fst_eq_of_sig {s : Bool} {y z : F.X s} (h : (⟨s, y⟩ : F.Pt) = ⟨s, z⟩) : y = z := eq_of_heq (Sigma.mk.inj h).2

/-- The frame point map is injective. -/
theorem pt_injective : Function.Injective (D.pt ρ) := by
  intro a b h
  have g : ∀ p, (⟨w p, D.pt ρ a p⟩ : F.Pt) = ⟨w p, D.pt ρ b p⟩ := fun p => by rw [h]
  have e21 := g C₀
  rw [sig_C₀, sig_C₀] at e21
  have e22 := g C₁
  rw [sig_C₁, sig_C₁] at e22
  have e11 : a.1.1 = b.1.1 := by
    by_cases hP : D.P₀ = C₀
    · have := D.single₀ hP; exact Subsingleton.elim _ _
    · have e := g D.P₀
      rw [sig_P₀ D ρ a hP, sig_P₀ D ρ b hP] at e
      exact fst_eq_of_sig e
  have e12 : a.1.2 = b.1.2 := by
    by_cases hP : D.P₁ = C₁
    · have := D.single₁ hP; exact Subsingleton.elim _ _
    · have e := g D.P₁
      rw [sig_P₁ D ρ a hP, sig_P₁ D ρ b hP] at e
      exact fst_eq_of_sig e
  exact Prod.ext (Prod.ext e11 e12) (Prod.ext (fst_eq_of_sig e21) (fst_eq_of_sig e22))

/-- The first pair read at its slots, as a pair of points. -/
def firstOf (x : F.Tup w) : F.X false × F.X true :=
  (cast (congrArg F.X D.hP₀) (x D.P₀), cast (congrArg F.X D.hP₁) (x D.P₁))

/-- The second pair read at the cell, as a pair of points. -/
def secondOf (x : F.Tup w) : F.X false × F.X true :=
  (cast (congrArg F.X D.hC₀) (x C₀), cast (congrArg F.X D.hC₁) (x C₁))

/-- The point at slot `p` of a tuple equals the point of sort `s` obtained by casting along `w p =
    s`. -/
theorem sig_cast {p : Fin (m + 2)} {s : Bool} (h : w p = s) (x : F.Tup w) :
    (⟨w p, x p⟩ : F.Pt) = ⟨s, cast (congrArg F.X h) (x p)⟩ :=
  Sigma.ext h (cast_heq _ _).symm

/-- The points before the cell agree exactly when the first pairs agree. -/
theorem prefix_iff :
    F.sectorEmb w (D.pt ρ b) ∘ Fin.castAdd 2 = F.sectorEmb w (D.pt ρ a) ∘ Fin.castAdd 2 ↔ b.1 = a.1 := by
  have pre : ∀ q : Fin m, (Fin.castAdd 2 q : Fin (m + 2)) ≠ C₀ ∧ (Fin.castAdd 2 q : Fin (m + 2)) ≠ C₁ :=
    fun q => ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
  constructor
  · intro h
    have g : ∀ p : Fin (m + 2), (p : ℕ) < m → (⟨w p, D.pt ρ b p⟩ : F.Pt) = ⟨w p, D.pt ρ a p⟩ :=
      fun p hp => congrFun h ⟨p, hp⟩
    have e11 : b.1.1 = a.1.1 := by
      by_cases hP : D.P₀ = C₀
      · have := D.single₀ hP; exact Subsingleton.elim _ _
      · have hlt : (D.P₀ : ℕ) < m := by
          have h1 := Fin.le_def.1 D.le₀
          have h2 : (D.P₀ : ℕ) ≠ m := fun e => hP (Fin.ext (by simpa using e))
          simp at h1; omega
        have e := g D.P₀ hlt
        rw [sig_P₀ D ρ b hP, sig_P₀ D ρ a hP] at e
        exact fst_eq_of_sig e
    have e12 : b.1.2 = a.1.2 := by
      by_cases hP : D.P₁ = C₁
      · have := D.single₁ hP; exact Subsingleton.elim _ _
      · have hlt : (D.P₁ : ℕ) < m := by
          have h1 := Fin.le_def.1 D.le₁
          have h2 : (D.P₁ : ℕ) ≠ m + 1 := fun e => hP (Fin.ext (by simpa using e))
          have h3 : (D.P₁ : ℕ) ≠ m := fun e => D.P₁_ne_C₀ (Fin.ext (by simpa using e))
          simp at h1; omega
        have e := g D.P₁ hlt
        rw [sig_P₁ D ρ b hP, sig_P₁ D ρ a hP] at e
        exact fst_eq_of_sig e
    exact Prod.ext e11 e12
  · intro hab
    funext q
    simp only [Function.comp_apply, CodeFamily.sectorEmb]
    rw [D.pt_prefix ρ b a (pre q).1 (pre q).2 hab]

/-- The tuples of the cell of the tuples of two pairs. -/
theorem cellTup_pt (E : (F.X false × F.X true) ≃ F.Tup (lastTwo w))
    (hE : ∀ c j, F.sectorEmb (lastTwo w) (E c) j = (![⟨false, c.1⟩, ⟨true, c.2⟩] : Fin 2 → F.Pt) j) :
    cellTup F w (D.pt ρ a) = E a.2 := by
  apply F.sectorEmb_injective (lastTwo w)
  funext j
  rw [sectorEmb_cellTup, hE]
  fin_cases j
  · exact D.sig_C₀ ρ a
  · exact D.sig_C₁ ρ a

variable (W : Type) [Fintype W] [DecidableEq W]

/-- **The embedding of the coordinates of two pairs of points and a word into the frame.** -/
abbrev frameEmb : Matrix (F.Tup w × W) (PairPts F × W) ℂ := embMat (Prod.map (D.pt ρ) id)

/-- The frame embedding is injective. -/
theorem frameEmb_injective : Function.Injective (Prod.map (D.pt ρ) (id : W → W)) :=
  Function.Injective.prodMap (D.pt_injective ρ) Function.injective_id

/-- The frame embedding of the second pair is an isometry. -/
theorem frameEmb_iso : (D.frameEmb ρ W)ᴴ * D.frameEmb ρ W = 1 :=
  embMat_adj_mul _ (D.frameEmb_injective ρ W)

/-- **A matrix of the cell beside the first pair**: the identity on the first pair. -/
def pairLift {W W' : Type} (g : Matrix ((F.X false × F.X true) × W') ((F.X false × F.X true) × W) ℂ) :
    Matrix (PairPts F × W') (PairPts F × W) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 then g (p.1.2, p.2) (q.1.2, q.2) else 0

/-- **A matrix opened by the slots before the cell restricts to the embedding as its matrix of the cell beside the
first pair.** -/
theorem pairOpened_frameEmb {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {M : Matrix (F.Tup w × W') (F.Tup w × W) ℂ} {f : Matrix (F.Tup (lastTwo w) × W') (F.Tup (lastTwo w) × W) ℂ}
    (hM : PairOpened w M f) (E : (F.X false × F.X true) ≃ F.Tup (lastTwo w))
    (hE : ∀ c j, F.sectorEmb (lastTwo w) (E c) j = (![⟨false, c.1⟩, ⟨true, c.2⟩] : Fin 2 → F.Pt) j) :
    M * D.frameEmb ρ W = D.frameEmb ρ W' * pairLift (f.submatrix (Prod.map E id) (Prod.map E id)) := by
  refine mul_embMat_eq (D.frameEmb_injective ρ W') (fun p q => ?_) (fun i q hi => ?_)
  · obtain ⟨b, y⟩ := p
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id, pairLift, Matrix.of_apply, Matrix.submatrix_apply]
    rw [PairOpened.apply F hM, D.cellTup_pt ρ b E hE, D.cellTup_pt ρ a E hE]
    exact if_congr (D.prefix_iff ρ a b) rfl rfl
  · obtain ⟨x, y⟩ := i
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id]
    rw [PairOpened.apply F hM]
    refine ite_eq_right fun hpre => absurd ?_ (hi ((a.1, D.secondOf x), y))
    have hx : x = D.pt ρ (a.1, D.secondOf x) := by
      have g : ∀ p : Fin (m + 2), (p : ℕ) < m → x p = D.pt ρ a p := fun p hp =>
        (Fine.sectorEmb_eq_iff F w x _ p).1 (congrFun hpre ⟨p, hp⟩)
      have hm : ∀ p : Fin (m + 2), p ≠ C₀ → p ≠ C₁ → (p : ℕ) < m := fun p h0 h1 => by
        have := p.isLt
        have e0 : (p : ℕ) ≠ m := fun e => h0 (Fin.ext (by simpa using e))
        have e1 : (p : ℕ) ≠ m + 1 := fun e => h1 (Fin.ext (by simpa using e))
        omega
      refine D.pt_eq_of_sig ρ _ x (sig_cast D.hC₀ x) (sig_cast D.hC₁ x) (fun h0 => ?_) (fun h1 => ?_)
        (fun p h0 h1 h2 h3 => ?_)
      · rw [g _ (hm _ h0 D.P₀_ne_C₁), sig_P₀ D ρ a h0]
      · rw [g _ (hm _ D.P₁_ne_C₀ h1), sig_P₁ D ρ a h1]
      · rw [g _ (hm _ h0 h1), D.pt_off ρ a h0 h1 h2 h3]
    simp only [Prod.map_apply, id]
    exact congrArg (fun z => (z, y)) hx

/-- **The self-crossing of the first code between the points of the two pairs.** -/
def cross₀ : Matrix (PairPts F) (PairPts F) ℂ :=
  Matrix.of fun b a => if b.1.2 = a.1.2 ∧ b.2.2 = a.2.2 then F.cross false false (b.1.1, b.2.1) (a.1.1, a.2.1) else 0

/-- **The self-crossing of the second code between the points of the two pairs.** -/
def cross₁ : Matrix (PairPts F) (PairPts F) ℂ :=
  Matrix.of fun b a => if b.1.1 = a.1.1 ∧ b.2.1 = a.2.1 then F.cross true true (b.1.2, b.2.2) (a.1.2, a.2.2) else 0

/-- The swap exchange of a slot with itself is the identity. -/
theorem swapExchange_self {N : ℕ} (v : Fin (N + 2) → Bool) (i : Fin (N + 2)) : F.swapExchange v i i = 1 := by
  unfold CodeFamily.swapExchange
  rw [swap_self, Equiv.Perm.one_def.symm, map_one, Matrix.mul_one, F.sectorMat_iso]

/-- The swap exchanges are self-adjoint. -/
theorem swapExchange_conjTranspose {N : ℕ} (v : Fin (N + 2) → Bool) (i j : Fin (N + 2)) :
    (F.swapExchange v i j)ᴴ = F.swapExchange v i j := by
  unfold CodeFamily.swapExchange
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, F.fρ_conjTranspose, swap_inv,
    Matrix.mul_assoc]

variable (hlit : ∀ s t, s ≠ t → ∀ a b : F.X s, passageBlock (F.cross s t) a b = if a = b then 1 else 0)
include hlit

/-- **The exchange of `P₀` with the cell restricts to the embedding as the self-crossing of the first code.** -/
theorem swapExchange₀_frameEmb :
    (F.swapExchange w D.P₀ C₀ ⊗ₖ (1 : Matrix W W ℂ)) * D.frameEmb ρ W =
      D.frameEmb ρ W * (cross₀ ⊗ₖ (1 : Matrix W W ℂ)) := by
  by_cases hP : D.P₀ = C₀
  · have := D.single₀ hP
    have hc : (cross₀ : Matrix (PairPts F) (PairPts F) ℂ) = 1 := by
      ext b a
      simp only [cross₀, Matrix.of_apply, cross_self_subsingleton, Matrix.one_apply]
      have e1 : b.1.1 = a.1.1 := Subsingleton.elim _ _
      have e2 : b.2.1 = a.2.1 := Subsingleton.elim _ _
      by_cases h : b.1.2 = a.1.2 ∧ b.2.2 = a.2.2
      · rw [ite_eq_left h, ite_eq_left (Prod.ext (Prod.ext e1 h.1) (Prod.ext e2 h.2))]
      · rw [ite_eq_right h, ite_eq_right (fun e => h ⟨congrArg (fun z => z.1.2) e, congrArg (fun z => z.2.2) e⟩)]
    rw [hP, swapExchange_self, hc, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul]
    exact (Matrix.mul_one _).symm
  have hlt : D.P₀ < C₀ := lt_of_le_of_ne D.le₀ hP
  have hw : w D.P₀ = w C₀ := D.hP₀.trans D.hC₀.symm
  have hb := D.between₀
  refine mul_embMat_eq (D.frameEmb_injective ρ W) (fun p q => ?_) (fun i q hi => ?_)
  · obtain ⟨b, y⟩ := p
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id, Matrix.kroneckerMap_apply]
    congr 1
    rw [swapExchange_apply_local hlit w hlt hw hb, sig_P₀ D ρ b hP, sig_C₀, sig_P₀ D ρ a hP, sig_C₀,
      F.fusedCross_mk false false]
    simp only [cross₀, Matrix.of_apply]
    refine if_congr ⟨fun h => ⟨?_, ?_⟩, fun h p hp0 hpC => ?_⟩ rfl rfl
    · by_cases h1 : D.P₁ = C₁
      · have := D.single₁ h1; exact Subsingleton.elim _ _
      · have e : (⟨w D.P₁, D.pt ρ b D.P₁⟩ : F.Pt) = ⟨w D.P₁, D.pt ρ a D.P₁⟩ := by
          rw [h D.P₁ D.P₀_ne_P₁.symm D.P₁_ne_C₀]
        rw [sig_P₁ D ρ b h1, sig_P₁ D ρ a h1] at e
        exact fst_eq_of_sig e
    · have e : (⟨w C₁, D.pt ρ b C₁⟩ : F.Pt) = ⟨w C₁, D.pt ρ a C₁⟩ := by
        rw [h C₁ D.P₀_ne_C₁.symm (C₀_ne_C₁ (m := m)).symm]
      rw [sig_C₁, sig_C₁] at e
      exact fst_eq_of_sig e
    · apply (Fine.sectorEmb_eq_iff F w _ _ p).1
      change (⟨w p, D.pt ρ b p⟩ : F.Pt) = ⟨w p, D.pt ρ a p⟩
      by_cases e1 : p = C₁
      · subst e1; rw [sig_C₁, sig_C₁, h.2]
      by_cases e2 : p = D.P₁
      · subst e2
        by_cases h1 : D.P₁ = C₁
        · exact absurd h1 e1
        · rw [sig_P₁ D ρ b h1, sig_P₁ D ρ a h1, h.1]
      rw [D.pt_off ρ b hpC e1 hp0 e2, D.pt_off ρ a hpC e1 hp0 e2]
  · obtain ⟨x, y⟩ := i
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id, Matrix.kroneckerMap_apply]
    rw [swapExchange_apply_local hlit w hlt hw hb]
    by_cases hoff : ∀ p, p ≠ D.P₀ → p ≠ C₀ → x p = D.pt ρ a p
    · refine absurd ?_ (hi ((((D.firstOf x).1, a.1.2), ((D.secondOf x).1, a.2.2)), y))
      simp only [Prod.map_apply, id]
      refine congrArg (fun z => (z, y)) (D.pt_eq_of_sig ρ _ x (sig_cast D.hC₀ x) ?_ (fun _ => sig_cast D.hP₀ x)
        (fun h1 => ?_) (fun p h0 h1 h2 h3 => ?_))
      · rw [hoff C₁ D.P₀_ne_C₁.symm (C₀_ne_C₁ (m := m)).symm, sig_C₁]
      · rw [hoff D.P₁ D.P₀_ne_P₁.symm D.P₁_ne_C₀, sig_P₁ D ρ a h1]
      · rw [hoff p h2 h0, D.pt_off ρ a h0 h1 h2 h3]
    · rw [ite_eq_right hoff, zero_mul]

/-- **The exchange of `P₁` with the cell restricts to the embedding as the self-crossing of the second code.** -/
theorem swapExchange₁_frameEmb :
    (F.swapExchange w D.P₁ C₁ ⊗ₖ (1 : Matrix W W ℂ)) * D.frameEmb ρ W =
      D.frameEmb ρ W * (cross₁ ⊗ₖ (1 : Matrix W W ℂ)) := by
  by_cases hP : D.P₁ = C₁
  · have := D.single₁ hP
    have hc : (cross₁ : Matrix (PairPts F) (PairPts F) ℂ) = 1 := by
      ext b a
      simp only [cross₁, Matrix.of_apply, cross_self_subsingleton, Matrix.one_apply]
      have e1 : b.1.2 = a.1.2 := Subsingleton.elim _ _
      have e2 : b.2.2 = a.2.2 := Subsingleton.elim _ _
      by_cases h : b.1.1 = a.1.1 ∧ b.2.1 = a.2.1
      · rw [ite_eq_left h, ite_eq_left (Prod.ext (Prod.ext h.1 e1) (Prod.ext h.2 e2))]
      · rw [ite_eq_right h, ite_eq_right (fun e => h ⟨congrArg (fun z => z.1.1) e, congrArg (fun z => z.2.1) e⟩)]
    rw [hP, swapExchange_self, hc, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul]
    exact (Matrix.mul_one _).symm
  have hlt : D.P₁ < C₁ := lt_of_le_of_ne D.le₁ hP
  have hw : w D.P₁ = w C₁ := D.hP₁.trans D.hC₁.symm
  have hb := D.between₁
  refine mul_embMat_eq (D.frameEmb_injective ρ W) (fun p q => ?_) (fun i q hi => ?_)
  · obtain ⟨b, y⟩ := p
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id, Matrix.kroneckerMap_apply]
    congr 1
    rw [swapExchange_apply_local hlit w hlt hw hb, sig_P₁ D ρ b hP, sig_C₁, sig_P₁ D ρ a hP, sig_C₁,
      F.fusedCross_mk true true]
    simp only [cross₁, Matrix.of_apply]
    refine if_congr ⟨fun h => ⟨?_, ?_⟩, fun h p hp1 hpC => ?_⟩ rfl rfl
    · by_cases h0 : D.P₀ = C₀
      · have := D.single₀ h0; exact Subsingleton.elim _ _
      · have e : (⟨w D.P₀, D.pt ρ b D.P₀⟩ : F.Pt) = ⟨w D.P₀, D.pt ρ a D.P₀⟩ := by
          rw [h D.P₀ D.P₀_ne_P₁ D.P₀_ne_C₁]
        rw [sig_P₀ D ρ b h0, sig_P₀ D ρ a h0] at e
        exact fst_eq_of_sig e
    · have e : (⟨w C₀, D.pt ρ b C₀⟩ : F.Pt) = ⟨w C₀, D.pt ρ a C₀⟩ := by
        rw [h C₀ D.P₁_ne_C₀.symm (C₀_ne_C₁ (m := m))]
      rw [sig_C₀, sig_C₀] at e
      exact fst_eq_of_sig e
    · apply (Fine.sectorEmb_eq_iff F w _ _ p).1
      change (⟨w p, D.pt ρ b p⟩ : F.Pt) = ⟨w p, D.pt ρ a p⟩
      by_cases e1 : p = C₀
      · subst e1; rw [sig_C₀, sig_C₀, h.2]
      by_cases e2 : p = D.P₀
      · subst e2
        by_cases h0 : D.P₀ = C₀
        · exact absurd h0 e1
        · rw [sig_P₀ D ρ b h0, sig_P₀ D ρ a h0, h.1]
      rw [D.pt_off ρ b e1 hpC e2 hp1, D.pt_off ρ a e1 hpC e2 hp1]
  · obtain ⟨x, y⟩ := i
    obtain ⟨a, y'⟩ := q
    simp only [Prod.map_apply, id, Matrix.kroneckerMap_apply]
    rw [swapExchange_apply_local hlit w hlt hw hb]
    by_cases hoff : ∀ p, p ≠ D.P₁ → p ≠ C₁ → x p = D.pt ρ a p
    · refine absurd ?_ (hi (((a.1.1, (D.firstOf x).2), (a.2.1, (D.secondOf x).2)), y))
      simp only [Prod.map_apply, id]
      refine congrArg (fun z => (z, y)) (D.pt_eq_of_sig ρ _ x ?_ (sig_cast D.hC₁ x) (fun h0 => ?_)
        (fun _ => sig_cast D.hP₁ x) (fun p h0 h1 h2 h3 => ?_))
      · rw [hoff C₀ D.P₁_ne_C₀.symm (C₀_ne_C₁ (m := m)), sig_C₀]
      · rw [hoff D.P₀ D.P₀_ne_P₁ D.P₀_ne_C₁, sig_P₀ D ρ a h0]
      · rw [hoff p h3 h1, D.pt_off ρ a h0 h1 h2 h3]
    · rw [ite_eq_right hoff, zero_mul]

end SecondPair

section Exists

variable {m : ℕ} {w : Fin (m + 2) → Bool}

/-- **The last slot of a code before a slot of that code**, or that slot when there is none. -/
theorem exists_lastSlot (C : Fin (m + 2)) (b : Bool) (hC : w C = b) (hle : ∀ p, w p = b → p ≤ C)
    (hcard : F.slotCount w b = Fintype.card (F.X b)) :
    ∃ P : Fin (m + 2), w P = b ∧ P ≤ C ∧ (∀ p, P < p → p < C → w p ≠ w P) ∧ (P = C → Subsingleton (F.X b)) := by
  classical
  by_cases hne : (Finset.univ.filter fun p => p < C ∧ w p = b).Nonempty
  · set P := (Finset.univ.filter fun p => p < C ∧ w p = b).max' hne with hP
    have mem := Finset.max'_mem _ hne
    rw [← hP, Finset.mem_filter] at mem
    refine ⟨P, mem.2.2, le_of_lt mem.2.1, fun p h1 h2 hp => ?_, fun e => absurd e (ne_of_lt mem.2.1)⟩
    have hpm : p ∈ Finset.univ.filter fun p => p < C ∧ w p = b :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hp.trans mem.2.2⟩
    exact absurd (Finset.le_max' _ p hpm) (not_le.2 h1)
  · refine ⟨C, hC, le_rfl, fun p h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _), fun _ => ?_⟩
    have hone : (Finset.univ.filter fun p => w p = b) = {C} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hp => ?_, fun e => e ▸ hC⟩
      rcases lt_or_eq_of_le (hle p hp) with h | h
      · exact absurd ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hp⟩⟩ hne
      · exact h
    have h1 : Fintype.card (F.X b) = 1 := by
      rw [← hcard]
      change (Finset.univ.filter fun p => w p = b).card = 1
      rw [hone, Finset.card_singleton]
    exact Fintype.card_le_one_iff_subsingleton.1 h1.le

/-- **A frame on as many slots of each code as points, whose cell carries the two codes, has a second slot pair.** -/
theorem SecondPair.nonempty (hC₀ : w (Fin.natAdd m (0 : Fin 2)) = false) (hC₁ : w (Fin.natAdd m (1 : Fin 2)) = true)
    (hfull : ∀ b, F.slotCount w b = Fintype.card (F.X b)) : Nonempty (SecondPair (F := F) w) := by
  have le₀ : ∀ p, w p = false → p ≤ Fin.natAdd m (0 : Fin 2) := fun p hp => by
    by_contra h
    have h' : (p : ℕ) = m + 1 := by
      have := p.isLt; rw [not_le, Fin.lt_def] at h; simp at h; omega
    have : p = Fin.natAdd m (1 : Fin 2) := Fin.ext (by simp [h'])
    rw [this, hC₁] at hp
    exact absurd hp (by decide)
  have le₁ : ∀ p, w p = true → p ≤ Fin.natAdd m (1 : Fin 2) := fun p _ => by
    rw [Fin.le_def]; have := p.isLt; simp; omega
  obtain ⟨P₀, h0, l0, b0, s0⟩ := exists_lastSlot (F := F) _ false hC₀ le₀ (hfull false)
  obtain ⟨P₁, h1, l1, b1, s1⟩ := exists_lastSlot (F := F) _ true hC₁ le₁ (hfull true)
  exact ⟨⟨P₀, P₁, hC₀, hC₁, h0, h1, l0, l1, b0, b1, s0, s1⟩⟩

/-- **A tuple of the frame**, when every code has a point at each of its slots. -/
noncomputable def SecondPair.baseTup (hfull : ∀ b, F.slotCount w b = Fintype.card (F.X b)) : F.Tup w := fun i =>
  Classical.choice (Fintype.card_pos_iff.1 (by
    rw [← hfull (w i)]
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩))

end Exists

end SecondPair

end SymPlGH.Evaluation.Odd.Fine
