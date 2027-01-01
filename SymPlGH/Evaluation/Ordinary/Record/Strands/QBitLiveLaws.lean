module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPorts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The port laws on the live coordinates from the port laws on all coordinates

See Lemma 17.27.

Let the coordinates of every letter of a smaller family of dimensions embed into those of a larger one. A family of
operators by position restricts to the smaller dimensions (`restrF`), and its operator on a word restricts with it
(`posOp_restrF`). When the operators send the embedded coordinates only to embedded ones (`ColLive`, `RowLive`), the
product with an operator by position restricts to the product of the restrictions (`posOp_mul_restr`,
`mul_posOp_restr`). So a port law with letter operators `G` for the generators and `Z` for the parity on all
coordinates (`GHolds`) restricts to the port law on the live coordinates (`kHolds_live_of_gHolds`) when `G` and `Z`
keep the live coordinates and restrict to the odd generators and the parity of the bit coordinates there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped BigOperators

section Restrict

variable {n : ℕ} {d d' : Fin n → ℕ} (emb : ∀ x, Fin (d' x) → Fin (d x))

/-- **The restriction of a family of operators by position** to the embedded coordinates. -/
def restrF (F : PosFam d) : PosFam d' := fun k x t t' => F k x (emb x t) (emb x t')

/-- The operator by position of a restricted family is the restriction of the operator. -/
theorem posOp_restrF : ∀ (w : List (Fin n)) (F : PosFam d) (j j' : WordIdx d' w),
    posOp w (restrF emb F) j j' = posOp w F (embW emb w j) (embW emb w j')
  | [], F, j, j' => by rw [posOp_nil_apply, posOp_nil_apply]
  | x :: w, F, (t, j), (t', j') => by
    show restrF emb F 0 x t t' * posOp w (PosFam.shift 1 (restrF emb F)) j j' =
      F 0 x (emb x t) (emb x t') * posOp w (PosFam.shift 1 F) (embW emb w j) (embW emb w j')
    rw [show PosFam.shift 1 (restrF emb F) = restrF emb (PosFam.shift 1 F) from rfl, posOp_restrF w]
    rfl

/-- **A family sends the embedded coordinates to embedded ones**, read along the rows. -/
def ColLive (F : PosFam d) : Prop := ∀ k x t s, F k x (emb x t) s ≠ 0 → ∃ t', emb x t' = s

/-- **A family receives the embedded coordinates only from embedded ones**, read along the columns. -/
def RowLive (F : PosFam d) : Prop := ∀ k x t s, F k x s (emb x t) ≠ 0 → ∃ t', emb x t' = s

/-- Position operators of column-live families vanish off the live columns. -/
theorem posOp_colLive : ∀ (w : List (Fin n)) (F : PosFam d), ColLive emb F → ∀ (j : WordIdx d' w) (s : WordIdx d w),
    posOp w F (embW emb w j) s ≠ 0 → ∃ s', embW emb w s' = s
  | [], _, _, _, _, _ => ⟨(), Subsingleton.elim _ _⟩
  | x :: w, F, hF, (t, j), (sx, s), h => by
    have h' : F 0 x (emb x t) sx * posOp w (PosFam.shift 1 F) (embW emb w j) s ≠ 0 := h
    obtain ⟨t', ht⟩ := hF 0 x t sx (left_ne_zero_of_mul h')
    obtain ⟨s', hs⟩ := posOp_colLive w (PosFam.shift 1 F) (fun k => hF (k + 1)) j s (right_ne_zero_of_mul h')
    exact ⟨(t', s'), by rw [embW, ht, hs]⟩

/-- Position operators of row-live families vanish off the live rows. -/
theorem posOp_rowLive : ∀ (w : List (Fin n)) (F : PosFam d), RowLive emb F → ∀ (j : WordIdx d' w) (s : WordIdx d w),
    posOp w F s (embW emb w j) ≠ 0 → ∃ s', embW emb w s' = s
  | [], _, _, _, _, _ => ⟨(), Subsingleton.elim _ _⟩
  | x :: w, F, hF, (t, j), (sx, s), h => by
    have h' : F 0 x sx (emb x t) * posOp w (PosFam.shift 1 F) s (embW emb w j) ≠ 0 := h
    obtain ⟨t', ht⟩ := hF 0 x t sx (left_ne_zero_of_mul h')
    obtain ⟨s', hs⟩ := posOp_rowLive w (PosFam.shift 1 F) (fun k => hF (k + 1)) j s (right_ne_zero_of_mul h')
    exact ⟨(t', s'), by rw [embW, ht, hs]⟩

variable (hemb : ∀ x, Function.Injective (emb x))

include hemb in
/-- **An operator by position times a matrix restricts** to the product of the restrictions, when the operator sends
the embedded coordinates to embedded ones. -/
theorem posOp_mul_restr {w v : List (Fin n)} (F : PosFam d) (hF : ColLive emb F)
    (X : Matrix (WordIdx d w) (WordIdx d v) ℂ) (j : WordIdx d' w) (i : WordIdx d' v) :
    (posOp w F * X) (embW emb w j) (embW emb v i) =
      (posOp w (restrF emb F) * X.submatrix (embW emb w) (embW emb v)) j i := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, posOp_restrF]
  symm
  refine Fintype.sum_of_injective (embW emb w) (embW_injective hemb w) _ _ (fun s hs => ?_) (fun _ => rfl)
  by_contra hne
  obtain ⟨s', rfl⟩ := posOp_colLive emb w F hF j s (left_ne_zero_of_mul hne)
  exact hs ⟨s', rfl⟩

include hemb in
/-- **A matrix times an operator by position restricts** to the product of the restrictions, when the operator
receives the embedded coordinates only from embedded ones. -/
theorem mul_posOp_restr {w v : List (Fin n)} (F : PosFam d) (hF : RowLive emb F)
    (X : Matrix (WordIdx d w) (WordIdx d v) ℂ) (j : WordIdx d' w) (i : WordIdx d' v) :
    (X * posOp v F) (embW emb w j) (embW emb v i) =
      (X.submatrix (embW emb w) (embW emb v) * posOp v (restrF emb F)) j i := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, posOp_restrF]
  symm
  refine Fintype.sum_of_injective (embW emb v) (embW_injective hemb v) _ _ (fun s hs => ?_) (fun _ => rfl)
  by_contra hne
  obtain ⟨s', rfl⟩ := posOp_rowLive emb v F hF i s (right_ne_zero_of_mul hne)
  exact hs ⟨s', rfl⟩

include hemb in
/-- The restriction of a family at one position is the family of the restriction there. -/
theorem restrF_single (m : ℕ) (G : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    restrF emb (PosFam.single m G) = PosFam.single m (fun x t t' => G x (emb x t) (emb x t')) := by
  funext k x t t'
  by_cases hk : k = m
  · simp [restrF, PosFam.single, hk]
  · simp [restrF, PosFam.single, hk, Matrix.one_apply, (hemb x).eq_iff]

/-- A family at one position is column-live when its entries are. -/
theorem colLive_single (m : ℕ) (G : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (hG : ∀ x t s, G x (emb x t) s ≠ 0 → ∃ t', emb x t' = s) : ColLive emb (PosFam.single m G) := by
  intro k x t s h
  simp only [PosFam.single] at h
  split_ifs at h
  · exact hG x t s h
  · rw [Pi.one_apply, Matrix.one_apply] at h
    split_ifs at h with he
    · exact ⟨t, he⟩
    · exact absurd rfl h

/-- A family at one position is row-live when its entries are. -/
theorem rowLive_single (m : ℕ) (G : ∀ x, Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (hG : ∀ x t s, G x s (emb x t) ≠ 0 → ∃ t', emb x t' = s) : RowLive emb (PosFam.single m G) := by
  intro k x t s h
  simp only [PosFam.single] at h
  split_ifs at h
  · exact hG x t s h
  · rw [Pi.one_apply, Matrix.one_apply] at h
    split_ifs at h with he
    · exact ⟨t, he.symm⟩
    · exact absurd rfl h

end Restrict

section Laws

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {n : ℕ} (K : KronCoords n J₀)
  (G : Bool → ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ) (Z : ∀ x, Matrix (Fin (K.dim x)) (Fin (K.dim x)) ℂ)

/-- **A port law with letter operators** `G` for the generators and `Z` for the parity. -/
def GHolds {wo wi : List (Fin n)} (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) : QRel → Prop
  | .comm P Q e z m m' => posOp wo (PosFam.single m (G P)) * X =
      iPow e • (X * posOp wi (PosFam.single m' (G Q)) * (if z then posOp wi (PosFam.single m' Z) else 1))
  | .out P Q e m m' => posOp wo (PosFam.single m (G P)) * X = iPow e • (posOp wo (PosFam.single m' (G Q)) * X)
  | .inn P Q e m m' => X * posOp wi (PosFam.single m (G P)) = iPow e • (X * posOp wi (PosFam.single m' (G Q)))

variable (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]
  (C : QCoordsK (liveCoords K live)) (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (rS : Fin n → Bool)

open scoped Ribbon.Notation.em

/-- **The letter operators keep the live coordinates and restrict to the odd generators and the parity there.** -/
structure LiveGens : Prop where
  col : ∀ P x t s, G P x (em x t) s ≠ 0 → ∃ t', em x t' = s
  row : ∀ P x t s, G P x s (em x t) ≠ 0 → ∃ t', em x t' = s
  zrow : ∀ x t s, Z x s (em x t) ≠ 0 → ∃ t', em x t' = s
  gen : ∀ P x t t', G P x (em x t) (em x t') = qOp C sec rS P x t t'
  par : ∀ x t t', Z x (em x t) (em x t') = parOp C x t t'

variable {K G Z live C sec rS}

/-- Restricting the generator family at position `m` gives the family at `m` of the type Q
    generator `qOp C sec rS P`. -/
theorem LiveGens.restr_G (h : LiveGens K G Z live C sec rS) (P : Bool) (m : ℕ) :
    restrF em (PosFam.single m (G P)) = PosFam.single m (qOp C sec rS P) := by
  rw [restrF_single em (liveEmb_injective K live)]
  congr 1
  funext x t t'
  exact h.gen P x t t'

/-- Restricting the parity family at position `m` gives the family at `m` of the parity operator
    `parOp C`. -/
theorem LiveGens.restr_Z (h : LiveGens K G Z live C sec rS) (m : ℕ) :
    restrF em (PosFam.single m Z) = PosFam.single m (parOp C) := by
  rw [restrF_single em (liveEmb_injective K live)]
  congr 1
  funext x t t'
  exact h.par x t t'

set_option linter.unusedTactic false in
/-- **A port law on all coordinates restricts to the port law on the live coordinates** (Lemma 17.27, type Q) when the
letter operators keep the live coordinates and restrict to the odd generators and the parity of the bit
coordinates. -/
theorem kHolds_live_of_gHolds (h : LiveGens K G Z live C sec rS) {wo wi : List (Fin n)}
    (X : Matrix (WordIdx K.dim wo) (WordIdx K.dim wi) ℂ) (r : QRel) (hX : GHolds K G Z X r) :
    KHolds C sec rS (X.submatrix (embW em wo) (embW em wi)) r := by
  have hemb := liveEmb_injective K live
  have hc : ∀ P m, ColLive em (PosFam.single m (G P)) := fun P m => colLive_single em m _ (h.col P)
  have hr : ∀ P m, RowLive em (PosFam.single m (G P)) := fun P m => rowLive_single em m _ (h.row P)
  have hz : ∀ m, RowLive em (PosFam.single m Z) := fun m => rowLive_single em m _ h.zrow
  have hXP : ∀ Q m', (X * posOp wi (PosFam.single m' (G Q))).submatrix (embW em wo) (embW em wi) =
      (X.submatrix (embW em wo) (embW em wi) :
        Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ) *
        posOp wi (PosFam.single m' (qOp C sec rS Q)) := fun Q m' => by
    ext j' i'
    exact (mul_posOp_restr em hemb _ (hr Q m') X j' i').trans (by rw [h.restr_G Q m']; try rfl)
  have hPX : ∀ P m, (posOp wo (PosFam.single m (G P)) * X).submatrix (embW em wo) (embW em wi) =
      posOp wo (PosFam.single m (qOp C sec rS P)) *
        (X.submatrix (embW em wo) (embW em wi) :
          Matrix (WordIdx (liveCoords K live).dim wo) (WordIdx (liveCoords K live).dim wi) ℂ) := fun P m => by
    ext j' i'
    exact (posOp_mul_restr em hemb _ (hc P m) X j' i').trans (by rw [h.restr_G P m]; try rfl)
  cases r with
  | comm P Q e z m m' =>
    have hX' : posOp wo (PosFam.single m (G P)) * X =
        iPow e • (X * posOp wi (PosFam.single m' (G Q)) * (if z then posOp wi (PosFam.single m' Z) else 1)) := hX
    show posOp wo (PosFam.single m (qOp C sec rS P)) * _ =
      iPow e • (_ * posOp wi (PosFam.single m' (qOp C sec rS Q)) * zPos C wi z m')
    rw [← hPX P m, hX']
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, zPos]
      rw [← hXP Q m']
      rfl
    · simp only [↓reduceIte, zPos]
      ext j i
      simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      exact (mul_posOp_restr em hemb _ (hz m') _ j i).trans (by
        rw [h.restr_Z m']
        exact congrFun (congrFun (congrArg (fun M : Matrix (WordIdx (liveCoords K live).dim wo)
          (WordIdx (liveCoords K live).dim wi) ℂ => M * posOp wi (PosFam.single m' (parOp C))) (hXP Q m')) j) i)
  | out P Q e m m' =>
    have hX' : posOp wo (PosFam.single m (G P)) * X = iPow e • (posOp wo (PosFam.single m' (G Q)) * X) := hX
    show posOp wo (PosFam.single m (qOp C sec rS P)) * _ = iPow e • (posOp wo (PosFam.single m' (qOp C sec rS Q)) * _)
    rw [← hPX P m, ← hPX Q m', hX']
    rfl
  | inn P Q e m m' =>
    have hX' : X * posOp wi (PosFam.single m (G P)) = iPow e • (X * posOp wi (PosFam.single m' (G Q))) := hX
    show _ * posOp wi (PosFam.single m (qOp C sec rS P)) = iPow e • (_ * posOp wi (PosFam.single m' (qOp C sec rS Q)))
    rw [← hXP P m, ← hXP Q m', hX']
    rfl

end Laws

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
