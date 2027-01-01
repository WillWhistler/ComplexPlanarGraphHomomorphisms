module

public import SymPlGH.Decision.Even.Open.CornersQ

/-!
# A black face with two corners

Lemma 14.9, the black bigon (the absorption recursion on `Tr(P_i I Q_j J)` uses the corner law to pass a
corner, `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to graft at the two roots, and
`Tr(P_k Q_c) = q^{-1}` at the end; in the contraction of a degree-two vertex any straddling host visits are
pushed to the leaves; the same calculation applies if the exterior connects two boundary points to each
other), used for the black bigon, the separating bigon, the black leaf petal and the terminal petal.

A host interval is a list of fringe leaves (`Fringe`: a shore, an input word and a map from the colours of
its strand and the assignments of its word), read as the product of the leaves (`fringeProd`). Instead of
sorting the leaves by shore, they are absorbed one at a time at the two corners (`absorb`): with the two
corners adjacent, `Tr(P_k Q_j F_1 ⋯ F_m)`, a leaf of the shore R collapses at `Q_j`
(`Q_j j_R(T) = T(j) Q_j`), and a leaf of the shore L passes `Q_j` by the corner law at `Q` (its opposite
square) and collapses at `P_k` (`P_k j_L(T) = T(k) P_k`), the colour of `Q` moving by the passage of `A_R`
through the word of the leaf. At the end `Tr(P_k Q_c) = q^{-1}` (`trace_absorb`). The corners become
adjacent by moving `P` across the interval `I` with the corner law at `P` (`trace_bigon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- **A fringe leaf of a host interval**: its shore (`false` the shore L), its input word and its map from
the colours of its strand and the assignments of its word. -/
structure Fringe where
  s : Bool
  w : Word
  T : ℕ → List ℕ → ℂ

/-- The input word of a host interval. -/
def fringeWord (Fs : List Fringe) : Word := Fs.flatMap (·.w)

/-- The fringe word of `F :: Fs` is the word of `F` followed by the fringe word of `Fs`. -/
theorem fringeWord_cons (F : Fringe) (Fs : List Fringe) : fringeWord (F :: Fs) = F.w ++ fringeWord Fs := rfl

/-- The fringe word of a concatenation is the concatenation of the fringe words. -/
theorem fringeWord_append (Fs Gs : List Fringe) : fringeWord (Fs ++ Gs) = fringeWord Fs ++ fringeWord Gs := by
  simp [fringeWord, List.flatMap_append]

variable (H) in
/-- **The host product of a host interval** at an assignment of its input word. -/
def fringeProd : List Fringe → List ℕ → Matrix (Fin n) (Fin n) ℂ
  | [], _ => 1
  | F :: Fs, z => jLeaf H F.s (fun x => F.T x (z.take F.w.length)) * fringeProd Fs (z.drop F.w.length)

variable (n) in
/-- **The absorption of a host interval at two adjacent corners**: `Tr(P_k Q_j F_1 ⋯ F_m) = q^{-1} ·
absorb`. A leaf of the shore R collapses at the colour `j` of `Q`; a leaf of the shore L is read at the colour
`k` of `P`, the colour of `Q` moving by the passage of `A_R` through its word. -/
def absorb (dim : ℕ → ℕ) (hR : Blocks ℂ) : List Fringe → ℕ → ℕ → List ℕ → ℂ
  | [], _, _, _ => 1
  | F :: Fs, k, j, z =>
      if F.s then F.T j (z.take F.w.length) * absorb dim hR Fs k j (z.drop F.w.length)
      else ∑ c : Fin n, sumOver dim F.w (fun z' => wordBlock n hR F.w c.val j z' (z.take F.w.length) * F.T k z') *
        absorb dim hR Fs k c.val (z.drop F.w.length)

/-- The leaves of a host interval of the shore L have their opposite squares. -/
def LeavesOppL (dim : ℕ → ℕ) (hR : Blocks ℂ) (Fs : List Fringe) : Prop :=
  ∀ F ∈ Fs, F.s = false → OppSquareL n H dim hR F.w F.T

variable (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH hn in
/-- The trace of the product of the projections `P_k` and `Q_j` is `1/n`. -/
theorem trace_Pc_Qc (k j : Fin n) : Matrix.trace (Pc k * Qc H j) = (n : ℂ)⁻¹ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, checkerboardRowProjection_apply,
    checkerboardColumnProjection_apply, Fintype.card_fin]
  have inner : ∀ a : Fin n, ∑ c : Fin n, (if a = k ∧ c = k then (1 : ℂ) else 0) * ((n : ℂ)⁻¹ * (H c j * star (H a j))) =
      if a = k then (n : ℂ)⁻¹ * (H k j * star (H k j)) else 0 := by
    intro a
    rw [Finset.sum_eq_single k (fun c _ hc => by simp [hc]) (by simp)]
    by_cases h : a = k
    · subst h; simp
    · simp [h]
  simp only [inner]
  rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
  simp only [ite_true, had_unit hH, mul_one]

/-- The trace of a sum over assignments is the sum of the traces. -/
theorem trace_sumOver (dim : ℕ → ℕ) :
    ∀ (w : Word) (F : List ℕ → Matrix (Fin n) (Fin n) ℂ),
      Matrix.trace (sumOver dim w F) = sumOver dim w (fun l => Matrix.trace (F l))
  | [], F => rfl
  | a :: w, F => by
      simp only [sumOver]
      rw [Matrix.trace_sum]
      exact Finset.sum_congr rfl fun i _ => trace_sumOver dim w _

include hH hn in
/-- **The absorption of a host interval at two adjacent corners** (Lemma 14.9, the black bigon):
`Tr(P_k Q_j F_1 ⋯ F_m) = q^{-1} · absorb`. -/
theorem trace_absorb {dim : ℕ → ℕ} {hR : Blocks ℂ} :
    ∀ (Fs : List Fringe), LeavesOppL (H := H) dim hR Fs → ∀ (k j : Fin n) (z : List ℕ),
      Valid dim (fringeWord Fs) z →
        Matrix.trace (Pc k * Qc H j * fringeProd H Fs z) = (n : ℂ)⁻¹ * absorb n dim hR Fs k.val j.val z
  | [], _, k, j, z, _ => by
      simp only [fringeProd, absorb, mul_one]
      exact trace_Pc_Qc hH hn k j
  | F :: Fs, hFs, k, j, z, hz => by
      rw [fringeWord_cons] at hz
      obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hz
      have l₁ : z₁.length = F.w.length := h₁.length
      have e₁ : (z₁ ++ z₂).take F.w.length = z₁ := by rw [← l₁]; exact List.take_left' rfl
      have e₂ : (z₁ ++ z₂).drop F.w.length = z₂ := by rw [← l₁]; exact List.drop_left' rfl
      have rest : LeavesOppL (H := H) dim hR Fs := fun G hG => hFs G (List.mem_cons_of_mem F hG)
      simp only [fringeProd, absorb, e₁, e₂]
      cases hs : F.s with
      | true =>
          simp only [ite_true]
          rw [← Matrix.mul_assoc, Matrix.mul_assoc (Pc k), Qc_mul_jLeaf_true hH hn, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.trace_smul, trace_absorb Fs rest k j z₂ h₂, smul_eq_mul]
          ring
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          have law := cornerLawQ_opp hH hn (hFs F List.mem_cons_self hs)
          have step : Pc k * Qc H j * (jLeaf H false (fun x => F.T x z₁) * fringeProd H Fs z₂) =
              ∑ c : Fin n, sumOver dim F.w (fun z' => (wordBlock n hR F.w c.val j.val z' z₁ * F.T k.val z') •
                (Pc k * Qc H c * fringeProd H Fs z₂)) := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc (Pc k), law j z₁ h₁, Matrix.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← mat_mul_sumOver, ← sumOver_mul_mat]
            refine sumOver_congr' dim F.w fun z' _ => ?_
            rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Pc_mul_jLeaf_false, Matrix.smul_mul,
              Matrix.smul_mul, smul_smul]
          first | rw [step, Matrix.trace_sum, Finset.mul_sum] | (rw [step]; dsimp only; rw [Matrix.trace_sum, Finset.mul_sum])
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [trace_sumOver]
          simp only [Matrix.trace_smul, smul_eq_mul, trace_absorb Fs rest k c z₂ h₂]
          rw [sumOver_mul_right']
          ring

/-- The fringe product of an append is the product of the fringe products. -/
theorem fringeProd_append (H : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (Fs Gs : List Fringe) (z₁ z₂ : List ℕ), z₁.length = (fringeWord Fs).length →
      fringeProd H (Fs ++ Gs) (z₁ ++ z₂) = fringeProd H Fs z₁ * fringeProd H Gs z₂
  | [], Gs, z₁, z₂, h => by
      have : z₁ = [] := List.eq_nil_of_length_eq_zero (by simpa [fringeWord] using h)
      subst this
      simp [fringeProd]
  | F :: Fs, Gs, z₁, z₂, h => by
      rw [fringeWord_cons, List.length_append] at h
      have e₁ : (z₁ ++ z₂).take F.w.length = z₁.take F.w.length := by
        rw [List.take_append_of_le_length (by omega)]
      have e₂ : (z₁ ++ z₂).drop F.w.length = z₁.drop F.w.length ++ z₂ := by
        rw [List.drop_append_of_le_length (by omega)]
      simp only [List.cons_append, fringeProd, e₁, e₂]
      rw [fringeProd_append H Fs Gs (z₁.drop F.w.length) z₂ (by simp; omega), Matrix.mul_assoc]

/-- The leaves of a host interval pass the corner `P`: own leaves of the shore L by their own squares,
opposite leaves of the shore R by their opposite squares. -/
def LeavesPassP (dim : ℕ → ℕ) (hL : Blocks ℂ) (Fs : List Fringe) : Prop :=
  ∀ F ∈ Fs, if F.s then OppSquareR n H dim hL F.w F.T else OwnSquare n dim hL F.w F.T

/-- The leaves of a host interval pass the corner `Q`: own leaves of the shore R by their own squares,
opposite leaves of the shore L by their opposite squares. -/
def LeavesPassQ (dim : ℕ → ℕ) (hR : Blocks ℂ) (Fs : List Fringe) : Prop :=
  ∀ F ∈ Fs, if F.s then OwnSquare n dim hR F.w F.T else OppSquareL n H dim hR F.w F.T

include hH hn in
/-- **A host interval of fringe leaves passes the corner `P`** (Lemma 14.7). -/
theorem cornerLawP_fringeProd {dim : ℕ → ℕ} {hL : Blocks ℂ} :
    ∀ (Fs : List Fringe), LeavesPassP (H := H) dim hL Fs → CornerLawP n dim hL (fringeWord Fs) (fringeProd H Fs)
  | [], _ => by
      have : fringeProd H [] = fun _ => 1 := funext fun _ => rfl
      rw [this]
      exact cornerLawP_one dim hL
  | F :: Fs, hF => by
      have rest := cornerLawP_fringeProd Fs fun G hG => hF G (List.mem_cons_of_mem F hG)
      have leaf : CornerLawP n dim hL F.w (fun z => jLeaf H F.s (fun x => F.T x z)) := by
        have h0 := hF F List.mem_cons_self
        rcases hs : F.s with _ | _
        · have h1 : OwnSquare n dim hL F.w F.T := by simpa only [hs, Bool.false_eq_true, ite_false] using h0
          exact cornerLawP_own H h1
        · have h1 : OppSquareR n H dim hL F.w F.T := by simpa only [hs, ite_true] using h0
          exact cornerLawP_opp H hH hn h1
      have e : fringeProd H (F :: Fs) =
          fun z => jLeaf H F.s (fun x => F.T x (z.take F.w.length)) * fringeProd H Fs (z.drop F.w.length) :=
        funext fun _ => rfl
      rw [e, fringeWord_cons]
      exact cornerLawP_mul (F := fun z => jLeaf H F.s (fun x => F.T x z)) (G := fringeProd H Fs) leaf rest

include hH hn in
/-- **A host interval of fringe leaves passes the corner `Q`** (Lemma 14.7, the exchanged case). -/
theorem cornerLawQ_fringeProd {dim : ℕ → ℕ} {hR : Blocks ℂ} :
    ∀ (Fs : List Fringe), LeavesPassQ (H := H) dim hR Fs → CornerLawQ n H dim hR (fringeWord Fs) (fringeProd H Fs)
  | [], _ => by
      have : fringeProd H [] = fun _ => 1 := funext fun _ => rfl
      rw [this]
      exact cornerLawQ_one hH hn dim hR
  | F :: Fs, hF => by
      have rest := cornerLawQ_fringeProd Fs fun G hG => hF G (List.mem_cons_of_mem F hG)
      have leaf : CornerLawQ n H dim hR F.w (fun z => jLeaf H F.s (fun x => F.T x z)) := by
        have h0 := hF F List.mem_cons_self
        rcases hs : F.s with _ | _
        · have h1 : OppSquareL n H dim hR F.w F.T := by simpa only [hs, Bool.false_eq_true, ite_false] using h0
          exact cornerLawQ_opp hH hn h1
        · have h1 : OwnSquare n dim hR F.w F.T := by simpa only [hs, ite_true] using h0
          exact cornerLawQ_own hH hn h1
      have e : fringeProd H (F :: Fs) =
          fun z => jLeaf H F.s (fun x => F.T x (z.take F.w.length)) * fringeProd H Fs (z.drop F.w.length) :=
        funext fun _ => rfl
      rw [e, fringeWord_cons]
      exact cornerLawQ_mul (F := fun z => jLeaf H F.s (fun x => F.T x z)) (G := fringeProd H Fs) leaf rest

include hH hn in
/-- **A black face with two corners** (Lemma 14.9, the black bigon): with the corner `P_i` before the
interval `I` and the corner `Q_j` before the interval `J`, `Tr(P_i I Q_j J)` is `q^{-1}` times the sum over
the colour `k` that `P` takes after passing `I` (the passage of `A_L` through the word of `I`) of the
absorption of `J I` at the adjacent corners `P_k Q_j`. -/
theorem trace_bigon {dim : ℕ → ℕ} {hL hR : Blocks ℂ} (I J : List Fringe) (hI : LeavesPassP (H := H) dim hL I)
    (hJI : LeavesOppL (H := H) dim hR (J ++ I)) (i j : Fin n) (zI zJ : List ℕ)
    (vI : Valid dim (fringeWord I) zI) (vJ : Valid dim (fringeWord J) zJ) :
    Matrix.trace (Pc i * fringeProd H I zI * Qc H j * fringeProd H J zJ) =
      (n : ℂ)⁻¹ * ∑ k : Fin n, sumOver dim (fringeWord I) (fun z' =>
        wordBlock n hL (fringeWord I) k.val i.val z' zI * absorb n dim hR (J ++ I) k.val j.val (zJ ++ z')) := by
  rw [cornerLawP_fringeProd hH hn I hI i zI vI, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumOver_mul_mat, ← sumOver_mul_mat, trace_sumOver, ← sumOver_mul_left]
  refine sumOver_congr dim _ fun z' vz' => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have cyc : Matrix.trace (fringeProd H I z' * Pc k * Qc H j * fringeProd H J zJ) =
      Matrix.trace (Pc k * Qc H j * fringeProd H (J ++ I) (zJ ++ z')) := by
    rw [fringeProd_append H J I zJ z' vJ.length, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have vJI : Valid dim (fringeWord (J ++ I)) (zJ ++ z') := by
    rw [fringeWord_append]; exact valid_append_iff.mpr ⟨zJ, z', rfl, vJ, vz'⟩
  rw [cyc, trace_absorb hH hn (J ++ I) hJI k j (zJ ++ z') vJI]
  ring

end SymPlGH.Decision.Even.Open
