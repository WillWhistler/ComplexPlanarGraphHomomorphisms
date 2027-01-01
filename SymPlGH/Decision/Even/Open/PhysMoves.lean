module

public import SymPlGH.Decision.Even.Open.BlackFace

/-!
# The value identities of the physical moves

Lemmas 14.8 and 14.9: the moves M2, BB, BO and the black leaf petal change
only the host word of one black face and the root trees at its corners. Their value identities, read on a host
word:

* `trace_M2_P`, `trace_M2_Q` (**M2**: by the corner law, `P_i F P_j` keeps a single copy of `F` beside the retained
  `P_j`, after a passage from `i` to `j` on all of its input): between two corners of one shore the interval `F` moves
  out of the sandwich, and the colour of the first corner enters a passage through the word of `F` (`sum_trace_M2_P`:
  summed against the root value of the first corner, it is a strip on that root).
* `trace_jLeaf` (read from its host, the single corner of an unmarked vertex of degree two is a fringe,
  grafts included): a corner summed against the root value of its vertex is a leaf `j_s`.
* `absorb_split`, `trace_bigon_grafts` (**the black bigon, the separating bigon and the black leaf petal**,
  Lemma 14.9: the absorption recursion on `Tr(P_i I Q_j J)` uses the corner law to pass a corner,
  `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to graft at the two roots, and `Tr(P_k Q_c) = q^{-1}` at
  the end; the host is deleted and the scalar kept): the absorption of a host interval at two adjacent corners
  is a contraction of a graft at the corner `P` (`xGraft`: the leaves of the shore `L`, read at the colour of
  `P`) with a graft at the corner `Q` (`yGraft`: the leaves of the shore `R`, read at the moving colour of
  `Q`, and the passage of `A_R` through the word of every leaf of the shore `L`), over the words of the leaves
  of the shore `L`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-! ### M2 -/

section M2

variable (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

/-- The trace of `A` times a weighted sum over assignments times `B` is the weighted sum of the
    traces. -/
theorem trace_smul_sumOver (dim : ℕ → ℕ) (w : Word) (c : List ℕ → ℂ) (M : List ℕ → Matrix (Fin n) (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * sumOver dim w (fun y => c y • M y) * B) =
      sumOver dim w (fun y => c y * Matrix.trace (A * M y * B)) := by
  rw [← mat_mul_sumOver, ← sumOver_mul_mat, trace_sumOver]
  refine sumOver_congr dim w fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

include hH hn in
/-- **M2 at two corners `P`**: `Tr(A P_i F(y) P_j B) = Σ_{y'} h^Y_{j i}(y', y) Tr(A F(y') P_j B)`. -/
theorem trace_M2_P {dim : ℕ → ℕ} {hL : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawP n dim hL w F) (A B : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (y : List ℕ)
    (hy : Valid dim w y) :
    Matrix.trace (A * Pc i * F y * Pc j * B) =
      sumOver dim w (fun y' => wordBlock n hL w j.val i.val y' y * Matrix.trace (A * F y' * Pc j * B)) := by
  have e : A * Pc i * F y * Pc j * B = A * (Pc i * F y * Pc j) * B := by simp only [Matrix.mul_assoc]
  rw [e, cornerLawP_sandwich hF i j y hy, trace_smul_sumOver]
  refine sumOver_congr dim w fun y' _ => ?_
  simp only [Matrix.mul_assoc]

include hH hn in
/-- **M2 at two corners `Q`** (the mirror). -/
theorem trace_M2_Q {dim : ℕ → ℕ} {hR : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawQ n H dim hR w F) (A B : Matrix (Fin n) (Fin n) ℂ) (y c : Fin n) (z : List ℕ)
    (hz : Valid dim w z) :
    Matrix.trace (A * Qc H y * F z * Qc H c * B) =
      sumOver dim w (fun z' => wordBlock n hR w c.val y.val z' z * Matrix.trace (A * F z' * Qc H c * B)) := by
  have e : A * Qc H y * F z * Qc H c * B = A * (Qc H y * F z * Qc H c) * B := by simp only [Matrix.mul_assoc]
  rw [e, cornerLawQ_sandwich hH hn hF y c z hz, trace_smul_sumOver]
  refine sumOver_congr dim w fun z' _ => ?_
  simp only [Matrix.mul_assoc]

include hH hn in
/-- **M2 summed against the root value `α` of the first corner**: the root value becomes a strip through the
word of the interval, read at the colour `j` of the retained corner. -/
theorem sum_trace_M2_P {dim : ℕ → ℕ} {hL : Blocks ℂ} {w : Word} {F : List ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hF : CornerLawP n dim hL w F) (A B : Matrix (Fin n) (Fin n) ℂ) (α : ℕ → ℂ) (j : Fin n) (y : List ℕ)
    (hy : Valid dim w y) :
    ∑ i : Fin n, α i.val * Matrix.trace (A * Pc i * F y * Pc j * B) =
      sumOver dim w (fun y' => (∑ i : Fin n, α i.val * wordBlock n hL w j.val i.val y' y) *
        Matrix.trace (A * F y' * Pc j * B)) := by
  simp only [trace_M2_P hH hn hF A B _ j y hy, ← sumOver_mul_left]
  rw [← sumOver_fin_sum]
  refine sumOver_congr dim w fun y' _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **A corner summed against the root value of its vertex is a leaf**: `Σ_x T(x) Tr(A Proj_s(x) B) =
Tr(A j_s(T) B)`. -/
theorem trace_jLeaf (s : Bool) (T : ℕ → ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ x : Fin n, T x.val * Matrix.trace (A * corner H s x * B) = Matrix.trace (A * jLeaf H s T * B) := by
  simp only [jLeaf, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

end M2

/-! ### BB, BO and the black leaf petal -/

section Bigon

variable (n) in
/-- The input word of the leaves of the shore `L` of a host interval. -/
def lWord : List Fringe → Word
  | [] => []
  | F :: Fs => if F.s then lWord Fs else F.w ++ lWord Fs

/-- **The graft at the corner `P`**: the COPY product of the leaves of the shore `L`, read at the colour `k`, at an
assignment of their words. -/
def xGraft : List Fringe → ℕ → List ℕ → ℂ
  | [], _, _ => 1
  | F :: Fs, k, zL => if F.s then xGraft Fs k zL
      else F.T k (zL.take F.w.length) * xGraft Fs k (zL.drop F.w.length)

variable (n) in
/-- **The graft at the corner `Q`**: the leaves of the shore `R`, read at the moving colour of `Q`, and the
passage of `A_R` through the word of every leaf of the shore `L`, from its input `z` to its leaf side `zL`. -/
def yGraft (dim : ℕ → ℕ) (hR : Blocks ℂ) : List Fringe → ℕ → List ℕ → List ℕ → ℂ
  | [], _, _, _ => 1
  | F :: Fs, j, z, zL => if F.s then F.T j (z.take F.w.length) * yGraft dim hR Fs j (z.drop F.w.length) zL
      else ∑ c : Fin n, wordBlock n hR F.w c.val j (zL.take F.w.length) (z.take F.w.length) *
        yGraft dim hR Fs c.val (z.drop F.w.length) (zL.drop F.w.length)

/-- **The absorption splits into the two grafts** joined along the words of the leaves of the shore `L`. -/
theorem absorb_split (dim : ℕ → ℕ) (hR : Blocks ℂ) :
    ∀ (Fs : List Fringe) (k j : ℕ) (z : List ℕ), Valid dim (fringeWord Fs) z →
      absorb n dim hR Fs k j z = sumOver dim (lWord Fs) (fun zL => xGraft Fs k zL * yGraft n dim hR Fs j z zL)
  | [], k, j, z, hz => by
      cases hz
      simp [absorb, lWord, xGraft, yGraft, sumOver]
  | F :: Fs, k, j, z, hz => by
      rw [fringeWord_cons] at hz
      obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hz
      have l₁ : z₁.length = F.w.length := h₁.length
      have e₁ : (z₁ ++ z₂).take F.w.length = z₁ := by rw [← l₁]; exact List.take_left' rfl
      have e₂ : (z₁ ++ z₂).drop F.w.length = z₂ := by rw [← l₁]; exact List.drop_left' rfl
      cases hs : F.s with
      | true =>
          simp only [absorb, lWord, xGraft, yGraft, hs, ite_true, e₁, e₂]
          rw [absorb_split dim hR Fs k j z₂ h₂, ← sumOver_mul_left]
          exact sumOver_congr dim _ fun zL _ => by ring
      | false =>
          simp only [absorb, lWord, xGraft, yGraft, hs, Bool.false_eq_true, ite_false, e₁, e₂]
          rw [sumOver_append_words]
          have lhs : (∑ c : Fin n, (sumOver dim F.w fun z' => wordBlock n hR F.w c.val j z' z₁ * F.T k z') *
              absorb n dim hR Fs k c.val z₂) =
              sumOver dim F.w (fun z' => ∑ c : Fin n, wordBlock n hR F.w c.val j z' z₁ * F.T k z' *
                absorb n dim hR Fs k c.val z₂) := by
            rw [sumOver_fin_sum]
            exact Finset.sum_congr rfl fun c _ => (sumOver_mul_right' dim F.w _ _).symm
          rw [lhs]
          simp only [absorb_split dim hR Fs k _ z₂ h₂]
          refine sumOver_congr dim F.w fun z' hz' => ?_
          have lz' : z'.length = F.w.length := hz'.length
          have f₁ : ∀ zL : List ℕ, (z' ++ zL).take F.w.length = z' := fun zL => by
            rw [← lz']; exact List.take_left' rfl
          have f₂ : ∀ zL : List ℕ, (z' ++ zL).drop F.w.length = zL := fun zL => by
            rw [← lz']; exact List.drop_left' rfl
          simp only [f₁, f₂]
          rw [Finset.sum_congr rfl fun c _ => (sumOver_mul_left dim (lWord Fs) _ _).symm, ← sumOver_fin_sum]
          refine sumOver_congr dim (lWord Fs) fun zL _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring

variable (hH : H.IsHadamard) (hn : (n : ℂ) ≠ 0)

include hH hn in
/-- **A black face with two corners, in graft form** (Lemma 14.9: the absorption recursion on
`Tr(P_i I Q_j J)` uses the corner law to pass a corner, `P_k j_L(f) = f_k P_k` and `Q_j j_R(g) = g_j Q_j` to
graft at the two roots, and `Tr(P_k Q_c) = q^{-1}` at the end): `Tr(P_i I Q_j J)` is `q^{-1}` times the contraction of
the strip of `A_L` through the word of `I` on the corner `P` and the graft `xGraft` of the leaves of the shore
`L` of `J I` with the graft `yGraft` at the corner `Q`. -/
theorem trace_bigon_grafts {dim : ℕ → ℕ} {hL hR : Blocks ℂ} (I J : List Fringe)
    (hI : LeavesPassP (H := H) dim hL I) (hJI : LeavesOppL (H := H) dim hR (J ++ I)) (i j : Fin n)
    (zI zJ : List ℕ) (vI : Valid dim (fringeWord I) zI) (vJ : Valid dim (fringeWord J) zJ) :
    Matrix.trace (Pc i * fringeProd H I zI * Qc H j * fringeProd H J zJ) =
      (n : ℂ)⁻¹ * ∑ k : Fin n, sumOver dim (fringeWord I) (fun z' =>
        wordBlock n hL (fringeWord I) k.val i.val z' zI *
          sumOver dim (lWord (J ++ I)) (fun zL =>
            xGraft (J ++ I) k.val zL * yGraft n dim hR (J ++ I) j.val (zJ ++ z') zL)) := by
  rw [trace_bigon hH hn I J hI hJI i j zI zJ vI vJ]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun k _ => sumOver_congr dim _ fun z' vz' => ?_
  have vJI : Valid dim (fringeWord (J ++ I)) (zJ ++ z') := by
    rw [fringeWord_append]; exact valid_append_iff.mpr ⟨zJ, z', rfl, vJ, vz'⟩
  rw [absorb_split dim hR (J ++ I) k.val j.val (zJ ++ z') vJI]

end Bigon

end SymPlGH.Decision.Even.Open
