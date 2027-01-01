module

public import SymPlGH.Evaluation.Odd.Overlap.Labelled.SiteCode
public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Record.DiagWordAlgebra

/-!
# The code of a block and its controlled weights

See Section 15.

Give every site type `t` lines `u_t(a)`, homogeneous unitaries, pairwise trace orthogonal, with an
actual code `Q_t`. On the doubled word `t₁ t₁ t₂ t₂ …` of a word of sites the tensors of the
normalised line vectors `Ŵ_g = ŵ_{g₁} ⊗ ŵ_{g₂} ⊗ …` are orthonormal (`bW_orth`) and even
(`bW_even`). The copies of the site codes, followed by the graded moves that bring the second
copies to the right, form the copy of the block code `Δ Ŵ_g = Ŵ_g ⊗ Ŵ_g` (`bΔ_eq`, `bΔ_mem`); a
leg is moved past an even vector without sign (`moveLeft_adj_vkron`). For an actual vector `V`
of the doubled word, `(V^* ⊗ 1) Δ = ∑_g ⟨V, Ŵ_g⟩ |Ŵ_g⟩⟨Ŵ_g|`, and (R1) applied to its product
with its adjoint gives `|⟨V, Ŵ_g⟩|` one value at every `g` where it is nonzero (`block_r1`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix Moves
open PlanarCounting.Statement (ExactFieldPresentation)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

variable {S : SiteAlphabet}

/-! ## Moving a letter past an even vector -/

/-- A vector of a word is homogeneous of parity `f`. -/
def IsHomW {X : List (Fin S.types)} (f : ZMod 2) (A : WordSiteIdx S X → ℂ) : Prop :=
  ∀ z, A z ≠ 0 → wordParity S z = f

/-- The Kronecker product of word vectors is associative when the first word has two letters. -/
theorem vkron_two_assoc {t t' : Fin S.types} {X Y : List (Fin S.types)}
    (a : WordSiteIdx S [t, t'] → ℂ) (b : WordSiteIdx S X → ℂ) (c : WordSiteIdx S Y → ℂ) :
    vkron (X := t :: t' :: X) (X' := Y) (vkron (X := [t, t']) (X' := X) a b) c =
      vkron (X := [t, t']) (X' := X ++ Y) a (vkron b c) := by
  funext z
  simp only [vkron]
  rw [mul_assoc]
  rfl

/-- The vector Kronecker product associates over `t :: X ++ Y`. -/
theorem vkron_cons_assoc {t : Fin S.types} {X Y : List (Fin S.types)} (a : WordSiteIdx S [t] → ℂ)
    (b : WordSiteIdx S X → ℂ) (c : WordSiteIdx S Y → ℂ) :
    vkron (X := t :: X) (X' := Y) (vkron (X := [t]) (X' := X) a b) c =
      vkron (X := [t]) (X' := X ++ Y) a (vkron b c) := by
  funext z
  simp only [vkron]
  rw [mul_assoc]
  rfl

/-- The Kronecker product with a vector on the empty word on the left is scalar multiplication. -/
theorem vkron_nil_left {X : List (Fin S.types)} (c : WordSiteIdx S [] → ℂ)
    (b : WordSiteIdx S X → ℂ) : vkron (X := []) (X' := X) c b = c () • b := by
  funext z
  rfl

/-- The sign of an element of `ZMod 2` is real. -/
alias sgn_star := SymPlGH.Evaluation.Odd.Record.star_sgn_eq_sgn

/-- **Moving a letter right past a homogeneous vector**: the adjoint of `moveLeft` on
`y ⊗ A ⊗ B` is `(-1)^{|y||A|} A ⊗ y ⊗ B`. -/
theorem moveLeft_adj_vkron (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    {e f : ZMod 2} (y : WordSiteIdx S [t] → ℂ) (A : WordSiteIdx S U → ℂ)
    (B : WordSiteIdx S W → ℂ) (hy : IsHomV e y) (hA : IsHomW f A) :
    (moveLeft U t W : SiteMatrix ℂ S _ _)ᴴ *ᵥ vkron (X := [t]) (X' := U ++ W) y (vkron A B) =
      Algebra.Super.sgn (e * f) • vkron (X := U) (X' := t :: W) A (vkron (X := [t]) (X' := W) y B) := by
  funext x
  simp only [mulVec, dotProduct, conjTranspose_apply, moveLeft, signedPerm, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (moveIdx U t W x)]
  · rw [if_true_of' rfl, sgn_star, moveExp_eq, moveIdx_eq]
    simp only [vkron]
    set z := siteAppendEquiv S U (t :: W) x
    have e1 : siteAppendEquiv S [t] (U ++ W) (z.2.1, (siteAppendEquiv S U W).symm (z.1, z.2.2)) =
        ((z.2.1, ()), (siteAppendEquiv S U W).symm (z.1, z.2.2)) := rfl
    have e2 : siteAppendEquiv S [t] W z.2 = ((z.2.1, ()), z.2.2) := rfl
    rw [e1, e2]
    simp only [Equiv.apply_symm_apply]
    by_cases h1 : y ((siteAppendEquiv S U (t :: W) x).2.1, ()) = 0
    · rw [h1]; ring
    by_cases h2 : A (siteAppendEquiv S U (t :: W) x).1 = 0
    · rw [h2]; ring
    rw [hy _ h1, hA _ h2, sgn_eq_super]
    ring
  · intro z _ hz
    rw [if_false_of' hz, star_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The two moves `t t D D' → D t t D'` carrying a pair of letters past `D`. -/
def movePair (t : Fin S.types) (D : List (Fin S.types)) :
    SiteMatrix ℂ S (t :: t :: (D ++ D)) (D ++ t :: t :: D) :=
  mulW (B := WordSiteIdx S (t :: (D ++ t :: D)))
    (moveLeft D t (t :: D) : SiteMatrix ℂ S _ _)ᴴ
    (siteKron (1 : SiteMatrix ℂ S [t] [t]) (moveLeft D t D : SiteMatrix ℂ S _ _)ᴴ)

/-- Moving a pair of letters past `D` acts on Kronecker products of homogeneous vectors of equal
    parity, with `A` even, by reordering the factors. -/
theorem movePair_vkron (t : Fin S.types) (D : List (Fin S.types)) {e : ZMod 2}
    (x₃ x₄ : WordSiteIdx S [t] → ℂ) (hx₃ : IsHomV e x₃) (hx₄ : IsHomV e x₄)
    (A B : WordSiteIdx S D → ℂ) (hA : IsHomW 0 A) :
    movePair t D *ᵥ vkron (X := [t]) (X' := t :: (D ++ D)) x₃
        (vkron (X := [t]) (X' := D ++ D) x₄ (vkron A B)) =
      vkron (X := D) (X' := t :: t :: D) A
        (vkron (X := [t]) (X' := t :: D) x₃ (vkron (X := [t]) (X' := D) x₄ B)) := by
  rw [movePair, mulW, ← mulVec_mulVec, siteKron_mulVec_vkron, one_mulVec,
    moveLeft_adj_vkron D t D x₄ A B hx₄ hA, mul_zero, Algebra.Super.sgn_zero, one_smul,
    moveLeft_adj_vkron D t (t :: D) x₃ A _ hx₃ hA, mul_zero, Algebra.Super.sgn_zero, one_smul]

/-- `M (x y*) = (M x) y*`. -/
theorem mul_vecMulVec' {m k l : Type} [Fintype k] (M : Matrix m k ℂ) (x : k → ℂ) (y : l → ℂ) :
    M * vecMulVec x y = vecMulVec (M *ᵥ x) y := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ => ?_
  ring

/-! ## The block -/

variable (d : Fin S.types → ℕ) (u : ∀ t, Fin (d t) → SiteMat S t)

/-- The positions of the lines of a word of sites. -/
@[reducible] def bIdx : List (Fin S.types) → Type
  | [] => Unit
  | t :: w => Fin (d t) × bIdx w

/-- The block index set of every word is finite. -/
@[instance_reducible]
def bIdxFintype : ∀ w, Fintype (bIdx d w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w => @instFintypeProd _ _ _ (bIdxFintype w)

/-- The block index set of every word has decidable equality. -/
@[instance_reducible]
def bIdxDecEq : ∀ w, DecidableEq (bIdx d w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => @instDecidableEqProd _ _ _ (bIdxDecEq w)

instance (w : List (Fin S.types)) : Fintype (bIdx d w) := bIdxFintype d w

instance (w : List (Fin S.types)) : DecidableEq (bIdx d w) := bIdxDecEq d w

/-- The normalised line vector of the block at the positions `g`, on the doubled word. -/
def bW : ∀ (w : List (Fin S.types)), bIdx d w → WordSiteIdx S (dbl w) → ℂ
  | [], _ => fun _ => 1
  | t :: w, g => vkron (X := [t, t]) (X' := dbl w) (wv (u t) g.1) (bW w g.2)

/-- The properties of the lines of a site type used for the block. -/
structure GoodLines {L : ExactFieldPresentation} {conj : L.K →+* L.K}
    (C : ActualCollection L S conj) (deg : ∀ t, Fin (d t) → ZMod 2) (t : Fin S.types) : Prop where
  ne : Nonempty (Fin (S.spin t))
  unitary : ∀ a, (u t a)ᴴ * u t a = 1
  orth : ∀ a b, a ≠ b → trace ((u t a)ᴴ * u t b) = 0
  hom : ∀ a, Algebra.Super.IsHom (sitePar S t) (deg t a) (u t a)
  code : codeProj (u t) ∈ CActual C [t, t] [t, t]

variable {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj)
  (deg : ∀ t, Fin (d t) → ZMod 2)

/-- The lines of a good family are nonzero. -/
theorem GoodLines.ne_zero {t : Fin S.types} (h : GoodLines d u C deg t) (a : Fin (d t)) :
    u t a ≠ 0 := by
  intro h0
  have hu := h.unitary a
  rw [h0, Matrix.mul_zero] at hu
  obtain ⟨i⟩ := h.ne
  have := congrFun (congrFun hu i) i
  simp at this

/-- For good lines, each squared norm equals the code normalisation `nC t`. -/
theorem GoodLines.sq_eq {t : Fin S.types} (h : GoodLines d u C deg t) (a : Fin (d t)) :
    sq (u t) a = nC t := by
  rw [sq, h.unitary a, trace_one]

/-- The normalised line vector is `n⁻¹ (u ⊗ u^*)`. -/
theorem GoodLines.wv_eq {t : Fin S.types} (h : GoodLines d u C deg t) (a : Fin (d t)) :
    wv (u t) a = (nC t)⁻¹ • vkron (X := [t]) (X' := [t]) (vecOf (u t a)) (vecOf (u t a)ᴴ) := by
  rw [wv, h.sq_eq, lineVec_eq]

/-- For good lines, each line vector is even. -/
theorem GoodLines.wv_even {t : Fin S.types} (h : GoodLines d u C deg t) (a : Fin (d t)) :
    IsHomW 0 (wv (u t) a) := by
  intro z hz
  rw [h.wv_eq] at hz
  simp only [Pi.smul_apply, smul_eq_mul, vkron] at hz
  have h1 := h.hom a z.1.1 z.1.2 (left_ne_zero_of_mul (right_ne_zero_of_mul hz))
  have h2 := (h.hom a).conjTranspose z.2.1.1 z.2.1.2
    (right_ne_zero_of_mul (right_ne_zero_of_mul hz))
  change siteParity S z.1 + (siteParity S z.2.1 + 0) = 0
  change siteParity S z.1 = deg t a at h1
  change siteParity S z.2.1 = deg t a at h2
  rw [add_zero, h1, h2, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- When every letter of `w` has good lines, every block word vector is even. -/
theorem bW_even : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g : bIdx d w, IsHomW 0 (bW d u w g)
  | [], _, _ => fun _ _ => rfl
  | t :: w, hw, g => by
    intro z hz
    simp only [bW, vkron] at hz
    have h1 := (hw t List.mem_cons_self).wv_even d u C deg g.1 _ (left_ne_zero_of_mul hz)
    have h2 := bW_even w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 _
      (right_ne_zero_of_mul hz)
    change siteParity S z.1 + (siteParity S z.2.1 + wordParity S z.2.2) = 0
    change siteParity S z.1 + (siteParity S z.2.1 + 0) = 0 at h1
    have h2' : wordParity S z.2.2 = 0 := h2
    rw [h2']
    exact h1

/-- The block vectors of a word of good lines are orthonormal. -/
theorem bW_orth : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    ∀ g h : bIdx d w, star (bW d u w g) ⬝ᵥ bW d u w h = if g = h then 1 else 0
  | [], _, _, _ => by
    simp [bW, dotProduct]
  | t :: w, hw, g, h => by
    have ht := hw t List.mem_cons_self
    have ih := bW_orth w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g.2 h.2
    simp only [bW]
    rw [dot_vkron, wv_orth (u t) (ht.ne_zero d u C deg) ht.orth, ih]
    by_cases h1 : g.1 = h.1 <;> by_cases h2 : g.2 = h.2
    · rw [if_true_of' h1, if_true_of' h2, if_true_of' (Prod.ext h1 h2), mul_one]
    · rw [if_true_of' h1, if_false_of' h2, if_false_of' (fun e => h2 (congrArg Prod.snd e)),
        mul_zero]
    · rw [if_false_of' h1, if_true_of' h2, if_false_of' (fun e => h1 (congrArg Prod.fst e)),
        zero_mul]
    · rw [if_false_of' h1, if_false_of' (fun e => h1 (congrArg Prod.fst e)), zero_mul]

/-- **The copy of the block code**. -/
def bΔ : ∀ (w : List (Fin S.types)), SiteMatrix ℂ S (dbl w) (dbl w ++ dbl w)
  | [] => (1 : SiteMatrix ℂ S [] [])
  | t :: w => mulW (B := WordSiteIdx S ([t, t, t, t] ++ (dbl w ++ dbl w)))
      (siteKron (X := [t, t]) (Y := [t, t]) (X' := t :: t :: (dbl w ++ dbl w))
        (Y' := dbl w ++ t :: t :: dbl w) 1 (movePair t (dbl w)))
      (siteKron (copyM (u t)) (bΔ w))

/-- For good lines, the copy map is the sum of the outer products of the doubled line vectors with
    the line vectors. -/
theorem copyM_eq {t : Fin S.types} (h : GoodLines d u C deg t) :
    copyM (u t) = ∑ a, vecMulVec (vkron (X := [t, t]) (X' := [t, t]) (wv (u t) a) (wv (u t) a))
      (star (wv (u t) a)) := by
  apply mat_ext_mulVec
  intro v
  rw [copy_mulVec (u t) (h.ne_zero d u C deg) h.orth, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul]

/-- The block code of a word of good lines is the sum of the rank-one maps of its block vectors. -/
theorem bΔ_eq : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    bΔ d u w = ∑ g, vecMulVec (vkron (bW d u w g) (bW d u w g)) (star (bW d u w g))
  | [], _ => by
    ext y z
    simp only [bΔ, bW, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, vkron]
    change (1 : Matrix Unit Unit ℂ) y z = ∑ _g : Unit, (1 : ℂ) * 1 * star 1
    cases y; cases z
    simp
  | t :: w, hw => by
    have ht := hw t List.mem_cons_self
    have ih := bΔ_eq w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht'))
    rw [bΔ, copyM_eq d u C deg ht, ih, siteKron_sum_left]
    simp only [siteKron_sum_right]
    rw [mulW, Matrix.mul_sum]
    change _ = ∑ g : Fin (d t) × bIdx d w, _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [siteKron_vecMulVec (X := [t, t]) (Y := [t, t, t, t]) (X' := dbl w)
      (Y' := dbl w ++ dbl w), mul_vecMulVec', ← star_vkron]
    congr 1
    have hw' := ht.wv_eq d u C deg a
    have hx₁ : IsHomV (deg t a) (vecOf (u t a)) := isHomV_vecOf (ht.hom a)
    have hx₂ : IsHomV (deg t a) (vecOf (u t a)ᴴ) := isHomV_vecOf (ht.hom a).conjTranspose
    have hA := bW_even d u C deg w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht')) g
    simp only [bW]
    rw [hw']
    simp only [vkron_smul_left, vkron_smul_right, mulVec_smul, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [vkron_two_assoc, vkron_two_assoc, siteKron_mulVec_vkron, one_mulVec, vkron_cons_assoc,
      vkron_cons_assoc, movePair_vkron t (dbl w) _ _ hx₁ hx₂ _ _ hA]
    rw [vkron_cons_assoc (X := [t]), vkron_cons_assoc (X := [t])]

/-! ## Actuality -/

/-- The matrix read of the move-left tensor is the move-left matrix. -/
theorem cread_moveLeft (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)) :
    cread (moveLeft U t W : SiteTensor L S _ _) = (moveLeft U t W : SiteMatrix ℂ S _ _) := by
  ext y x
  simp only [cread, moveLeft, signedPerm, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · exact cread_sgn _
  · exact map_zero _

/-- Moving a letter to the front is an actual map. -/
theorem moveLeft_mem' (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types)) :
    (moveLeft U t W : SiteMatrix ℂ S _ _) ∈ CActual C (U ++ t :: W) (t :: (U ++ W)) := by
  rw [← cread_moveLeft (L := L)]
  exact CActual.of_actual C (C.moveLeft_mem U t W)

/-- Moving a pair of letters past `D` is an actual map. -/
theorem movePair_mem (t : Fin S.types) (D : List (Fin S.types)) :
    movePair t D ∈ CActual C (t :: t :: (D ++ D)) (D ++ t :: t :: D) :=
  CActual.mul_mem C (CActual.adj_mem C (moveLeft_mem' C D t (t :: D)))
    (CActual.kron_mem C (CActual.one_mem C [t]) (CActual.adj_mem C (moveLeft_mem' C D t D)))

/-- The block code of a word of good lines is actual. -/
theorem bΔ_mem : ∀ (w : List (Fin S.types)), (∀ t ∈ w, GoodLines d u C deg t) →
    bΔ d u w ∈ CActual C (dbl w) (dbl w ++ dbl w)
  | [], _ => by
    show (1 : SiteMatrix ℂ S [] []) ∈ CActual C [] []
    exact CActual.one_mem C []
  | t :: w, hw => by
    have ht := hw t List.mem_cons_self
    have ih := bΔ_mem w (fun t' ht' => hw t' (List.mem_cons_of_mem t ht'))
    have h1 : siteKron (X := [t, t]) (Y := [t, t]) (X' := t :: t :: (dbl w ++ dbl w))
        (Y' := dbl w ++ t :: t :: dbl w) 1 (movePair t (dbl w)) ∈
        CActual C ([t, t] ++ t :: t :: (dbl w ++ dbl w)) ([t, t] ++ (dbl w ++ t :: t :: dbl w)) :=
      CActual.kron_mem C (CActual.one_mem C [t, t]) (movePair_mem C t (dbl w))
    have h2 : siteKron (copyM (u t)) (bΔ d u w) ∈
        CActual C ([t, t] ++ dbl w) ([t, t, t, t] ++ (dbl w ++ dbl w)) :=
      CActual.kron_mem C (copyM_mem (u t) C ht.code) ih
    exact CActual.mul_mem C h1 h2

/-! ## The controlled weights of a vector -/

/-- A vector of a word as a tensor from the empty word. -/
def colOf {X : List (Fin S.types)} (V : WordSiteIdx S X → ℂ) : SiteMatrix ℂ S [] X :=
  Matrix.of fun y _ => V y

/-- The diagonal operator of the weights `⟨V, Ŵ_g⟩` on the block code. -/
def bK (w : List (Fin S.types)) (V : WordSiteIdx S (dbl w) → ℂ) : SiteMatrix ℂ S (dbl w) (dbl w) :=
  mulW (B := WordSiteIdx S (dbl w ++ dbl w))
    (siteKron (X := dbl w) (Y := []) (X' := dbl w) (Y' := dbl w) (colOf V)ᴴ 1) (bΔ d u w)

/-- `(c x) y* = c (x y*)`. -/
theorem vecMulVec_smul' {m k : Type} (c : ℂ) (x : m → ℂ) (y : k → ℂ) :
    vecMulVec (c • x) y = c • vecMulVec x y := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- `(a b*) (c e*) = (b · c) (a e*)`. -/
theorem vecMulVec_mul_vecMulVec' {m k l : Type} [Fintype k] (a : m → ℂ) (b c : k → ℂ)
    (e : l → ℂ) : vecMulVec a b * vecMulVec c e = (b ⬝ᵥ c) • vecMulVec a e := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k' _ => ?_
  ring

/-- When every letter of `w` has good lines, the block Kraus map applied to `V` is the sum over
    blocks of its overlap with the block vector times the block projection. -/
theorem bK_eq (w : List (Fin S.types)) (hw : ∀ t ∈ w, GoodLines d u C deg t)
    (V : WordSiteIdx S (dbl w) → ℂ) :
    bK d u w V = ∑ g, (star V ⬝ᵥ bW d u w g) • vecMulVec (bW d u w g) (star (bW d u w g)) := by
  rw [bK, mulW, bΔ_eq d u C deg w hw, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_vecMulVec', siteKron_mulVec_vkron, one_mulVec, vkron_nil_left, vecMulVec_smul']
  congr 1

variable (w : List (Fin S.types)) (hw : ∀ t ∈ w, GoodLines d u C deg t)
  (V : WordSiteIdx S (dbl w) → ℂ)
include hw

/-- The block Kraus map times its adjoint is the sum over blocks of the squared overlaps times the
    block projections. -/
theorem bK_mul_adj : bK d u w V * (bK d u w V)ᴴ = ∑ g, ((Complex.normSq (star V ⬝ᵥ bW d u w g) : ℝ) : ℂ) •
    vecMulVec (bW d u w g) (star (bW d u w g)) := by
  rw [bK_eq d u C deg w hw, conjTranspose_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single g]
  · rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec', bW_orth d u C deg w hw, if_true_of' rfl, one_smul, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [Complex.star_def, Complex.mul_conj]
  · intro h _ hgh
    rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec', bW_orth d u C deg w hw, if_false_of' (Ne.symm hgh), zero_smul,
      smul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ g) h

/-- **(R1) on the block**: the weights `|⟨V, Ŵ_g⟩|` agree wherever they are nonzero. -/
theorem block_r1 (hV : colOf V ∈ CActual C [] (dbl w)) (g h : bIdx d w)
    (hg : star V ⬝ᵥ bW d u w g ≠ 0) (hh : star V ⬝ᵥ bW d u w h ≠ 0) :
    Complex.normSq (star V ⬝ᵥ bW d u w g) = Complex.normSq (star V ⬝ᵥ bW d u w h) := by
  have hK : bK d u w V ∈ CActual C (dbl w) (dbl w) :=
    CActual.mul_mem C (CActual.kron_mem C (CActual.adj_mem C hV) (CActual.one_mem C (dbl w)))
      (bΔ_mem d u C deg w hw)
  have hM := CActual.mul_mem C hK (CActual.adj_mem C hK)
  let ι := {g : bIdx d w // star V ⬝ᵥ bW d u w g ≠ 0}
  have hsum : bK d u w V * (bK d u w V)ᴴ = ∑ i : ι,
      ((Complex.normSq (star V ⬝ᵥ bW d u w i.1) : ℝ) : ℂ) •
        vecMulVec (bW d u w i.1) (star (bW d u w i.1)) := by
    rw [bK_mul_adj d u C deg w hw V,
      ← Fintype.sum_subtype_add_sum_subtype (fun g => star V ⬝ᵥ bW d u w g ≠ 0)]
    have h0 : ∑ i : {g : bIdx d w // ¬ (star V ⬝ᵥ bW d u w g ≠ 0)},
        ((Complex.normSq (star V ⬝ᵥ bW d u w i.1) : ℝ) : ℂ) •
          vecMulVec (bW d u w i.1) (star (bW d u w i.1)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [not_not.mp i.2, map_zero, Complex.ofReal_zero, zero_smul]
    rw [h0, add_zero]
  exact Structure.eq_of_r1 C hM (fun i : ι => bW d u w i.1)
    (fun i j => by
      rw [bW_orth d u C deg w hw]
      by_cases hij : i = j
      · rw [if_true_of' hij, if_true_of' (congrArg Subtype.val hij)]
      · rw [if_false_of' hij, if_false_of' (fun e => hij (Subtype.ext e))])
    (fun i => Complex.normSq (star V ⬝ᵥ bW d u w i.1))
    (fun i => Complex.normSq_pos.mpr i.2) hsum ⟨g, hg⟩ ⟨h, hh⟩

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
