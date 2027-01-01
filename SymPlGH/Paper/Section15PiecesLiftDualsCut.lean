module

public import SymPlGH.Paper.Section15PiecesLiftDualsGen
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsFibre

/-!
# The conjugates of the letters of the generating wire at a cut, at the family of Lemma 15.67(a)

At a cut `e` of the lifts (a central projection of `𝒩` acting alike from the two sides on every lift), a cup `coev`
and a cap `ev` of two words of lifts that are maps of the lifts and satisfy the two snake equations give, cut by `e`,
a cup `L_e coev` and a cap `L_e ev` among the maps of the calculus of the lifts at the cut, satisfying the two snake
equations on the cut identities `L_e ⊗ 1`: the cut commutes with the maps of the lifts, is carried past a word as the
right action, which is the left one, and is idempotent. The letters of the generating wire, dual to themselves, so give
the conjugates of the letters of the calculus of the lifts at the cut.

* `liftWordProd_one_wordLeft`, `liftWordProd_wordLeft_right`, `liftWordProd_wordLeft_left`: the cut beside a map.
* `cut_zig`, `cut_zag`: **the snake equations at the cut**.
* `liftDuals_genBundle`: **the conjugates of the letters of the generating wire at the cut**.

Paper: Lemma 15.71 (*the calculus of the lifts*), Lemma 15.44(iii); Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-! ### The cut beside a map -/

section Beside

variable {e : Fin k → ℂ}
  (hC : ∀ W : List LO, wordRight M xfer roots conj keep positive d lxfer hpc R W e = Lf W e)

include hC in
/-- **The cut carried past a word is the cut**: `1_U ⊗_𝒩 (L_e ⊗ 1) = L_e ⊗ 1`, the right action of `e` being the left
one. -/
theorem liftWordProd_one_wordLeft (U V : List LO) :
    LWP (1 : Matrix (LL k U) (LL k U) ℂ) (Lf V e) = Lf (U ++ V) e := by
  rw [← hC V, ← wordRight_append, hC]

include hC in
/-- `f ⊗_𝒩 (L_e ⊗ 1) = (f ⊗_𝒩 1)(L_e ⊗ 1)`. -/
theorem liftWordProd_wordLeft_right {U U' : List LO} (f : Matrix (LL k U') (LL k U) ℂ) (V : List LO) :
    LWP f (Lf V e) = LWP f (1 : Matrix (LL k V) (LL k V) ℂ) * Lf (U ++ V) e := by
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R f (1 : Matrix (LL k U) (LL k U) ℂ)
    (1 : Matrix (LL k V) (LL k V) ℂ) (Lf V e) (fun w => by rw [Matrix.one_mul, Matrix.mul_one])
    (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
  rw [Matrix.mul_one, Matrix.one_mul] at h
  rw [h, liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R hC]

/-- `(L_e ⊗ 1) ⊗_𝒩 g = (1 ⊗_𝒩 g)(L_e ⊗ 1)` for a map `g` commuting with the left actions. -/
theorem liftWordProd_wordLeft_left (U : List LO) {V V' : List LO} (g : Matrix (LL k V') (LL k V) ℂ)
    (hg : ∀ z, g * Lf V z = Lf V' z * g) :
    LWP (Lf U e) g = LWP (1 : Matrix (LL k U) (LL k U) ℂ) g * Lf (U ++ V) e := by
  have h := liftWordProd_mul M xfer roots conj keep positive d lxfer hpc R (1 : Matrix (LL k U) (LL k U) ℂ) (Lf U e)
    g (1 : Matrix (LL k V) (LL k V) ℂ)
    (fun w => wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R U e w) hg
  rw [Matrix.one_mul, Matrix.mul_one] at h
  rw [h, ← wordLeft_append]

end Beside

/-! ### The snake equations at the cut -/

section CutSnakes

variable {e : Fin k → ℂ} (he : regAlgProd (frobRegAlg R) e e = e) (hc : RegAlgCentral (frobRegAlg R) e)
  (hC : ∀ W : List LO, wordRight M xfer roots conj keep positive d lxfer hpc R W e = Lf W e)

include hc in
/-- The cut commutes with the left actions. -/
theorem wordLeft_cut_comm' (U : List LO) (z : Fin k → ℂ) : Lf U e * Lf U z = Lf U z * Lf U e := by
  unfold wordLeft
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hc,
    (leftMulR_rightMulR_comm (frobRegAlg R) (frobRegAlg_assoc R) z e).symm]

variable (a c : LO) {coev : Matrix (LL k [a, c]) (LL k []) ℂ} {ev : Matrix (LL k []) (LL k [c, a]) ℂ}

include he hc hC in
/-- **The first snake equation at the cut**: `(L_e ev ⊗_𝒩 L_e)(L_e ⊗_𝒩 L_e coev) = L_e` on `c`, from the uncut one
`(ev ⊗_𝒩 1)(1 ⊗_𝒩 coev) = 1` for maps of the lifts. -/
theorem cut_zig (hcoev : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R coev)
    (hev : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ev)
    (h : @HMul.hMul (Matrix (LL k [c]) (LL k [c, a, c]) ℂ) (Matrix (LL k [c, a, c]) (LL k [c]) ℂ)
      (Matrix (LL k [c]) (LL k [c]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c, a]) (U' := []) (V := [c]) (V' := [c]) ev 1)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c]) (U' := [c]) (V := []) (V' := [a, c]) 1 coev) = 1) :
    @HMul.hMul (Matrix (LL k [c]) (LL k [c, a, c]) ℂ) (Matrix (LL k [c, a, c]) (LL k [c]) ℂ)
      (Matrix (LL k [c]) (LL k [c]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c, a]) (U' := []) (V := [c]) (V' := [c]) (Lf [] e * ev) (Lf [c] e))
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c]) (U' := [c]) (V := []) (V' := [a, c]) (Lf [c] e) (Lf [a, c] e * coev)) = Lf [c] e := by
  set A : Matrix (LL k [c]) (LL k [c, a, c]) ℂ := liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c, a]) (U' := []) (V := [c]) (V' := [c]) ev 1 with hA
  set B : Matrix (LL k [c, a, c]) (LL k [c]) ℂ := liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c]) (U' := [c]) (V := []) (V' := [a, c]) 1 coev with hB
  set Lc : Matrix (LL k [c]) (LL k [c]) ℂ := Lf [c] e with hLc
  set L3 : Matrix (LL k [c, a, c]) (LL k [c, a, c]) ℂ := Lf [c, a, c] e with hL3
  have h1 : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c, a]) (U' := []) (V := [c]) (V' := [c]) (Lf [] e * ev) (Lf [c] e) = Lc * A * L3 := by
    rw [liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R hC, liftWordProd_mul_one,
      ← wordLeft_append]
    rfl
  have hg : ∀ z, (Lf [a, c] e * coev) * Lf [] z = Lf [a, c] z * (Lf [a, c] e * coev) := fun z => by
    rw [Matrix.mul_assoc, hcoev.2.1 z, ← Matrix.mul_assoc, wordLeft_cut_comm' M xfer roots conj keep positive d lxfer hpc R hc,
      Matrix.mul_assoc]
  have h2 : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [c]) (U' := [c]) (V := []) (V' := [a, c]) (Lf [c] e) (Lf [a, c] e * coev) = L3 * B * Lc := by
    rw [liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R [c] _ hg, liftWordProd_one_mul,
      liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R hC]
    rfl
  have hcomm : A * L3 = Lc * A :=
    liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R hev.2.1 hev.2.2.1
      (fun z => by rw [Matrix.one_mul, Matrix.mul_one]) e
  have hid : Lc * Lc = Lc := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [c]
  have hid3 : L3 * L3 = L3 := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [c, a, c]
  have hAB : A * B = 1 := h
  rw [h1, h2]
  calc Lc * A * L3 * (L3 * B * Lc) = Lc * (A * (L3 * L3)) * B * Lc := by simp only [Matrix.mul_assoc]
    _ = Lc * Lc * (A * B) * Lc := by rw [hid3, hcomm]; simp only [Matrix.mul_assoc]
    _ = Lc := by rw [hAB, Matrix.mul_one, hid, hid]

include he hc hC in
/-- **The second snake equation at the cut**: `(L_e ⊗_𝒩 L_e ev)(L_e coev ⊗_𝒩 L_e) = L_e` on `a`, from the uncut one
`(1 ⊗_𝒩 ev)(coev ⊗_𝒩 1) = 1` for maps of the lifts. -/
theorem cut_zag (hcoev : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R coev)
    (hev : IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ev)
    (h : @HMul.hMul (Matrix (LL k [a]) (LL k [a, c, a]) ℂ) (Matrix (LL k [a, c, a]) (LL k [a]) ℂ)
      (Matrix (LL k [a]) (LL k [a]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [c, a]) (V' := []) 1 ev)
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, c]) (V := [a]) (V' := [a]) coev 1) = 1) :
    @HMul.hMul (Matrix (LL k [a]) (LL k [a, c, a]) ℂ) (Matrix (LL k [a, c, a]) (LL k [a]) ℂ)
      (Matrix (LL k [a]) (LL k [a]) ℂ) _
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [c, a]) (V' := []) (Lf [a] e) (Lf [] e * ev))
      (liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, c]) (V := [a]) (V' := [a]) (Lf [a, c] e * coev) (Lf [a] e)) = Lf [a] e := by
  set A : Matrix (LL k [a]) (LL k [a, c, a]) ℂ := liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [c, a]) (V' := []) 1 ev with hA
  set B : Matrix (LL k [a, c, a]) (LL k [a]) ℂ := liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, c]) (V := [a]) (V' := [a]) coev 1 with hB
  set La : Matrix (LL k [a]) (LL k [a]) ℂ := Lf [a] e with hLa
  set L3 : Matrix (LL k [a, c, a]) (LL k [a, c, a]) ℂ := Lf [a, c, a] e with hL3
  have hg : ∀ z, (Lf [] e * ev) * Lf [c, a] z = Lf [] z * (Lf [] e * ev) := fun z => by
    rw [Matrix.mul_assoc, hev.2.1 z, ← Matrix.mul_assoc, wordLeft_cut_comm' M xfer roots conj keep positive d lxfer hpc R hc,
      Matrix.mul_assoc]
  have h1 : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := [a]) (U' := [a]) (V := [c, a]) (V' := []) (Lf [a] e) (Lf [] e * ev) = La * A * L3 := by
    rw [liftWordProd_wordLeft_left M xfer roots conj keep positive d lxfer hpc R [a] _ hg, liftWordProd_one_mul,
      liftWordProd_one_wordLeft M xfer roots conj keep positive d lxfer hpc R hC]
    rfl
  have h2 : liftWordProd M xfer roots conj keep positive d lxfer hpc R (U := []) (U' := [a, c]) (V := [a]) (V' := [a]) (Lf [a, c] e * coev) (Lf [a] e) = L3 * B * La := by
    rw [liftWordProd_wordLeft_right M xfer roots conj keep positive d lxfer hpc R hC, liftWordProd_mul_one,
      ← wordLeft_append]
    rfl
  have hcomm : A * L3 = La * A :=
    liftWordProd_wordLeft M xfer roots conj keep positive d lxfer hpc R (fun z => by rw [Matrix.one_mul, Matrix.mul_one])
      (fun w => by rw [Matrix.one_mul, Matrix.mul_one]) hev.2.1 e
  have hid : La * La = La := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [a]
  have hid3 : L3 * L3 = L3 := wordLeft_idem M xfer roots conj keep positive d lxfer hpc R he [a, c, a]
  have hAB : A * B = 1 := h
  rw [h1, h2]
  calc La * A * L3 * (L3 * B * La) = La * (A * (L3 * L3)) * B * La := by simp only [Matrix.mul_assoc]
    _ = La * La * (A * B) * La := by rw [hid3, hcomm]; simp only [Matrix.mul_assoc]
    _ = La := by rw [hAB, Matrix.mul_one, hid, hid]

end CutSnakes

/-! ### The conjugates of the letters of the generating wire at a cut -/

section GenDuals

open SignedCoordsAt

variable (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)

/-- **The conjugates of the letters of the generating wire at the cut `e`** (Lemma 15.71, Lemma 15.44(iii)): every
letter `X̲_b` of the generating wire is its own conjugate, with the cup `L_e coev_b` and the cap `L_e ev_b`, the lifted
cup and cap cut by `e`, among the maps of the calculus of the lifts at the cut, satisfying the two snake equations on
the cut identities. -/
def liftDuals_genBundle :
    LiftDuals M xfer roots conj keep positive d lxfer hpc hper R E (genBundle M xfer roots conj keep positive d hpc) where
  dual := id
  coev b := Lf [genBundle M xfer roots conj keep positive d hpc b, genBundle M xfer roots conj keep positive d hpc b] E.e *
    genCoev M xfer roots conj keep positive d hpc b
  ev b := Lf [] E.e * genEv M xfer roots conj keep positive d hpc b
  coev_mem b := Submodule.subset_span
    ⟨_, genCoev_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper, rfl⟩
  ev_mem b := Submodule.subset_span
    ⟨_, genEv_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper, rfl⟩
  zig b := cut_zig M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.central.1 E.alike
    (genBundle M xfer roots conj keep positive d hpc b) (genBundle M xfer roots conj keep positive d hpc b)
    (genCoev_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper)
    (genEv_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper)
    (genBundle_snakes M xfer roots conj keep positive d lxfer hpc b R).1
  zag b := cut_zag M xfer roots conj keep positive d lxfer hpc hper R E.central.2.1 E.central.1 E.alike
    (genBundle M xfer roots conj keep positive d hpc b) (genBundle M xfer roots conj keep positive d hpc b)
    (genCoev_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper)
    (genEv_isWordLiftMap M xfer roots conj keep positive d lxfer hpc b R hper)
    (genBundle_snakes M xfer roots conj keep positive d lxfer hpc b R).2

end GenDuals

end SymPlGH.Paper.Section15Steps
