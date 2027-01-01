module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtLiftsAlg
public import SymPlGH.Paper.Section15PiecesLiftCrossSymm
public import SymPlGH.Paper.Section15StepsSymmetryCalculusPair

/-!
# The calculus of the lifts as a calculus of words in the letters of a generating wire

The proof of Lemma 15.72 (*the calculus of the lifts*), read in the calculus of words of Lemma 15.44(iii). Let
`gl : κ → LiftObj` be a family of bundles (the letters of the generating wire) and `e` a central projection of `𝒩`
whose two actions agree on the lifts of every word (`LiftCut`). The words `u` in the letters `κ` are read as the
words `u.map gl` of bundles:

* `wordLiftData gl E`: the letters `X a = X̲_{gl a}` with the numbering adjoined: the algebra `𝒩` of the numberings
  (`liftNAlg`), the right action of `𝒩` on the lift of every letter (`carrierRAct`), the identity projections, and `e`;
* `wordLiftEq`, `liftTT`: the coordinates of a word are those of its word of bundles, and a matrix between lifts of
  words is read as a matrix between the spaces of the words;
* `wordR_wordLiftData`: the right action of the calculus of words is that of `𝒩` on the lifts;
* `bTens_liftTT`: **the balanced tensor of the calculus of words is the product `⊗_𝒩` of the lifts**, on maps of left
  modules.

Paper: Lemma 15.44(iii); the proof of Lemma 15.72 (*the calculus of the lifts*); Lemmas 15.67 and 15.75.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15Steps.NumberedCalculus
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
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "LL" => liftL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Lf" => wordLeft M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "Rt" => wordRight M xfer roots conj keep positive d lxfer hpc R

set_option quotPrecheck false in
set_option hygiene false in
local notation "LWP" => liftWordProd M xfer roots conj keep positive d lxfer hpc R

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

/-- **A cut of the calculus of the lifts**: a central projection `e` of `𝒩` whose two actions agree on the lifts of
every word (`e ∈ 𝒞`). -/
structure LiftCut where
  e : Fin k → ℂ
  central : IsNumCentralProj M xfer roots conj keep positive d lxfer hpc R e
  alike : ∀ W : List (LiftObj M xfer roots conj keep positive d hpc), Rt W e = Lf W e

variable {M xfer roots conj keep positive d lxfer hpc R} in
theorem LiftCut.leftMulR_herm (E : LiftCut M xfer roots conj keep positive d lxfer hpc R) :
    (leftMulR (frobRegAlg R) E.e)ᴴ = leftMulR (frobRegAlg R) E.e := by
  rw [frobRegAlg_leftMulR_adj, E.central.2.2]

variable {M xfer roots conj keep positive d lxfer hpc R} in
theorem LiftCut.leftMulR_idem (E : LiftCut M xfer roots conj keep positive d lxfer hpc R) :
    leftMulR (frobRegAlg R) E.e * leftMulR (frobRegAlg R) E.e = leftMulR (frobRegAlg R) E.e := by
  rw [← leftMulR_regAlgProd _ (frobRegAlg_assoc R), E.central.2.1]

variable {κ : Type} (gl : κ → LiftObj M xfer roots conj keep positive d hpc)
  (E : LiftCut M xfer roots conj keep positive d lxfer hpc R)

/-! ### The letters with the numbering adjoined -/

/-- The right action of `𝒩` on the lift of a bundle is the carried right action of the calculus of words. -/
theorem liftRight_eq_carrierRAct (B : LiftObj M xfer roots conj keep positive d hpc) (w : Fin k → ℂ) :
    liftRight M xfer roots conj keep positive d lxfer hpc R B w =
      ∑ n, w n • carrierRAct R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) B) n :=
  numberedRightAct_eq_sum_carrierRAct R _ w

theorem liftRight_cut (B : LiftObj M xfer roots conj keep positive d hpc) :
    liftRight M xfer roots conj keep positive d lxfer hpc R B E.e =
      leftMulR (frobRegAlg R) E.e ⊗ₖ (1 : Matrix B.L B.L ℂ) := by
  have h := E.alike [B]
  rw [wordRight_single_eq] at h
  ext ⟨i, x⟩ ⟨j, x'⟩
  have := congrFun (congrFun h (i, (x, ()))) (j, (x', ()))
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply_eq,
    mul_one, wordLeft] at this
  rw [this]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hx : x = x' <;> simp [hx] <;> intro h <;> exact absurd (congrArg Prod.fst h) hx

/-- **The letters of the generating wire with the numbering adjoined** (Lemma 15.44(iii) at the lifts): the
letters `X a = X̲_{gl a}`, the algebra `𝒩` of the numberings of the family, its right action on the lift of every
letter, the identity projections (the lifts are of grade zero), and the cut `e`. -/
abbrev wordLiftData : Data where
  ι := κ
  X a := (gl a).L
  G := Fin k
  m := (frobRegAlg R).mul
  one := (frobRegAlg R).unit
  alg := liftNAlg R
  rAct a := carrierRAct R (bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc) (gl a))
  rAct_isRAct a := isRAct_carrierRAct R _
  proj _ := 1
  proj_herm _ := Matrix.conjTranspose_one
  proj_idem _ := Matrix.one_mul 1
  proj_rAct _ _ := by rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  e := E.e
  e_herm := by rw [← leftMulR_eq_sum_lb]; exact E.leftMulR_herm
  e_idem := by rw [← leftMulR_eq_sum_lb]; exact E.leftMulR_idem
  e_central x := by
    rw [← leftMulR_eq_sum_lb, E.central.1, lb_eq_leftMulR]
    exact (StepsBimoduleMaps.leftMulR_mul_rightMulR (frobRegAlg R) (frobRegAlg_assoc R) _ _).symm
  e_alike a := by
    rw [← leftMulR_eq_sum_lb, ← numberedRightAct_eq_sum_carrierRAct]
    exact liftRight_cut M xfer roots conj keep positive d lxfer hpc R E (gl a)

theorem ecut_wordLiftData : ecut (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) =
    leftMulR (frobRegAlg R) E.e :=
  (leftMulR_eq_sum_lb R E.e).symm

theorem projW_wordLiftData : ∀ u : List κ, projW (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u = 1
  | [] => rfl
  | a :: u => by
    show (1 : Matrix (gl a).L (gl a).L ℂ) ⊗ₖ projW (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u = 1
    rw [projW_wordLiftData u]
    exact Matrix.one_kronecker_one

/-! ### Words in the letters as words of bundles -/

/-- **The coordinates of a word in the letters are those of its word of bundles.** -/
def wordLiftEquiv : ∀ u : List κ, SymPlGH.Evaluation.Odd.Codes.wordOf (fun a => (gl a).L) u ≃ WL (u.map gl)
  | [] => Equiv.refl Unit
  | _ :: u => Equiv.prodCongr (Equiv.refl _) (wordLiftEquiv u)

/-- The coordinates of a word in the letters, read on a word of bundles equal to its word of bundles. -/
def wordLiftEq {u : List κ} {U : List (LiftObj M xfer roots conj keep positive d hpc)} (h : u.map gl = U) :
    SymPlGH.Evaluation.Odd.Codes.wordOf (fun a => (gl a).L) u ≃ WL U :=
  (wordLiftEquiv M xfer roots conj keep positive d hpc gl u).trans (Equiv.cast (congrArg (fun W => WL W) h))

theorem wordL_cast_cons (B : LiftObj M xfer roots conj keep positive d hpc)
    {L L' : List (LiftObj M xfer roots conj keep positive d hpc)} (h : B :: L = B :: L') (x : B.L) (y : WL L) :
    Equiv.cast (congrArg (fun W => WL W) h) ((x, y) : WL (B :: L)) =
      ((x, Equiv.cast (congrArg (fun W => WL W) (List.cons.inj h).2) y) : WL (B :: L')) := by
  obtain rfl := (List.cons.inj h).2
  rfl

theorem wordLiftEq_cons (a : κ) {u : List κ} {U : List (LiftObj M xfer roots conj keep positive d hpc)}
    (h : (a :: u).map gl = gl a :: U) (x : (gl a).L) (y : SymPlGH.Evaluation.Odd.Codes.wordOf (fun a => (gl a).L) u) :
    wordLiftEq M xfer roots conj keep positive d hpc gl h (x, y) =
      ((x, wordLiftEq M xfer roots conj keep positive d hpc gl (List.cons.inj h).2 y) : WL (gl a :: U)) := by
  unfold wordLiftEq
  rw [Equiv.trans_apply]
  exact wordL_cast_cons M xfer roots conj keep positive d hpc (gl a) h x _

theorem wordLiftEq_nil (h : ([] : List κ).map gl = []) (x : SymPlGH.Evaluation.Odd.Codes.wordOf (fun a => (gl a).L) []) :
    wordLiftEq M xfer roots conj keep positive d hpc gl h x = () := rfl

/-- **The coordinates of a joined word, split, are those of the joined word of bundles, split.** -/
theorem wordLiftEq_append : ∀ (u v : List κ) {U V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (hu : u.map gl = U) (hv : v.map gl = V) (h : (u ++ v).map gl = U ++ V)
    (x : SymPlGH.Evaluation.Odd.Codes.wordOf (fun a => (gl a).L) (u ++ v)),
    wordAppend M xfer roots conj keep positive d hpc U V (wordLiftEq M xfer roots conj keep positive d hpc gl h x) =
      (wordLiftEq M xfer roots conj keep positive d hpc gl hu
          (SymPlGH.Evaluation.Odd.Codes.wordAppend (fun a => (gl a).L) u v x).1,
        wordLiftEq M xfer roots conj keep positive d hpc gl hv
          (SymPlGH.Evaluation.Odd.Codes.wordAppend (fun a => (gl a).L) u v x).2)
  | [], v, U, V, hu, hv, h, x => by
    subst hu hv
    rfl
  | a :: u, v, U, V, hu, hv, h, ⟨x, y⟩ => by
    subst hu hv
    have h' : (u ++ v).map gl = u.map gl ++ v.map gl := List.map_append
    have e1 := wordLiftEq_cons M xfer roots conj keep positive d hpc gl a (U := u.map gl ++ v.map gl) h x y
    erw [e1, wordAppend_cons_apply, wordLiftEq_append u v rfl rfl h' y]
    rfl

/-- The space of a word in the letters is that of its word of lifts. -/
def liftSpaceEq {u : List κ} {U : List (LiftObj M xfer roots conj keep positive d hpc)} (h : u.map gl = U) :
    wordSpace (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u ≃ LL k U :=
  Equiv.prodCongr (Equiv.refl (Fin k)) (wordLiftEq M xfer roots conj keep positive d hpc gl h)

/-- **A matrix between the lifts of words, read between the spaces of words in the letters.** -/
def liftTT {u v : List κ} {U V : List (LiftObj M xfer roots conj keep positive d hpc)} (hu : u.map gl = U)
    (hv : v.map gl = V) (f : Matrix (LL k V) (LL k U) ℂ) :
    Matrix (wordSpace (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) v)
      (wordSpace (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u) ℂ :=
  f.submatrix (liftSpaceEq M xfer roots conj keep positive d lxfer hpc R gl E hv)
    (liftSpaceEq M xfer roots conj keep positive d lxfer hpc R gl E hu)

section Transport

variable {u v w : List κ} {U V W : List (LiftObj M xfer roots conj keep positive d hpc)}

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R gl E

theorem liftTT_mul (hu : u.map gl = U) (hv : v.map gl = V) (hw : w.map gl = W) (f : Matrix (LL k V) (LL k U) ℂ)
    (g : Matrix (LL k W) (LL k V) ℂ) : TT hv hw g * TT hu hv f = TT hu hw (g * f) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem liftTT_one (hu : u.map gl = U) : TT hu hu (1 : Matrix (LL k U) (LL k U) ℂ) = 1 :=
  Matrix.submatrix_one_equiv _

theorem liftTT_conjTranspose (hu : u.map gl = U) (hv : v.map gl = V) (f : Matrix (LL k V) (LL k U) ℂ) :
    (TT hu hv f)ᴴ = TT hv hu fᴴ :=
  Matrix.conjTranspose_submatrix _ _ _

theorem liftTT_add (hu : u.map gl = U) (hv : v.map gl = V) (f g : Matrix (LL k V) (LL k U) ℂ) :
    TT hu hv (f + g) = TT hu hv f + TT hu hv g := rfl

theorem liftTT_smul (hu : u.map gl = U) (hv : v.map gl = V) (c : ℂ) (f : Matrix (LL k V) (LL k U) ℂ) :
    TT hu hv (c • f) = c • TT hu hv f := rfl

theorem liftTT_zero (hu : u.map gl = U) (hv : v.map gl = V) : TT hu hv (0 : Matrix (LL k V) (LL k U) ℂ) = 0 := rfl

theorem liftTT_injective (hu : u.map gl = U) (hv : v.map gl = V) {f g : Matrix (LL k V) (LL k U) ℂ}
    (h : TT hu hv f = TT hu hv g) : f = g := by
  ext i j
  have := congrFun (congrFun h ((liftSpaceEq M xfer roots conj keep positive d lxfer hpc R gl E hv).symm i))
    ((liftSpaceEq M xfer roots conj keep positive d lxfer hpc R gl E hu).symm j)
  simpa [liftTT] using this

theorem liftTT_kron (hu : u.map gl = U) (hv : v.map gl = V) (A : Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (WL V) (WL U) ℂ) :
    TT hu hv (A ⊗ₖ B) = A ⊗ₖ B.submatrix (wordLiftEq M xfer roots conj keep positive d hpc gl hv)
      (wordLiftEq M xfer roots conj keep positive d hpc gl hu) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rfl

theorem liftTT_wordLeft (hu : u.map gl = U) (z : Fin k → ℂ) :
    TT hu hu (Lf U z) = leftMulR (frobRegAlg R) z ⊗ₖ (1 : Matrix _ _ ℂ) := by
  rw [wordLeft, liftTT_kron, Matrix.submatrix_one_equiv]

/-- **The identity of a word of the calculus is the lift of the cut.** -/
theorem idw_wordLiftData (u : List κ) :
    idw (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u = TT rfl rfl (Lf (u.map gl) E.e) := by
  rw [idw, ecut_wordLiftData, projW_wordLiftData, liftTT_wordLeft]

theorem lb_kron_wordLiftData (u : List κ) (x : Fin k) :
    Lb (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E).m x ⊗ₖ
        (1 : Matrix (SymPlGH.Evaluation.Odd.Codes.wordOf (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E).X u)
          (SymPlGH.Evaluation.Odd.Codes.wordOf (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E).X u) ℂ) =
      TT rfl rfl (Lf (u.map gl) (Pi.single x 1)) := by
  rw [liftTT_wordLeft]
  exact congrArg (· ⊗ₖ _) (lb_eq_leftMulR R x)

theorem nCoeff_liftTT (hu : u.map gl = U) (hv : v.map gl = V) (n : Fin k) (g : Matrix (LL k V) (LL k U) ℂ) :
    nCoeff (frobRegAlg R).unit n (TT hu hv g) =
      (nCoeff (frobRegAlg R).unit n g).submatrix (wordLiftEq M xfer roots conj keep positive d hpc gl hv)
        (wordLiftEq M xfer roots conj keep positive d hpc gl hu) := rfl

end Transport

set_option quotPrecheck false in
set_option hygiene false in
local notation "TT" => liftTT M xfer roots conj keep positive d lxfer hpc R gl E

/-- **The right action of the calculus of words is the right action of `𝒩` on the lifts.** -/
theorem wordR_wordLiftData : ∀ (u : List κ) (n : Fin k),
    wordR (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u n = TT rfl rfl (Rt (u.map gl) (Pi.single n 1))
  | [], n => by
    show Rb (frobRegAlg R).mul n ⊗ₖ (1 : Matrix Unit Unit ℂ) = _
    rw [show Rt (List.map gl []) (Pi.single n 1) = _ from
      wordRight_nil_eq M xfer roots conj keep positive d lxfer hpc R (Pi.single n 1),
      liftTT_kron, Matrix.submatrix_one_equiv, rb_eq_rightMulR]
  | a :: u, n => by
    show nCarry (frobRegAlg R).unit (carrierRAct R (bundleJointCarrier lxfer
      (partCFamily M xfer roots conj keep positive d hpc) (gl a)))
      (wordR (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) u n) = _
    rw [wordR_wordLiftData u n]
    rw [show Rt ((a :: u).map gl) (Pi.single n 1) = LWP
        (1 : Matrix (LL k [gl a]) (LL k [gl a]) ℂ) (Rt (u.map gl) (Pi.single n 1)) from
      wordRight_cons M xfer roots conj keep positive d lxfer hpc R (gl a) (u.map gl) _,
      liftWordProd_single_left_eq_nCarry M xfer roots conj keep positive d lxfer hpc R (gl a) _
        (fun z => (wordLeft_wordRight_comm M xfer roots conj keep positive d lxfer hpc R _ z _).symm)]
    ext ⟨i, x, y⟩ ⟨j, x', y'⟩
    simp only [nCarry, asc, liftTT, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    rfl

/-- **The balanced tensor of the calculus of words is the product `⊗_𝒩` of the lifts**: for a map `g` of left
modules, `f ⊗ g` read in the words is `f ⊗_𝒩 g` read in the lifts. -/
theorem map_append_of {u v : List κ} {U V : List (LiftObj M xfer roots conj keep positive d hpc)}
    (hu : u.map gl = U) (hv : v.map gl = V) : (u ++ v).map gl = U ++ V := by
  subst hu hv
  exact List.map_append

theorem bTens_liftTT {u u' v v' : List κ} {U U' V V' : List (LiftObj M xfer roots conj keep positive d hpc)}
    (hu : u.map gl = U) (hu' : u'.map gl = U') (hv : v.map gl = V) (hv' : v'.map gl = V')
    (f : Matrix (LL k U') (LL k U) ℂ)
    (g : Matrix (LL k V') (LL k V) ℂ) (hg : ∀ z, g * Lf V z = Lf V' z * g) :
    bTens (wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E) (TT hu hu' f) (TT hv hv' g) =
      TT (map_append_of M xfer roots conj keep positive d hpc gl hu hv)
        (map_append_of M xfer roots conj keep positive d hpc gl hu' hv') (LWP f g) := by
  subst hu hu' hv hv'
  have h1 : (u ++ v).map gl = u.map gl ++ v.map gl := List.map_append
  have h2 : (u' ++ v').map gl = u'.map gl ++ v'.map gl := List.map_append
  have hR := funext (wordR_wordLiftData M xfer roots conj keep positive d lxfer hpc R gl E u)
  have hc := carriedPast_eq_sum_coeff M xfer roots conj keep positive d lxfer hpc R
    (liftWordCarrier M xfer roots conj keep positive d lxfer hpc (u.map gl)) g
    (fun z => by simpa [wordLeft] using hg z)
  unfold liftWordProd
  rw [hc]
  ext ⟨i, x'⟩ ⟨j, x⟩
  simp only [bTens, wordJoin, nCarry, hR, Matrix.submatrix_apply, Matrix.mul_apply, liftTT]
  refine Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (liftSpaceEq M xfer roots conj keep positive d lxfer hpc R gl E (rfl : u.map gl = u.map gl))
      (wordLiftEq M xfer roots conj keep positive d hpc gl (rfl : v'.map gl = v'.map gl)))) _ _ (fun m => ?_)
  obtain ⟨l, y1, y2⟩ := m
  simp only [asc, splitEq, liftAppend, liftSpaceEq, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map, id, Equiv.prodAssoc_symm_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Matrix.one_apply, wordLiftEq_append M xfer roots conj keep positive d hpc gl u' v' rfl rfl h2 x',
    wordLiftEq_append M xfer roots conj keep positive d hpc gl u v rfl rfl h1 x, EmbeddingLike.apply_eq_iff_eq]
  rfl

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
