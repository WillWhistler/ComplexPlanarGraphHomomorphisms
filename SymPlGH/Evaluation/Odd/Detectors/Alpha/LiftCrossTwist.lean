module

public import SymPlGH.Evaluation.Odd.Chains.BimTwistWords
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.NestedCup

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossings of lifts under twisted unitaries (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16: a slot action carries the
structures at one slot to those at the image slot, so the crossing of two lifts is carried to the crossing of their
images, and the symmetry `c_(Y,X) c_(X,Y) = 1` passes from the images to the lifts.

For a chain datum in the words in letters read as bimodules over the reference, with twisted unitaries `uL` of the
letters `W`, `Wᵛ`:

* `TwistIso.compressTo`, `TwistIso.compressTo_comm`: a twisted unitary intertwining the range projections of two
  isometric sub-objects compresses to a twisted unitary between them;
* `TwistIso.eq_id_of_comm`, `pair_eq_id_of_twist`: an endomorphism intertwined with the identity is the identity, so two
  crossings intertwined with crossings composing to the identity compose to the identity;
* `powTwist`, `powerPassage_twist`: for probe sides whose passages through the letters are intertwined by a twisted
  unitary of their probes, the twisted unitaries of the powers intertwine the passages of the powers;
* `restrict_twist`: the restrictions of these passages to intertwined sub-objects of the powers are intertwined;
* `appendInv_twist`, `powIncl_twist`: the products of words and the powers of intertwined unit realizations are
  intertwined by the twisted unitaries of the words;
* `cross_twist`: **the passage of a sub-object of a power through a realized sub-object, compressed by the realization,
  is intertwined** by the twisted unitaries of the two sub-objects (the form of `Alpha.liftCross`);
* `LiftTwist`, `subCross`: the slot action at two sub-objects of powers of two probes of a family (a twisted unitary
  of the probes intertwining their passages, realized units and range projections), and the crossing of two
  sub-objects in the form of `Alpha.liftCross`;
* `LiftTwist.range`, `incl_twist`, `letters_twist`, `lincl_twist`, `cross_twist`, `symm_of_twist`: the twisted
  unitary of the sub-objects, the intertwined inclusions, passages, realizations and crossings, and **the symmetry of
  the crossings passes from the images to the sub-objects**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords
open SymPlGH.Decision.Spaces (Word)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

namespace TwistIso

variable {X X' R R' : BimCat F}

/-- **The compression of a twisted unitary to isometric sub-objects** whose range projections it intertwines:
`ι'^* U ι`. -/
def compressTo (u : TwistIso a X X') (ι : R ⟶ X) (ι' : R' ⟶ X') (hι : ι ≫ adj ι = 𝟙 R)
    (hι' : ι' ≫ adj ι' = 𝟙 R') (h : u.U * mat (adj ι ≫ ι) = mat (adj ι' ≫ ι') * u.U) : TwistIso a R R' where
  U := (mat ι')ᴴ * u.U * mat ι
  adj_mul := by
    have e : (mat ι)ᴴ * mat ι = 1 := congrArg mat hι
    have p : mat ι' * (mat ι')ᴴ * u.U = u.U * (mat ι * (mat ι)ᴴ) := h.symm
    calc ((mat ι')ᴴ * u.U * mat ι)ᴴ * ((mat ι')ᴴ * u.U * mat ι)
        = (mat ι)ᴴ * u.Uᴴ * (mat ι' * (mat ι')ᴴ * u.U) * mat ι := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (mat ι)ᴴ * (u.Uᴴ * u.U) * (mat ι * ((mat ι)ᴴ * mat ι)) := by
          rw [p]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [u.adj_mul, e, Matrix.mul_one, Matrix.mul_one, e]
  mul_adj := by
    have e' : (mat ι')ᴴ * mat ι' = 1 := congrArg mat hι'
    have p : u.U * (mat ι * (mat ι)ᴴ) = mat ι' * (mat ι')ᴴ * u.U := h
    calc ((mat ι')ᴴ * u.U * mat ι) * ((mat ι')ᴴ * u.U * mat ι)ᴴ
        = (mat ι')ᴴ * (u.U * (mat ι * (mat ι)ᴴ)) * u.Uᴴ * mat ι' := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = ((mat ι')ᴴ * mat ι') * (mat ι')ᴴ * (u.U * u.Uᴴ) * mat ι' := by
          rw [p]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [u.mul_adj, e', Matrix.one_mul, Matrix.mul_one, e']
  left_comm k := by
    have h₁ := ι.left_comm k
    have h₂ := (adj ι').left_comm (a k)
    change (mat ι')ᴴ * X'.bim.left (a k) = R'.bim.left (a k) * (mat ι')ᴴ at h₂
    calc (mat ι')ᴴ * u.U * mat ι * R.bim.left k = (mat ι')ᴴ * (u.U * X.bim.left k) * mat ι := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h₁]; simp only [Matrix.mul_assoc]
      _ = R'.bim.left (a k) * ((mat ι')ᴴ * u.U * mat ι) := by
          rw [u.left_comm k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂]; simp only [Matrix.mul_assoc]
  right_comm k := by
    have h₁ := ι.right_comm (MulOpposite.op k)
    have h₂ := (adj ι').right_comm (MulOpposite.op (a k))
    change (mat ι')ᴴ * X'.bim.right (MulOpposite.op (a k)) = R'.bim.right (MulOpposite.op (a k)) * (mat ι')ᴴ at h₂
    calc (mat ι')ᴴ * u.U * mat ι * R.bim.right (MulOpposite.op k)
        = (mat ι')ᴴ * (u.U * X.bim.right (MulOpposite.op k)) * mat ι := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h₁]; simp only [Matrix.mul_assoc]
      _ = R'.bim.right (MulOpposite.op (a k)) * ((mat ι')ᴴ * u.U * mat ι) := by
          rw [u.right_comm k, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₂]; simp only [Matrix.mul_assoc]

/-- **The compressed twisted unitary is intertwined with the twisted unitary by the inclusions.** -/
theorem compressTo_comm (u : TwistIso a X X') (ι : R ⟶ X) (ι' : R' ⟶ X') (hι : ι ≫ adj ι = 𝟙 R)
    (hι' : ι' ≫ adj ι' = 𝟙 R') (h : u.U * mat (adj ι ≫ ι) = mat (adj ι' ≫ ι') * u.U) :
    u.U * mat ι = mat ι' * (u.compressTo ι ι' hι hι' h).U := by
  have e : (mat ι)ᴴ * mat ι = 1 := congrArg mat hι
  have p : u.U * (mat ι * (mat ι)ᴴ) = mat ι' * (mat ι')ᴴ * u.U := h
  change u.U * mat ι = mat ι' * ((mat ι')ᴴ * u.U * mat ι)
  calc u.U * mat ι = u.U * (mat ι * (mat ι)ᴴ) * mat ι := by
        rw [Matrix.mul_assoc u.U, Matrix.mul_assoc, e, Matrix.mul_one]
    _ = mat ι' * ((mat ι')ᴴ * u.U * mat ι) := by rw [p]; simp only [Matrix.mul_assoc]

/-- **Maps intertwined by twisted unitaries**: `U_Y f₁ = f₂ U_X`, the condition for `(f₁, f₂)` to be a map of
twisted correspondences. -/
def Intertwines {Y Y' : BimCat F} (uX : TwistIso a X X') (uY : TwistIso a Y Y') (f₁ : X ⟶ Y) (f₂ : X' ⟶ Y') :
    Prop :=
  uY.U * mat f₁ = mat f₂ * uX.U

/-- **Intertwined maps compose.** -/
theorem Intertwines.comp {Y Y' Z Z' : BimCat F} {uX : TwistIso a X X'} {uY : TwistIso a Y Y'}
    {uZ : TwistIso a Z Z'} {f₁ : X ⟶ Y} {f₂ : X' ⟶ Y'} {g₁ : Y ⟶ Z} {g₂ : Y' ⟶ Z'} (hf : uX.Intertwines uY f₁ f₂)
    (hg : uY.Intertwines uZ g₁ g₂) : uX.Intertwines uZ (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  unfold Intertwines at hf hg ⊢
  rw [mat_comp, mat_comp, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, ← Matrix.mul_assoc]

/-- **An endomorphism intertwined with the identity is the identity.** -/
theorem eq_id_of_comm {Y : BimCat F} (u : TwistIso a X Y) {f : X ⟶ X} {f' : Y ⟶ Y} (h : u.U * mat f = mat f' * u.U)
    (hf' : f' = 𝟙 Y) : f = 𝟙 X := by
  subst hf'
  apply mat_injective
  rw [mat_id, Matrix.one_mul] at h
  rw [mat_id, ← Matrix.one_mul (mat f), ← u.adj_mul, Matrix.mul_assoc, h, u.adj_mul]

end TwistIso

/-- **Two crossings intertwined with crossings composing to the identity compose to the identity.** -/
theorem pair_eq_id_of_twist {A₁ B₁ A₂ B₂ : BimCat F} (uA : TwistIso a A₁ A₂) (uB : TwistIso a B₁ B₂)
    {f₁ : A₁ ⊗ B₁ ⟶ B₁ ⊗ A₁} {g₁ : B₁ ⊗ A₁ ⟶ A₁ ⊗ B₁} {f₂ : A₂ ⊗ B₂ ⟶ B₂ ⊗ A₂} {g₂ : B₂ ⊗ A₂ ⟶ A₂ ⊗ B₂}
    (hf : (uB.tensor uA).U * mat f₁ = mat f₂ * (uA.tensor uB).U)
    (hg : (uA.tensor uB).U * mat g₁ = mat g₂ * (uB.tensor uA).U) (h₂ : f₂ ≫ g₂ = 𝟙 _) : f₁ ≫ g₁ = 𝟙 _ :=
  TwistIso.eq_id_of_comm (uA.tensor uB)
    (TwistIso.Intertwines.comp (uX := uA.tensor uB) (uY := uB.tensor uA) (uZ := uA.tensor uB) hf hg) h₂

variable {L : Type} {read : L → BimCat F} {act : ActualClass (dagger read (bimMonoidalDagger (F := F)))}
  (D : ChainData (dagger read (bimMonoidalDagger (F := F))) act)
  (uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (D.letter b))
    (SymPlGH.Decision.Spaces.Words.real read (D.letter b)))

/-! ### Words -/

include uL in
/-- **The product of two words is intertwined** by the twisted unitaries of the words. -/
theorem appendInv_twist : ∀ T T' : List Bool,
    (wordTwist D D uL (T ++ T')).U * mat (D.appendIso T T').inv.hom =
      mat (D.appendIso T T').inv.hom * ((wordTwist D D uL T).tensor (wordTwist D D uL T')).U
  | [], T' => ((λ_ (twWord D D uL T')).hom).comm
  | b :: T, T' =>
    ((α_ (twLetter D D uL b) (twWord D D uL T) (twWord D D uL T')).hom ≫
      (twLetter D D uL b ◁ (⟨(D.appendIso T T').inv.hom, (D.appendIso T T').inv.hom, appendInv_twist T T'⟩ :
        twWord D D uL T ⊗ twWord D D uL T' ⟶ twWord D D uL (T ++ T')))).comm

/-- **The comparison `(Wᵛ W)(Wᵛ W) → Wᵛ W Wᵛ W` of the realized units is intertwined** by the twisted unitaries of the
letters and of the word. -/
theorem pairWords_twist :
    TwistIso.Intertwines (((uL true).tensor (uL false)).tensor ((uL true).tensor (uL false)))
      (wordTwist D D uL [true, false, true, false]) D.pairWords.hom D.pairWords.hom :=
  (((twLetter D D uL true ◁ (ρ_ (twLetter D D uL false)).inv) ⊗ₘ
      (twLetter D D uL true ◁ (ρ_ (twLetter D D uL false)).inv)) ≫
    (⟨(D.appendIso [true, false] [true, false]).inv.hom, (D.appendIso [true, false] [true, false]).inv.hom,
      appendInv_twist D uL [true, false] [true, false]⟩ :
      twWord D D uL [true, false] ⊗ twWord D D uL [true, false] ⟶
        twWord D D uL ([true, false] ++ [true, false]))).comm

/-! ### Powers of probes -/

variable {s₁ s₂ : D.ProbeSide}
  (uP : TwistIso a (SymPlGH.Decision.Spaces.Words.real read s₁.probe.obj)
    (SymPlGH.Decision.Spaces.Words.real read s₂.probe.obj))

/-- **The twisted unitaries of the powers of the probes**: the balanced products of the twisted unitary of the
probes. -/
def powTwist : ∀ n, TwistIso a (SymPlGH.Decision.Spaces.Words.real read (s₁.power n))
    (SymPlGH.Decision.Spaces.Words.real read (s₂.power n))
  | 0 => TwistIso.unit F a
  | n + 1 => uP.tensor (powTwist n)

/-- The powers of the probes with the twisted unitary between them. -/
abbrev twPow (n : ℕ) : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read (s₁.power n), SymPlGH.Decision.Spaces.Words.real read (s₂.power n),
    powTwist D uP n⟩

/-- The probes with the twisted unitary between them. -/
abbrev twProbe : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read s₁.probe.obj, SymPlGH.Decision.Spaces.Words.real read s₂.probe.obj, uP⟩

variable (hP : ∀ b, ((uL b).tensor uP).U * mat (s₁.letterPassage b).map.hom =
  mat (s₂.letterPassage b).map.hom * (uP.tensor (uL b)).U)

include hP in
/-- **The passages of the powers of the probes through the letters are intertwined** by the twisted unitaries of the
powers and of the letters. -/
theorem powerPassage_twist (b : Bool) (n : ℕ) :
    ((uL b).tensor (powTwist D uP n)).U * mat (s₁.powerPassage b n).map.hom =
      mat (s₂.powerPassage b n).map.hom * ((powTwist D uP n).tensor (uL b)).U := by
  induction n with
  | zero => exact Twisted.Hom.comm ((λ_ (twLetter D D uL b)).hom ≫ (ρ_ (twLetter D D uL b)).inv)
  | succ n ih =>
    exact Twisted.Hom.comm ((α_ (twProbe D uP) (twPow D uP n) (twLetter D D uL b)).hom ≫
      (twProbe D uP ◁ (show twPow D uP n ⊗ twLetter D D uL b ⟶ twLetter D D uL b ⊗ twPow D uP n from
        ⟨(s₁.powerPassage b n).map.hom, (s₂.powerPassage b n).map.hom, ih⟩)) ≫
      (α_ (twProbe D uP) (twLetter D D uL b) (twPow D uP n)).inv ≫
      ((show twProbe D uP ⊗ twLetter D D uL b ⟶ twLetter D D uL b ⊗ twProbe D uP from
        ⟨(s₁.letterPassage b).map.hom, (s₂.letterPassage b).map.hom, hP b⟩) ▷ twPow D uP n) ≫
      (α_ (twLetter D D uL b) (twProbe D uP) (twPow D uP n)).hom)

/-! ### Sub-objects of the powers -/

variable (n : ℕ) {R₁ R₂ : Words read} (incl₁ : R₁ ⟶ s₁.power n) (incl₂ : R₂ ⟶ s₂.power n)
  (uR : TwistIso a (SymPlGH.Decision.Spaces.Words.real read R₁) (SymPlGH.Decision.Spaces.Words.real read R₂))
  (hincl : (powTwist D uP n).U * mat incl₁.hom = mat incl₂.hom * uR.U)

/-- The sub-objects with the twisted unitary between them. -/
abbrev twSub : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read R₁, SymPlGH.Decision.Spaces.Words.real read R₂, uR⟩

/-- The inclusions of the sub-objects as a map of twisted correspondences. -/
abbrev twIncl : twSub uR ⟶ twPow D uP n := ⟨incl₁.hom, incl₂.hom, hincl⟩

include hP hincl in
/-- **The restrictions of the passages of the powers to intertwined sub-objects are intertwined.** -/
theorem restrict_twist (b : Bool)
    (iso₁ : incl₁ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint incl₁ = 𝟙 R₁)
    (comm₁ : (((dagger read (bimMonoidalDagger (F := F))).adjoint incl₁ ≫ incl₁) ▷ D.letter b) ≫
      (s₁.powerPassage b n).map =
        (s₁.powerPassage b n).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint incl₁ ≫ incl₁)))
    (iso₂ : incl₂ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint incl₂ = 𝟙 R₂)
    (comm₂ : (((dagger read (bimMonoidalDagger (F := F))).adjoint incl₂ ≫ incl₂) ▷ D.letter b) ≫
      (s₂.powerPassage b n).map =
        (s₂.powerPassage b n).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint incl₂ ≫ incl₂))) :
    ((uL b).tensor uR).U * mat ((s₁.powerPassage b n).restrict incl₁ iso₁ comm₁).map.hom =
      mat ((s₂.powerPassage b n).restrict incl₂ iso₂ comm₂).map.hom * (uR.tensor (uL b)).U :=
  Twisted.Hom.comm ((twIncl D uP n incl₁ incl₂ uR hincl ▷ twLetter D D uL b) ≫
    (show twPow D uP n ⊗ twLetter D D uL b ⟶ twLetter D D uL b ⊗ twPow D uP n from
      ⟨(s₁.powerPassage b n).map.hom, (s₂.powerPassage b n).map.hom, powerPassage_twist D uL uP hP b n⟩) ≫
    (twLetter D D uL b ◁ Twisted.Hom.adj (twIncl D uP n incl₁ incl₂ uR hincl)))

/-! ### Realizations -/

/-- **The powers of intertwined unit realizations are intertwined** by the twisted unitaries of the power words and
of the powers. -/
theorem powIncl_twist {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (UR : ∀ k, D.UnitRealization (S k))
    (k₁ k₂ : Pk)
    (uQ : TwistIso a (SymPlGH.Decision.Spaces.Words.real read (S k₁).probe.obj)
      (SymPlGH.Decision.Spaces.Words.real read (S k₂).probe.obj))
    (hr : TwistIso.Intertwines uQ (wordTwist D D uL [true, false, true, false]) (UR k₁).incl.hom
      (UR k₂).incl.hom) (n : ℕ) :
    TwistIso.Intertwines (powTwist D uQ n) (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] n))
      (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ n).hom
      (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ n).hom := by
  induction n with
  | zero => exact Twisted.Hom.comm (𝟙 (twWord D D uL []))
  | succ n ih =>
    exact Twisted.Hom.comm
      (((show twProbe D uQ ⟶ twWord D D uL [true, false, true, false] from
          ⟨(UR k₁).incl.hom, (UR k₂).incl.hom, hr⟩) ⊗ₘ
        (show twPow D uQ n ⟶ twWord D D uL (Detectors.Alpha.pw [true, false, true, false] n) from
          ⟨(Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ n).hom,
            (Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ n).hom, ih⟩)) ≫
      (show twWord D D uL [true, false, true, false] ⊗ twWord D D uL (Detectors.Alpha.pw [true, false, true, false] n)
          ⟶ twWord D D uL ([true, false, true, false] ++ Detectors.Alpha.pw [true, false, true, false] n) from
        ⟨(D.appendIso [true, false, true, false] (Detectors.Alpha.pw [true, false, true, false] n)).inv.hom,
          (D.appendIso [true, false, true, false] (Detectors.Alpha.pw [true, false, true, false] n)).inv.hom,
          appendInv_twist D uL _ _⟩))

/-! ### Crossings -/

variable {Y₁ Y₂ : Words read} (p₁ : ∀ b, Passage (dagger read (bimMonoidalDagger (F := F))) R₁ (D.letter b))
  (p₂ : ∀ b, Passage (dagger read (bimMonoidalDagger (F := F))) R₂ (D.letter b))

/-- **The passage of a sub-object of a power through a realized sub-object, compressed by the realization, is
intertwined** by the twisted unitaries of the two sub-objects (the form of `Alpha.liftCross`). -/
theorem cross_twist (hp : ∀ b, ((uL b).tensor uR).U * mat (p₁ b).map.hom = mat (p₂ b).map.hom * (uR.tensor (uL b)).U)
    (T : List Bool) (ι₁ : Y₁ ⟶ D.wordObj T) (ι₂ : Y₂ ⟶ D.wordObj T)
    (uY : TwistIso a (SymPlGH.Decision.Spaces.Words.real read Y₁) (SymPlGH.Decision.Spaces.Words.real read Y₂))
    (hι : (wordTwist D D uL T).U * mat ι₁.hom = mat ι₂.hom * uY.U) :
    (uY.tensor uR).U * mat ((R₁ ◁ ι₁) ≫ (D.cablePassage p₁ T).map ≫
        ((dagger read (bimMonoidalDagger (F := F))).adjoint ι₁ ▷ R₁)).hom =
      mat ((R₂ ◁ ι₂) ≫ (D.cablePassage p₂ T).map ≫
        ((dagger read (bimMonoidalDagger (F := F))).adjoint ι₂ ▷ R₂)).hom * (uR.tensor uY).U :=
  Twisted.Hom.comm ((twSub uR ◁ (show twSub uY ⟶ twWord D D uL T from ⟨ι₁.hom, ι₂.hom, hι⟩)) ≫
    (show twSub uR ⊗ twWord D D uL T ⟶ twWord D D uL T ⊗ twSub uR from
      ⟨(D.cablePassage p₁ T).map.hom, (D.cablePassage p₂ T).map.hom, cablePassage_twist D D uL p₁ p₂ uR hp T⟩) ≫
    (Twisted.Hom.adj (show twSub uY ⟶ twWord D D uL T from ⟨ι₁.hom, ι₂.hom, hι⟩) ▷ twSub uR))

/-! ### Sub-objects of the powers of the probes of a family -/

section LiftTwist

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (UR : ∀ k, D.UnitRealization (S k))

/-- **The slot action at two sub-objects of powers of two probes of a family** (Lemmas 13.27 and 15.16): a twisted
unitary of the probes intertwining their passages through the letters, their realized units and the range
projections of the two sub-objects. -/
structure LiftTwist (m : ℕ) (k₁ k₂ : Pk) {X₁ X₂ : Words read} (j₁ : X₁ ⟶ (S k₁).power m)
    (j₂ : X₂ ⟶ (S k₂).power m) where
  /-- The twisted unitary of the probes. -/
  uP : TwistIso a (SymPlGH.Decision.Spaces.Words.real read (S k₁).probe.obj)
    (SymPlGH.Decision.Spaces.Words.real read (S k₂).probe.obj)
  /-- The passages of the probes through the letters are intertwined. -/
  letters : ∀ b, ((uL b).tensor uP).U * mat ((S k₁).letterPassage b).map.hom =
    mat ((S k₂).letterPassage b).map.hom * (uP.tensor (uL b)).U
  /-- The realized units of the probes are intertwined. -/
  real : TwistIso.Intertwines uP (wordTwist D D uL [true, false, true, false]) (UR k₁).incl.hom (UR k₂).incl.hom
  /-- The range projections of the sub-objects are intertwined. -/
  proj : (powTwist D uP m).U * mat (adj j₁.hom ≫ j₁.hom) = mat (adj j₂.hom ≫ j₂.hom) * (powTwist D uP m).U

/-- **The passage of a sub-object of a power of a probe through the realization of a sub-object of a power of a probe
of the family**, compressed by the realization (the form of `Alpha.liftCross`). -/
abbrev subCross {m m' : ℕ} {k k' : Pk} {X X' : Words read} (j : X ⟶ (S k).power m)
    (iso : j ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j = 𝟙 X)
    (c : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j ≫ j) ▷ D.letter b) ≫
      ((S k).powerPassage b m).map =
        ((S k).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j ≫ j)))
    (j' : X' ⟶ (S k').power m') : X ⊗ X' ⟶ X' ⊗ X :=
  (X ◁ (j' ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k' m')) ≫
    (D.cablePassage (fun b => ((S k).powerPassage b m).restrict j iso (c b))
      (Detectors.Alpha.pw (UR k').toReal.word m')).map ≫
    ((dagger read (bimMonoidalDagger (F := F))).adjoint (j' ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k' m') ▷
      X)

namespace LiftTwist

variable {D uL UR} {m m' : ℕ} {k₁ k₂ k₃ k₄ : Pk} {X₁ X₂ X₃ X₄ : Words read} {j₁ : X₁ ⟶ (S k₁).power m}
  {j₂ : X₂ ⟶ (S k₂).power m} {j₃ : X₃ ⟶ (S k₃).power m'} {j₄ : X₄ ⟶ (S k₄).power m'}
  (T : LiftTwist D uL UR m k₁ k₂ j₁ j₂)
  (iso₁ : j₁ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₁ = 𝟙 X₁)
  (iso₂ : j₂ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₂ = 𝟙 X₂)

/-- **The twisted unitary of the sub-objects**: the compression of that of the powers. -/
def range : TwistIso a (SymPlGH.Decision.Spaces.Words.real read X₁) (SymPlGH.Decision.Spaces.Words.real read X₂) :=
  (powTwist D T.uP m).compressTo j₁.hom j₂.hom (congrArg InducedCategory.Hom.hom iso₁)
    (congrArg InducedCategory.Hom.hom iso₂) T.proj

/-- **The inclusions of the sub-objects are intertwined.** -/
theorem incl_twist : TwistIso.Intertwines (T.range iso₁ iso₂) (powTwist D T.uP m) j₁.hom j₂.hom :=
  TwistIso.compressTo_comm _ _ _ _ _ T.proj

/-- **The passages of the sub-objects through the letters are intertwined.** -/
theorem letters_twist (b : Bool)
    (c₁ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁) ▷ D.letter b) ≫
      ((S k₁).powerPassage b m).map =
        ((S k₁).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁)))
    (c₂ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂) ▷ D.letter b) ≫
      ((S k₂).powerPassage b m).map =
        ((S k₂).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂))) :
    ((uL b).tensor (T.range iso₁ iso₂)).U * mat (((S k₁).powerPassage b m).restrict j₁ iso₁ (c₁ b)).map.hom =
      mat (((S k₂).powerPassage b m).restrict j₂ iso₂ (c₂ b)).map.hom * ((T.range iso₁ iso₂).tensor (uL b)).U :=
  restrict_twist D uL T.uP T.letters m j₁ j₂ (T.range iso₁ iso₂) (T.incl_twist iso₁ iso₂) b iso₁ (c₁ b) iso₂ (c₂ b)

/-- **The realizations of the sub-objects are intertwined**: the inclusions followed by the powers of the realized
units. -/
theorem lincl_twist :
    TwistIso.Intertwines (T.range iso₁ iso₂) (wordTwist D D uL (Detectors.Alpha.pw [true, false, true, false] m))
      (j₁ ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₁ m).hom
      (j₂ ≫ Detectors.Alpha.powIncl (fun k => (UR k).toReal) k₂ m).hom :=
  TwistIso.Intertwines.comp (T.incl_twist iso₁ iso₂) (powIncl_twist D uL UR k₁ k₂ T.uP T.real m)

/-- **The crossings of the sub-objects are intertwined** (Lemmas 15.16 and 13.27). -/
theorem cross_twist (U : LiftTwist D uL UR m' k₃ k₄ j₃ j₄)
    (iso₃ : j₃ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₃ = 𝟙 X₃)
    (iso₄ : j₄ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₄ = 𝟙 X₄)
    (c₁ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁) ▷ D.letter b) ≫
      ((S k₁).powerPassage b m).map =
        ((S k₁).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁)))
    (c₂ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂) ▷ D.letter b) ≫
      ((S k₂).powerPassage b m).map =
        ((S k₂).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂))) :
    TwistIso.Intertwines ((T.range iso₁ iso₂).tensor (U.range iso₃ iso₄))
      ((U.range iso₃ iso₄).tensor (T.range iso₁ iso₂)) (subCross D UR j₁ iso₁ c₁ j₃).hom
      (subCross D UR j₂ iso₂ c₂ j₄).hom :=
  BimCat.cross_twist D uL (T.range iso₁ iso₂) (fun b => ((S k₁).powerPassage b m).restrict j₁ iso₁ (c₁ b))
    (fun b => ((S k₂).powerPassage b m).restrict j₂ iso₂ (c₂ b)) (fun b => T.letters_twist iso₁ iso₂ b c₁ c₂)
    (Detectors.Alpha.pw [true, false, true, false] m') _ _ (U.range iso₃ iso₄) (U.lincl_twist iso₃ iso₄)

include T in
/-- **The symmetry of the crossings passes from the images to the sub-objects** (Lemmas 15.16 and 13.27). -/
theorem symm_of_twist (U : LiftTwist D uL UR m' k₃ k₄ j₃ j₄)
    (iso₃ : j₃ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₃ = 𝟙 X₃)
    (iso₄ : j₄ ≫ (dagger read (bimMonoidalDagger (F := F))).adjoint j₄ = 𝟙 X₄)
    (c₁ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁) ▷ D.letter b) ≫
      ((S k₁).powerPassage b m).map =
        ((S k₁).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₁ ≫ j₁)))
    (c₂ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂) ▷ D.letter b) ≫
      ((S k₂).powerPassage b m).map =
        ((S k₂).powerPassage b m).map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₂ ≫ j₂)))
    (c₃ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₃ ≫ j₃) ▷ D.letter b) ≫
      ((S k₃).powerPassage b m').map =
        ((S k₃).powerPassage b m').map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₃ ≫ j₃)))
    (c₄ : ∀ b, (((dagger read (bimMonoidalDagger (F := F))).adjoint j₄ ≫ j₄) ▷ D.letter b) ≫
      ((S k₄).powerPassage b m').map =
        ((S k₄).powerPassage b m').map ≫ (D.letter b ◁ ((dagger read (bimMonoidalDagger (F := F))).adjoint j₄ ≫ j₄)))
    (h : subCross D UR j₂ iso₂ c₂ j₄ ≫ subCross D UR j₄ iso₄ c₄ j₂ = 𝟙 _) :
    subCross D UR j₁ iso₁ c₁ j₃ ≫ subCross D UR j₃ iso₃ c₃ j₁ = 𝟙 _ := by
  have h' := congrArg InducedCategory.Hom.hom h
  exact InducedCategory.hom_ext (pair_eq_id_of_twist (T.range iso₁ iso₂) (U.range iso₃ iso₄)
    (T.cross_twist iso₁ iso₂ U iso₃ iso₄ c₁ c₂) (U.cross_twist iso₃ iso₄ T iso₁ iso₂ c₃ c₄) h')

end LiftTwist

end LiftTwist

end BimCat

end SymPlGH.Evaluation.Odd.Chains
