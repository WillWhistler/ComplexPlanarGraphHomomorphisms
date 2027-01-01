module

public import SymPlGH.Evaluation.Odd.Fine.RefChainRealize
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# Maps at a corner carried to a corner of a refined reference (Lemma 15.17)

See Lemma 15.17.

Let `Cn` be a column chain from the reference of a slot resolution `R` into a refined reference `(m', η')`, `V` a corner
of the old reference and `V'` a corner of the refined one. A map `g` at the corner `V` commuting with the compressed
left actions is extended to the whole old reference (`cornerExtend`), where it commutes with the left multiplications
(`leftLin_cornerExtend`); it is realized along the chain and cut by `V'` (`refineMat`).

* `refineMat_mul`, `refineMat_conjTranspose`: the refined map is multiplicative and preserves adjoints;
* `refineMat_left`: it commutes with the compressed left actions of the refined reference;
* `refineMat_right`: it commutes with the compressed right actions of the refined reference through the passages of the
  two carriers when the realization does (`RefChain.Natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open scoped Kronecker

section Kron

variable {A B D : Type} [Fintype B] {Y : Type} [Fintype Y] [DecidableEq Y]

theorem cornerKron_mul (P : Matrix A B ℂ) (Q : Matrix B D ℂ) :
    (P ⊗ₖ (1 : Matrix Y Y ℂ)) * (Q ⊗ₖ (1 : Matrix Y Y ℂ)) = (P * Q) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end Kron

section Corner

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {r : ℕ} {V : Matrix X (Fin r) ℂ}
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

variable (m V) in
/-- A map at the corner `V` commuting with the compressed left actions of the reference. -/
def CornerLeftComm (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) : Prop :=
  ∀ T ∈ regularAlg m laws, g * ((Vᴴ * T * V) ⊗ₖ (1 : Matrix Y Y ℂ)) = ((Vᴴ * T * V) ⊗ₖ (1 : Matrix Z Z ℂ)) * g

variable (V) in
/-- **The extension of a map at a corner to the whole reference**: `(V ⊗ 1) g (Vᴴ ⊗ 1)`. -/
def cornerExtend (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) : Matrix (X × Z) (X × Y) ℂ :=
  (V ⊗ₖ (1 : Matrix Z Z ℂ)) * g * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ))

/-- **The extension commutes with the left multiplications of the reference.** -/
theorem leftLin_cornerExtend (hV : CornerData (regularAlg m laws) V) {g : Matrix (Fin r × Z) (Fin r × Y) ℂ}
    (hg : CornerLeftComm m laws V g) : LeftLin m (cornerExtend V g) := by
  intro a
  have hL : frobeniusLeftAction m a ∈ regularAlg m laws := frobeniusLeftAction_intertwines _ _ laws.assoc
  set L := frobeniusLeftAction m a
  unfold cornerExtend
  calc (V ⊗ₖ (1 : Matrix Z Z ℂ)) * g * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * (L ⊗ₖ (1 : Matrix Y Y ℂ))
      = (V ⊗ₖ (1 : Matrix Z Z ℂ)) * g * ((Vᴴ * L * V) ⊗ₖ (1 : Matrix Y Y ℂ)) * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (Vᴴ ⊗ₖ _), cornerKron_mul, Matrix.mul_assoc _ (_ ⊗ₖ _),
          cornerKron_mul, corner_left laws hV hL]
    _ = (V ⊗ₖ (1 : Matrix Z Z ℂ)) * ((Vᴴ * L * V) ⊗ₖ (1 : Matrix Z Z ℂ)) * g * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc (V ⊗ₖ _) g, hg L hL, ← Matrix.mul_assoc]
    _ = (L ⊗ₖ (1 : Matrix Z Z ℂ)) * ((V ⊗ₖ (1 : Matrix Z Z ℂ)) * g * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [cornerKron_mul, ← corner_right laws hV hL, ← cornerKron_mul]
        simp only [Matrix.mul_assoc]

theorem cornerExtend_mul (hV : CornerData (regularAlg m laws) V) {W : Type} [Fintype W] [DecidableEq W]
    (g : Matrix (Fin r × W) (Fin r × Z) ℂ) (h : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    cornerExtend V (g * h) = cornerExtend V g * cornerExtend V h := by
  unfold cornerExtend
  have e : (Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 := by
    rw [cornerKron_mul, hV.iso, one_kronecker_one]
  calc (V ⊗ₖ (1 : Matrix W W ℂ)) * (g * h) * (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ))
      = (V ⊗ₖ (1 : Matrix W W ℂ)) * g * ((Vᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (V ⊗ₖ (1 : Matrix Z Z ℂ))) * h *
          (Vᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by rw [e, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem cornerExtend_conjTranspose (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    cornerExtend V gᴴ = (cornerExtend V g)ᴴ := by
  unfold cornerExtend
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem cornerExtend_one : cornerExtend V (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ) = (V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  unfold cornerExtend
  rw [Matrix.mul_one, cornerKron_mul]

theorem cornerLeftComm_mul {W : Type} [Fintype W] [DecidableEq W] {g : Matrix (Fin r × W) (Fin r × Z) ℂ}
    {h : Matrix (Fin r × Z) (Fin r × Y) ℂ} (hg : CornerLeftComm m laws V g) (hh : CornerLeftComm m laws V h) :
    CornerLeftComm m laws V (g * h) := by
  intro T hT
  rw [Matrix.mul_assoc, hh T hT, ← Matrix.mul_assoc, hg T hT, Matrix.mul_assoc]

theorem cornerLeftComm_one : CornerLeftComm m laws V (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ) := by
  intro T _
  rw [Matrix.one_mul, Matrix.mul_one]

theorem cornerLeftComm_conjTranspose {g : Matrix (Fin r × Z) (Fin r × Y) ℂ} (hg : CornerLeftComm m laws V g) :
    CornerLeftComm m laws V gᴴ := by
  intro T hT
  have hT' : Tᴴ ∈ regularAlg m laws := by
    have := star_mem hT
    rwa [star_eq_conjTranspose] at this
  have e := congrArg conjTranspose (hg Tᴴ hT')
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc] at e
  simp only [Matrix.mul_assoc]
  exact e.symm

/-- **A matrix of the regular algebra commutes with a map commuting with the left multiplications.** -/
theorem leftLin_comm_regular {F : Matrix (X × Z) (X × Y) ℂ} (hF : LeftLin m F) {S : Matrix X X ℂ}
    (hS : S ∈ regularAlg m laws) : F * (S ⊗ₖ (1 : Matrix Y Y ℂ)) = (S ⊗ₖ (1 : Matrix Z Z ℂ)) * F := by
  rw [IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one S) hS]
  exact hF _

/-- **The cut by an element of the regular algebra commutes with the opened right actions.** -/
theorem openedRight_comm_corner {c : Matrix (Y × X) (X × Y) ℂ} (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (passMul : ∀ y' v x y'' y, ∑ t, c (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c (y₁, s) (y'', y) * c (y', t) (x, y₁) * m v (t, s))
    {S : Matrix X X ℂ} (hS : S ∈ regularAlg m laws) (T : Matrix X X ℂ) :
    (S ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T = openedRight m η c T * (S ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [openedRight_eq_rightActM cu cu' passMul]
  exact kron_comm_rightActM laws hS _ cᴴ

end Corner

section Refine

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {k' : ℕ} {m' : Matrix (Fin k') (Fin k' × Fin k') ℂ} {η' : Matrix (Fin k') Unit ℂ}
  (Cn : RefChain R m' η') {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

variable (V V') in
/-- **A map at the corner `V` carried to the corner `V'` of the refined reference**: extended to the whole old
reference, realized along the chain and cut by `V'`. -/
def refineMat (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) : Matrix (Fin r' × Z) (Fin r' × Y) ℂ :=
  (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * Cn.realizeMat (cornerExtend V g) * (V' ⊗ₖ (1 : Matrix Y Y ℂ))

variable (hV : CornerData R.refAlg V) (hV' : CornerData (regularAlg m' Cn.laws) V')
  (hp' : V' * V'ᴴ ∈ regularAlg m' Cn.laws)

include hV hV' hp' in
/-- **The refined map is multiplicative.** -/
theorem refineMat_mul {g : Matrix (Fin r × W) (Fin r × Z) ℂ} {h : Matrix (Fin r × Z) (Fin r × Y) ℂ}
    (hg : CornerLeftComm (F.compMulOf sort R.ι) R.specialDaggerFrobenius V g)
    (hh : CornerLeftComm (F.compMulOf sort R.ι) R.specialDaggerFrobenius V h) :
    refineMat Cn V V' (g * h) = refineMat Cn V V' g * refineMat Cn V V' h := by
  have lg := leftLin_cornerExtend R.specialDaggerFrobenius hV hg
  have lh := leftLin_cornerExtend R.specialDaggerFrobenius hV hh
  unfold refineMat
  rw [cornerExtend_mul R.specialDaggerFrobenius hV, Cn.realizeMat_mul lh lg]
  have comm := leftLin_comm_regular Cn.laws (Cn.leftLin_realizeMat (cornerExtend V g)) hp'
  calc (V'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (Cn.realizeMat (cornerExtend V g) * Cn.realizeMat (cornerExtend V h)) *
        (V' ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((V'ᴴ * (V' * V'ᴴ)) ⊗ₖ (1 : Matrix W W ℂ)) * Cn.realizeMat (cornerExtend V g) *
          Cn.realizeMat (cornerExtend V h) * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← Matrix.mul_assoc V'ᴴ, hV'.iso, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = (V'ᴴ ⊗ₖ (1 : Matrix W W ℂ)) * (((V' * V'ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * Cn.realizeMat (cornerExtend V g)) *
          Cn.realizeMat (cornerExtend V h) * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [← cornerKron_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← comm, ← cornerKron_mul]; simp only [Matrix.mul_assoc]

include hV in
/-- **The refined map preserves adjoints.** -/
theorem refineMat_conjTranspose {g : Matrix (Fin r × Z) (Fin r × Y) ℂ}
    (hg : CornerLeftComm (F.compMulOf sort R.ι) R.specialDaggerFrobenius V g) :
    refineMat Cn V V' gᴴ = (refineMat Cn V V' g)ᴴ := by
  unfold refineMat
  rw [cornerExtend_conjTranspose, Cn.realizeMat_conjTranspose (leftLin_cornerExtend R.specialDaggerFrobenius hV hg)]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

include hV' in
/-- **The refined map commutes with the compressed left actions of the refined reference.** -/
theorem refineMat_left (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) {T : Matrix (Fin k') (Fin k') ℂ}
    (hT : T ∈ regularAlg m' Cn.laws) :
    refineMat Cn V V' g * ((V'ᴴ * T * V') ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((V'ᴴ * T * V') ⊗ₖ (1 : Matrix Z Z ℂ)) * refineMat Cn V V' g := by
  have comm := leftLin_comm_regular Cn.laws (Cn.leftLin_realizeMat (cornerExtend V g)) hT
  have f1 : (V' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V'ᴴ * T * V') ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (T ⊗ₖ (1 : Matrix Y Y ℂ)) * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [cornerKron_mul, cornerKron_mul, ← corner_right Cn.laws hV' hT]
  have f3 : (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * (T ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((V'ᴴ * T * V') ⊗ₖ (1 : Matrix Z Z ℂ)) * (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) := by
    rw [cornerKron_mul, cornerKron_mul, corner_left Cn.laws hV' hT]
  unfold refineMat
  set A := V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)
  set B := V' ⊗ₖ (1 : Matrix Y Y ℂ)
  set C := V'ᴴ * T * V'
  set G := Cn.realizeMat (cornerExtend V g)
  simp only [Matrix.mul_assoc]
  rw [f1, ← Matrix.mul_assoc G, comm, Matrix.mul_assoc, ← Matrix.mul_assoc A, f3]
  simp only [Matrix.mul_assoc]

include hV' hp' in
/-- **The refined map commutes with the compressed right actions of the refined reference** when the realization
commutes with the opened right actions through the passages `cY`, `cZ` of the two carriers. -/
theorem refineMat_right {cY : Matrix (Y × Fin k') (Fin k' × Y) ℂ} {cZ : Matrix (Z × Fin k') (Fin k' × Z) ℂ}
    (cuZ : cZᴴ * cZ = 1) (cuZ' : cZ * cZᴴ = 1)
    (passMulZ : ∀ y' v x y'' y, ∑ t, cZ (y', v) (t, y) * m' t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, cZ (y₁, s) (y'', y) * cZ (y', t) (x, y₁) * m' v (t, s))
    (cuY : cYᴴ * cY = 1) (cuY' : cY * cYᴴ = 1)
    (passMulY : ∀ y' v x y'' y, ∑ t, cY (y', v) (t, y) * m' t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, cY (y₁, s) (y'', y) * cY (y', t) (x, y₁) * m' v (t, s))
    (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) (hn : Cn.Natural cY cZ (cornerExtend V g)) (t : regularAlg m' Cn.laws) :
    refineMat Cn V V' g * ((V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix Z Z ℂ))) * refineMat Cn V V' g := by
  have cG := leftLin_comm_regular Cn.laws (Cn.leftLin_realizeMat (cornerExtend V g)) hp'
  have cY' := openedRight_comm_corner Cn.laws cuY cuY' passMulY hp' (t : Matrix (Fin k') (Fin k') ℂ)
  have cZ' := openedRight_comm_corner Cn.laws cuZ cuZ' passMulZ hp' (t : Matrix (Fin k') (Fin k') ℂ)
  have iso : V'ᴴ * (V' * V'ᴴ) = V'ᴴ := by rw [← Matrix.mul_assoc, hV'.iso, Matrix.one_mul]
  have hnt := hn t
  unfold refineMat
  set G := Cn.realizeMat (cornerExtend V g)
  set oY := openedRight m' η' cY (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight m' η' cZ (t : Matrix (Fin k') (Fin k') ℂ)
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)
  have g1 : (V' ⊗ₖ (1 : Matrix Y Y ℂ)) * (V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = PY := cornerKron_mul _ _
  have g4 : (V' ⊗ₖ (1 : Matrix Z Z ℂ)) * (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) = PZ := cornerKron_mul _ _
  have g3 : (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * PZ = V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ) := by
    rw [cornerKron_mul, iso]
  set A := V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)
  set AY := V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)
  set B := V' ⊗ₖ (1 : Matrix Y Y ℂ)
  set BZ := V' ⊗ₖ (1 : Matrix Z Z ℂ)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B AY, g1, ← Matrix.mul_assoc G PY, cG, Matrix.mul_assoc, ← Matrix.mul_assoc A PZ, g3,
    ← Matrix.mul_assoc G oY, hnt, Matrix.mul_assoc, ← Matrix.mul_assoc BZ A, g4, ← Matrix.mul_assoc oZ PZ, ← cZ',
    Matrix.mul_assoc, ← Matrix.mul_assoc A PZ, g3]

end Refine

end SymPlGH.Evaluation.Odd.Fine
