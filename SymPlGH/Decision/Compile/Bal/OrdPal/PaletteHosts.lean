module

public import SymPlGH.Evaluation.Ordinary.OddStrand
public import SymPlGH.Decision.Spaces.Diagram

/-!
# The hosts of the palette in the class chart

Section 43 (the parity palette of Section 17 on `A, X`; both sorts have their
coordinate cups and caps, so all adjoints and bends are native), Section 17
(the sorts `A` and `X` with the class basis, `X` presented on the even word `A A` by `W_f`, and the tilde `F̃`
of a typed coupon, an actual coupon on even words) and the realization of the palette.

A word of sorts (`Word Bool`, `false` for `A`, `true` for `X`) has a class word, one class letter per sort
(`classWord`), and a host word, a letter for `A` and a pair of letters for `X` (`hostWord`). The chart of a
word of sorts (`chart`) is the identity on `A` and the presenting isometry `j = oddIso D φ` on `X`, tensored
along the word; it is an isometry (`chart_isometry`). The host of a map between class words is its
compression `ι_w g ι_v*` (`hostOf`); it is multiplicative, compatible with adjoints and tensor products, and
carries the coherence maps to the coherence maps of the host words restricted to the ranges
(`hostOf_mul`, `hostOf_conjTranspose`, `hostOf_kronecker`, `hostOf_one`).

A family of maps between words closed under composition, tensor products and adjoints, with identities and
coherence maps (`ClosedMaps`, for instance the generated maps of an alphabet, `ClosedMaps.ofAlphabet`), is a
target for hosts: the class maps whose host lies in the family are closed under the same operations
(`HostIn`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped BigOperators Kronecker

/-! ### Closed families of maps between words -/

/-- **A closed family of maps between words**: subspaces containing the identities and the coherence maps,
closed under composition, tensor products and adjoints. -/
structure ClosedMaps (d : Unit → ℕ) where
  /-- The maps of the family between two words. -/
  S : ∀ X Y : Word Unit, Submodule ℂ (Word.Mat d X Y)
  one : ∀ X, (1 : Word.Mat d X X) ∈ S X X
  assoc : ∀ X Y Z, ofEquiv (Equiv.prodAssoc (Index d X) (Index d Y) (Index d Z)) ∈
    S (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  unitL : ∀ X, ofEquiv (Equiv.uniqueProd (Index d X) Unit) ∈ S (.tensor .empty X) X
  unitR : ∀ X, ofEquiv (Equiv.prodUnique (Index d X) Unit) ∈ S (.tensor X .empty) X
  comp : ∀ {X Y Z : Word Unit} {g : Word.Mat d X Y} {h : Word.Mat d Y Z}, g ∈ S X Y → h ∈ S Y Z →
    h * g ∈ S X Z
  tensor : ∀ {X Y Z W : Word Unit} {g : Word.Mat d X Y} {h : Word.Mat d Z W}, g ∈ S X Y → h ∈ S Z W →
    (g ⊗ₖ h : Word.Mat d (.tensor X Z) (.tensor Y W)) ∈ S (.tensor X Z) (.tensor Y W)
  adjoint : ∀ {X Y : Word Unit} {g : Word.Mat d X Y}, g ∈ S X Y → gᴴ ∈ S Y X

/-- **The generated maps of an alphabet** form a closed family. -/
def ClosedMaps.ofAlphabet (F : Alphabet Unit) : ClosedMaps F.dim where
  S := F.homSpan
  one := F.one_mem
  assoc X Y Z := F.read_mem (.assoc X Y Z)
  unitL X := F.read_mem (.unitL X)
  unitR X := F.read_mem (.unitR X)
  comp := F.comp_mem
  tensor := F.tensor_mem
  adjoint := F.adjoint_mem

/-! ### Words of sorts and their charts -/

/-- The class word of a word of sorts: one class letter per sort. -/
@[reducible] def classWord : Word Bool → Word Unit
  | .empty => .empty
  | .letter _ => .letter ()
  | .tensor v w => .tensor (classWord v) (classWord w)

/-- The host word of a word of sorts: a letter for `A`, a pair of letters for `X`. -/
@[reducible] def hostWord : Word Bool → Word Unit
  | .empty => .empty
  | .letter false => .letter ()
  | .letter true => .tensor (.letter ()) (.letter ())
  | .tensor v w => .tensor (hostWord v) (hostWord w)

/-- The letter dimension `n` of the class letter. -/
abbrev cdim (n : ℕ) : Unit → ℕ := fun _ => n

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- **The chart of a word of sorts**: the identity on `A`, the presenting isometry `j` on `X`. -/
def chart : (w : Word Bool) → Matrix (Index (cdim n) (hostWord w)) (Index (cdim n) (classWord w)) ℂ
  | .empty => (1 : Matrix Unit Unit ℂ)
  | .letter false => (1 : Matrix (Fin n) (Fin n) ℂ)
  | .letter true => oddIso D φ
  | .tensor v w => chart v ⊗ₖ chart w

variable {φ}

/-- For a unit vector `φ`, the chart of every Boolean word is an isometry. -/
theorem chart_isometry (hφ : ∑ b, star (φ b) * φ b = 1) :
    ∀ w : Word Bool, (chart D φ w)ᴴ * chart D φ w = 1
  | .empty => by simp [chart]
  | .letter false => by simp [chart]
  | .letter true => oddIso_isometry D hφ
  | .tensor v w => by
    rw [chart, conjTranspose_kronecker, ← mul_kronecker_mul, chart_isometry hφ v, chart_isometry hφ w,
      one_kronecker_one]

variable (φ)

/-- **The host of a map between class words**: its compression `ι_w g ι_v*` by the charts. -/
def hostOf {v w : Word Bool} (g : Word.Mat (cdim n) (classWord v) (classWord w)) :
    Word.Mat (cdim n) (hostWord v) (hostWord w) :=
  chart D φ w * g * (chart D φ v)ᴴ

/-- The range projection of the chart of a word of sorts. -/
def chartRange (w : Word Bool) : Word.Mat (cdim n) (hostWord w) (hostWord w) := chart D φ w * (chart D φ w)ᴴ

variable {D φ}

/-- For a unit vector `φ`, the host of a product is the product of the hosts. -/
theorem hostOf_mul (hφ : ∑ b, star (φ b) * φ b = 1) {u v w : Word Bool}
    (g : Word.Mat (cdim n) (classWord u) (classWord v)) (h : Word.Mat (cdim n) (classWord v) (classWord w)) :
    hostOf D φ (h * g) = hostOf D φ h * hostOf D φ g := by
  simp only [hostOf, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (chart D φ v)ᴴ (chart D φ v), chart_isometry D hφ v, Matrix.one_mul]

/-- The host of a conjugate transpose is the conjugate transpose of the host. -/
theorem hostOf_conjTranspose {v w : Word Bool} (g : Word.Mat (cdim n) (classWord v) (classWord w)) :
    hostOf D φ gᴴ = (hostOf D φ g)ᴴ := by
  simp only [hostOf, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The host of a Kronecker product is the Kronecker product of the hosts, up to the identification
    of the tensor word. -/
theorem hostOf_kronecker {v w v' w' : Word Bool} (g : Word.Mat (cdim n) (classWord v) (classWord w))
    (h : Word.Mat (cdim n) (classWord v') (classWord w')) :
    hostOf D φ (v := .tensor v v') (w := .tensor w w') (g ⊗ₖ h) = hostOf D φ g ⊗ₖ hostOf D φ h := by
  simp only [hostOf, chart, conjTranspose_kronecker, mul_kronecker_mul]

/-- The host of the identity on a class word is the chart range of the word. -/
theorem hostOf_one (w : Word Bool) : hostOf D φ (1 : Word.Mat (cdim n) (classWord w) (classWord w)) = chartRange D φ w := by
  simp [hostOf, chartRange]

/-! ### Coherence maps and charts -/

section Coherence

variable {α β γ α' β' γ' : Type} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] [Fintype α'] [Fintype β'] [Fintype γ']

/-- Multiplying by the permutation matrix of `e` on the right permutes the columns along `e`. -/
theorem mul_ofEquiv_apply {ι : Type} (M : Matrix ι α' ℂ) (e : α ≃ α') (i : ι) (x : α) :
    (M * ofEquiv e) i x = M i (e x) := by
  simp [Matrix.mul_apply, ofEquiv_apply]

/-- Multiplying by the permutation matrix of `e` on the left permutes the rows along `e`. -/
theorem ofEquiv_mul_apply {ι : Type} (N : Matrix α ι ℂ) (e : α ≃ α') (y : α') (x : ι) :
    (ofEquiv e * N) y x = N (e.symm y) x := by
  simp only [Matrix.mul_apply, ofEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro z _ hz
    rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, Equiv.symm_apply_apply]) hz
  · simp

/-- Kronecker products are associative up to the permutation matrices of the product associator. -/
theorem kronecker_assoc_ofEquiv (A : Matrix α' α ℂ) (B : Matrix β' β ℂ) (C : Matrix γ' γ ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)) * ofEquiv (Equiv.prodAssoc α β γ) =
      ofEquiv (Equiv.prodAssoc α' β' γ') * ((A ⊗ₖ B) ⊗ₖ C) := by
  ext ⟨a, b, c⟩ ⟨⟨x, y⟩, z⟩
  rw [mul_ofEquiv_apply, ofEquiv_mul_apply]
  simp [kroneckerMap_apply, mul_assoc]

/-- Conjugating by the permutation matrix of `Unit × α ≃ α` turns `A` into `1 ⊗ A`. -/
theorem uniqueProd_ofEquiv (A : Matrix α' α ℂ) :
    A * ofEquiv (Equiv.uniqueProd α Unit) = ofEquiv (Equiv.uniqueProd α' Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ A) := by
  ext a ⟨u, x⟩
  rw [mul_ofEquiv_apply, ofEquiv_mul_apply]
  simp [kroneckerMap_apply]

/-- Conjugating by the permutation matrix of `α × Unit ≃ α` turns `A` into `A ⊗ 1`. -/
theorem prodUnique_ofEquiv (A : Matrix α' α ℂ) :
    A * ofEquiv (Equiv.prodUnique α Unit) = ofEquiv (Equiv.prodUnique α' Unit) * (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  ext a ⟨x, u⟩
  rw [mul_ofEquiv_apply, ofEquiv_mul_apply]
  simp [kroneckerMap_apply]

end Coherence

section HostIn

variable (D φ) (S : ClosedMaps (cdim n))

/-- **The class maps whose host lies in the family.** -/
def HostIn {v w : Word Bool} (g : Word.Mat (cdim n) (classWord v) (classWord w)) : Prop :=
  hostOf D φ g ∈ S.S (hostWord v) (hostWord w)

variable {D φ S}

/-- When the chart range of the odd letter is a host map, the chart range of every word is. -/
theorem chartRange_mem (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true))) :
    ∀ w : Word Bool, chartRange D φ w ∈ S.S (hostWord w) (hostWord w)
  | .empty => by simpa [chartRange, chart] using S.one .empty
  | .letter false => by simpa [chartRange, chart] using S.one (.letter ())
  | .letter true => hPX
  | .tensor v w => by
    first | rw [chartRange, chart, conjTranspose_kronecker, ← mul_kronecker_mul] | (rw [chartRange, chart]; dsimp only; rw [conjTranspose_kronecker, ← mul_kronecker_mul])
    exact S.tensor (chartRange_mem hPX v) (chartRange_mem hPX w)

/-- For a unit vector `φ`, the hosted maps are closed under products. -/
theorem HostIn.mul (hφ : ∑ b, star (φ b) * φ b = 1) {u v w : Word Bool}
    {g : Word.Mat (cdim n) (classWord u) (classWord v)} {h : Word.Mat (cdim n) (classWord v) (classWord w)}
    (hg : HostIn D φ S g) (hh : HostIn D φ S h) : HostIn D φ S (h * g) := by
  unfold HostIn at *
  rw [hostOf_mul hφ]
  exact S.comp hg hh

/-- The hosted maps are closed under conjugate transposes. -/
theorem HostIn.conjTranspose {v w : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)}
    (hg : HostIn D φ S g) : HostIn D φ S gᴴ := by
  unfold HostIn at *
  rw [hostOf_conjTranspose]
  exact S.adjoint hg

/-- The hosted maps are closed under Kronecker products. -/
theorem HostIn.kronecker {v w v' w' : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)}
    {h : Word.Mat (cdim n) (classWord v') (classWord w')} (hg : HostIn D φ S g) (hh : HostIn D φ S h) :
    HostIn D φ S (v := .tensor v v') (w := .tensor w w') (g ⊗ₖ h) := by
  unfold HostIn at *
  rw [hostOf_kronecker]
  exact S.tensor hg hh

/-- The hosted maps are closed under scalar multiplication. -/
theorem HostIn.smul {v w : Word Bool} {g : Word.Mat (cdim n) (classWord v) (classWord w)} (c : ℂ)
    (hg : HostIn D φ S g) : HostIn D φ S (c • g) := by
  unfold HostIn at *
  simp only [hostOf, Matrix.mul_smul, Matrix.smul_mul]
  exact (S.S _ _).smul_mem c hg

/-- When the chart range of the letter `true` is a symmetric map, the identity on every class word
    is hosted. -/
theorem hostIn_one (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true)))
    (w : Word Bool) : HostIn D φ S (1 : Word.Mat (cdim n) (classWord w) (classWord w)) := by
  unfold HostIn
  rw [hostOf_one]
  exact chartRange_mem hPX w

/-- When the chart range of the letter `true` is a symmetric map, the associators of class words
    are hosted. -/
theorem hostIn_assoc (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true)))
    (u v w : Word Bool) :
    HostIn D φ S (v := .tensor (.tensor u v) w) (w := .tensor u (.tensor v w))
      (ofEquiv (Equiv.prodAssoc (Index (cdim n) (classWord u)) (Index (cdim n) (classWord v))
        (Index (cdim n) (classWord w)))) := by
  unfold HostIn hostOf
  simp only [chart]
  rw [kronecker_assoc_ofEquiv, Matrix.mul_assoc]
  exact S.comp (chartRange_mem hPX (.tensor (.tensor u v) w)) (S.assoc _ _ _)

/-- When the chart range of the letter `true` is a symmetric map, the left unitors of class words
    are hosted. -/
theorem hostIn_unitL (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true)))
    (w : Word Bool) :
    HostIn D φ S (v := .tensor .empty w) (w := w) (ofEquiv (Equiv.uniqueProd (Index (cdim n) (classWord w)) Unit)) := by
  unfold HostIn hostOf
  rw [uniqueProd_ofEquiv, Matrix.mul_assoc]
  exact S.comp (chartRange_mem hPX (.tensor .empty w)) (S.unitL _)

/-- When the chart range of the letter `true` is a symmetric map, the right unitors of class words
    are hosted. -/
theorem hostIn_unitR (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true)))
    (w : Word Bool) :
    HostIn D φ S (v := .tensor w .empty) (w := w) (ofEquiv (Equiv.prodUnique (Index (cdim n) (classWord w)) Unit)) := by
  unfold HostIn hostOf
  rw [prodUnique_ofEquiv, Matrix.mul_assoc]
  exact S.comp (chartRange_mem hPX (.tensor w .empty)) (S.unitR _)

end HostIn

/-! ### The generators of the palette in class coordinates -/

section Generators

/-- The unit `η` of `A` in class coordinates: the sum of the class basis. -/
def clsUnit (n : ℕ) : Matrix (Fin n) Unit ℂ := fun _ _ => 1

/-- The balanced products in class coordinates, on any sorts: `e_C ⊗ e_D ↦ [C = D] e_C`. -/
def clsProd (n : ℕ) : Matrix (Fin n) (Fin n × Fin n) ℂ := fun C p => if p.1 = C ∧ p.2 = C then 1 else 0

/-- The edge state `vec H` of `X ⊗ X` in class coordinates. -/
def clsEdge (D : TriangleData n) : Matrix (Fin n × Fin n) Unit ℂ := fun p _ => D.H p.1 p.2

/-- A state of one sort in class coordinates with the coefficients `w`. -/
def clsState (w : Fin n → ℂ) : Matrix (Fin n) Unit ℂ := fun C _ => w C

variable {S : ClosedMaps (cdim n)}

/-- When the all-ones state is a symmetric map, the class unit is hosted. -/
theorem hostIn_clsUnit (hu : (fun _ _ => (1 : ℂ) : Word.Mat (cdim n) .empty (.letter ())) ∈ S.S .empty (.letter ())) :
    HostIn D φ S (v := .empty) (w := .letter false) (clsUnit n) := by
  have e : hostOf D φ (v := .empty) (w := .letter false) (clsUnit n) = fun _ _ => 1 := by
    ext C u
    simp [hostOf, chart, clsUnit]
  unfold HostIn
  rw [e]
  exact hu

/-- When the copy matrix is a symmetric map, the class product on two `A` letters is hosted. -/
theorem hostIn_clsProd_AA
    (hcopy : SymPlGH.Evaluation.Frames.copyMatrix (Fin n) ∈ S.S (.letter ()) (.tensor (.letter ()) (.letter ()))) :
    HostIn D φ S (v := .tensor (.letter false) (.letter false)) (w := .letter false) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter false) (.letter false)) (w := .letter false) (clsProd n) =
      (SymPlGH.Evaluation.Frames.copyMatrix (Fin n))ᴴ := by
    simp only [hostOf, chart, one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    ext C p
    simp only [clsProd, conjTranspose_apply, SymPlGH.Evaluation.Frames.copyMatrix]
    split_ifs <;> simp
  unfold HostIn
  rw [e]
  exact S.adjoint hcopy

/-- Under the chart and left action conditions, the class product on an `A` and an `X` letter is
    hosted. -/
theorem hostIn_clsProd_AX (hφ : ∑ b, star (φ b) * φ b = 1)
    (hPX : chartRange D φ (.letter true) ∈ S.S (hostWord (.letter true)) (hostWord (.letter true)))
    (hleft : leftActTilde (n := n) ∈ S.S (.tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
      (.tensor (.letter ()) (.letter ()))) :
    HostIn D φ S (v := .tensor (.letter false) (.letter true)) (w := .letter true) (clsProd n) := by
  have hc : clsProd n = classLeftAct (n := n) := by
    ext C p
    simp [clsProd, classLeftAct]
  have e : hostOf D φ (v := .tensor (.letter false) (.letter true)) (w := .letter true) (clsProd n) =
      chartRange D φ (.letter true) * leftActTilde (n := n) * chartRange D φ (.tensor (.letter false) (.letter true)) := by
    rw [hostOf, hc, ← leftAct_compress D hφ]
    simp only [chartRange, chart, Matrix.mul_assoc]
  unfold HostIn
  rw [e]
  exact S.comp (chartRange_mem hPX (.tensor (.letter false) (.letter true))) (S.comp hleft hPX)

/-- When the split map is a symmetric map, the class product on an `X` and an `A` letter is hosted. -/
theorem hostIn_clsProd_XA
    (hsplit : splitTilde D φ ∈ S.S (.tensor (.letter ()) (.letter ()))
      (.tensor (.tensor (.letter ()) (.letter ())) (.letter ()))) :
    HostIn D φ S (v := .tensor (.letter true) (.letter false)) (w := .letter true) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter true) (.letter false)) (w := .letter true) (clsProd n) =
      (splitTilde D φ)ᴴ := by
    simp only [hostOf, splitTilde, chart, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext C p
    simp [clsProd, classCopy]
  unfold HostIn
  rw [e]
  exact S.adjoint hsplit

/-- Under the class action condition, the class product on two `X` letters is hosted. -/
theorem hostIn_clsProd_XX
    (hZ : classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ ∈
      S.S (.tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ()))) (.letter ())) :
    HostIn D φ S (v := .tensor (.letter true) (.letter true)) (w := .letter false) (clsProd n) := by
  have e : hostOf D φ (v := .tensor (.letter true) (.letter true)) (w := .letter false) (clsProd n) =
      classLeftAct (n := n) * (oddIso D φ ⊗ₖ oddIso D φ)ᴴ := by
    simp only [hostOf, chart, Matrix.one_mul]
    congr 1
  unfold HostIn
  rw [e]
  exact hZ

/-- When the encoded edge is a symmetric map, the class edge is hosted. -/
theorem hostIn_clsEdge
    (hedge : (oddIso D φ ⊗ₖ oddIso D φ) * clsEdge D ∈
      S.S .empty (.tensor (.tensor (.letter ()) (.letter ())) (.tensor (.letter ()) (.letter ())))) :
    HostIn D φ S (v := .empty) (w := .tensor (.letter true) (.letter true)) (clsEdge D) := by
  unfold HostIn hostOf
  simpa [chart] using hedge

/-- When the encoded state is a symmetric map, the odd class state of `w` is hosted. -/
theorem hostIn_clsState_odd (w : Fin n → ℂ)
    (hodd : oddIso D φ * clsState w ∈ S.S .empty (.tensor (.letter ()) (.letter ()))) :
    HostIn D φ S (v := .empty) (w := .letter true) (clsState w) := by
  unfold HostIn hostOf
  simpa [chart] using hodd

/-- When the even state is a symmetric map, the even class state of `w` is hosted. -/
theorem hostIn_clsState_even (w : Fin n → ℂ) (heven : clsState (n := n) w ∈ S.S .empty (.letter ())) :
    HostIn D φ S (v := .empty) (w := .letter false) (clsState w) := by
  unfold HostIn hostOf
  simpa [chart] using heven

end Generators

end SymPlGH.Decision.Compile.Bal.OrdPal
