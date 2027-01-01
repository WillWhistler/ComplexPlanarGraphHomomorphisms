module

public import SymPlGH.Evaluation.Ordinary.ProbeTwoControl

@[expose] public section

attribute [local simp] Function.swap

/-!
# Transports natural for the probe passage commute with all transports

Lemma 17.8: for two fields `w, w'`, the naturality of the exchange for `w` at the input `e ⊗ w'`
shows that the transports commute, disjoint supports included. The passage of the pair over a word has blocks
(`probeWordBlock`) which are products of the blocks over its letters, the first letter first
(`probeWordBlock_tensor`). An operator commuting with the letter blocks on the probe
commutes with all word blocks there (`probeWordBlock_comm`), hence with the transport of every state that
the probe passes (`transport_commute_of_blocks`, reading the passage at a nonzero coordinate of the
state). With the commutation of the transport with the passage for a field on one strand this gives the commutation of
its transport with every transport (`letter_transport_commute_all`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The block of the passage of the pair over a word, at word output `y` and input `y₀`. -/
def probeWordBlock (Z : Word Unit) (y y₀ : cI D PK Z) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun x' k => cpair D PK Z (y, x') (k, y₀)

/-- The probe block of a tensor word is the product of the probe blocks of the two words. -/
theorem probeWordBlock_tensor (Z₁ Z₂ : Word Unit) (y₁ z₁ : cI D PK Z₁) (y₂ z₂ : cI D PK Z₂) :
    probeWordBlock D PK (.tensor Z₁ Z₂) (y₁, y₂) (z₁, z₂) =
      probeWordBlock D PK Z₂ y₂ z₂ * probeWordBlock D PK Z₁ y₁ z₁ := by
  ext x' k
  simp only [probeWordBlock, Matrix.mul_apply]
  rw [cpair_tensor]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The probe block of the empty word is the identity. -/
theorem probeWordBlock_empty (u u₀ : cI D PK .empty) : probeWordBlock D PK .empty u u₀ = 1 := by
  ext x' k
  simp only [probeWordBlock, Matrix.one_apply]
  exact crossing_right_empty_apply _ _ pair u x' k u₀

variable {D PK}

/-- **An operator commuting with the letter blocks on the range of `P` commutes with every word
block there.** -/
theorem probeWordBlock_comm {P Tm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hMP : ∀ y x, probeBlock D PK y x * P = P * probeBlock D PK y x)
    (hT : ∀ y x, Tm * (probeBlock D PK y x * P) = probeBlock D PK y x * (Tm * P)) :
    ∀ (Z : Word Unit) (y y₀ : cI D PK Z),
      probeWordBlock D PK Z y y₀ * P = P * probeWordBlock D PK Z y y₀ ∧
        Tm * (probeWordBlock D PK Z y y₀ * P) = probeWordBlock D PK Z y y₀ * (Tm * P)
  | .empty, u, u₀ => by
    rw [probeWordBlock_empty]
    simp
  | .letter (), y, y₀ => ⟨hMP y y₀, hT y y₀⟩
  | .tensor Z₁ Z₂, (y₁, y₂), (z₁, z₂) => by
    obtain ⟨h1P, h1T⟩ := probeWordBlock_comm hMP hT Z₁ y₁ z₁
    obtain ⟨h2Program, h2T⟩ := probeWordBlock_comm hMP hT Z₂ y₂ z₂
    rw [probeWordBlock_tensor]
    constructor
    · rw [Matrix.mul_assoc, h1P, ← Matrix.mul_assoc, h2Program, Matrix.mul_assoc]
    · calc Tm * (probeWordBlock D PK Z₂ y₂ z₂ * probeWordBlock D PK Z₁ y₁ z₁ * P)
          = Tm * (probeWordBlock D PK Z₂ y₂ z₂ * P) * probeWordBlock D PK Z₁ y₁ z₁ := by
            rw [Matrix.mul_assoc (probeWordBlock D PK Z₂ y₂ z₂), h1P]; simp only [Matrix.mul_assoc]
        _ = probeWordBlock D PK Z₂ y₂ z₂ * (Tm * P) * probeWordBlock D PK Z₁ y₁ z₁ := by rw [h2T]
        _ = probeWordBlock D PK Z₂ y₂ z₂ * (Tm * (probeWordBlock D PK Z₁ y₁ z₁ * P)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h1P]
        _ = probeWordBlock D PK Z₂ y₂ z₂ * probeWordBlock D PK Z₁ y₁ z₁ * (Tm * P) := by
            rw [h1T]; simp only [Matrix.mul_assoc]

/-- The passage of the probe past a state, in vector form. -/
theorem moves_mulVec {C : CodeAtoms (Fin n)} {Z : Word Unit} {g : cI D PK Z → ℂ}
    {Tg : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hg : ProbeMoves (D := D) (PK := PK) C Z g Tg) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ probeComm C) (y : cI D PK Z) :
    ∑ y₀, g y₀ • (probeWordBlock D PK Z y y₀ *ᵥ entries X) = g y • entries (Tg X) := by
  funext x'
  have h := hg X hX y x'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, probeWordBlock,
    entries]
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  ring

/-- **An operator natural for the letter blocks on the probe commutes with the transport of every
state the probe passes** (Lemma 17.8). -/
theorem transport_commute_of_blocks {C : CodeAtoms (Fin n)} {Tm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hMP : ∀ y x, probeBlock D PK y x * pinchChannel C = pinchChannel C * probeBlock D PK y x)
    (hT : ∀ y x, Tm * (probeBlock D PK y x * pinchChannel C) =
      probeBlock D PK y x * (Tm * pinchChannel C))
    {Tw : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hTm : ∀ X, Tm *ᵥ entries X = entries (Tw X)) (hTwmem : ∀ X ∈ probeComm C, Tw X ∈ probeComm C)
    {Z : Word Unit} {g : cI D PK Z → ℂ} {Tg : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hg : ProbeMoves (D := D) (PK := PK) C Z g Tg) (hne : ∃ y, g y ≠ 0)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ probeComm C) :
    Tw (Tg X) = Tg (Tw X) := by
  obtain ⟨y, hy⟩ := hne
  have hPX : pinchChannel C *ᵥ entries X = entries X := pinch_mulVec_of_mem hX
  have key : g y • entries (Tg (Tw X)) = g y • entries (Tw (Tg X)) := by
    calc g y • entries (Tg (Tw X))
        = ∑ y₀, g y₀ • (probeWordBlock D PK Z y y₀ *ᵥ entries (Tw X)) :=
          (moves_mulVec hg (hTwmem X hX) y).symm
      _ = ∑ y₀, g y₀ • (Tm *ᵥ (probeWordBlock D PK Z y y₀ *ᵥ entries X)) := by
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [← hTm, ← hPX]
          congr 1
          simp only [Matrix.mulVec_mulVec]
          rw [(probeWordBlock_comm hMP hT Z y y₀).2]
      _ = Tm *ᵥ (∑ y₀, g y₀ • (probeWordBlock D PK Z y y₀ *ᵥ entries X)) := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun y₀ _ => ?_
          rw [Matrix.mulVec_smul]
      _ = g y • entries (Tw (Tg X)) := by
          rw [moves_mulVec hg hX y, Matrix.mulVec_smul, hTm]
  have h2 := smul_right_injective _ hy key
  exact (probe_entries_injective h2).symm

section Lift

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **Lemma 17.8 for a field on one strand**: given the finite type of its closed two-control operator,
its transport commutes on the aggregate probe with the transport of every state of every word that
the probe passes, disjoint supports included. -/
theorem letter_transport_commute_all (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (hB : (letterTwoControl L hdiag scale frt ht hT).B * (letterTwoControl L hdiag scale frt ht hT).B =
      (Fintype.card (Fin L.order) : ℂ) • (letterTwoControl L hdiag scale frt ht hT).B)
    {Z : Word Unit} {g : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z → ℂ}
    {Tg : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ}
    (hg : ProbeMoves (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
      (liftAtoms L frt) Z g Tg) (hne : ∃ y, g y ≠ 0)
    {X : Matrix (Fin L.order) (Fin L.order) ℂ} (hX : X ∈ probeComm (liftAtoms L frt)) :
    probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (.letter ())) t
        (Tg X) =
      Tg (probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
        (.letter ())) t X) :=
  transport_commute_of_blocks (letterTwoControl L hdiag scale frt ht hT).M_P
    (letter_transport_commutes L hdiag scale frt ht hT hB) (transportMatrix_mulVec _ t)
    (fun _ hY => probeTransport_mem (letterState_probeLaws L hdiag scale frt ht hT)
      (liftAtoms_transpose L frt) hY) hg hne hX

end Lift

end SymPlGH.Evaluation.Ordinary
