module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLoopBar

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 17.24, last sentence: a diagram enclosed in one closed colour wire

For a map `N` of code legs (a diagram of the scheme) and the cup `ω` of a wire passed literally by
the code legs, the loop of `N` around the wire, divided by the factor `q` of the weights of the cup,
is again a diagram of the scheme (`RReal`), and when the weights of the cup average every function
of the labels at every label, its reading at every label is the mean over the labels of the
readings of `N` (`loop_mean_at_every_label`): its table is the mean table of `N`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}
  (C : CodeFibre Φ D)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The loop of a diagram, divided by `q`, has the mean reading at every label** (Lemma 17.24, last
sentence): with weights of the cup that are `q` times the average over the labels at every label,
the loop of `N` around `A` divided by `q` is a diagram, and at every label `x` and every point `w` its
reading is the mean over the labels of the readings of `N`. -/
theorem loop_mean_at_every_label {A Ab : Word (Option ι)} {ω : Mat F.dim .empty (.tensor Ab A)} (hω : RReal ω)
    (Mk : ∀ m, Mat F.dim (.tensor (kWord (ι := ι) m) A) (.tensor A (kWord (ι := ι) m))) (hMk : ∀ m, RReal (Mk m))
    (hpass : ∀ m, PassageK C m (Mk m) (hMk m).mem) {Y : Type} (y : J₀ → Y) (q : ℂ) (hq : q ≠ 0)
    (hdep : ∀ (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) (w : PIdx D (kWord (ι := ι) m)),
      ∃ f : Y → ℂ, ∀ b, rval C b N hN.mem w = f (y b))
    (hwt : ∀ (x : J₀) (f : Y → ℂ), ∑ b, loopWeight Φ ω hω.mem x b * f (y b) =
      q * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x', f (y x')))
    (m : ℕ) (N : Mat F.dim (kWord (ι := ι) m) .empty) (hN : RReal N) :
    ∃ hN' : RReal ((star q)⁻¹ • (ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) *
        loopMat ω (Mk m) (codeState N))ᴴ),
      ∀ (x : J₀) (w : PIdx D (kWord (ι := ι) m)),
        rval C x ((star q)⁻¹ • (ofEquiv (Equiv.uniqueProd (Index F.dim (kWord (ι := ι) m)) Unit) *
          loopMat ω (Mk m) (codeState N))ᴴ) hN'.mem w =
        (Fintype.card J₀ : ℂ)⁻¹ * ∑ x', rval C x' N hN.mem w := by
  have hbar := ((rreal_loopMat hω (hMk m) (rreal_codeState hN)).comp
    (rreal_unitL (kWord (ι := ι) m))).adj
  refine ⟨hbar.smul _, fun x w => ?_⟩
  obtain ⟨f, hf⟩ := hdep m N hN w
  rw [rval_smul C x hbar.mem, rval_loopMat C hω (hMk m) (hpass m) hN x w]
  simp only [hf]
  rw [hwt x f, star_inv₀, star_star, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
