module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsE

/-!
# The right generator of the exchange past its output line

See Lemma 17.19.

On a word `y z` the right action of the strand on `y`, after the strand is exchanged from the right of `z` to its left
(`passOutW`), is the right multiplication on `y` by the element `uv` to which the exchange carries the generator
(`passOut_rightMulMat`). A map whose right action on its input is this action on its output therefore carries the
right generator at the end of its input to the right multiplication by `uv` on the first letter of its output
(`pass_tail_out`). At the cut this is the right conjunct of the bit law of the exchange, so the bit law of the exchange
holds with the twist `s ℓ ⋆ u` on both sides (`bit_exch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- Composition of generated maps. -/
def homComp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) : F.homSpan X Z :=
  ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩

/-- **The right action on the first of two letters after the exchange of the strand past the second**; zero on other
words. -/
def passOutW {N : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x)))) :
    ∀ U : List (Fin n), F.homSpan (.tensor (ofList σ U) N) (ofList σ U)
  | [y, z] => homComp (homComp
      (⟨ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (σ y))) (Index F.dim (ofList σ [z])) (Index F.dim N)),
        F.read_mem (.assoc _ _ _)⟩ : F.homSpan (.tensor (.tensor (.letter (σ y)) (ofList σ [z])) N)
          (.tensor (.letter (σ y)) (.tensor (ofList σ [z]) N)))
      (⟨(1 : Mat F.dim (.letter (σ y)) (.letter (σ y))) ⊗ₖ (passTW σ pass [z]).1,
        F.tensor_mem (F.one_mem _) (passTW σ pass [z]).2⟩ :
          F.homSpan (.tensor (.letter (σ y)) (.tensor (ofList σ [z]) N)) (insWord σ N [y, z])))
      (balR σ actR [y, z])
  | _ => 0

/-- The inverse right unitor is unitary. -/
theorem unitRInv_mul_conjTranspose (X : Word L) (a c : Lab) :
    R.map (unitRInv X) a c * (R.map (unitRInv X) a c)ᴴ = 1 := by
  have e : ((unitRInv X).1 * (unitRInv X).1ᴴ : Mat F.dim (.tensor X .empty) (.tensor X .empty)) = 1 := by
    simp only [unitRInv, conjTranspose_conjTranspose]
    exact (RegularFermionFibre.ofEquiv_unitary _).1
  rw [← R.map_adjoint, ← R.map_comp]
  convert R.map_one (.tensor X .empty) a c using 2
  exact Subtype.ext e

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)

/-- **The right action through the exchange past the second letter is the right multiplication of the first letter
by the generator carried past the second.** -/
theorem passOut_rightMulMat {N : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x))))
    (u uv : ∀ a, R.Idx N a a → ℂ)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (y z : Fin n) (hy : ∀ a b, H' y a b = R.rightMulMat (actR y) (uv b) a)
    (hpass : ∀ a m (t : R.Idx (.letter (σ z)) a m → ℂ),
      R.map (pass z) a m *ᵥ (R.J (.letter (σ z)) N a m *ᵥ relTensorVec m t (u m)) =
        R.J N (.letter (σ z)) a m *ᵥ relTensorVec a (uv a) t) (a c : Lab) :
    R.rightMulMat (passOutW σ actR pass [y, z]) (u c) a = shapeAt Pp.fibre σ H' [y, z] 0 a c := by
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v r => ?_
  obtain ⟨t, rfl⟩ : ∃ t, r = R.J (.letter (σ z)) .empty b c *ᵥ relTensorVec c t (Pi.single (R.unitPt c) 1) :=
    ⟨(R.map (unitRInv (.letter (σ z))) b c)ᴴ *ᵥ r, by
      rw [← R.unitRInv_mulVec, mulVec_mulVec, R.unitRInv_mul_conjTranspose, one_mulVec]⟩
  have e0 := RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H' y [z] a c b v
    (R.J (.letter (σ z)) .empty b c *ᵥ relTensorVec c t (Pi.single (R.unitPt c) 1))
  rw [e0, hy, R.rightMulMat_mulVec, R.rightMulMat_mulVec]
  simp only [rightMul]
  rw [show R.map (passOutW σ actR pass [y, z]) a c = _ from R.map_comp _ (balR σ actR [y, z]) a c]
  erw [R.map_comp
    (⟨ofEquiv (Equiv.prodAssoc (Index F.dim (.letter (σ y))) (Index F.dim (ofList σ [z])) (Index F.dim N)),
      F.read_mem (.assoc _ _ _)⟩ : F.homSpan (.tensor (.tensor (.letter (σ y)) (ofList σ [z])) N)
        (.tensor (.letter (σ y)) (.tensor (ofList σ [z]) N)))
    (⟨(1 : Mat F.dim (.letter (σ y)) (.letter (σ y))) ⊗ₖ (passTW σ pass [z]).1,
      F.tensor_mem (F.one_mem _) (passTW σ pass [z]).2⟩ :
        F.homSpan (.tensor (.letter (σ y)) (.tensor (ofList σ [z]) N)) (insWord σ N [y, z])) a c]
  simp only [← mulVec_mulVec]
  erw [R.J_assoc (.letter (σ y)) (ofList σ [z]) N a b c c v _ (u c)]
  have hn := R.j_natural ⟨1, F.one_mem (.letter (σ y))⟩ (passTW σ pass [z]) a c b v
    (R.J (ofList σ [z]) N b c *ᵥ relTensorVec c
      (R.J (.letter (σ z)) .empty b c *ᵥ relTensorVec c t (Pi.single (R.unitPt c) 1)) (u c))
  rw [R.map_one, one_mulVec] at hn
  erw [hn, R.passT_mulVec (pass z) t (u c) (uv b) t (hpass b c t)]
  exact R.balR_mulVec σ actR y [z] v (uv b) _

/-- **A map whose right action on its input is the right action through the exchange on its output** carries the
right generator at the end of its input to the right multiplication of the first letter of its output by the
generator carried past the second. -/
theorem pass_tail_out {N : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (pass : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.tensor N (.letter (σ x))))
    (u uv : ∀ a, R.Idx N a a → ℂ)
    (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    {U W : List (Fin n)} (g : F.homSpan (ofList σ U) (ofList σ W))
    (hg : g.1 * (tailActW σ actR U).1 = (passOutW σ actR pass W).1 * (g.1 ⊗ₖ (1 : Mat F.dim N N)))
    (x y z : Fin n) (U' : List (Fin n)) (hU : U = U' ++ [x]) (hW : W = [y, z])
    (hx : ∀ a b, H x a b = R.rightMulMat (actR x) (u b) a) (hy : ∀ a b, H' y a b = R.rightMulMat (actR y) (uv b) a)
    (hpass : ∀ a m (t : R.Idx (.letter (σ z)) a m → ℂ),
      R.map (pass z) a m *ᵥ (R.J (.letter (σ z)) N a m *ᵥ relTensorVec m t (u m)) =
        R.J N (.letter (σ z)) a m *ᵥ relTensorVec a (uv a) t) (a c : Lab) :
    shapeAt Pp.fibre σ H' W 0 a c * R.map g a c = R.map g a c * shapeAt Pp.fibre σ H U U'.length a c := by
  subst hU hW
  rw [tailActW_append] at hg
  rw [← R.passOut_rightMulMat σ Pp actR pass u uv H' y z hy hpass a c, R.shapeAt_tail Pp σ H x (actR x) u hx U' a c]
  exact R.map_rightMulMat _ _ g hg (u c) a

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

variable (pass : ∀ y : PLetter Lf.period,
  (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.tensor (.letter qStrandL) (.letter y)))

/-- **The coupon map of a role carries the right action of the last letter of its input to the right action of the
first letter of its output after the exchange of the strand past the second.** -/
def QPassOut {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1 * (RegularFibre.tailActW (someL (physLetterT T R))
      (fun x => actR (someL (physLetterT T R) x)) (cutSigIn T R k)).1 =
    (RegularFibre.passOutW (someL (physLetterT T R)) (fun x => actR (someL (physLetterT T R) x))
      (fun x => pass (someL (physLetterT T R) x)) (cutSigOut T R k)).1 *
      ((cutCoupon T R k h).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) :
        Mat (cutPalB pd).dim (.tensor (ofList (someL (physLetterT T R)) (cutSigIn T R k)) (.letter qStrandL))
          (.tensor (ofList (someL (physLetterT T R)) (cutSigOut T R k)) (.letter qStrandL)))

variable {T carrier actL actR u pass}

/-- **The bit law of the exchange** (rule 2 at the odd generator). -/
theorem bit_exch
    (s : LineLetter Lf.period → ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)
    (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
    (hpU : ∀ ℓ : LineLetter Lf.period, PassesU u pass (twistL actL u (s ℓ)) (cutL (.line ℓ.1 ℓ.2)))
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ o h,
      QPassHead T actL pass R (.exch ℓ o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) ℓ o h,
      QPassOut T actR pass R (.exch ℓ o) h) :
    BitLawExch T Pp (oddGenL carrier actL u) (oddGenR carrier actR u)
      (fun ℓ => oddGenL carrier actL (twistL actL u (s ℓ))) (fun ℓ => oddGenR carrier actR (twistL actL u (s ℓ))) := by
  intro extra R ℓ o h a c
  exact ⟨bit_exch_left Pp s hcA hcX hpU hL R ℓ o h a c,
    RegularFibre.pass_tail_out Rg (someL (physLetterT T R)) Pp (fun x => actR (someL (physLetterT T R) x))
      (fun x => pass (someL (physLetterT T R) x)) u _ _ _
      (cutCoupon T R (.exch ℓ o) h) (hR R ℓ o h) _ _ _ [(physRoles T R).letter (.line ℓ.1 ℓ.2)]
      (cutSigIn_exch T R ℓ o) (cutSigOut_exch T R ℓ o) (oddGenR_carrier (hcX o)) (oddGenR_carrier (hcX o))
      (hpU ℓ) a c⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
