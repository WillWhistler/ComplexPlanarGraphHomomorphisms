module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutEdgePlainSource
public import SymPlGH.Evaluation.Ordinary.Record.EdgeLetterField
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionEvenGates
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The edge of the even matrix units over the pairs at the cut

Lemma 17.20 (Lemma 17.20 and the),
Lemmas 17.16 and 17.27.

On the regular fibre at the cut the edge `E` of an odd letter is `s U` with one scalar `s` at every pair of labels
and `U* U = U U* = P` (`cutEdgeP_unitary_all`). The right units pass the edge as the left units combined with the
values at the left label of closed scalars (`cutEdgeP_right_at`), and the left units pass it as the right units
combined with the values at the right label (`cutEdgeP_left_at`). A closed scalar has the same value at a label and at
its partner (`evL_flipLabel`), so at the labels `(a, false)` and `(c, s)` these combinations do not depend on `s`. Read
block by block on the fibre over the pairs (`unitSys_liftPair`, `liftPair_repU`) the edge is a source carrying each
system of units into the span of the other, so the units of the two sides correspond through one implementer at the
pair `(a, c)` (`exists_edgeImpl`), which implements the edge at `(c, false)` and at `(c, true)`
(`exists_pairEdgeImplR`, `exists_pairEdgeImplL`). These are the implementers of the edge on the pairs and the law of the
edge of the even units over the pairs (`pairEdgeImplR`, `pairEdgeImplL`, `pairGate_edge_units`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.RegularFermionFibre

open SymPlGH.Decision.Spaces Word Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord (UnitImpl UnitSys repU repU_apply BlockAlg)

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {W : Word L}

/-- **A system of units at the labels `(a, false)` and `(c, s)` for both `s` is a system of units at `(a, c)`, read
block by block.** -/
theorem unitSys_liftPair {P : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ}
    {G : Blk → Fin B → Fin B → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ} (a c : J₀)
    (h : ∀ s : Bool, UnitSys (P (a, false) (c, s)) fun i p q => G i p q (a, false) (c, s)) :
    UnitSys (R.liftPair P a c) fun i p q => R.liftPair (G i p q) a c where
  mul i p q i' p' q' := by
    rw [← R.liftPair_mul]
    by_cases hc : i = i' ∧ q = p'
    · rw [ite_eq_left hc]
      unfold RegularFermionFibre.liftPair
      congr 1
      funext s
      beta_reduce
      rw [(h s).mul, ite_eq_left hc]
    · rw [ite_eq_right hc]
      unfold RegularFermionFibre.liftPair
      rw [← blockDiagonal'_zero]
      congr 1
      funext s
      beta_reduce
      rw [(h s).mul, ite_eq_right hc]
      rfl
  sum := by
    have e : ∀ i, ∑ p, R.liftPair (G i p p) a c = R.liftPair (fun l m => ∑ p, G i p p l m) a c := fun i =>
      (R.liftPair_sum Finset.univ (fun p => G i p p) a c).symm
    simp only [e]
    rw [← R.liftPair_sum Finset.univ (fun i l m => ∑ p, G i p p l m) a c]
    unfold RegularFermionFibre.liftPair
    congr 1
    funext s
    exact (h s).sum
  adj i p q := by
    rw [← R.liftPair_conjTranspose]
    unfold RegularFermionFibre.liftPair
    congr 1
    funext s
    exact (h s).adj i p q

/-- **A combination of families read block by block is the family of the combinations.** -/
theorem liftPair_repU (G : Blk → Fin B → Fin B → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ)
    (K : BlockAlg Blk B) (a c : J₀) :
    R.liftPair (fun l m => repU (fun j r s => G j r s l m) K) a c = repU (fun j r s => R.liftPair (G j r s) a c) K := by
  simp only [repU_apply]
  rw [R.liftPair_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [R.liftPair_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [R.liftPair_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [R.liftPair_smul]

/-- **The image of a family under an implementer, read block by block.** -/
theorem conj_liftPair (I : UnitImpl Blk B)
    (G : Blk → Fin B → Fin B → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ) (i : Blk) (p q : Fin B)
    (a c : J₀) : I.conj (fun j r s => R.liftPair (G j r s) a c) i p q =
      R.liftPair (fun l m => I.conj (fun j r s => G j r s l m) i p q) a c := by
  unfold UnitImpl.conj
  rw [R.liftPair_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [R.liftPair_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [R.liftPair_smul]

/-- **A partial isometry at the labels `(a, false)` and `(c, s)` for both `s`, read block by block.** -/
theorem liftPair_adj_mul {H P : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ} (κ : ℂ) (a c : J₀)
    (h : ∀ s : Bool, (H (a, false) (c, s))ᴴ * H (a, false) (c, s) = κ • P (a, false) (c, s)) :
    (R.liftPair H a c)ᴴ * R.liftPair H a c = κ • R.liftPair P a c := by
  rw [← R.liftPair_conjTranspose, ← R.liftPair_mul, ← R.liftPair_smul]
  unfold RegularFermionFibre.liftPair
  congr 1
  funext s
  exact h s

/-- The lift of `H` to the fibre over pairs times its adjoint is `κ` times the lift of `P`. -/
theorem liftPair_mul_adj {H P : ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ} (κ : ℂ) (a c : J₀)
    (h : ∀ s : Bool, H (a, false) (c, s) * (H (a, false) (c, s))ᴴ = κ • P (a, false) (c, s)) :
    R.liftPair H a c * (R.liftPair H a c)ᴴ = κ • R.liftPair P a c := by
  rw [← R.liftPair_conjTranspose, ← R.liftPair_mul, ← R.liftPair_smul]
  unfold RegularFermionFibre.liftPair
  congr 1
  funext s
  exact h s

/-- **A block of an identity of products read block by block.** -/
theorem mul_eq_of_liftPair {X Y Y' Z : Word L} {H : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ}
    {H' : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y' a c) ℂ}
    {K' : ∀ a c : J₀ × Bool, Matrix (R.Idx Y' a c) (R.Idx X a c) ℂ} (a c : J₀)
    (h : R.liftPair H a c * R.liftPair K a c = R.liftPair H' a c * R.liftPair K' a c) (s : Bool) :
    H (a, false) (c, s) * K (a, false) (c, s) = H' (a, false) (c, s) * K' (a, false) (c, s) := by
  rw [← R.liftPair_mul, ← R.liftPair_mul] at h
  exact congrFun (blockDiagonal'_injective h) s

end SymPlGH.Evaluation.Ordinary.RegularFermionFibre

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Symmetric SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Ordinary.Palette (statePalette PLetter RoleParity StateMatrixUnits cutReadProj PointsOrth
  PointsPass)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear
attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {Rd : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

open scoped Notation.PD_PW Notation.dK SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.αA

variable {k : ℕ} {u : Fin k → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w αA)}
  {cc : Blk × Fin B × Fin B → Fin k → ℂ} {D : Fin k → Blk × Fin B × Fin B → ℂ}
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀}
  (horth : PointsOrth Rd u) (hDM : ∀ l m, ∑ t, D l t * cc t m = if l = m then 1 else 0)
  (hpass : PointsPass Rd u)
  (hvp : ∀ a : 𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶ Rd.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)),
    a ≫ Rd.G (Palette.stateVacPin (PD) (PW)) = a ≫ pointsProj dK u)
  (hRP : ∀ x, pd.RP x = cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))

open scoped Notation.fc

/-! ## The edge on the regular fibre with the coefficients of the combinations -/

section Regular

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab}

/-- The coefficients of the image of the right unit `(i, q, p)` under `Ψ`, valued at a label. -/
def edgeCoeffR (o : Bool) (l : Lab) (i : Blk) (p q : Fin B) : BlockAlg Blk B :=
  fun j => Matrix.of fun r s => Palette.evL dK Pl l
    (Palette.stateCoeff Rd u D (coordPt u (cc (i, q, p)) ≫ Rd.G (Palette.psiH (PD) (PW) o)) (j, r, s))

/-- The transposed coefficients of the image of the left unit `(i, p, q)` under `Φ`, valued at a label. -/
def edgeCoeffL (o : Bool) (m : Lab) (i : Blk) (p q : Fin B) : BlockAlg Blk B :=
  fun j => (Matrix.of fun r s => Palette.evL dK Pl m
    (Palette.stateCoeff Rd u D (coordPt u (cc (i, p, q)) ≫ Rd.G (Palette.phiUH (PD) (PW) o)) (j, r, s)))ᵀ

variable (T) in
include hRP in
/-- **The edge is one multiple of a partial isometry with range and support the read projection at every pair of
labels.** -/
theorem cutEdgeP_unitary_all {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) :
    ∃ s : ℂ, (s = 0 → ∀ l m, cutEdgeP pd Rd Pl T Rf o h l m = 0) ∧ ∀ l m,
      (cutEdgeP pd Rd Pl T Rf o h l m)ᴴ * cutEdgeP pd Rd Pl T Rf o h l m = (star s * s) • cutPXP pd Rd Pl o l m ∧
      cutEdgeP pd Rd Pl T Rf o h l m * (cutEdgeP pd Rd Pl T Rf o h l m)ᴴ = (star s * s) • cutPXP pd Rd Pl o l m := by
  obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
  refine ⟨s, fun h0 l m => by rw [hs l m, h0]; exact zero_smul _ _, fun l m => ⟨?_, ?_⟩⟩
  · rw [hs l m, cutPXP_eq hRP]
    exact smul_conjTranspose_mul_smul s _ _ (cutEdgeFibre_adj_mul (pd := pd) (Rd := Rd) (Pl := Pl) o l m)
  · rw [hs l m, cutPXP_eq hRP]
    exact smul_mul_conjTranspose_smul s _ _ (cutEdgeFibre_mul_adj (pd := pd) (Rd := Rd) (Pl := Pl) o l m)

variable (T) in
include horth hDM hpass hvp in
/-- **The right units pass the edge as the left units combined with values at the left label** (Section 17). -/
theorem cutEdgeP_right_at {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (l m : Lab) (i : Blk) (p q : Fin B) :
    cutEdgeP pd Rd Pl T Rf o h l m * cutRuP pd Rd (fc) Pl o l m i p q =
      repU (cutLuP pd Rd (fc) Pl o l m) (edgeCoeffR (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o l i p q) *
        cutEdgeP pd Rd Pl T Rf o h l m := by
  obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
  have hR : cutRuP pd Rd (fc) Pl o l m i p q =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        Palette.splitActX (PD) (PW) Rd o (coordPt u (cc (i, q, p))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) l m :=
    congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g l m)
      (cutLetterUnitR_oddAt (fc) o _ (cutL_eq (.odd o)) i q p)
  have hL : (fun j r s' => (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        Palette.leftActX (PD) (PW) Rd o (coordPt u (cc (j, r, s'))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) l m) =
      cutLuP pd Rd (fc) Pl o l m :=
    funext fun j => funext fun r => funext fun s' => (congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g l m)
      (cutLetterUnitL_oddAt (fc) o _ (cutL_eq (.odd o)) j r s')).symm
  have key := cutEdgeFibre_splitAct (pd := pd) (Rd := Rd) (Pl := Pl) o (Palette.stateVacPin (PD) (PW))
    (Palette.stateVacPin_host (PD) (PW)) _ (coordPt_comp_vacPin horth hvp (cc (i, q, p)))
    (Palette.coordPt_passes hpass _ (some (.odd o))) l m
  rw [fibre_leftAct_expand cc hDM Pl o _ (cutL_eq (.odd o)) (psiH_coordPt_range horth hvp o _) l m, hL] at key
  rw [hs l m, hR]
  exact smul_mul_comm_of s _ _ _ key

variable (T) in
include horth hDM hpass hvp in
/-- **The left units pass the edge as the right units combined with values at the right label** (Section 17). -/
theorem cutEdgeP_left_at {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (l m : Lab) (i : Blk) (p q : Fin B) :
    cutEdgeP pd Rd Pl T Rf o h l m * cutLuP pd Rd (fc) Pl o l m i p q =
      repU (cutRuP pd Rd (fc) Pl o l m) (edgeCoeffL (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o m i p q) *
        cutEdgeP pd Rd Pl T Rf o h l m := by
  obtain ⟨s, hs⟩ := cutEdgeP_eq_smul (pd := pd) (Rd := Rd) (Pl := Pl) T Rf o h
  have hR : cutLuP pd Rd (fc) Pl o l m i p q =
      (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        Palette.leftActX (PD) (PW) Rd o (coordPt u (cc (i, p, q))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) l m :=
    congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g l m)
      (cutLetterUnitL_oddAt (fc) o _ (cutL_eq (.odd o)) i p q)
  have hL : (fun j r s' => (cutReadingB pd Rd).fibreMor Pl (cutInclAt pd Rd _ _ (cutL_eq (.odd o)) ≫
        Palette.splitActX (PD) (PW) Rd o (coordPt u (cc (j, r, s'))) ≫ cutOutAt pd Rd _ _ (cutL_eq (.odd o))) l m) =
      fun j r s' => cutRuP pd Rd (fc) Pl o l m j s' r :=
    funext fun j => funext fun r => funext fun s' => (congrArg (fun g => (cutReadingB pd Rd).fibreMor Pl g l m)
      (cutLetterUnitR_oddAt (fc) o _ (cutL_eq (.odd o)) j r s')).symm
  have key := cutEdgeFibre_leftAct (pd := pd) (Rd := Rd) (Pl := Pl) o (Palette.stateVacPin (PD) (PW))
    (Palette.stateVacPin_host (PD) (PW)) _ (coordPt_comp_vacPin horth hvp (cc (i, p, q)))
    (Palette.coordPt_passes hpass _ (some (.odd o))) l m
  rw [fibre_splitAct_expand cc hDM Pl o _ (cutL_eq (.odd o)) (phiUH_coordPt_range horth hvp o _) l m, hL] at key
  rw [hs l m, hR]
  exact smul_mul_comm_of s _ _ _ (key.trans (congrArg (· * _) (repU_transpose _ _)))

end Regular

/-! ## The implementers of the edge on the pairs -/

section Pairs

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)

open scoped Notation.RF

include Mv in
/-- The coefficients at the right label `(c, s)` do not depend on `s`. -/
theorem edgeCoeffL_flip (o : Bool) (c : J₀) (s : Bool) (i : Blk) (p q : Fin B) :
    edgeCoeffL (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (c, s) i p q =
      edgeCoeffL (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (c, false) i p q := by
  cases s
  · rfl
  · funext j
    simp only [edgeCoeffL]
    congr 1
    funext r t
    exact evL_flipLabel Mv (c, false) _

variable (hf : StateMatrixUnits _ _ Rd (fc)) (hB : 0 < B)

set_option hygiene false in
local notation "GL" => fun (j : Blk) (r t : Fin B) (l m : J₀ × Bool) => cutLuP pd Rd (fc) Pl o l m j r t
set_option hygiene false in
local notation "GR" => fun (j : Blk) (r t : Fin B) (l m : J₀ × Bool) => cutRuP pd Rd (fc) Pl o l m j r t

include horth hDM hpass hvp hRP hf hB Mv in
/-- **One implementer at a pair carries the units of each side of the edge to the other** (Lemmas 17.20 and 17.27
): if the right units pass the edge after the record field `Rf₀` as the left units conjugated by `I` on the
fibre over the pairs, then so they do at the labels `(a, false)` and `(c, s)` for both `s`. -/
theorem exists_pairEdgeImpl (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (o : Bool) (a c : J₀)
    {extra₀ : Finset ℂ} (Rf₀ : PhysRecordField P (physCover T extra₀))
    (h₀ : RoleParity (physRoleOf T Rf₀ ((physRoles T Rf₀).coupon (.edge o)))) :
    ∃ I : UnitImpl Blk B, ∀ i p q, (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c *
      (RF).liftPair (GR i p q) a c = I.conj (fun j r t => (RF).liftPair (GL j r t) a c) i p q *
        (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c ∨ (∀ l m, cutEdgeP pd Rd Pl T Rf₀ o h₀ l m = 0) := by
  obtain ⟨s₀, hz, hu⟩ := cutEdgeP_unitary_all (T := T) hRP Rf₀ o h₀ (Pl := Pl)
  by_cases h0 : s₀ = 0
  · exact ⟨UnitImpl.refl Blk B, fun _ _ _ => Or.inr (hz h0)⟩
  have hU : UnitSys ((RF).liftPair (cutPXP pd Rd Pl o) a c) fun i p q => (RF).liftPair (GL i p q) a c :=
    (RF).unitSys_liftPair a c fun s => cutLuP_unitSys (pd := pd) (Rd := Rd) (f := fc) (Pl := Pl) hf hRP o
      (a, false) (c, s)
  have hUr : UnitSys ((RF).liftPair (cutPXP pd Rd Pl o) a c) fun i p q => (RF).liftPair (GR i p q) a c :=
    (RF).unitSys_liftPair a c fun s => cutRuP_unitSys (pd := pd) (Rd := Rd) (f := fc) (Pl := Pl) hf hRP o
      (a, false) (c, s)
  have h₁ : ((RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c)ᴴ * (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c =
      (star s₀ * s₀) • (RF).liftPair (cutPXP pd Rd Pl o) a c := by
    exact (RF).liftPair_adj_mul _ a c fun s => (hu (a, false) (c, s)).1
  have h₂ : (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c * ((RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c)ᴴ =
      (star s₀ * s₀) • (RF).liftPair (cutPXP pd Rd Pl o) a c := by
    exact (RF).liftPair_mul_adj _ a c fun s => (hu (a, false) (c, s)).2
  obtain ⟨I, -, hlaw⟩ := exists_edgeImpl (upar := fun _ _ => 0)
    (sourceData_one h₁ h₂ (mul_ne_zero (star_ne_zero.mpr h0) h0) (by rw [star_mul, star_star])) hB
    hUr (gradedFam_one _) hU (gradedFam_one _)
    (fun i p q => ⟨edgeCoeffR (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (a, false) i p q, by
      rw [gpow_one_one, Matrix.mul_one, ← (RF).liftPair_repU (GL)]
      exact (RF).liftPair_mul_eq_at a c fun s =>
        cutEdgeP_right_at (T := T) horth hDM hpass hvp Rf₀ o h₀ (a, false) (c, s) i p q⟩)
    (fun i p q => ⟨edgeCoeffL (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (c, false) i p q, by
      rw [gpow_one_one, Matrix.mul_one, ← (RF).liftPair_repU (GR)]
      refine (RF).liftPair_mul_eq_at a c fun s => ?_
      rw [← edgeCoeffL_flip Mv o c s i p q]
      exact cutEdgeP_left_at (T := T) horth hDM hpass hvp Rf₀ o h₀ (a, false) (c, s) i p q⟩)
  refine ⟨I, fun i p q => Or.inl ?_⟩
  have e := hlaw i p q
  simp only [gpow_one_one, Matrix.mul_one, add_zero, zero_mul, SymPlGH.Algebra.Super.sgn_zero, one_smul] at e
  exact e

include horth hDM hpass hvp hRP hf hB Mv in
/-- **One implementer at a pair carries the left units through the edge to the right units** (Lemmas 17.20 and 17.27
), on the fibre over the pairs, or the edge is zero. -/
theorem exists_pairEdgeImplF (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (o : Bool) (a c : J₀)
    {extra₀ : Finset ℂ} (Rf₀ : PhysRecordField P (physCover T extra₀))
    (h₀ : RoleParity (physRoleOf T Rf₀ ((physRoles T Rf₀).coupon (.edge o)))) :
    ∃ I : UnitImpl Blk B, ∀ i p q, (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c *
      (RF).liftPair (GL i p q) a c = I.conj (fun j r t => (RF).liftPair (GR j r t) a c) i p q *
        (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c ∨ (∀ l m, cutEdgeP pd Rd Pl T Rf₀ o h₀ l m = 0) := by
  obtain ⟨s₀, hz, hu⟩ := cutEdgeP_unitary_all (T := T) hRP Rf₀ o h₀ (Pl := Pl)
  by_cases h0 : s₀ = 0
  · exact ⟨UnitImpl.refl Blk B, fun _ _ _ => Or.inr (hz h0)⟩
  have hU : UnitSys ((RF).liftPair (cutPXP pd Rd Pl o) a c) fun i p q => (RF).liftPair (GL i p q) a c :=
    (RF).unitSys_liftPair a c fun s => cutLuP_unitSys (pd := pd) (Rd := Rd) (f := fc) (Pl := Pl) hf hRP o
      (a, false) (c, s)
  have hUr : UnitSys ((RF).liftPair (cutPXP pd Rd Pl o) a c) fun i p q => (RF).liftPair (GR i p q) a c :=
    (RF).unitSys_liftPair a c fun s => cutRuP_unitSys (pd := pd) (Rd := Rd) (f := fc) (Pl := Pl) hf hRP o
      (a, false) (c, s)
  have h₁ : ((RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c)ᴴ * (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c =
      (star s₀ * s₀) • (RF).liftPair (cutPXP pd Rd Pl o) a c := by
    exact (RF).liftPair_adj_mul _ a c fun s => (hu (a, false) (c, s)).1
  have h₂ : (RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c * ((RF).liftPair (cutEdgeP pd Rd Pl T Rf₀ o h₀) a c)ᴴ =
      (star s₀ * s₀) • (RF).liftPair (cutPXP pd Rd Pl o) a c := by
    exact (RF).liftPair_mul_adj _ a c fun s => (hu (a, false) (c, s)).2
  obtain ⟨I, -, hlaw⟩ := exists_edgeImpl (upar := fun _ _ => 0)
    (sourceData_one h₁ h₂ (mul_ne_zero (star_ne_zero.mpr h0) h0) (by rw [star_mul, star_star])) hB
    hU (gradedFam_one _) hUr (gradedFam_one _)
    (fun i p q => ⟨edgeCoeffL (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (c, false) i p q, by
      rw [gpow_one_one, Matrix.mul_one, ← (RF).liftPair_repU (GR)]
      refine (RF).liftPair_mul_eq_at a c fun s => ?_
      rw [← edgeCoeffL_flip Mv o c s i p q]
      exact cutEdgeP_left_at (T := T) horth hDM hpass hvp Rf₀ o h₀ (a, false) (c, s) i p q⟩)
    (fun i p q => ⟨edgeCoeffR (Rd := Rd) (u := u) (cc := cc) (D := D) (Pl := Pl) o (a, false) i p q, by
      rw [gpow_one_one, Matrix.mul_one, ← (RF).liftPair_repU (GL)]
      exact (RF).liftPair_mul_eq_at a c fun s =>
        cutEdgeP_right_at (T := T) horth hDM hpass hvp Rf₀ o h₀ (a, false) (c, s) i p q⟩)
  refine ⟨I, fun i p q => Or.inl ?_⟩
  have e := hlaw i p q
  simp only [gpow_one_one, Matrix.mul_one, add_zero, zero_mul, SymPlGH.Algebra.Super.sgn_zero, one_smul] at e
  exact e


include horth hDM hpass hvp hRP hf hB Mv in
/-- **The implementer of the edge on the pairs from the right units to the left units** (Lemmas 17.20 and 17.27):
at the labels `(a, false)` and `(c, s)`, for both `s` and every record field. -/
theorem exists_pairEdgeImplR (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (o : Bool) (a c : J₀) :
    ∃ I : UnitImpl Blk B, ∀ (s : Bool) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
      I.conj (cutLuP pd Rd (fc) Pl o (a, false) (c, s)) i p q * cutEdgeP pd Rd Pl T Rf o h (a, false) (c, s) =
        cutEdgeP pd Rd Pl T Rf o h (a, false) (c, s) * cutRuP pd Rd (fc) Pl o (a, false) (c, s) i p q := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover T extra)),
      RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    obtain ⟨I, hI⟩ := exists_pairEdgeImpl horth hDM hpass hvp hRP Mv hf hB T o a c Rf₀ h₀
    refine ⟨I, fun s extra Rf h i p q => ?_⟩
    rw [cutEdgeP_eq (fun Rf Rf' o h h' => edgeLetter_val_eq (pd := pd) T Rf Rf' o h h') Rf Rf₀ o h h₀]
    rcases hI i p q with e | hz
    · rw [(RF).conj_liftPair I (GL) i p q a c] at e
      exact ((RF).mul_eq_of_liftPair a c e s).symm
    · rw [hz, Matrix.zero_mul, Matrix.mul_zero]
  · exact ⟨UnitImpl.refl Blk B, fun s extra Rf h => absurd ⟨_, Rf, h⟩ hex⟩

include horth hDM hpass hvp hRP hf hB Mv in
/-- **The implementer of the edge on the pairs from the left units to the right units** (Lemmas 17.20 and 17.27):
at the labels `(a, false)` and `(c, s)`, for both `s` and every record field. -/
theorem exists_pairEdgeImplL (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (o : Bool) (a c : J₀) :
    ∃ I : UnitImpl Blk B, ∀ (s : Bool) {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B),
      I.conj (fun j r t => cutUnitR pd Rd Pl (fc) (cutL (.odd o)) j r t (a, false) (c, s)) i p q *
          cutEdgeP pd Rd Pl T Rf o h (a, false) (c, s) =
        cutEdgeP pd Rd Pl T Rf o h (a, false) (c, s) * cutLuP pd Rd (fc) Pl o (a, false) (c, s) i q p := by
  by_cases hex : ∃ (extra : Finset ℂ) (Rf : PhysRecordField P (physCover T extra)),
      RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))
  · obtain ⟨extra₀, Rf₀, h₀⟩ := hex
    obtain ⟨I, hI⟩ := exists_pairEdgeImplF horth hDM hpass hvp hRP Mv hf hB T o a c Rf₀ h₀
    refine ⟨I.swapT, fun s extra Rf h i p q => ?_⟩
    rw [cutEdgeP_eq (fun Rf Rf' o h h' => edgeLetter_val_eq (pd := pd) T Rf Rf' o h h') Rf Rf₀ o h h₀,
      UnitImpl.swapT_conj]
    rcases hI i q p with e | hz
    · rw [(RF).conj_liftPair I (GR) i q p a c] at e
      exact ((RF).mul_eq_of_liftPair a c e s).symm
    · rw [hz, Matrix.zero_mul, Matrix.mul_zero]
  · exact ⟨UnitImpl.refl Blk B, fun s extra Rf h => absurd ⟨_, Rf, h⟩ hex⟩

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)

/-- **The implementer of the edge on the pairs from the right units to the left units.** -/
def pairEdgeImplR (o : Bool) (a c : J₀) : UnitImpl Blk B :=
  Classical.choose (exists_pairEdgeImplR horth hDM hpass hvp hRP Mv hf hB T o a c)

/-- **The implementer of the edge on the pairs from the left units to the right units.** -/
def pairEdgeImplL (o : Bool) (a c : J₀) : UnitImpl Blk B :=
  Classical.choose (exists_pairEdgeImplL horth hDM hpass hvp hRP Mv hf hB T o a c)

open scoped Notation.PpR Notation.mLR_mRR

/-- **The law of the edge at the labels `(a, false)` and `(c, s)` with the implementers on the pairs** (the premise
of `pairGate_edge`). -/
theorem pairEdge_laws {extra : Finset ℂ} (Rf : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T Rf ((physRoles T Rf).coupon (.edge o)))) (i : Blk) (p q : Fin B) (a c : J₀)
    (s : Bool) :
    cutShape T Rf PpR (unitConjF (pairEdgeImplR horth hDM hpass hvp hRP Mv hf hB T o a c) mLR)
          (cutSigOut T Rf (.edge o)) 0 i p q (a, false) (c, s) *
        cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) =
      cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) *
        cutShape T Rf PpR mRR (cutSigIn T Rf (.edge o)) 0 i q p (a, false) (c, s) ∧
    cutShape T Rf PpR (unitConjF (pairEdgeImplL horth hDM hpass hvp hRP Mv hf hB T o a c) mRR)
          (cutSigOut T Rf (.edge o)) 0 i p q (a, false) (c, s) *
        cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) =
      cutRoleF T Rf PpR (.edge o) h (a, false) (c, s) *
        cutShape T Rf PpR mLR (cutSigIn T Rf (.edge o)) 0 i q p (a, false) (c, s) :=
  ⟨RegularFibre.shapeAt_letterMap (cutFibreR pd Rd Pl) (someL (physLetterT T Rf)) PpR _ _
      ((physRoles T Rf).letter (.odd o)) (cutSigIn_edge T Rf o) (cutSigOut_edge T Rf o) (cutCoupon T Rf (.edge o) h)
      _ _ (a, false) (c, s)
      (Classical.choose_spec (exists_pairEdgeImplR horth hDM hpass hvp hRP Mv hf hB T o a c) s Rf h i p q),
    RegularFibre.shapeAt_letterMap (cutFibreR pd Rd Pl) (someL (physLetterT T Rf)) PpR _ _
      ((physRoles T Rf).letter (.odd o)) (cutSigIn_edge T Rf o) (cutSigOut_edge T Rf o) (cutCoupon T Rf (.edge o) h)
      _ _ (a, false) (c, s)
      (Classical.choose_spec (exists_pairEdgeImplL horth hDM hpass hvp hRP Mv hf hB T o a c) s Rf h i p q)⟩

end Pairs

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
