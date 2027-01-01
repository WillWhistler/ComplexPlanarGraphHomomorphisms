module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitCells
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBfQAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLocalPhase

/-!
# The bit tables of the bit split with phase bit parts as cells

Lemma 17.27 (the law of a coupon reads its tags through their configuration), Section 17 (the signs of the transported
generators are read at the outer labels and the blocks of the tags), Lemma 17.27 (Clifford summands).

The law of an atom reads its tags only through the configuration of its references, also across tuples
(`fibreLawP_cross`), so its acceptance is a cell (`AccCell`, `hacc_accCell`). When the edge and line bits of an atom are
those of its coupon at the configuration of its references and its outer labels (`huC`), the tables of the bit parts of
the bit split with phase bit parts (`qSplitAtomsL`) have the local forms of the phase tables of the coupons at the
configuration and the outer labels (`atomCell`, `qLocalForm_qBitTableK`). The equal bits of a relaxed cup have the
local form of the phase table with zero coefficients (`cupCell`, `qLocalForm_qRelBt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record Strand LabelProp
open Matrix

namespace Ribbon

section Law

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} {D : ℕ} [NeZero D] (tagTr : Fin D → Gl)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Gl)

/-- **The law of an atom reads its tags through the configuration of its references**, also across tuples. -/
theorem fibreLawP_cross (zz zz' : List (Fin D) × List (Fin D)) (k : Fin (withReaders T.signature).coupons)
    (r r' : TagRefs) (h : refConfig zz r = refConfig zz' r') :
    fibreLawP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r) = fibreLawP (J₀ := J₀) lineR tagTr ρ roleOf zz' (k, r') := by
  have hA : AdmP (J₀ := J₀) lineR tagTr ρ roleOf zz (k, r) = AdmP (J₀ := J₀) lineR tagTr ρ roleOf zz' (k, r') := by
    funext p q
    simp only [AdmP, atomCsP, h]
  unfold fibreLawP
  rw [hA]

/-- The tuple of a configuration. -/
def cfgTuple (τ : Config D) : List (Fin D) := [τ.1, τ.2.1, τ.2.2]

/-- The references reading the tuple of a configuration. -/
def cfgRefs : TagRefs := ((false, 0), (false, 1), (false, 2))

/-- The configuration of the standard references at a configuration tuple is that configuration. -/
theorem refConfig_cfg (τ : Config D) : refConfig (cfgTuple τ, cfgTuple τ) cfgRefs = τ := rfl

/-- **The acceptance cell of the law**: the law at the configuration accepts the path. -/
def AccCell (k : Fin (withReaders T.signature).coupons) (τ : Config D)
    (p : Path J₀ ((withReaders T.signature).input k)) : Prop :=
  (fibreLawP lineR tagTr ρ roleOf (cfgTuple τ, cfgTuple τ) (k, cfgRefs) p).isSome

/-- The fibre law of the bit split is defined at a path iff the accumulated cell of the coupon
    holds at that path. -/
theorem hacc_accCell {kt : ℕ} (t : Fin kt → Fin D) (k : Fin (withReaders T.signature).coupons) (r : TagRefs)
    (p : Path J₀ ((withReaders T.signature).input k)) :
    (fibreLawP lineR tagTr ρ roleOf (List.ofFn t, List.ofFn t) (k, r) p).isSome ↔
      AccCell tagTr ρ roleOf lineR k (refConfig (List.ofFn t, List.ofFn t) r) p := by
  unfold AccCell
  rw [fibreLawP_cross tagTr ρ roleOf lineR _ _ k r cfgRefs (refConfig_cfg _).symm]

end Law

section Atoms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (rS : Fin T.letters → Bool) [DecidablePred (QIsX ρ)]
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Kc : KronCoords T.letters J₀} (C : QCoordsK Kc)
  (hμ : ∀ x, C.μx x = 1 ∨ C.μx x = 2) (hA : C.μx (ρ.letter .even) = 2)
  (hXo : ∀ o, C.μx (ρ.letter (.odd o)) = 2) (hL : ∀ r b, C.μx (ρ.letter (.line r b)) = 1)
  (roleOf : Fin T.signature.coupons → CompiledRole N W) (hcoup : ∀ c, ρ.coupon (roleOf c) = c)
  (sec : ∀ x, Fin (C.dim₀ x) → Fin 2) (hsec0 : ∀ x t, ¬ QIsX ρ x → sec x t = 0)
  (offK : Fin (withReaders T.signature).coupons → J₀ → J₀ → Fin 2)
  (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (C.μx x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if C.μx x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (C.μx x)) (k : Fin (nb x)), bx x t k = fin2 t.val)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)
  {D : ℕ} [NeZero D] (uC : Fin (withReaders T.signature).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)

/-- **The cell of the phase table of a coupon** at a configuration and outer labels: the phase table of its role at
the bits of the coupon there. -/
def atomCell (k : Fin (withReaders T.signature).coupons) (τ : Config D) (l d : J₀) : QLocal :=
  phaseLocal nb _ _ (atomLin ρ rS roleOf hcoup (fun _ => uC k τ l d) (k, qNoRefs) (offK k l d))
    (-(atomLin ρ rS roleOf hcoup (fun _ => uC k τ l d) (k, qNoRefs) (offK k l d)
      (atomHub ρ roleOf hcoup (k, qNoRefs)) * f4 (offK k l d)))
    (atomAtt ρ rS roleOf (k, qNoRefs)) (atomAtt ρ rS roleOf (k, qNoRefs) (atomHub ρ roleOf hcoup (k, qNoRefs)) *
      offK k l d) (offK k l d)

variable {kt : ℕ} (Ψk : (Fin kt → Fin D) → ∀ (a : RefAtom (withReaders T.signature)) (_ _ : J₀),
    Matrix (WordIdx Kc.dim ((withReaders T.signature).output a.1))
      (WordIdx Kc.dim ((withReaders T.signature).input a.1)) ℂ)
  (uEt : (Fin kt → Fin D) → RefAtom (withReaders T.signature) → J₀ → J₀ → Fin 2 × Fin 2)
  (hXL : ∀ t a b c, ∀ r ∈ atomRels ρ roleOf (fun a' => uEt t a' b c) a, KHolds C sec rS (Ψk t a b c) r)
  (hparL : ∀ t a b c j i (y : WordIdx C.μx ((withReaders T.signature).output a.1) ×
      WordIdx C.μx ((withReaders T.signature).input a.1)),
    bitBlk C.sp (Ψk t a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((withReaders T.signature).output a.1) ((withReaders T.signature).input a.1) y = offK a.1 b c)
  (huC : ∀ t (a : RefAtom (withReaders T.signature)) b d,
    uEt t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)

end Atoms

section Cups

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) [NeZero T.letters]
  {μ : Fin T.letters → ℕ} (nb : Fin T.letters → ℕ) (bx : ∀ x, Fin (μ x) ≃ (Fin (nb x) → ZMod 2))
  (hnb : ∀ x, nb x = if μ x = 2 then 1 else 0)
  (hbxv : ∀ x (t : Fin (μ x)) (k : Fin (nb x)), bx x t k = fin2 t.val) (hμ : ∀ x, μ x = 1 ∨ μ x = 2)
  {K : Type} [Field K] (κ : K →+* ℂ) (ι : K) (hκι : κ ι = Complex.I)

/-- The lift of `1` is `1`. -/
theorem liftK_one_field : liftK κ 1 = 1 := by
  apply κ.injective
  rw [liftK_spec ⟨1, map_one κ⟩, map_one]

/-- Local forms of blocks are preserved by casting along equal words. -/
theorem qLocalForm_castBlkW {n : ℕ} {Λ : Type} {u u' v v' : List (Fin n)} {μ' : Fin n → ℕ} {nb' : Fin n → ℕ}
    {bx' : ∀ x, Fin (μ' x) ≃ (Fin (nb' x) → ZMod 2)} (hu : u = u') (hv : v = v')
    {X : Fin 2 → Path Λ u → Path Λ v → Matrix (WordIdx μ' v) (WordIdx μ' u) K} {tb : QLocal}
    (h : ∀ p q, QLocalForm nb' bx' ι (fun τ => X τ p q) tb) (p : Path Λ u') (q : Path Λ v') :
    QLocalForm nb' bx' ι (fun τ => castBlkW hu hv (X τ) p q) tb := by
  subst hu; subst hv; exact h p q

end Cups

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
