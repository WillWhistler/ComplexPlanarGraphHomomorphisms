module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QKeyLinkQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The family of matrix parts at the tags is the configured family

See Lemma 17.27.

Where the family at the tag points is the configured family at the tags (`hΨ`), its restriction to the live
coordinates, and so its sector-blind matrix part, is that of the configured family (`blindM_LF_cfg`): the unit laws and
the keyings of the configured family (`cfgBlind_comm`, `copy_hkey_cfg`, …) hold for the matrix parts read off at the
tags (`hread_copy`, `hread_role`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section KeyLink

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ}
  (σ' : Fin T.letters → ι) {e : Fin d ≃ Fin Dp}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  (live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop) [∀ x, DecidablePred (live x)]
  {C : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)}
  (Bt : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
    Matrix (WordIdx C.μx ((withReaders T.signature).output a.1)) (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
  (τOf : (Fin kt → Fin d) → ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
    WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
      Fin 2)

open scoped Notation.LF_WO_etc

variable (hΨ : ∀ (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)), a ∈ S →
      Ψ a (tagPointAt ι e t (idx a)) =
        cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
          (Fam (List.ofFn t)) a)

include hΨ in
/-- **The sector-blind matrix part of the family at the tags is that of the configured family at the tags.** -/
theorem blindM_LF_cfg
    (Bt' : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ → Fin 2 →
      Matrix (WordIdx C.μx ((withReaders T.signature).output a.1))
        (WordIdx C.μx ((withReaders T.signature).input a.1)) ℂ)
    (τ' : ∀ a : RefAtom (withReaders T.signature), J₀ → J₀ →
      WordIdx C.dim₀ ((withReaders T.signature).output a.1) → WordIdx C.dim₀ ((withReaders T.signature).input a.1) →
        Fin 2)
    (t : Fin kt → Fin d) (a : RefAtom (withReaders T.signature)) (h : a ∈ S) (b c : J₀) :
    blindM (LF t) Bt' τ' a b c =
      blindM (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
        (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
        (liveFam (fullCoords Φ (someL σ')) live
          (kronFam Φ (someL σ')
            (inp := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).input a.1)
            (out := fun a : RefAtom (withReaders T.signature) => (withReaders T.signature).output a.1)
            (cfgFamily ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (List.ofFn t)) (ptAt Φ (someL σ') Pg (List.ofFn t))
              (Fam (List.ofFn t))))) Bt' τ' a b c := by
  unfold blindM liveFam kronFam
  simp only [hΨ t a h]

end KeyLink

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
