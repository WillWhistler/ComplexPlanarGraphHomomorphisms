module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainGlue

/-!
# The labelled relation (E) of the compiled atoms with the given maps with code legs

See Section 17. The labelled frames of the atoms of the
compiled expression from the conditions of their roles and readers (`compiledFramesOfCondsLP`) are glued atom by atom.
The labelled relation (E) of the compiled atoms is stated here with the given maps with code legs, their positions and
their fibre families as its fields (`compiledRelOfCondsLP`): at every atom the relation is that of the labelled frames
of the atom, by cases on its operation and its role (`readerFramesAllL`, `roleFramesLP`).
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

section Conds

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin T.letters → ι} {κ : Lp.K →+* ℂ} {e : Fin d ≃ Fin Dp}
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  {S : Set (RefAtom (withReaders T.signature))} {kt : ℕ} {Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ)}
  {legs : RefAtom (withReaders T.signature) → ℕ} {idx : ∀ a, Fin (legs a) → ℕ}
  {Ψ : ∀ a : RefAtom (withReaders T.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ}
  {Gm : ∀ a : RefAtom (withReaders T.signature), Mat F.dim (ofList (someL σ') ((withReaders T.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders T.signature).output a.1)) (kWord (legs a)))}
  {cL : ∀ ℓ : LineLetter N, J₀ → Fin (strandDim (d := sd) (sOf ρ) (ρ.letter (CompiledLetter.ofLine ℓ)))}

/-- **The labelled relation (E) of the atoms of the compiled expression with the given maps with code legs**
(for Lemma 17.27): from the conditions of the role atoms and of the reader atoms, the plain roles read at
their tags, with the given numbers and positions of the legs, fibre families and maps with code legs as fields. -/
def compiledRelOfCondsLP (cfg : ConfigRule N W) (groups : List (Group N W)) (hinj : ∀ k, roleOf (ρ.coupon k) = k)
    (hS : ∀ a ∈ compiledAtomsS ρ cfg groups, a ∈ S)
    (H : RoleCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    (HR : ReaderCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ)
    (HP : PlainCondsL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par (κ := κ) (e := e) S kt Fr legs idx Ψ
        cL)
    {σ : Lp.K →+* Lp.K} (hσ : ∀ z, κ (σ z) = star (κ z)) (hG : ∀ a, RReal (Gm a))
    (hdec : ∀ a, LegDecomp C (Gm a) (hG a).mem (Ψ a)) :
    AtomRelL Φ C σ' (Lp.toMatrixValuePresentation d) κ e (sOf ρ) {a | a ∈ compiledAtomsS ρ cfg groups} kt
      (compiledMLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par)
      (grFrame Φ (someL σ') crd (sOf ρ) Fr.gr Fr.B) where
  legs := legs
  idx := idx
  idx_lt a ha := by
    obtain ⟨⟨l, op, refs, t⟩, hr, rfl⟩ := List.mem_map.mp ha
    cases op with
    | read x => exact HR.idx_lt x t (hS _ ha)
    | role k => exact H.idx_lt k refs (hS _ ha)
  Ψ := Ψ
  G := Gm
  G_real := hG
  dec := hdec
  rel t a ha p q hpq := by
    obtain ⟨⟨l, op, refs, t'⟩, hr, rfl⟩ := List.mem_map.mp ha
    cases op with
    | read x =>
      exact ((readerFramesAllL ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par HR hσ hG hdec x t'
        (compiledOpsS_read_sort ρ cfg groups _ hr x rfl) (hS _ ha)).congrM fun t a ha => by
          obtain rfl := Set.mem_singleton_iff.1 ha
          exact (compiledMLP_eq ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par t _
            (notPlainAtom_reader roleOf _ _)).symm).rel t _ rfl p q hpq
    | role k =>
      cases k <;>
      exact (roleFramesLP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc par hinj H HP hσ hG hdec _ refs
        (hS _ ha)).rel t _ rfl p q hpq

end Conds

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
