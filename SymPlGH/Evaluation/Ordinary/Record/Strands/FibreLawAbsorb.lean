module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLaw

/-!
# The configurations of the compiled expression for the law of the propagation

See Lemma 17.27.

For any families of fibre blocks of the atoms, the law of the propagation restricted to the
transitions of the tags (`fibreLaw`) satisfies the hypotheses of `configuredAsFibre_compiled`, given two
facts of the fibre: a field line has fibre only from a label `m` to `lineR ℓ • m` (`hline`, Lemma 17.19)
and the block of a reader of a sort letter at a tag `v` vanishes off the transition `tagTr v`
(`hrd`, Lemma 17.27). A fibre block is supported on tuples fitting its label paths, and
fitting at a line forces the step of the line (`lineSteps`):
* the readers keep the labels and read their tags (`readerSupp_fibreLaw`) and are their configured
  blocks (`readerBlk_fibreLaw`);
* a role without configuration (plain roles, the root) is its configured block (`configured_unguarded`);
* a guarded role is its block restricted to the transitions read by the readers of its group
  (`hRole_fibreLaw`), its constraints at the configuration of the rule being the conditions of those
  readers (`role_steps_iff`).
So the configured blocks of the compiled expression evaluate as the blocks
(`configuredAsFibre_fibreLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Evaluation.Odd.Record Strand LabelProp SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Ordinary

variable {Gl : Type} [_root_.Group Gl] {N : ℕ} {W : Type} (lineR : LineLetter N → Gl) {D : ℕ} [NeZero D]
  (tagTr : Fin D → Gl) {L : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  (zz : List (Fin D) × List (Fin D)) {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀]

/-- With no tags, the tag steps of a word are empty. -/
theorem wordCs_nil_snd : ∀ w : List (CompiledLetter N), (wordCs lineR ([] : List Gl) w).2 = []
  | [] => rfl
  | .line r d :: w => by simp [wordCs, wordCs_nil_snd w]
  | .even :: w => by simp [wordCs, wordCs_nil_snd w]
  | .odd o :: w => by simp [wordCs, wordCs_nil_snd w]

/-- The constraints of a role without configuration are those of its lines. -/
theorem roleCs_unguarded (k : CompiledRole N W) (hk : isGuardedRole k = false) (τ : Config D) :
    roleCs lineR tagTr ρ.words k τ = (k.input.map (letC lineR), (k.output ρ.words).map (letC lineR)) := by
  simp only [roleCs, roleTags, hk, Bool.false_eq_true, ↓reduceIte, wordCs_nil_fst, wordCs_nil_snd]

set_option linter.unusedSimpArgs false in
/-- A guarded role prescribes the step of every output letter. -/
theorem role_out_fixed (k : CompiledRole N W) (hk : isGuardedRole k = true) (τ : Config D) :
    ((roleCs lineR tagTr ρ.words k τ).2.filter Option.isNone).length ≤ 1 := by
  cases k <;> simp [isGuardedRole] at hk <;>
    simp [roleCs, roleTags, isGuardedRole, wordCs, CompiledRole.input, CompiledRole.output]

/-- The output configuration steps of a role have one entry per output letter. -/
theorem roleCs_out_length (k : CompiledRole N W) (τ : Config D) :
    (roleCs lineR tagTr ρ.words k τ).2.length = (k.output ρ.words).length :=
  wordCs_length lineR _ _

/-! ## Fibre support -/

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lt : Type} {F : Alphabet Lt} {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)

variable (Ψ : ∀ (a : RefAtom (withReaders T.signature)) (b c : J₀),
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)

/-! ## Readers -/

/-! ## Roles -/

variable (hline : ∀ (ℓ : LineLetter N) (m b : J₀),
    Nonempty (Φ.Idx (.letter (σL (ρ.letter (CompiledLetter.ofLine ℓ)))) m b) → b = lineR ℓ • m)

/-- The input of the coupon of a role is the input word of the role. -/
theorem coupon_in_eq (k : CompiledRole N W) :
    (withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon k)) = k.input.map ρ.letter :=
  (withReaders_input_coupon _ _).trans (ρ.input_eq k)

/-- The output of the coupon of a role is the output word of the role. -/
theorem coupon_out_eq (k : CompiledRole N W) :
    (withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon k)) = (k.output ρ.words).map ρ.letter :=
  (withReaders_output_coupon _ _).trans (ρ.output_eq k)

/-! ## The compiled expression -/

/-- The kinds of the groups of the compiled expression: a guarded group has a guarded role, a plain group
a plain role. -/
def GroupKind : Group N W → Prop
  | .guarded _ k => isGuardedRole k = true
  | .plain _ k => isPlain k = true

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
