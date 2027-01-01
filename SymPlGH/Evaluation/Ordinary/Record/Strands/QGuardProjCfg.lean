module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.GuardPorts

/-!
# The projectors of the readers of the guarded roles at the canonical configuration

See Lemma 17.27.

At the canonical configuration of a tuple of three tags, the projector of the reader at a sort port of a guarded role
is the projector of the tag of that port: the first tag at the first port, the second and the third at the next ones
(`split_inProj_cfg`, …).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Guard

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d : ℕ} [NeZero d] {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {σ' : Fin T.letters → ι}
  (Pt Pg : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim Φ (someL σ') x)) (Fin (pdim Φ (someL σ') x)) ℂ)
  (hinj : ∀ k, roleOf (ρ.coupon k) = k) (τ : Config d)

set_option hygiene false in
local notation "IP" k:max => inProj roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
  (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀)

set_option hygiene false in
local notation "OP" k:max => outProj ρ roleOf Φ (someL σ') (ptAt Φ (someL σ') Pt (cfgList τ))
  (ptAt Φ (someL σ') Pg (cfgList τ)) (Fin.castAdd T.letters (ρ.coupon k), refs₀)

include hinj

/-- The input projection of the split at its configuration. -/
theorem split_inProj_cfg (b : Bool) (y : Fin T.letters) : (IP (.split b)) 0 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.split b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
    cfgList, roleProj]

/-- The first output projection of the split at its configuration. -/
theorem split_outProj_cfg₀ (b : Bool) (y : Fin T.letters) : (OP (.split b)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.split b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
    cfgList, roleProj, nIn]

/-- The second output projection of the split at its configuration. -/
theorem split_outProj_cfg₁ (b : Bool) (y : Fin T.letters) : (OP (.split b)) 1 y = Pt y τ.2.2 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.split b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt, refIdxTag, refs₀,
    cfgList, roleProj, nIn]

/-- The input projection of the cup at its configuration. -/
theorem cup_inProj_cfg (b : Bool) (y : Fin T.letters) : (IP (.cup b)) 0 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.cup b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The first output projection of the cup at its configuration. -/
theorem cup_outProj_cfg₀ (b : Bool) (y : Fin T.letters) : (OP (.cup b)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.cup b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The second output projection of the cup at its configuration. -/
theorem cup_outProj_cfg₁ (b : Bool) (y : Fin T.letters) : (OP (.cup b)) 1 y = Pt y τ.2.2 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.cup b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The first input projection of the cap at its configuration. -/
theorem cap_inProj_cfg₀ (b : Bool) (y : Fin T.letters) : (IP (.cap b)) 0 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.cap b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The second input projection of the cap at its configuration. -/
theorem cap_inProj_cfg₁ (b : Bool) (y : Fin T.letters) : (IP (.cap b)) 1 y = Pt y τ.2.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.cap b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The input projection of the copy at its configuration. -/
theorem copy_inProj_cfg  (y : Fin T.letters) : (IP (.copy)) 0 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.copy) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The first output projection of the copy at its configuration. -/
theorem copy_outProj_cfg₀  (y : Fin T.letters) : (OP (.copy)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.copy) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The second output projection of the copy at its configuration. -/
theorem copy_outProj_cfg₁  (y : Fin T.letters) : (OP (.copy)) 1 y = Pt y τ.2.2 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.copy) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn]

/-- The input projection of the edge at its configuration. -/
theorem edge_inProj_cfg (b : Bool) (y : Fin T.letters) : (IP (.edge b)) 0 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.edge b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The output projection of the edge at its configuration. -/
theorem edge_outProj_cfg₀ (b : Bool) (y : Fin T.letters) : (OP (.edge b)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.edge b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The input projection of the exchange at its configuration. -/
theorem exch_inProj_cfg (ℓ : LineLetter N) (b : Bool) (y : Fin T.letters) : (IP (.exch ℓ b)) 1 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.exch ℓ b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The output projection of the exchange at its configuration. -/
theorem exch_outProj_cfg₀ (ℓ : LineLetter N) (b : Bool) (y : Fin T.letters) : (OP (.exch ℓ b)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.exch ℓ b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The input projection of the even field at its configuration. -/
theorem evenField_inProj_cfg (r₀ : Fin N) (y : Fin T.letters) : (IP (.evenField r₀)) 1 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.evenField r₀) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The output projection of the even field at its configuration. -/
theorem evenField_outProj_cfg₀ (r₀ : Fin N) (y : Fin T.letters) : (OP (.evenField r₀)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.evenField r₀) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The input projection of the odd field at its configuration. -/
theorem oddField_inProj_cfg (r₀ : Fin N) (b : Bool) (y : Fin T.letters) : (IP (.oddField r₀ b)) 1 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.oddField r₀ b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The output projection of the odd field at its configuration. -/
theorem oddField_outProj_cfg₀ (r₀ : Fin N) (b : Bool) (y : Fin T.letters) : (OP (.oddField r₀ b)) 0 y = Pt y τ.2.1 := by
  rw [outProj_guarded ρ roleOf Pt Pg hinj (.oddField r₀ b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

/-- The input projection of the odd leaf at its configuration. -/
theorem oddLeaf_inProj_cfg (r₀ : Fin N) (b : Bool) (y : Fin T.letters) : (IP (.oddLeaf r₀ b)) 1 y = Pt y τ.1 := by
  rw [inProj_guarded ρ roleOf Pt Pg hinj (.oddLeaf r₀ b) rfl τ]
  simp [portProj, portReaders, sortPorts, CompiledRole.output, CompiledRole.input, PosFam.single, projAt, ptAt,
    refIdxTag, refs₀, cfgList, roleProj, nIn, CompiledLetter.ofLine]

end Guard

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
