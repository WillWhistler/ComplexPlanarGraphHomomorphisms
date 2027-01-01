module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayers
public import SymPlGH.Algorithm.BlockProductFrame
public import SymPlGH.Evaluation.Ordinary.Record.StrandLayout
public import SymPlGH.Evaluation.Odd.Overlap.Positive
/-!
# The first support of the witness: one block per guarded group

See Lemmas 12.7 and 17.26: each label belongs to one vertex, allowing an edge label at a subdivision
vertex. The product start is nonzero at a tuple
exactly when every bent layer is (`start_ne_zero_iff`). A reader's bent state depends on its own tag
only, and the coupon of a guarded group reads the tags of the readers of its own group (`stdConfig`),
so the bent layers of a guarded group depend only on the tags of its readers. When the coupons of
plain roles are nonzero at every configuration, the start is nonzero exactly when, for every guarded
group, the tags of its readers form an admissible configuration of the group (`groupOK`): this is the
product relation of one block per guarded group (`groupBlocks`, `start_ne_zero_iff_groups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement SymPlGH.Algorithm.BlockFrame SymPlGH.Evaluation.Odd.Record

section Start

variable {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) {L : ExactFieldPresentation} (σ : L.K →+* L.K)
  (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))

end Start

section Groups

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The bent reader of the letter `a` at the tag value `v` is nonzero. -/
def ReaderOK (a : Fin T.letters) (v : Fin D) : Prop :=
  stateOf par (bent ⟨0, s a, (readerL a).map fun e => (localMove Tab tab (v, v, v) e).1⟩) ≠ 0

/-- The bent coupon of the role `k` at the configuration `τ` is nonzero. -/
def couponOK (k : CompiledRole N W) (τ : Config D) : Prop :=
  stateOf par (bent ⟨0, letterStrands ρ s k.input, (couponL (ρ.coupon k)).map fun e => (localMove Tab tab τ e).1⟩) ≠ 0

/-- The letters of the readers of a guarded group, in order. -/
def portLetters (k : CompiledRole N W) : List (CompiledLetter N) :=
  (sortPorts k.input ++ sortPorts (k.output ρ.words)).map Prod.snd

/-- The number of readers of a group. -/
def groupReads : Group N W → ℕ
  | .guarded _ k => (portLetters ρ k).length
  | .plain _ _ => 0

end Groups

section Layers

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The number of port letters of a role is its number of inputs plus the number of sort ports of
    its output. -/
theorem sum_ports (k : CompiledRole N W) :
    (portLetters ρ k).length = nIn k + (sortPorts (k.output ρ.words)).length := by
  simp [portLetters, nIn]

/-- The standard references of a guarded role. -/
theorem refs_guarded (k : CompiledRole N W) (hk : isPlain k = false) (inR : List TagRef) (t : ℕ) :
    (stdConfig ρ.words).refs k inR (t + nIn k) =
      takeRefs ((List.range (portLetters ρ k).length).map fun j => ((false, t + j) : TagRef)) := by
  simp only [stdConfig, plainIdx, backIdx, fwdIdx, hk, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.nil_append,
    sum_ports, List.range_add, List.map_append, List.map_map]
  congr 2
  · refine List.map_congr_left fun j _ => ?_; simp
  · refine List.map_congr_left fun j _ => ?_; simp [Function.comp, add_assoc]

/-- An admissible plain group has a plain role. -/
theorem isPlain_of_admissible (pos : ℕ) (k : CompiledRole N W) (h : (Group.plain pos k).Admissible) :
    isPlain k = true := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- The number of readers of the groups. -/
def totalReads (groups : List (Group N W)) : ℕ := (groups.map (groupReads ρ)).sum

end Layers

section First

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {m R D : ℕ} [NeZero R] [NeZero D] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))
  {sd : ℕ} [NeZero sd] (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tab : Fin R → Config D → Fin m × ZMod 2) (σ : L.K →+* L.K) (ι : L.K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))

end First

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
