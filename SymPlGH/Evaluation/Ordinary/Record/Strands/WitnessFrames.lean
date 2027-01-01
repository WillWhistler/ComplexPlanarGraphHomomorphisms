module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ClosedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OrdinaryParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreCompiled
public import SymPlGH.Evaluation.Ordinary.Record.Strands.TemplateRecord
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledCouponParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FrameRecord
/-!
# The memberships of the layer-cap witness of every input from frames

See Lemmas 17.24 and 17.26. For the compiled expression of every input over the closed slot tables
of the frames of the slots, the squared norms of the states between layers and the kernels of the layer caps are
in the scaled family of fibre readings (the hypotheses `hnorm` and `hker` of `ordinaryFrameParts` and of the
physical record evaluation) when, for every input, the atoms of the operations of the compiled expression and the
letter cups have frames with reflections, with common frames on the letters (`witness_mem_frames`). The closure of
the slot tables under adjoint and conjugation, their shapes and homogeneity are those of `ordinaryFrameParts`; that
a letter and its dual have equally many strands is `sOf_dualL`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH SymPlGH.Geometry SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary
open scoped Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : ExactFieldPresentation} {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} {W : Type} (ρ : CompiledRoles Tb N W)
  (hN : 0 < N) (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (D : ℕ) [NeZero D] (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (fr : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) L.K)
  (frR : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → ZMod 2)
  (parI : Fin n → ZMod 2) (par : Fin sd → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfr : ∀ sl v v₁ v₂, HomogMat parI (fr sl v v₁ v₂) (frSh sl (v, v₁, v₂)))
  (hfrR : ∀ sl (τ : Config D) h, HomogMat parI (frR sl τ.1 h) (frSh sl τ))
  (plainM : Slot N Tb.letters Tb.signature.coupons → Matrix (Fin sd) (Fin sd) L.K)
  (hplainH : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D), sl.Plain → HomogMat par (plainM sl) (frSh
      sl τ))
  (σ : L.K →+* L.K) (hσ : ∀ x, L.complexEmbedding (σ x) = star (L.complexEmbedding x))
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {Dp : ℕ} (C : CodeFibre Φ Dp) {O : CodeOps F}
  (σ' : Fin Tb.letters → ι) (e : Fin D ≃ Fin Dp)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
