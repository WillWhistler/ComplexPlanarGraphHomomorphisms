module

public import SymPlGH.Evaluation.Ordinary.Record.PhysFrameLaw
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjectorFamily

/-!
# The record evaluation on the physical tables with the guarded roles configured by the reader projectors

See Lemma 17.27. The record evaluation on the physical record tables for the law of the propagation
(`nonempty_evaluation_phys_law`) when the maps with code legs of the atoms of the compiled expression, read at the
points of their tags, have the fibre family configured by the reader projectors (`cfgFamily`) from a family of label
blocks of the atoms: at a guarded role its block between the projectors of the readers of its group, at a line exchange
and a collected block its block after the grade projector of its sort input, elsewhere its block. The absorption of
the projectors by the readers (Lemma 17.27)
gives the physical identity on the compiled expression with references (`absorb_cfgFamily_atoms`), so the evaluation
rests on the reader projectors keeping the labels and being absorbed by the reader blocks, and on the plain roles
commuting with the grade projectors of their sort wires (`nonempty_evaluation_phys_proj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.BlockFrame SymPlGH.Geometry
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity LabelProp CodeLegs
open Strand
open SymPlGH.Evaluation.Ordinary.Palette (RoleParity)
open scoped Matrix

namespace Ribbon

/-! ## A family configured by the reader projectors at the atoms -/

section Atoms

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σL : Fin T.letters → Lt)
  (Pj Pg : ∀ x : Fin T.letters, ℕ → Matrix (Fin (pdim Φ σL x)) (Fin (pdim Φ σL x)) ℂ)

/-- **A family that is the family configured by the reader projectors at the atoms of the compiled expression
evaluates as the generated family** (Lemma 17.27): when the projectors of the tags and the grade projectors keep the
labels and the reader blocks absorb them, the fibre blocks of the family evaluate at every label on the compiled
expression with references as the fibre blocks of the family before the configuration. The labelled references carry
the atoms of the compiled expression (`atoms_compiledRefExprL`), so the comparison of the two families is made on the
expression with labelled references and moved back by forgetting the references (`lvalB_compiledRefExprL_forget`). -/
theorem absorb_cfgFamily_atoms
    (hPl : ∀ x t s s', Pj x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (hPg : ∀ x t s s', Pg x t s s' ≠ 0 → coordLabels Φ σL x s = coordLabels Φ σL x s')
    (Ψ ψ : ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
      Matrix (Φ.Idx (ofList σL ((withReaders T.signature).output a.1)) b c)
        (Φ.Idx (ofList σL ((withReaders T.signature).input a.1)) b c) ℂ)
    (hinj : ∀ k, roleOf (ρ.coupon k) = k) (hR : ReaderAbsorbs Pj (fibreBlkΨ Φ σL Ψ))
    (hRg : ReaderAbsorbs Pg (fibreBlkΨ Φ σL Ψ))
    (hcomm : ∀ k, isPlain k = true → PlainComm ρ Pg (fibreBlkΨ Φ σL Ψ) k) (groups : List (Group N W))
    (hkind : ∀ g ∈ groups, GroupKind g)
    (hfit : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (hψ : ∀ a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups, ψ a = cfgFamily ρ roleOf Φ σL Pj Pg Ψ a) (x : J₀) :
    lvalB (fibreBlkΨ Φ σL ψ) (compiledRefExpr ρ (stdConfig ρ.words) groups) (atLabel x, ()) (atLabel x, ()) =
      lvalB (fibreBlkΨ Φ σL Ψ) (compiledRefExpr ρ (stdConfig ρ.words) groups) (atLabel x, ()) (atLabel x, ()) := by
  have hL : lvalB (fun a => fibreBlkΨ Φ σL ψ (forgetL a)) (compiledRefExprL ρ (stdConfig ρ.words) groups) =
      lvalB (fun a => fibreBlkΨ Φ σL (cfgFamily ρ roleOf Φ σL Pj Pg Ψ) (forgetL a))
        (compiledRefExprL ρ (stdConfig ρ.words) groups) :=
    lvalB_congr_ends _ fun a ha p q _ _ => by
      have ha' : forgetL a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups := by
        rw [← compiledAtomsSL_forget ρ (stdConfig ρ.words) groups]
        exact List.mem_map_of_mem (by rw [← atoms_compiledRefExprL ρ (stdConfig ρ.words) groups hfit]; exact ha)
      exact congrFun (congrFun (fibreBlkΨ_atom_congr Φ σL _ _ _ (hψ _ ha')) p) q
  rw [← lvalB_compiledRefExprL_forget ρ (stdConfig ρ.words) groups hfit (fibreBlkΨ Φ σL ψ), hL,
    lvalB_compiledRefExprL_forget ρ (stdConfig ρ.words) groups hfit]
  exact absorb_cfgFamily ρ roleOf Φ σL Pj Pg hPl hPg Ψ hinj hR hRg hcomm groups hkind hfit x

end Atoms

/-! ## The physical tables -/

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
