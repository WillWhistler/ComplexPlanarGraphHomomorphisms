module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryEnvBase

/-!
# The program of the start marks of the walk of the route reads the start marks of its family

See Lemma 14.34.

The start marks of the walk of the route at an input (`routeFamMk`) are the typing starts of its state
(`routeFamMarks`) with no further marks (`routeFamMk_fst`). A program computing the typing starts of the states of a
family computes the start marks of the walk (`routeFam_hMK`); at the replay of the design of the route this is the
program of the typing starts of the environment (`routeEnv_hMK`, from `routeEnv_marks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB NodeTablePrograms)

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Record.Direct.CutGraph SymPlGH.Record.Direct.StrandProg

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The start marks of the walk of the route are the typing starts of its state** (Lemma 14.34). -/
theorem routeFamMk_fst {Ctx : Type} (p : Ctx → MacroState) (x : Ctx) :
    (routeFamMk X p x).1 = routeFamMarks X (p x) :=
  rfl

/-- **A program of the typing starts of the states of a family computes the start marks of the walk** (Lemma 14.34). -/
theorem routeFam_hMK {Ctx : Type} {bits : BitEncoding Ctx} (p : Ctx → MacroState)
    (MKP : Program Ctx (List ((ℕ × ℕ) × ℕ)) bits (listBitEncoding (prodBitEncoding (prodBitEncoding NB NB) NB)))
    (hrun : ∀ x, MKP.run x = routeFamMarks X (p x)) (x : Ctx) :
    MKP.run x = (routeFamMk X p x).1 :=
  (hrun x).trans (routeFamMk_fst X p x).symm

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D n) (finite : Cp.HasFiniteRawType)

/-- **The program of the typing starts of the environment computes the start marks of the walk at the replay of the
design of the route** (Lemma 14.34; `routeEnv_marks`). -/
theorem routeEnv_hMK (x : Input D) :
    (routeTypingMarksFamilyProgram (routeNTPrograms X) (routeEnvQ X) (routeEx X)
      (routeNTPrograms X).readLetter (readLetter_run_route X (routeNTPrograms X)) (routeEnvO X) (routeEnvLegsRP X)
      (routeEnvNslProgram X) (routeEnvTtProgram X) (routeEnvTbProgram X) (routeNTPrograms X).listOne (InputBits D)
      (routeEnvStProgram X d Cp finite) (routeEnvCE X d Cp finite).1 (routeEnvCE X d Cp finite).2).run x =
      (routeFamMk X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) x).1 :=
  routeFam_hMK X (fun x => ((routeDesignAt X d Cp finite).replay.run x).1) _ (routeEnv_marks X d Cp finite) x

end Route

end SymPlGH.Record.Direct
