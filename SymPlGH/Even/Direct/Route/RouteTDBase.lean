module

public import SymPlGH.Even.Direct.Route.RouteTDPrograms
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkEnvL

/-!
# The base of the environment at the typed datum of the route

Lemma 14.37, at the typed datum of the route (Lemma 14.24). The reading of the typed
decorated program at the typed datum (`tdReading`) reads the datum letters of the typed letters, the starting slot of a
label at a typed letter at its untyped letter, and the values of the decorations given at the typed datum, read at the
twists accumulated above them (`typedDecoVals`). Its selected
letters at the letter nodes are those of the typed reading through the slot permutations (`letterSlots_tdReading`): a
selected letter reads only the letter and the start. So the nodes of the typed program with their selected letters,
as the program of the route computes them (`routeTypedXsP_run`), carry the selected letters of this reading, and the
base of the environment program at the typed program is the base of the environment of every expression and tuple at
the typed datum (`routeEnvBase`), the hypothesis of the hook at the lifts on its base.

The untyped letter of the dual of a typed letter is the dual of its untyped letter (`routeUntyped_dualAt`), so a
reading of the datum of the route whose starts agree at a letter and its dual gives a reading at the typed datum whose
starts agree at a typed letter and its dual (`tdReading_start_dualAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record.EvenProg (letterSlots Slot EnvBase tdEnv envBaseProgram envBase_tdEnv OTab
  LedgerOps letterBits permsBits swBits colBits eBits)
open SymPlGH.Record.Direct.CompileProg (NB lensOf)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The selected letters of the reading at the typed datum -/

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L}

/-- **The reading at the typed datum has the selected letters of the typed reading** at every node: a selected letter
reads the datum letter and the starting slot, which the two readings share. -/
theorem letterSlots_tdReading {H : Type} [Group H] [Fintype H] (D₀ : DecoReading R₀)
    (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin R₀.letters)
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms)
    (permMap : R₀.Perms → RT.Perms) (Pd : DecoProgram) (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)
    (nd : DecoNode) :
    letterSlots (tdReading D₀ loT untyped hcount vals Pd act κ) nd =
      letterSlots (typedDecoReading D₀ loT untyped hcount permMap Pd act κ) nd := by
  cases nd <;> rfl

end Generic

/-! ## The route -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (f : ℂ → (routeLetters X).K.K) (conj : (routeLetters X).K.K →+* (routeLetters X).K.K)

/-- **The untyped letter of the dual of a typed letter is the dual of its untyped letter.** -/
theorem routeUntyped_dualAt (b : Fin (2 * (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length)) :
    routeUntyped X R (dualAt b) = dualAt (routeUntyped X R b) := by
  unfold routeUntyped
  rw [← EvenDatumCore.lo_dual]
  congr 1
  simp [untypedLetter, dualAt, dualLetter]

variable (s : Letter → Equiv.Perm (ClassVariant D DL DR C))
  (Xc : CompressedExpansion ((routeDatumAt X R).datum f conj).signature)
  (hXc : ∀ x, Xc.letterOf x = (routeDatumAt X R).lo x)
  {laws : ((routeTD X R).datum f conj).Laws} {M : MoritaLines ((routeTD X R).datum f conj) laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* (routeLetters X).K.K ˣ}
  (Tb : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) {d : ℕ}
  (code : ((routeTD X R).datum f conj).Perms ↪ Fin d)
  (trProgram : Program (Letter × ℕ) ℕ (prodBitEncoding letterBits NB) NB)
  (leafP : Program (((routeTD X R).datum f conj).Perms × SelWord ((routeTD X R).datum f conj))
    (Fin M.blocks → Tb.Entry) (prodBitEncoding permsBits swBits) (colBits Tb LB)) (LK : ℕ)
  (cupFbP : Program (Word × ((routeTD X R).datum f conj).Perms × SelWord ((routeTD X R).datum f conj) × Fin M.blocks)
    Tb.Entry (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks)))) (eBits Tb LB))
  (capFbP : Program (Word × ((routeTD X R).datum f conj).Perms × SelWord ((routeTD X R).datum f conj) ×
      SelWord ((routeTD X R).datum f conj) × Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding permsBits (prodBitEncoding swBits
      (prodBitEncoding swBits (finBitEncoding M.blocks))))) (eBits Tb LB))
  (clP : Program ℕ (Fin ((routeTD X R).datum f conj).letters) NB (finBitEncoding ((routeTD X R).datum f conj).letters))
  (trFbP : Program (Word × ℕ × ((routeTD X R).datum f conj).Perms × SelWord ((routeTD X R).datum f conj) ×
      Fin M.blocks) Tb.Entry
    (prodBitEncoding (listBitEncoding letterBits) (prodBitEncoding NB (prodBitEncoding permsBits (prodBitEncoding swBits
      (finBitEncoding M.blocks))))) (eBits Tb LB)) (FbW Ks K : ℕ)

end Route

end SymPlGH.Record.Direct
