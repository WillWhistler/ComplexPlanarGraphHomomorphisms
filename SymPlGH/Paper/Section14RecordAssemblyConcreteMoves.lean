module

public import SymPlGH.Paper.Section14RecordAssemblyConcrete
public import SymPlGH.Paper.Section14RecordMoveM2RunDen
public import SymPlGH.Paper.Section14RecordMoveWBAssembly
public import SymPlGH.Paper.Section14RecordMoveWBTermStages
public import SymPlGH.Paper.Section14RecordMoveWBClearDiskFactsStrip
public import SymPlGH.Paper.Section14RecordNormRecRun
public import SymPlGH.Paper.Section14RecordKitGenClosure
public import SymPlGH.Paper.Section14RecordKitClosed
public import SymPlGH.Paper.Section14RecordKitWhite
public import SymPlGH.Paper.Section14RecordKitCorrespondEntrance

/-!
# The moves of Lemma 14.23 at the matrix of the datum

At the matrix of the datum the laws of the kit (`kitLaws`, Lemma 14.4), the laws of its white faces (`whiteLaws`)
and the reading of the maps `φ_ψ` below their trees (`recordKit_detachedLocal`) hold. The base vectors of the kit
are the vacua of the banks (`recordKit_base_vac`), the bank wire types are listed (`recordKit_bank_letters`), and
the operations of the kit on base-vector forms (`routeFormOps`) are read on the bank wire types of the kit
(`concreteFormOps`).

So at the matrix of the datum:

* the contraction (Lemma 14.8) is a move of the run from its invariants after the move, the description of the
  cleaned state after it and the cut of the content (`concrete_contraction`);
* the unshaded bigon (Theorem 14.10) is a move of the run from the clearing, the three stages of its term (the
  vacuum step, the host visit and the merge), the value of one term and the cleanness of the cleaned states
  (`concrete_unshadedBigon`); the normal form of the trees is `normRec` (`normRec_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (r : ℕ)

/-! ## The kit at the matrix of the datum -/

/-- **The base vector of a bank wire type is the vacuum of its bank.** -/
theorem recordKit_base_vac (N : ℕ) :
    ((recordKit X r).base N).src = [] ∧ ((recordKit X r).base N).tgt = [(recordKit X r).wire N] ∧
      ∀ a, ((recordKit X r).base N).f [a] [] = (routeBanks X).vac ((recordKit X r).wire N) a :=
  ⟨rfl, rfl, fun a => by simp [recordKit]⟩

/-- **The bank wire types of the kit are listed.** -/
theorem recordKit_bank_letters (s : Bool) (b : ℕ) (h : (recordKit X r).bank s ((recordKit X r).wire b)) :
    ((recordKit X r).wire b).1 ∈ (routeBlocks X).letters := by
  obtain ⟨-, hb⟩ := h
  obtain ⟨ω, hω, rfl⟩ := List.mem_map.1 hb
  have h₁ := le_sum_of_mem hω
  have h₂ : (((routeTable X (routeTyping X)).vacua s).sum) + 1 ≤ routeBound X := by
    cases s <;> simp [routeBound] <;> omega
  have hs := Bool.toNat_le s
  refine (routeBlocks X).mem_letters.2 ⟨?_, ?_⟩
  · show bankBlock s ω < 8 * routeBound X + 8
    rw [bankBlock]
    omega
  · show routeWl X (bankBlock s ω) ≠ []
    rw [routeWl_bank (X := X) hω]
    simp

/-- The banks of the kit, read on the wire types of the kit, are the banks of the operations on forms. -/
theorem recordKit_bank_eq :
    (fun s b => (recordKit X r).bank s ((recordKit X r).wire b)) = routeBank X := by
  funext s b
  exact propext ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- **The operations of the kit on base-vector forms**, on the bank wire types of the kit. -/
def concreteFormOps :
    KitFormOps (recordKit X r) (concreteKt X) (routeBlocks X).letters
      (fun s b => (recordKit X r).bank s ((recordKit X r).wire b))
      (fun v => (recordKit X r).gen v.src v.tgt v.f) :=
  (recordKit_bank_eq X r).symm ▸ routeFormOps X r

theorem KitFormOps.rotInv_cast {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {b b' : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (e : b = b') (ops : KitFormOps K Kt letters b Gen) : (e ▸ ops).rotInv = ops.rotInv := by
  subst e
  rfl

/-- The rotations of the operations of the kit on forms read the inverse transports. -/
theorem concreteFormOps_rotInv : (concreteFormOps X r).rotInv = true :=
  (KitFormOps.rotInv_cast _ _).trans rfl

/-- **The generated maps of the kit are closed** under the operations of the expressions. -/
theorem recordKit_mapClosure :
    MapClosure (recordKit X r).A.dim (routeBlocks X).letters
      (fun v => (recordKit X r).gen v.src v.tgt v.f) := by
  rw [recordKit_dim X r]
  exact routeGen_mapClosure X (routeBlocks X).letters

/-! ## The contraction -/

variable {X r}

/-- **The contraction at the matrix of the datum** (Lemma 14.8 with Lemma 14.23), with the operations of the kit on
base-vector forms for the rotation of a content. -/
theorem concrete_contraction (W : RouteWireSystem X)
    (hRun : ∀ {r₀ r' : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes (concreteKt X) (recordKit X r) r₀ nm st →
      UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) st → st.Clean →
      RunInv (recordKit X r) r₀ → r₀.FormsSound (recordKit X r) (concreteKt X) →
      (∀ p < r₀.program.length, MagicBlocks.OnWord (routeBlocks X).letters (r₀.program.word p)) →
      M2Run (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) r₀ nm d st →
      m2Op (concreteFormOps X r) r₀ d = some r' →
      RunInv (recordKit X r) r' ∧ r'.FormsSound (recordKit X r) (concreteKt X))
    (hFaces : ∀ {r₀ r₂ : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {d : ℕ},
      Denotes (concreteKt X) (recordKit X r) r₀ nm st → UInv (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) st → st.Clean → RunInv (recordKit X r) r₀ → r₀.FormsSound (recordKit X r) (concreteKt X) →
      (R : M2Run (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) r₀ nm d st) → m2Core (m2RotStage (concreteFormOps X r) r₀ d) d = some r₂ →
      ∀ e₃ : (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart ≃
          Fin (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
            ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂).graph.count,
        (∀ y, (e₃ y).val = rankBelow (r₀.graph.m2Keep (r₀.m2z d))
          (R.e ((R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag y))) →
        ∃ outer inner, (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
            ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂).faces = outer :: inner ∧
          (∃ ds₀, (R.next.clean₃ (concreteKt X)).pieces = [.face ds₀] ∧
            FaceMatch (recordKit X r) (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
                ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂)
              ((m2RotStage (concreteFormOps X r) r₀ d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ (concreteKt X)).frame.dc.entry
              (R.next.clean₃ (concreteKt X)).ltr outer ds₀ (R.next.clean₃ (concreteKt X)).outerMap (R.next.clean₃ (concreteKt X)).frame.outerReading) ∧
          ∃ ws : List (WRec _), ws.Perm (R.next.clean₃ (concreteKt X)).whites ∧
            List.Forall₂ (fun f (w : WRec _) =>
              FaceMatch (recordKit X r) (m2CloseStage ((m2RotStage (concreteFormOps X r) r₀ d).m2Dead d) ((m2RotStage (concreteFormOps X r) r₀ d).m2CupTop d)
                  ((m2RotStage (concreteFormOps X r) r₀ d).m2CloseAt d) ((m2RotStage (concreteFormOps X r) r₀ d).m2Wy d).2 r₂)
                ((m2RotStage (concreteFormOps X r) r₀ d).m2Naming nm d R.yf R.ys) e₃ (R.next.clean₃ (concreteKt X)).frame.dc.entry
                (R.next.clean₃ (concreteKt X)).ltr f w.ds w.R ((R.next.clean₃ (concreteKt X)).frame.dc.reading w.ds)) inner ws) :
    MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .contraction (m2Op (concreteFormOps X r)) :=
  m2_moveSpec_of (D := D) (K := recordKit X r) (Kt := concreteKt X) (letters := (routeBlocks X).letters)
    (decs := (routeBlocks X).decs) (PM := concretePM X) (concreteFormOps X r) (kitLaws W (routeBlocks X)) hRun
    (m2_denotes_of (concreteFormOps X r) (concreteFormOps_rotInv X r) (kitLaws W (routeBlocks X))
      (recordKit_detachedLocal X r) (recordKit_dim X r)
      ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
      (recordKit_bank_letters X r) hFaces)

/-! ## The unshaded bigon -/

/-- **The unshaded bigon at the matrix of the datum** (Theorem 14.10 with Lemma 14.23), for the cleaning `strip.clean₃`:
from the clearing, the three stages of the term of its stored form and the value of one term. -/
theorem concrete_unshadedBigon (W : RouteWireSystem X)
    (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop)
    (clear vacR visitR : Record → ℕ → Record) (mergeR : Bool → Record → ℕ → Record)
    (hclear : WBClearSpec (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs
      (concretePM X) (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) (concreteFormOps X r) clear)
    (hvac : WBVacSpec (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (routeBanks X).vac (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) (wbTermOf (recordKit X r) (recordKit X r).wire) vacR)
    (hvis : WBVisitSpec (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (routeBanks X).vac (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) VOut visitR)
    (hmer : WBMergeSpec (concreteKt X) (recordKit X r) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      (routeBanks X).vac (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) VOut mergeR)
    (hone : WBOneTerm (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X) (routeBanks X).vac
      (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) (recordKit X r).bank (recordKit X r).gen)
    (hdep : MoveSpecDepths D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec)) :
    MoveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
      .unshadedBigon (ubOp clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i) normRec) :=
  ubOp_moveSpec D (recordKit X r) (concreteKt X) (routeBlocks X).letters (routeBlocks X).decs (concretePM X)
    (routeBanks X).vac (fun {E : Type} [Fintype E] [DecidableEq E] (s : OState E) => s.strip.clean₃ (concreteKt X)) clear (fun r₀ i => let v := vacR r₀ i; mergeR (v.hasQ i) (visitR v i) i)
    (wbTermOf (recordKit X r) (recordKit X r).wire) normRec (concreteFormOps X r) hclear
    (wbTermSpec_of_stages (kitLaws W (routeBlocks X)) (whiteLaws (routeBanks X)) (recordKit_detachedLocal X r)
      (recordKit_bank_letters X r) (wbDiskFacts_strip_clean₃ (kitLaws W (routeBlocks X))) (concreteFormOps X r) (concreteFormOps_rotInv X r)
      (recordKit_mapClosure X r) hvac hvis hmer)
    hone (normRec_spec (recordKit_detachedLocal X r)) (fun s => clean_clean₃ (concreteKt X) s.strip) (kitLaws W (routeBlocks X)) (kit_letters_dim_pos (routeBlocks X))
    (whiteLaws (routeBanks X)) (concreteFormOps_rotInv X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (recordKit_mapClosure X r)
    (fun N _ => recordKit_base_vac X r N) hdep

end Route

end SymPlGH.Paper.Section14Record
