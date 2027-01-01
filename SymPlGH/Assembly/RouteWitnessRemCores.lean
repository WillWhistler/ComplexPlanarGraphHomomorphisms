module

public import SymPlGH.Assembly.RouteOpenEveryOf
public import SymPlGH.Even.Direct.RouteWitness.RouteWitnessOpenInShared

/-!
# The remaining inputs of the support witness and the facts of its island cores at the route

Section 14, Lemmas 14.36 and 14.37.

On every covering ledger, at the tables of the entries on the ledger, the enumeration of the permutations of the
datum (`routeCodeFin`) and the premises of the entry from its gate, the remaining inputs of the support witness are
taken at the labels of the readings at the word offsets of the shared data of the entry (`routeSharedKd`) and the
directions of the route (`routeWitnessDirP`), the facts of the read descriptors of the island cores at these labels
coming from the facts of the contexts and of their visited cores (`routeWitnessRemRoute`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Bridge SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation
open SymPlGH.NativeOwner SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped NumberField BigOperators

attribute [local instance] SymPlGH.Statement.Presentation.numberField
  PlanarCounting.Statement.ExactFieldPresentation.numberField

section Route

open SymPlGH.Source SymPlGH.Record.Direct.CoreProg
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Decision.Even.Exist
open SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

variable (d : ℕ) [NumberField (Fld D d)] [DecidableEq (routeLetters X).K.K] {n : ℕ}
  (Cp : FramedCyclicPresentation D period) (finite : Cp.HasFiniteRawType)
  (Ct : FramedCyclicPresentation D period) (rawt : Ct.HasFiniteRawType)

/-- **The remaining inputs of the support witness at the route** (Lemma 14.36 and Section 14): on
every covering ledger, `routeWitnessRemOf` at the tables of the entries on the ledger, the enumeration `routeCodeFin`,
the premises of the entry from its gate, and the facts of the contexts `Cx` and of their visited cores `Kc` at every
input, which give the facts of the read descriptors of the island cores (`routeCoreHDataInst`). -/
def routeWitnessRemRoute
    (TSg : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters
      X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteWitnessTSgR X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen)
    (hTSg : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →*
      (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteWitnessTSgCongR X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen (TSg Γ k val hval))
    (rest : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →*
      (routeLetters X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c),
      RouteWitnessRestR X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen (TSg Γ k val hval))
    (Cx : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters
      X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c), ∀ x : Input D,
      RouteCoreCtxRS X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x)
    (Kc : ∀ (Γ : Type) [CommGroup Γ] [Fintype (CommGroup.torsion Γ)] (k : ℕ) (val : ScalarLedger Γ k →* (routeLetters
      X).K.Kˣ)
      (hval : ∀ c ∈ (routeEntryTables X d Cp finite Ct rawt).F,
        ∃ g, ((val g : (routeLetters X).K.Kˣ) : (routeLetters X).K.K) = c), ∀ x : Input D,
      RouteCoreKcRS X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen x (Cx Γ k val hval x)) :
    RouteWitnessRemRoute X d Cp finite Ct rawt :=
  fun Γ i₁ i₂ k val hval => kcast% (routeWitnessRemOf X d Cp finite ((routeEntryTables X d Cp finite Ct rawt).tabs Γ
    k val hval) (routeCodeFin X)
        (routeEntryGateRoute X d Cp finite Ct rawt ((routeEntryTables X d Cp finite Ct rawt).tabs Γ k val hval).env
        (routeCodeFin X) (routeEntryGateLive_route X d Cp finite Ct rawt (routeFamCarriedSorts_env X d Cp finite))
        (routeEntryGateCarried_route X d Cp finite Ct rawt) Γ k val hval).ledgerOpen (@TSg Γ i₁ i₂ k val hval)
    (@hTSg Γ i₁ i₂ k val hval) (@rest Γ i₁ i₂ k val hval) (fun x => @Cx Γ i₁ i₂ k val hval x)
    (fun x => @Kc Γ i₁ i₂ k val hval x))

end Route

end SymPlGH.Record.Direct
