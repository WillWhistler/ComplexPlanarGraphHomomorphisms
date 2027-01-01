module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntry
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPassProgram
public import SymPlGH.Evaluation.Ordinary.Record.Assembly
public import SymPlGH.Evaluation.Summation.CapRule
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerBridge
public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIsoBuild

/-!
# The parts of the ordinary record evaluation with labelled templates

See Section 17. `StrandRecordPartsL` collects the parts of the typed record evaluation whose entry
template is a template of labelled atoms: the record data of Theorem 17.23 and Lemma 17.24, the factor of
Lemma 17.28, the strand data with the labelled table as a program and the entry template of every input with its
identity (Lemma 17.27), and for Lemma 17.26 the data of the cap rule: the start frame, the step contexts with their
comparison and test programs, and the facts of `Summation.capWitness_isSupportWitness`.
`StrandRecordPartsL.evaluation` is the typed record evaluation, with the
complete-entry program `refEntryProgramL` and the witness `Summation.capWitness`.

`ordinaryStrandPartsL` builds the parts for the compiled expressions of the inputs: the labelled template is printed
from the group codes (`compiledTemplateSLProgram`), and its entry identity is the record identity of the labelled
template value, through `strandValue_templateL`. `ordinaryFramePartsL` takes the closed slot tables at the labels of
the faces as strand data (`TabLc`, `tabLabcProgram`), whose ribbon form and homogeneity are proved from the frames of
the slots (`ribbonFormAtL_cells`, `progsLc_homog`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Evaluation.Odd.Record SymPlGH.Geometry
open Strand

/-- **The parts of the record evaluation with labelled templates** at a presentation `P`. -/
structure StrandRecordPartsL {q : ℕ} (P : Presentation q) where
  L : ExactFieldPresentation
  ι : P.field.K →ₐ[ℚ] L.K
  tables : TypedRecordTables L
  expr : NonemptyConnectedPublicGraphInput → Expr tables.signature [] []
  scalar : NonemptyConnectedPublicGraphInput → L.K
  value_eq : ∀ G, ι (value P G.val.val) = scalar G * tables.value (expr G)
  d : ℕ
  [neZero_d : NeZero d]
  hr : ∀ a, tables.readers a ≤ d
  family : ClosedRecordFamily (L.toMatrixValuePresentation d)
  finite : (projectiveRay (L.toMatrixValuePresentation d).K '' family.functions (d * d)).Finite
  member : ∀ G, tables.tupleRecord (d := d) (expr G) = 0 ∨
    tables.tupleRecord (d := d) (expr G) ∈ family.scaled.functions (tagCount (expr G))
  factor : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding
  factor_eq : ∀ G, factor.run G = scalar G
  /-- The labelled strand data: letters, tables, kinds of atoms, codes of fixed transitions, slot dimension and
  parity, letter table, and the labelled table as a program. -/
  m : ℕ
  R : ℕ
  nA : ℕ
  nC : ℕ
  sd : ℕ
  [neZero_sd : NeZero sd]
  par : Fin sd → ZMod 2
  T : Fin m → Matrix (Fin sd) (Fin sd) L.K
  tab : Program (Fin R × Fin nA × ConfigL d nC) (Fin m × ZMod 2) (cellLBits R nA d nC)
    (prodBitEncoding (finBitEncoding m) zBits)
  /-- (iv) The labelled entry template of every input. -/
  template : Program NonemptyConnectedPublicGraphInput (List (RefEntryL m R nA nC))
    nonemptyConnectedPublicGraphBits (listBitEncoding (refEntryLBits m R nA nC))
  entry_eq : ∀ G (z : Fin (tagCount (expr G)) → Fin d),
    (strandValueProgram L par T).run ((template.run G).map (instantiateRefL (tabOfProgram tab)
      (List.ofFn z, List.ofFn z))) = tables.tupleRecord (d := d) (expr G) z
  /-- (iii) The data of the cap rule. -/
  r : ℕ
  positive : 0 < r
  fallback : Fin d
  operation : Fin d → Fin d → Fin d → Fin d
  E : Type
  ebits : BitEncoding E
  same : Program (E × (List (Fin d) × List (Fin d))) Bool
    (prodBitEncoding ebits (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits d)
      (SymPlGH.Evaluation.Summation.wordBits d))) boolBitEncoding
  keep : Program (E × List (Fin d)) Bool
    (prodBitEncoding ebits (SymPlGH.Evaluation.Summation.wordBits d)) boolBitEncoding
  start : Program NonemptyConnectedPublicGraphInput (RecordFrameCode d) nonemptyConnectedPublicGraphBits
    (recordFrameCodeBits d)
  steps : Program NonemptyConnectedPublicGraphInput (List E) nonemptyConnectedPublicGraphBits (listBitEncoding ebits)
  /-- (iii) The facts of the cap rule at every input. -/
  witness_facts : ∀ G, ∃ (support : ℕ → (Fin (tagCount (expr G)) → Fin d) → Prop)
      (cls : ℕ → (Fin (tagCount (expr G)) → Fin d) → Fin r)
      (pass : ℕ → (Fin (tagCount (expr G)) → Fin d) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (steps.run G).length), ClassUnionHypotheses ebits same keep r operation
        (steps.run G)[j] (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) (start.run G) ∧
      support (steps.run G).length = fun z => tables.tupleRecord (d := d) (expr G) z ≠ 0

namespace StrandRecordPartsL

variable {q : ℕ} {P : Presentation q} (X : StrandRecordPartsL P)

attribute [instance] StrandRecordPartsL.neZero_d StrandRecordPartsL.neZero_sd

/-- **The record evaluation from its parts with labelled templates.** -/
def evaluation : TypedRecordEvaluation P where
  L := X.L
  ι := X.ι
  tables := X.tables
  expr := X.expr
  scalar := X.scalar
  value_eq := X.value_eq
  d := X.d
  hd := Nat.pos_of_ne_zero (NeZero.ne X.d)
  hr := X.hr
  family := X.family
  finite := X.finite
  member := X.member
  witness := capWitness X.ebits X.same X.keep X.r X.positive X.fallback X.operation nonemptyConnectedPublicGraphBits
    X.start X.steps
  witness_sound := fun G => by
    obtain ⟨support, cls, pass, next, facts, first, last⟩ := X.witness_facts G
    exact capWitness_isSupportWitness X.ebits X.same X.keep X.r X.positive X.fallback X.operation
      nonemptyConnectedPublicGraphBits X.L X.start X.steps G _ support cls pass next facts first last
  entry := refEntryProgramL X.tab X.L X.par X.T nonemptyConnectedPublicGraphBits X.template
  entry_eq := fun G z => by
    rw [refEntryProgramL_run]
    exact X.entry_eq G z
  factor := X.factor
  factor_eq := X.factor_eq

/-- **The typed record evaluation from the parts with labelled templates.** -/
theorem nonempty_evaluation (X : StrandRecordPartsL P) : Nonempty (TypedRecordEvaluation P) :=
  ⟨X.evaluation⟩

end StrandRecordPartsL

/-! ## The parts of the compiled expressions -/

/-- The number of labelled letters is positive. -/
instance neZero_lettersOfL (c R d nJ : ℕ) [NeZero c] : NeZero (lettersOfL c R d nJ) :=
  ⟨by have := NeZero.ne c; unfold lettersOfL; omega⟩

section Ordinary

variable {q : ℕ} {P : Presentation q} {L : ExactFieldPresentation} (ι : P.field.K →ₐ[ℚ] L.K)
  {Tb : TypedRecordTables L} [NeZero Tb.letters] {N : ℕ} {W : Type} (ρ : CompiledRoles Tb N W) (hN : 0 < N)
  {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  (collect : List (LineLetter N) → Option (List W))
  (hcollect : ∀ occ bs, collect occ = some bs → (bs.flatMap ρ.words).Perm occ)
  (code : NonemptyConnectedPublicGraphInput → PlaneTreeCode)
  (hcode : ∀ G : NonemptyConnectedPublicGraphInput,
    PlaneTreeCorrectOn (farOne G.val.val.val.edges) ((List.range G.val.val.val.vertices).map fun i => (false, i))
      G.val.val.val.edges.length (legsOne G.val.val.val.edges) (code G))
  (scalar : NonemptyConnectedPublicGraphInput → L.K)
  (hval : ∀ G, ι (value P G.val.val) = scalar G * Tb.value (compiledExprOf ρ hN collect (code G)))
  (groupsP : Program NonemptyConnectedPublicGraphInput (List (GroupCode M)) nonemptyConnectedPublicGraphBits
    (listBitEncoding (groupCodeBits M)))
  (hgroups : ∀ G, groupsP.run G = (compiledGroupsOf hN ρ.words collect (code G)).map (encodeGroup roleCode))
  (scalarP : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding)
  (hscalar : ∀ G, scalarP.run G = scalar G)
  (D : ℕ) [NeZero D] (hr : ∀ a, Tb.readers a ≤ D)
  (family : ClosedRecordFamily (L.toMatrixValuePresentation D))
  (hfin : (projectiveRay (L.toMatrixValuePresentation D).K '' family.functions (D * D)).Finite)
  (hmember : ∀ G, Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) = 0 ∨
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) ∈
      family.scaled.functions (tagCount (compiledExprOf ρ hN collect (code G))))
  -- the data of the cap rule
  (r : ℕ) (positive : 0 < r) (fallback : Fin D) (operation : Fin D → Fin D → Fin D → Fin D)
  {E : Type} (ebits : BitEncoding E)
  (same : Program (E × (List (Fin D) × List (Fin D))) Bool
    (prodBitEncoding ebits (prodBitEncoding (SymPlGH.Evaluation.Summation.wordBits D)
      (SymPlGH.Evaluation.Summation.wordBits D))) boolBitEncoding)
  (keep : Program (E × List (Fin D)) Bool
    (prodBitEncoding ebits (SymPlGH.Evaluation.Summation.wordBits D)) boolBitEncoding)
  (start : Program NonemptyConnectedPublicGraphInput (RecordFrameCode D) nonemptyConnectedPublicGraphBits
    (recordFrameCodeBits D))
  (steps : Program NonemptyConnectedPublicGraphInput (List E) nonemptyConnectedPublicGraphBits (listBitEncoding ebits))
  (hwit : ∀ G, ∃ (support : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop)
      (cls : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Fin r)
      (pass : ℕ → (Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D) → Prop),
      (∀ j, support (j + 1) = fun a => support j a ∧ pass j a) ∧
      (∀ j (h : j < (steps.run G).length), ClassUnionHypotheses ebits same keep r operation
        (steps.run G)[j] (support j) (cls j) (pass j)) ∧
      RecordFrameFor (support 0) (start.run G) ∧
      support (steps.run G).length = fun z => Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) z ≠ 0)

section Generic

variable {m R sd : ℕ} [NeZero m] [NeZero R] [NeZero sd] (s : Fin Tb.letters → ℕ)
  (couponL : Fin Tb.signature.coupons → List (LocalEntry m R))
  (readerL : Fin Tb.letters → List (LocalEntry m R))
  (par : Fin sd → ZMod 2) (Tab : Fin m → Matrix (Fin sd) (Fin sd) L.K)
  (tabP : Program (Fin R × Fin (withReaders Tb.signature).coupons × ConfigL D (1 + 2 * N)) (Fin m × ZMod 2)
    (cellLBits R (withReaders Tb.signature).coupons D (1 + 2 * N)) (prodBitEncoding (finBitEncoding m) zBits))
  (matAtL : ConfigL D (1 + 2 * N) → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).output c))
    (WordIdx (strandDim (d := sd) s) ((withReaders Tb.signature).input c)) L.K)
  (hR : RibbonFormAtL Tab s (couponsWithReaders couponL readerL) (tabOfProgram tabP) par matAtL)
  (hH : ∀ c, ∀ e ∈ couponsWithReaders couponL readerL c, ∀ τ,
    MoveHomog par (localMoveL Tab (tabOfProgram tabP) c τ e))
  (heqL : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) z =
      refTemplateValueL Tab (tabOfProgram tabP) par (List.ofFn z, List.ofFn z)
        (compiledTemplateSL ρ (stdConfig ρ.words) s couponL readerL (compiledGroupsOf hN ρ.words collect (code G))))

end Generic

/-! ## The parts from the frames of the slots at every label -/

section Frames

variable (roleOf : Fin Tb.signature.coupons → CompiledRole N W) (hcov : ∀ c, ρ.coupon (roleOf c) = c)
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction Gl J₀] (lineR : LineLetter N → Equiv.Perm J₀)
  (trXL : Bool → J₀ → J₀ → Gl)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {n sd : ℕ} [NeZero sd] (crd : Gl × Fin n ↪ Fin sd)
  (frL : Slot N Tb.letters Tb.signature.coupons → Fin D → Fin D → Fin D → J₀ →
      Matrix (Fin n) (Fin n) L.K)
  (frRL : Slot N Tb.letters Tb.signature.coupons → Fin D → Gl → J₀ → Matrix (Fin n) (Fin n) L.K)
  (frSh : Slot N Tb.letters Tb.signature.coupons → Config D → J₀ → ZMod 2)
  (plainML : Slot N Tb.letters Tb.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) L.K) (σc : L.K →+* L.K)
  (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
    (hfrRL : ∀ sl (τ : Config D) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Slot N Tb.letters Tb.signature.coupons) (τ : Config D) l, sl.Plain → HomogMat par (plainML sl l)
      (frSh sl τ l))
  (heqL : ∀ G (z : Fin (tagCount (compiledExprOf ρ hN collect (code G))) → Fin D),
    Tb.tupleRecord (d := D) (compiledExprOf ρ hN collect (code G)) z =
      refTemplateValueL (TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc)
        (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) par (List.ofFn z, List.ofFn z)
        (compiledTemplateSL ρ (stdConfig ρ.words) (sOf ρ) (couponLLc ρ roleOf (d := D) (nJ := nJ))
          (readerLLc ρ roleOf (d := D) (nJ := nJ)) (compiledGroupsOf hN ρ.words collect (code G))))

end Frames

end Ordinary

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
