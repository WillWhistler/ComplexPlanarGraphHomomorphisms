module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersFold
public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessLayoutFold
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# The pass over the layer codes as programs

See Section 17. The layer codes are annotated with the number of readers before
each (`annotProgram`, by an indexed row over the codes), and one step of the pass (`stepS`) is a
program (`stepProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-! ## Annotation -/

/-- Whether a layer code is a reader. -/
def isReadProg : Program (LayerCode T.letters M) Bool (layerCodeBits T.letters M) boolBitEncoding :=
  (projectFirst boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))).comp
    (projectSecond natBitEncoding (prodBitEncoding boolBitEncoding
      (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))))

/-- The read test program decides whether a layer code is a read. -/
theorem isReadProg_run (c : LayerCode T.letters M) : (isReadProg (T := T) (M := M)).run c = c.2.1 := rfl

/-- The client of the annotation: a code with the number of readers before it. -/
def annotClient : Program (List (LayerCode T.letters M) × (ℕ × LayerCode T.letters M)) (LayerCode T.letters M × ℕ)
    (prodBitEncoding (listBitEncoding (layerCodeBits T.letters M))
      (prodBitEncoding natBitEncoding (layerCodeBits T.letters M)))
    (prodBitEncoding (layerCodeBits T.letters M) natBitEncoding) := by
  let LC := layerCodeBits T.letters M
  let Ls := projectFirst (listBitEncoding LC) (prodBitEncoding natBitEncoding LC)
  let i := (projectFirst natBitEncoding LC).comp (projectSecond (listBitEncoding LC) (prodBitEncoding natBitEncoding LC))
  let c := (projectSecond natBitEncoding LC).comp (projectSecond (listBitEncoding LC) (prodBitEncoding natBitEncoding LC))
  let t := (lengthFramedList LC).comp ((filterFramedList (isReadProg (T := T) (M := M))).comp
    ((takeFramedList LC).comp (i.fanout Ls)))
  exact c.fanout t

/-- The annotation client annotates one layer code. -/
theorem annotClient_run (Ls : List (LayerCode T.letters M)) (i : ℕ) (c : LayerCode T.letters M) :
    (annotClient (T := T) (M := M)).run (Ls, (i, c)) = (c, (Ls.take i).countP (·.2.1)) := by
  simp [annotClient, List.countP_eq_length_filter]
  rfl

/-- **The annotation of the layer codes.** -/
def annotProgram : Program (List (LayerCode T.letters M)) (List (LayerCode T.letters M × ℕ))
    (listBitEncoding (layerCodeBits T.letters M)) (listBitEncoding (prodBitEncoding (layerCodeBits T.letters M) natBitEncoding)) :=
  (indexedRetainedWordRow (annotClient (T := T) (M := M))).comp ((Program.identity _).fanout (Program.identity _))

/-- The annotated layers. -/
theorem annotS_eq : ∀ (Ls : List (Layer N W)) (t : ℕ),
    annotS ρ roleCode Ls t = (Ls.map (layerCode ρ roleCode (fun a : Fin T.letters => a))).mapIdx fun i c =>
      (c, t + ((Ls.map (layerCode ρ roleCode (fun a : Fin T.letters => a))).take i).countP (·.2.1))
  | [], _ => rfl
  | ⟨pos, .read a⟩ :: Ls, t => by
    rw [annotS, annotS_eq Ls (t + 1), List.map_cons, List.mapIdx_cons]
    simp only [List.take_zero, List.countP_nil, add_zero]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_mapIdx, List.take_succ_cons, List.countP_cons]
    simp [layerCode]
    omega
  | ⟨pos, .role k⟩ :: Ls, t => by
    rw [annotS, annotS_eq Ls t, List.map_cons, List.mapIdx_cons]
    simp only [List.take_zero, List.countP_nil, add_zero]
    congr 1

/-- The annotation program annotates the layer codes. -/
theorem annotProgram_run (Ls : List (Layer N W)) :
    (annotProgram (T := T) (M := M)).run (Ls.map (layerCode ρ roleCode (fun a : Fin T.letters => a))) =
      annotS ρ roleCode Ls 0 := by
  rw [annotS_eq]
  simp [annotProgram, indexedRetainedWordRow_run, annotClient_run]

/-! ## Entries placed at references -/

/-- Bits of three tag references. -/
abbrev refsBits : BitEncoding TagRefs := prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)

/-- Bits of a local entry. -/
abbrev localEntryBits (m R : ℕ) : BitEncoding (LocalEntry m R) :=
  prodBitEncoding (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))

/-- `placeEntry` as a program. -/
def placeProg : Program (TagRefs × LocalEntry m R) (RefEntry m R)
    (prodBitEncoding refsBits (localEntryBits m R)) (refEntryBits m R) := by
  let rs := projectFirst refsBits (localEntryBits m R)
  let e := projectSecond refsBits (localEntryBits m R)
  let code := (projectFirst (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))).comp e
  let fl := (projectSecond (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))).comp e
  exact code.fanout (((projectFirst _ _).comp fl).fanout (rs.fanout ((projectSecond _ _).comp fl)))

/-- The place program places an entry at references. -/
theorem placeProg_run (rs : TagRefs) (e : LocalEntry m R) : (placeProg (m := m) (R := R)).run (rs, e) = placeEntry rs e := by
  obtain ⟨μ, b, κ⟩ := e; rfl

/-- The entries of a local program placed at references. -/
def placeAllProg : Program (TagRefs × List (LocalEntry m R)) (List (RefEntry m R))
    (prodBitEncoding refsBits (listBitEncoding (localEntryBits m R))) (rlBits m R) :=
  retainedWordRow (placeProg (m := m) (R := R))

/-- The place program places a list of entries at references. -/
theorem placeAllProg_run (rs : TagRefs) (P : List (LocalEntry m R)) :
    (placeAllProg (m := m) (R := R)).run (rs, P) = P.map (placeEntry rs) := by
  simp [placeAllProg, placeProg_run]

/-! ## One step -/

/-- Bits of the state of the pass. -/
abbrev stateBits (m R : ℕ) : BitEncoding (LState m R) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding (listBitEncoding tagRefBits)
    (listBitEncoding (layerBitsT m R)))

/-- Bits of an annotated code. -/
abbrev annotBits (T : TypedRecordTables L) (M : ℕ) : BitEncoding (LayerCode T.letters M × ℕ) :=
  prodBitEncoding (layerCodeBits T.letters M) natBitEncoding

abbrev CompiledLayersStep.IB (T : TypedRecordTables L) (M m R : ℕ) := prodBitEncoding (stateBits m R) (annotBits T M)
open CompiledLayersStep

/-- The first three references of a list, as a program. -/
def takeRefsProg {X : Type} {xb : BitEncoding X} (l : Program X (List TagRef) xb (listBitEncoding tagRefBits)) :
    Program X TagRefs xb refsBits :=
  let g0 := (selectFramedListGetD tagRefBits ((false, 0) : TagRef)).comp ((constant xb natBitEncoding 0).fanout l)
  let len := (lengthFramedList tagRefBits).comp l
  let g := fun (i : ℕ) => (selectByBool tagRefBits).comp ((lessThan.comp ((constant xb natBitEncoding i).fanout len)).fanout
    (((selectFramedListGetD tagRefBits ((false, 0) : TagRef)).comp ((constant xb natBitEncoding i).fanout l)).fanout g0))
  g0.fanout ((g 1).fanout (g 2))

set_option linter.unusedSimpArgs false in
/-- The reference program takes the references. -/
theorem takeRefsProg_run {X : Type} {xb : BitEncoding X} (l : Program X (List TagRef) xb (listBitEncoding tagRefBits))
    (x : X) : (takeRefsProg l).run x = takeRefs (l.run x) := by
  simp only [takeRefsProg, takeRefs, Program.comp_run, Program.fanout_run, constant_run, selectFramedListGetD_run,
    lengthFramedList_run, lessThan_run, selectByBool_run, List.getD_eq_getElem?_getD]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> split_ifs with h <;>
    simp_all [List.getElem?_eq_none_iff, List.getElem?_eq_getElem]

/-- One step at a reader. -/
def readStepProg : Program (LState m R × (LayerCode T.letters M × ℕ)) (LState m R) (IB T M m R) (stateBits m R) := by
  let x := projectFirst (stateBits m R) (annotBits T M)
  let e := projectSecond (stateBits m R) (annotBits T M)
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LA := listBitEncoding (layerBitsT m R)
  let ss := (projectFirst LN (prodBitEncoding LT LA)).comp x
  let y := (projectSecond LN (prodBitEncoding LT LA)).comp x
  let rs := (projectFirst LT LA).comp y
  let acc := (projectSecond LT LA).comp y
  let c := (projectFirst (layerCodeBits T.letters M) natBitEncoding).comp e
  let t := (projectSecond (layerCodeBits T.letters M) natBitEncoding).comp e
  let BFF := prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))
  let pos := (projectFirst natBitEncoding BFF).comp c
  let a := (projectFirst (finBitEncoding T.letters) (finBitEncoding M)).comp
    ((projectSecond boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))).comp
      ((projectSecond natBitEncoding BFF).comp c))
  let own : Program _ TagRef (IB T M m R) tagRefBits := (constant _ boolBitEncoding false).fanout t
  let refs := own.fanout (own.fanout own)
  let base := (ofFiniteDomain (finBitEncoding T.letters) (listBitEncoding (localEntryBits m R)) readerL).comp a
  let entries := (placeAllProg (m := m) (R := R)).comp (refs.fanout base)
  let offset := naturalListSum.comp ((takeFramedList natBitEncoding).comp (pos.fanout ss))
  let sa := (ofFiniteDomain (finBitEncoding T.letters) natBitEncoding s).comp a
  let layer : Program _ (LayerT m R) _ (layerBitsT m R) :=
    offset.fanout (sa.fanout (entries.fanout (constant _ (chkBits R) none)))
  let acc' := (appendSingletonFramedList (layerBitsT m R)).comp (acc.fanout layer)
  let rs' := (setFramedList tagRefBits).comp ((pos.fanout own).fanout rs)
  exact ss.fanout (rs'.fanout acc')

/-- One step at a role. -/
def roleStepProg : Program (LState m R × (LayerCode T.letters M × ℕ)) (LState m R) (IB T M m R) (stateBits m R) := by
  let x := projectFirst (stateBits m R) (annotBits T M)
  let e := projectSecond (stateBits m R) (annotBits T M)
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LA := listBitEncoding (layerBitsT m R)
  let ss := (projectFirst LN (prodBitEncoding LT LA)).comp x
  let y := (projectSecond LN (prodBitEncoding LT LA)).comp x
  let rs := (projectFirst LT LA).comp y
  let acc := (projectSecond LT LA).comp y
  let c := (projectFirst (layerCodeBits T.letters M) natBitEncoding).comp e
  let t := (projectSecond (layerCodeBits T.letters M) natBitEncoding).comp e
  let BFF := prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))
  let pos := (projectFirst natBitEncoding BFF).comp c
  let r := (projectSecond (finBitEncoding T.letters) (finBitEncoding M)).comp
    ((projectSecond boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))).comp
      ((projectSecond natBitEncoding BFF).comp c))
  let fM := finBitEncoding M
  let n := (ofFiniteDomain fM natBitEncoding fun r => (roleCode.symm r).input.length).comp r
  let pn := add.comp (pos.fanout n)
  let inR := (takeFramedList tagRefBits).comp (n.fanout ((dropVariableFramedList tagRefBits).comp (pos.fanout rs)))
  -- configuration
  let getR : Program (List TagRef × ℕ) TagRef (prodBitEncoding LT natBitEncoding) tagRefBits :=
    (selectFramedListGetD tagRefBits ((false, 0) : TagRef)).comp
      ((projectSecond LT natBitEncoding).fanout (projectFirst LT natBitEncoding))
  let sortP := (retainedWordRow getR).comp (inR.fanout
    ((ofFiniteDomain fM LN fun r => plainIdx (roleCode.symm r)).comp r))
  let offC : Program (ℕ × ℕ) TagRef (prodBitEncoding natBitEncoding natBitEncoding) tagRefBits :=
    (constant _ boolBitEncoding false).fanout add
  let nI := (ofFiniteDomain fM natBitEncoding fun r => nIn (roleCode.symm r)).comp r
  let back := (retainedWordRow offC).comp ((subtract.comp (t.fanout nI)).fanout
    ((ofFiniteDomain fM LN fun r => backIdx (roleCode.symm r)).comp r))
  let fwd := (retainedWordRow offC).comp (t.fanout
    ((ofFiniteDomain fM LN fun r => fwdIdx ρ.words (roleCode.symm r)).comp r))
  let refs := takeRefsProg ((appendFramedList tagRefBits).comp
    (((appendFramedList tagRefBits).comp (sortP.fanout back)).fanout fwd))
  let base := (ofFiniteDomain fM (listBitEncoding (localEntryBits m R))
    fun r => couponL (ρ.coupon (roleCode.symm r))).comp r
  let entries := (placeAllProg (m := m) (R := R)).comp (refs.fanout base)
  let offset := naturalListSum.comp ((takeFramedList natBitEncoding).comp (pos.fanout ss))
  let ins := (ofFiniteDomain fM natBitEncoding fun r => letterStrands ρ s (roleCode.symm r).input).comp r
  let layer : Program _ (LayerT m R) _ (layerBitsT m R) :=
    offset.fanout (ins.fanout (entries.fanout (constant _ (chkBits R) none)))
  let acc' := (appendSingletonFramedList (layerBitsT m R)).comp (acc.fanout layer)
  -- the new word
  let outS := (ofFiniteDomain fM LN fun r => strandsOf ρ s ((roleCode.symm r).output ρ.words)).comp r
  let ss' := (appendFramedList natBitEncoding).comp (((appendFramedList natBitEncoding).comp
    (((takeFramedList natBitEncoding).comp (pos.fanout ss)).fanout outS)).fanout
    ((dropVariableFramedList natBitEncoding).comp (pn.fanout ss)))
  let spec := (ofFiniteDomain fM (listBitEncoding (prodBitEncoding boolBitEncoding natBitEncoding))
    fun r => (outSpec ρ.words (roleCode.symm r)).map fun o => (o.isSome, o.getD 0)).comp r
  let outRC : Program (List TagRef × (Bool × ℕ)) TagRef
      (prodBitEncoding LT (prodBitEncoding boolBitEncoding natBitEncoding)) tagRefBits :=
    (selectByBool tagRefBits).comp (((projectFirst _ _).comp (projectSecond _ _)).fanout
      (((selectFramedListGetD tagRefBits ((false, 0) : TagRef)).comp
        (((projectSecond _ _).comp (projectSecond _ _)).fanout (projectFirst _ _))).fanout
        (constant _ tagRefBits ((false, 0) : TagRef))))
  let outR := (retainedWordRow outRC).comp (inR.fanout spec)
  let rs' := (appendFramedList tagRefBits).comp (((appendFramedList tagRefBits).comp
    (((takeFramedList tagRefBits).comp (pos.fanout rs)).fanout outR)).fanout
    ((dropVariableFramedList tagRefBits).comp (pn.fanout rs)))
  exact ss'.fanout (rs'.fanout acc')

/-- **One step of the pass.** -/
def stepProgram : Program (LState m R × (LayerCode T.letters M × ℕ)) (LState m R) (IB T M m R) (stateBits m R) :=
  (selectByBool (stateBits m R)).comp ((isReadProg.comp ((projectFirst _ _).comp (projectSecond (stateBits m R)
    (annotBits T M)))).fanout ((readStepProg (M := M) s readerL).fanout (roleStepProg ρ roleCode s couponL)))

/-- `Option.elim` as an `if` on `isSome`. -/
theorem option_elim_eq {α : Type} (o : Option ℕ) (d : α) (f : ℕ → α) :
    o.elim d f = if o.isSome then f (o.getD 0) else d := by
  cases o <;> rfl

/-- The step program performs one pass step on the layer state. -/
theorem stepProgram_run (x : LState m R) (e : LayerCode T.letters M × ℕ) :
    (stepProgram ρ roleCode s couponL readerL).run (x, e) = stepS ρ roleCode s couponL readerL x e := by
  obtain ⟨ss, rs, acc⟩ := x
  obtain ⟨⟨pos, b, a, r⟩, t⟩ := e
  cases b
  · simp [stepProgram, roleStepProg, stepS, isReadProg_run, placeAllProg_run, takeRefsProg_run,
      selectFramedListGetD_run, List.getD_eq_getElem?_getD, stdConfig, inRefs, ofFiniteDomain_run,
      option_elim_eq, List.map_map, Function.comp_def]
  · simp [stepProgram, readStepProg, stepS, isReadProg_run, placeAllProg_run, readerRefs, ofFiniteDomain_run]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
