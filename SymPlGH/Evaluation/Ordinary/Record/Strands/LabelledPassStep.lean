module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledPass
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CompiledLayersStep

/-!
# One step of the labelled pass as a program

See Section 17. One step of the labelled pass (`stepSL`) is a program (`stepProgramL`): at a reader it
sets the reference and the label reference of its position to its own tag; at a role it replaces the strand counts,
the references and the label references of its input positions by those of its outputs, the output label
references resolved from the finite specification of the role at its tag references (`resolveLabProg`); and it
appends the labelled layer, its entries placed at the labelled references of the atom (`placeAllProgL`).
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

/-! ## Encodings and placed entries -/

/-- Bits of the kind of a labelled atom with its labelled references. -/
abbrev atomRefsLBits (nA nC : ℕ) : BitEncoding (Fin nA × TagRefsL nC) :=
  prodBitEncoding (finBitEncoding nA) (tagRefsLBits nC)

/-- Bits of a labelled template layer. -/
abbrev layerBitsTL (m R nA nC : ℕ) : BitEncoding (LayerTL m R nA nC) :=
  prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding (refEntryLBits m R nA nC)))

/-- Bits of the state of the labelled pass. -/
abbrev stateBitsL (m R nA nC : ℕ) : BitEncoding (LStateL m R nA nC) :=
  prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding (listBitEncoding tagRefBits)
    (prodBitEncoding (listBitEncoding (labRefBits nC)) (listBitEncoding (layerBitsTL m R nA nC))))

/-- Bits of an entry of a specification of label references. -/
abbrev specBits (nC : ℕ) : BitEncoding (Bool × ℕ × Fin nC) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding nC))

section Place

variable {m R nA nC : ℕ}

/-- `placeEntryL` as a program. -/
def placeProgL : Program ((Fin nA × TagRefsL nC) × LocalEntry m R) (RefEntryL m R nA nC)
    (prodBitEncoding (atomRefsLBits nA nC) (localEntryBits m R)) (refEntryLBits m R nA nC) := by
  let a := projectFirst (atomRefsLBits nA nC) (localEntryBits m R)
  let e := projectSecond (atomRefsLBits nA nC) (localEntryBits m R)
  let code := (projectFirst (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))).comp e
  let fl := (projectSecond (moveCodeBits m) (prodBitEncoding boolBitEncoding (finBitEncoding R))).comp e
  exact code.fanout (((projectFirst _ _).comp fl).fanout (a.fanout ((projectSecond _ _).comp fl)))

/-- The labelled place program places an entry at labelled references. -/
theorem placeProgL_run (a : Fin nA × TagRefsL nC) (e : LocalEntry m R) :
    (placeProgL (m := m) (R := R) (nA := nA) (nC := nC)).run (a, e) = placeEntryL a e := by
  obtain ⟨μ, b, κ⟩ := e; rfl

/-- The entries of a local program placed at labelled references. -/
def placeAllProgL : Program ((Fin nA × TagRefsL nC) × List (LocalEntry m R)) (List (RefEntryL m R nA nC))
    (prodBitEncoding (atomRefsLBits nA nC) (listBitEncoding (localEntryBits m R)))
    (listBitEncoding (refEntryLBits m R nA nC)) :=
  retainedWordRow (placeProgL (m := m) (R := R) (nA := nA) (nC := nC))

/-- The labelled place program places a list of entries. -/
theorem placeAllProgL_run (a : Fin nA × TagRefsL nC) (P : List (LocalEntry m R)) :
    (placeAllProgL (m := m) (R := R) (nA := nA) (nC := nC)).run (a, P) = P.map (placeEntryL a) := by
  simp [placeAllProgL, placeProgL_run]

end Place

/-! ## Output label references -/

section Resolve

variable {N : ℕ}

/-- `pickRef` as a program. -/
def pickRefProg : Program (TagRefs × ℕ) TagRef (prodBitEncoding refsBits natBitEncoding) tagRefBits := by
  let rs := projectFirst refsBits natBitEncoding
  let i := projectSecond refsBits natBitEncoding
  let r1 := (projectFirst tagRefBits (prodBitEncoding tagRefBits tagRefBits)).comp rs
  let r23 := (projectSecond tagRefBits (prodBitEncoding tagRefBits tagRefBits)).comp rs
  let r2 := (projectFirst tagRefBits tagRefBits).comp r23
  let r3 := (projectSecond tagRefBits tagRefBits).comp r23
  let lt : ℕ → Program (TagRefs × ℕ) Bool (prodBitEncoding refsBits natBitEncoding) boolBitEncoding :=
    fun j => lessThan.comp (i.fanout (constant _ natBitEncoding j))
  exact (selectByBool tagRefBits).comp ((lt 1).fanout (r1.fanout
    ((selectByBool tagRefBits).comp ((lt 2).fanout (r2.fanout r3)))))

/-- The pick program picks the `i`th reference. -/
theorem pickRefProg_run (refs : TagRefs) (i : ℕ) : pickRefProg.run (refs, i) = pickRef refs i := by
  obtain ⟨r1, r2, r3⟩ := refs
  simp [pickRefProg, pickRef]

/-- `resolveLab` as a program. -/
def resolveLabProg : Program (TagRefs × (Bool × ℕ × Fin (1 + 2 * N))) (LabRef (1 + 2 * N))
    (prodBitEncoding refsBits (specBits (1 + 2 * N))) (labRefBits (1 + 2 * N)) := by
  let rs := projectFirst refsBits (specBits (1 + 2 * N))
  let p := projectSecond refsBits (specBits (1 + 2 * N))
  let fl := (projectFirst boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding (1 + 2 * N)))).comp p
  let ic := (projectSecond boolBitEncoding (prodBitEncoding natBitEncoding (finBitEncoding (1 + 2 * N)))).comp p
  let i := (projectFirst natBitEncoding (finBitEncoding (1 + 2 * N))).comp ic
  let c := (projectSecond natBitEncoding (finBitEncoding (1 + 2 * N))).comp ic
  let tag := (selectByBool tagRefBits).comp (fl.fanout ((constant _ tagRefBits ((false, 0) : TagRef)).fanout
    (pickRefProg.comp (rs.fanout i))))
  exact fl.fanout (tag.fanout (c.fanout (constant _ boolBitEncoding false)))

/-- The resolve program resolves a label reference. -/
theorem resolveLabProg_run (refs : TagRefs) (p : Bool × ℕ × Fin (1 + 2 * N)) :
    (resolveLabProg (N := N)).run (refs, p) = resolveLab refs p := by
  obtain ⟨f, i, c⟩ := p
  simp [resolveLabProg, resolveLab, pickRefProg_run]

/-- The label references of a specification at three tag references, as a program. -/
def outLabsProg : Program (TagRefs × List (Bool × ℕ × Fin (1 + 2 * N))) (List (LabRef (1 + 2 * N)))
    (prodBitEncoding refsBits (listBitEncoding (specBits (1 + 2 * N)))) (listBitEncoding (labRefBits (1 + 2 * N))) :=
  retainedWordRow (resolveLabProg (N := N))

/-- The output labels program resolves the output labels. -/
theorem outLabsProg_run (refs : TagRefs) (P : List (Bool × ℕ × Fin (1 + 2 * N))) :
    (outLabsProg (N := N)).run (refs, P) = P.map (resolveLab refs) := by
  simp [outLabsProg, resolveLabProg_run]

end Resolve

/-! ## One step -/

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W) [NeZero T.letters] {M : ℕ} [NeZero M] (roleCode : CompiledRole N W ≃ Fin M)
  {m R : ℕ} [NeZero R] [NeZero m] (s : Fin T.letters → ℕ)
  (couponL : Fin T.signature.coupons → List (LocalEntry m R))
  (readerL : Fin T.letters → List (LocalEntry m R))

/-- Bits of the input of one step of the labelled pass. -/
abbrev stepInBitsL (T : TypedRecordTables L) (M m R nC : ℕ) :=
  prodBitEncoding (stateBitsL m R (withReaders T.signature).coupons nC) (annotBits T M)

/-- One step of the labelled pass at a reader. -/
def readStepProgL :
    Program (LStateL m R (withReaders T.signature).coupons (1 + 2 * N) × (LayerCode T.letters M × ℕ))
      (LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (stepInBitsL T M m R (1 + 2 * N))
      (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) := by
  let x := projectFirst (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)
  let e := projectSecond (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LA := listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))
  let ss := (projectFirst LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp x
  let y := (projectSecond LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp x
  let rs := (projectFirst LT (prodBitEncoding LL LA)).comp y
  let y' := (projectSecond LT (prodBitEncoding LL LA)).comp y
  let ls := (projectFirst LL LA).comp y'
  let acc := (projectSecond LL LA).comp y'
  let c := (projectFirst (layerCodeBits T.letters M) natBitEncoding).comp e
  let t := (projectSecond (layerCodeBits T.letters M) natBitEncoding).comp e
  let BFF := prodBitEncoding boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))
  let pos := (projectFirst natBitEncoding BFF).comp c
  let a := (projectFirst (finBitEncoding T.letters) (finBitEncoding M)).comp
    ((projectSecond boolBitEncoding (prodBitEncoding (finBitEncoding T.letters) (finBitEncoding M))).comp
      ((projectSecond natBitEncoding BFF).comp c))
  let own : Program _ TagRef (stepInBitsL T M m R (1 + 2 * N)) tagRefBits :=
    (constant _ boolBitEncoding false).fanout t
  let refs := own.fanout (own.fanout own)
  let lab : Program _ (LabRef (1 + 2 * N)) (stepInBitsL T M m R (1 + 2 * N)) (labRefBits (1 + 2 * N)) :=
    (constant _ boolBitEncoding false).fanout (own.fanout
      ((constant _ (finBitEncoding (1 + 2 * N)) unitTrCode).fanout (constant _ boolBitEncoding false)))
  let lefts := (takeFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)
  let ins := (takeFramedList (labRefBits (1 + 2 * N))).comp ((constant _ natBitEncoding 1).fanout
    ((dropVariableFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)))
  let kind := (ofFiniteDomain (finBitEncoding T.letters) (finBitEncoding (withReaders T.signature).coupons)
    fun a => Fin.natAdd T.signature.coupons a).comp a
  let atom := kind.fanout (refs.fanout (lefts.fanout ins))
  let base := (ofFiniteDomain (finBitEncoding T.letters) (listBitEncoding (localEntryBits m R)) readerL).comp a
  let entries := placeAllProgL.comp (atom.fanout base)
  let offset := naturalListSum.comp ((takeFramedList natBitEncoding).comp (pos.fanout ss))
  let sa := (ofFiniteDomain (finBitEncoding T.letters) natBitEncoding s).comp a
  let layer : Program _ (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N)) _
      (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)) :=
    offset.fanout (sa.fanout entries)
  let acc' := (appendSingletonFramedList (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))).comp
    (acc.fanout layer)
  let rs' := (setFramedList tagRefBits).comp ((pos.fanout own).fanout rs)
  let ls' := (setFramedList (labRefBits (1 + 2 * N))).comp ((pos.fanout lab).fanout ls)
  exact ss.fanout (rs'.fanout (ls'.fanout acc'))

/-- One step of the labelled pass at a role. -/
def roleStepProgL :
    Program (LStateL m R (withReaders T.signature).coupons (1 + 2 * N) × (LayerCode T.letters M × ℕ))
      (LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (stepInBitsL T M m R (1 + 2 * N))
      (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) := by
  let x := projectFirst (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)
  let e := projectSecond (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)
  let LN := listBitEncoding natBitEncoding
  let LT := listBitEncoding tagRefBits
  let LL := listBitEncoding (labRefBits (1 + 2 * N))
  let LA := listBitEncoding (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))
  let ss := (projectFirst LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp x
  let y := (projectSecond LN (prodBitEncoding LT (prodBitEncoding LL LA))).comp x
  let rs := (projectFirst LT (prodBitEncoding LL LA)).comp y
  let y' := (projectSecond LT (prodBitEncoding LL LA)).comp y
  let ls := (projectFirst LL LA).comp y'
  let acc := (projectSecond LL LA).comp y'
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
  -- the tag references of the role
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
  -- the labelled layer
  let lefts := (takeFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)
  let ins := (takeFramedList (labRefBits (1 + 2 * N))).comp (n.fanout
    ((dropVariableFramedList (labRefBits (1 + 2 * N))).comp (pos.fanout ls)))
  let kind := (ofFiniteDomain fM (finBitEncoding (withReaders T.signature).coupons)
    fun r => Fin.castAdd T.letters (ρ.coupon (roleCode.symm r))).comp r
  let atom := kind.fanout (refs.fanout (lefts.fanout ins))
  let base := (ofFiniteDomain fM (listBitEncoding (localEntryBits m R))
    fun r => couponL (ρ.coupon (roleCode.symm r))).comp r
  let entries := placeAllProgL.comp (atom.fanout base)
  let offset := naturalListSum.comp ((takeFramedList natBitEncoding).comp (pos.fanout ss))
  let insS := (ofFiniteDomain fM natBitEncoding fun r => letterStrands ρ s (roleCode.symm r).input).comp r
  let layer : Program _ (LayerTL m R (withReaders T.signature).coupons (1 + 2 * N)) _
      (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N)) :=
    offset.fanout (insS.fanout entries)
  let acc' := (appendSingletonFramedList (layerBitsTL m R (withReaders T.signature).coupons (1 + 2 * N))).comp
    (acc.fanout layer)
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
  -- the label references of the new word
  let lspec := (ofFiniteDomain fM (listBitEncoding (specBits (1 + 2 * N)))
    fun r => outSpecL ρ.words (roleCode.symm r)).comp r
  let outL := outLabsProg.comp (refs.fanout lspec)
  let ls' := (appendFramedList (labRefBits (1 + 2 * N))).comp
    (((appendFramedList (labRefBits (1 + 2 * N))).comp (lefts.fanout outL)).fanout
      ((dropVariableFramedList (labRefBits (1 + 2 * N))).comp (pn.fanout ls)))
  exact ss'.fanout (rs'.fanout (ls'.fanout acc'))

/-- **One step of the labelled pass.** -/
def stepProgramL :
    Program (LStateL m R (withReaders T.signature).coupons (1 + 2 * N) × (LayerCode T.letters M × ℕ))
      (LStateL m R (withReaders T.signature).coupons (1 + 2 * N)) (stepInBitsL T M m R (1 + 2 * N))
      (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) :=
  (selectByBool (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N))).comp
    ((isReadProg.comp ((projectFirst _ _).comp (projectSecond
      (stateBitsL m R (withReaders T.signature).coupons (1 + 2 * N)) (annotBits T M)))).fanout
      ((readStepProgL (M := M) s readerL).fanout (roleStepProgL ρ roleCode s couponL)))

/-- The labelled step program performs one pass step. -/
theorem stepProgramL_run (x : LStateL m R (withReaders T.signature).coupons (1 + 2 * N))
    (e : LayerCode T.letters M × ℕ) :
    (stepProgramL ρ roleCode s couponL readerL).run (x, e) = stepSL ρ roleCode s couponL readerL x e := by
  obtain ⟨ss, rs, ls, acc⟩ := x
  obtain ⟨⟨pos, b, a, r⟩, t⟩ := e
  cases b
  · simp [stepProgramL, roleStepProgL, stepSL, isReadProg_run, placeAllProgL_run, takeRefsProg_run,
      selectFramedListGetD_run, List.getD_eq_getElem?_getD, stdConfig, inRefs, ofFiniteDomain_run,
      option_elim_eq, List.map_map, Function.comp_def, outLabs_eq_spec, outLabsProg_run]
  · simp [stepProgramL, readStepProgL, stepSL, isReadProg_run, placeAllProgL_run, readerRefs, ofFiniteDomain_run,
      tagLab]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
