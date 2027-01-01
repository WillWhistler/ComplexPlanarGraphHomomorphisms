module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RefExpressions
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledFrames

/-!
# Templates whose letters depend on the labels of the faces

For a complete assignment one exterior fibre label is fixed and labels are propagated through the planar dual
graph, by the prescribed permutation on crossing a strand from right to left and by its inverse in the other
direction; the local arrays at the propagated labels, whose tables may depend on the specified labels and tags
(Lemmas 17.20 and 17.27).

The label of a face is the exterior label moved by the transitions of the wires to its left. The transition of a
sort wire is that of the tag of its last reader; a line, and the `A` of the root before its first reader, have fixed
transitions. So a wire carries a **label reference** (`LabRef`): the reference of the tag of its last reader, or the
code of its fixed transition, and the direction in which it is crossed: a wire crossed from left to right moves the
label by the inverse of its transition (`labStep`). A **labelled atom** carries, besides its three tag references,
the label references of the wires to its left and of its input wires (`TagRefsL`); at two tuples of tags they resolve
to a labelled configuration (`refConfigL`), from which a table gives the letter of each of its tabled moves
(`instantiateRefL`).

A plane expression over labelled atoms has a template (`RefExprL.template`), and at two tuples of tags the template
value is the value of the expression with every atom read at its labelled configuration (`refTemplateValueL_eq_value`).
Forgetting the label references maps labelled atoms to atoms with references (`forgetL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement LabelProp

namespace Strand

/-- **A label reference of a wire**: a flag; the reference of the tag of the last reader of the wire, read when the
flag is `false`; the code of the fixed transition of the wire, read when the flag is `true`; and the direction in
which the wire is crossed, `true` when the label steps by the inverse of the transition. -/
abbrev LabRef (nC : ℕ) := Bool × TagRef × Fin nC × Bool

/-- A resolved label reference: the flag, the tag value, the code and the direction. -/
abbrev LabVal (D nC : ℕ) := Bool × Fin D × Fin nC × Bool

/-- **The references of a labelled atom**: its three tag references, and the label references of the wires to its
left and of its input wires. -/
abbrev TagRefsL (nC : ℕ) := TagRefs × List (LabRef nC) × List (LabRef nC)

/-- **The configuration of a labelled atom**: its three tags, and the resolved label references of the wires to its
left and of its input wires. -/
abbrev ConfigL (D nC : ℕ) := Config D × List (LabVal D nC) × List (LabVal D nC)

/-- **A template entry of a labelled atom**: a move code, whether its letter is read from a table, the kind of its
atom with the labelled references, and the table. -/
abbrev RefEntryL (m R nA nC : ℕ) := MoveCode m × (Bool × (Fin nA × TagRefsL nC) × Fin R)

variable {m R D nA nC : ℕ} [NeZero D]

/-- The resolved label reference at two tuples of tags. -/
def refLab (z : List (Fin D) × List (Fin D)) (r : LabRef nC) : LabVal D nC := (r.1, refTag z r.2.1, r.2.2)

/-- The labelled configuration of labelled references at two tuples of tags. -/
def refConfigL (z : List (Fin D) × List (Fin D)) (rs : TagRefsL nC) : ConfigL D nC :=
  (refConfig z rs.1, rs.2.1.map (refLab z), rs.2.2.map (refLab z))

variable (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)

/-- **The move code of a local entry of an atom of a given kind at a labelled configuration.** -/
def instLocalL (k : Fin nA) (τ : ConfigL D nC) (e : LocalEntry m R) : MoveCode m :=
  if e.2.1 then (e.1.1, e.1.2.1, (tabL e.2.2 k τ).1, (tabL e.2.2 k τ).2) else e.1

/-- **The move code of a template entry of a labelled atom at two tuples of tags.** -/
def instantiateRefL (z : List (Fin D) × List (Fin D)) (e : RefEntryL m R nA nC) : MoveCode m :=
  if e.2.1 then
    (e.1.1, e.1.2.1, (tabL e.2.2.2 e.2.2.1.1 (refConfigL z e.2.2.1.2)).1,
      (tabL e.2.2.2 e.2.2.1.1 (refConfigL z e.2.2.1.2)).2)
  else e.1

/-- A local entry placed in a template with its labelled atom. -/
def placeEntryL (a : Fin nA × TagRefsL nC) (e : LocalEntry m R) : RefEntryL m R nA nC := (e.1, (e.2.1, a, e.2.2))

/-- Instantiating a placed entry at a configuration. -/
theorem instantiateRefL_place (z : List (Fin D) × List (Fin D)) (a : Fin nA × TagRefsL nC) (e : LocalEntry m R) :
    instantiateRefL tabL z (placeEntryL a e) = instLocalL tabL a.1 (refConfigL z a.2) e := by
  obtain ⟨μ, b, k⟩ := e
  cases b <;> rfl

/-- A template entry of a labelled atom shifted by `k` slots. -/
def shiftRefL (k : ℕ) (e : RefEntryL m R nA nC) : RefEntryL m R nA nC := ((e.1.1, k + e.1.2.1, e.1.2.2), e.2)

/-! ## Programs -/

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- Bits of a label reference. -/
abbrev labRefBits (nC : ℕ) : BitEncoding (LabRef nC) :=
  prodBitEncoding boolBitEncoding (prodBitEncoding tagRefBits (prodBitEncoding (finBitEncoding nC) boolBitEncoding))

/-- Bits of a resolved label reference. -/
abbrev labValBits (D nC : ℕ) : BitEncoding (LabVal D nC) :=
  prodBitEncoding boolBitEncoding
    (prodBitEncoding (finBitEncoding D) (prodBitEncoding (finBitEncoding nC) boolBitEncoding))

/-- Bits of three tag references. -/
abbrev tagRefsBits : BitEncoding TagRefs := prodBitEncoding tagRefBits (prodBitEncoding tagRefBits tagRefBits)

/-- Bits of labelled references. -/
abbrev tagRefsLBits (nC : ℕ) : BitEncoding (TagRefsL nC) :=
  prodBitEncoding tagRefsBits (prodBitEncoding (listBitEncoding (labRefBits nC)) (listBitEncoding (labRefBits nC)))

/-- Bits of a configuration. -/
abbrev configBits (D : ℕ) : BitEncoding (Config D) :=
  prodBitEncoding (finBitEncoding D) (prodBitEncoding (finBitEncoding D) (finBitEncoding D))

/-- Bits of a labelled configuration. -/
abbrev configLBits (D nC : ℕ) : BitEncoding (ConfigL D nC) :=
  prodBitEncoding (configBits D)
    (prodBitEncoding (listBitEncoding (labValBits D nC)) (listBitEncoding (labValBits D nC)))

/-- Bits of a template entry of a labelled atom. -/
abbrev refEntryLBits (m R nA nC : ℕ) : BitEncoding (RefEntryL m R nA nC) :=
  prodBitEncoding (moveCodeBits m) (prodBitEncoding boolBitEncoding
    (prodBitEncoding (prodBitEncoding (finBitEncoding nA) (tagRefsLBits nC)) (finBitEncoding R)))

/-- Bits of the input of a table: the table, the kind of the atom and the labelled configuration. -/
abbrev cellLBits (R nA D nC : ℕ) : BitEncoding (Fin R × Fin nA × ConfigL D nC) :=
  prodBitEncoding (finBitEncoding R) (prodBitEncoding (finBitEncoding nA) (configLBits D nC))

/-- The resolved label reference at two tuples, as a program. -/
def refLabProgram :
    Program ((List (Fin D) × List (Fin D)) × LabRef nC) (LabVal D nC)
      (prodBitEncoding (tuplesBits D) (labRefBits nC)) (labValBits D nC) := by
  let z := projectFirst (tuplesBits D) (labRefBits nC)
  let r := projectSecond (tuplesBits D) (labRefBits nC)
  let flag := (projectFirst _ _).comp r
  let tag := (projectFirst _ _).comp ((projectSecond _ _).comp r)
  let codeDir := (projectSecond _ _).comp ((projectSecond _ _).comp r)
  exact flag.fanout ((refTagProgram.comp (z.fanout tag)).fanout codeDir)

/-- The label reference program resolves a label reference. -/
theorem refLabProgram_run (z : List (Fin D) × List (Fin D)) (r : LabRef nC) :
    (refLabProgram (D := D) (nC := nC)).run (z, r) = refLab z r := by
  obtain ⟨b, t, c, o⟩ := r
  simp [refLabProgram, refLab, refTagProgram_run]

/-- The configuration of three references at two tuples, as a program. -/
def refConfigProgram :
    Program ((List (Fin D) × List (Fin D)) × TagRefs) (Config D)
      (prodBitEncoding (tuplesBits D) tagRefsBits) (configBits D) := by
  let z := projectFirst (tuplesBits D) tagRefsBits
  let rs := projectSecond (tuplesBits D) tagRefsBits
  let r1 := (projectFirst _ _).comp rs
  let r2 := (projectFirst _ _).comp ((projectSecond _ _).comp rs)
  let r3 := (projectSecond _ _).comp ((projectSecond _ _).comp rs)
  exact (refTagProgram.comp (z.fanout r1)).fanout
    ((refTagProgram.comp (z.fanout r2)).fanout (refTagProgram.comp (z.fanout r3)))

/-- The configuration program reads the configuration of the references. -/
theorem refConfigProgram_run (z : List (Fin D) × List (Fin D)) (rs : TagRefs) :
    (refConfigProgram (D := D)).run (z, rs) = refConfig z rs := by
  obtain ⟨r1, r2, r3⟩ := rs
  simp [refConfigProgram, refConfig, refTagProgram_run]

/-- The labelled configuration of labelled references at two tuples, as a program. -/
def refConfigLProgram :
    Program ((List (Fin D) × List (Fin D)) × TagRefsL nC) (ConfigL D nC)
      (prodBitEncoding (tuplesBits D) (tagRefsLBits nC)) (configLBits D nC) := by
  let z := projectFirst (tuplesBits D) (tagRefsLBits nC)
  let rs := projectSecond (tuplesBits D) (tagRefsLBits nC)
  let tags := (projectFirst _ _).comp rs
  let lefts := (projectFirst _ _).comp ((projectSecond _ _).comp rs)
  let ins := (projectSecond _ _).comp ((projectSecond _ _).comp rs)
  let labs : Program ((List (Fin D) × List (Fin D)) × List (LabRef nC)) (List (LabVal D nC))
      (prodBitEncoding (tuplesBits D) (listBitEncoding (labRefBits nC))) (listBitEncoding (labValBits D nC)) :=
    retainedWordRow (refLabProgram (D := D) (nC := nC))
  exact (refConfigProgram.comp (z.fanout tags)).fanout
    ((labs.comp (z.fanout lefts)).fanout (labs.comp (z.fanout ins)))

/-- The configuration program reads the configuration of the references. -/
theorem refConfigLProgram_run (z : List (Fin D) × List (Fin D)) (rs : TagRefsL nC) :
    (refConfigLProgram (D := D) (nC := nC)).run (z, rs) = refConfigL z rs := by
  obtain ⟨tags, lefts, ins⟩ := rs
  simp [refConfigLProgram, refConfigL, refConfigProgram_run, refLabProgram_run]

variable (tabP : Program (Fin R × Fin nA × ConfigL D nC) (Fin m × ZMod 2) (cellLBits R nA D nC)
  (prodBitEncoding (finBitEncoding m) zBits))

/-- The table of a program, as a function. -/
def tabOfProgram : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2 := fun κ k τ => tabP.run (κ, k, τ)

/-- **The client of the instantiation of labelled entries**, the table given as a program. -/
def instantiateRefClientL :
    Program ((List (Fin D) × List (Fin D)) × RefEntryL m R nA nC) (MoveCode m)
      (prodBitEncoding (tuplesBits D) (refEntryLBits m R nA nC)) (moveCodeBits m) := by
  let z := projectFirst (tuplesBits D) (refEntryLBits m R nA nC)
  let e := projectSecond (tuplesBits D) (refEntryLBits m R nA nC)
  let code := (projectFirst _ _).comp e
  let flags := (projectSecond _ _).comp e
  let isTab := (projectFirst _ _).comp flags
  let atom := (projectFirst _ _).comp ((projectSecond _ _).comp flags)
  let kind := (projectSecond _ _).comp ((projectSecond _ _).comp flags)
  let akind := (projectFirst _ _).comp atom
  let arefs := (projectSecond _ _).comp atom
  let cfg := refConfigLProgram.comp (z.fanout arefs)
  let cell := tabP.comp (kind.fanout (akind.fanout cfg))
  let kindC := (projectFirst _ _).comp code
  let slotC := (projectFirst _ _).comp ((projectSecond _ _).comp code)
  let tabbed : Program _ (MoveCode m) _ (moveCodeBits m) :=
    kindC.fanout (slotC.fanout (((projectFirst _ _).comp cell).fanout ((projectSecond _ _).comp cell)))
  exact (selectByBool (moveCodeBits m)).comp (isTab.fanout (tabbed.fanout code))

/-- The labelled instantiation client instantiates an entry. -/
theorem instantiateRefClientL_run (z : List (Fin D) × List (Fin D)) (e : RefEntryL m R nA nC) :
    (instantiateRefClientL tabP).run (z, e) = instantiateRefL (tabOfProgram tabP) z e := by
  obtain ⟨⟨k, i, a, sh⟩, b, ⟨ak, rs⟩, κ⟩ := e
  cases b <;> simp [instantiateRefClientL, instantiateRefL, tabOfProgram, refConfigLProgram_run]

/-- **The move codes of a template of labelled atoms at two tuples.** -/
def instantiateRefProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) (List (MoveCode m))
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC)))
      (listBitEncoding (moveCodeBits m)) :=
  retainedWordRow (instantiateRefClientL tabP)

/-- The labelled instantiation program instantiates a template. -/
theorem instantiateRefProgramL_run (z : List (Fin D) × List (Fin D)) (template : List (RefEntryL m R nA nC)) :
    (instantiateRefProgramL tabP).run (z, template) = template.map (instantiateRefL (tabOfProgram tabP) z) := by
  simp [instantiateRefProgramL, instantiateRefClientL_run]

variable (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K)

/-- **The strand value of a template of labelled atoms at two tuples.** -/
def refValueProgramL :
    Program ((List (Fin D) × List (Fin D)) × List (RefEntryL m R nA nC)) L.K
      (prodBitEncoding (tuplesBits D) (listBitEncoding (refEntryLBits m R nA nC)))
      L.toValueCodecPresentation.bitEncoding :=
  (strandValueProgram L par T).comp (instantiateRefProgramL tabP)

set_option backward.isDefEq.respectTransparency false in
/-- The labelled value program computes the value of an instantiated template. -/
theorem refValueProgramL_run (z : List (Fin D) × List (Fin D)) (template : List (RefEntryL m R nA nC)) :
    (refValueProgramL tabP L par T).run (z, template) =
      (strandValueProgram L par T).run (template.map (instantiateRefL (tabOfProgram tabP) z)) := by
  rw [refValueProgramL, Program.comp_run, instantiateRefProgramL_run]

/-- **The complete-entry program of labelled atoms** (Section 17): the strand value of the template of the
context, read at the query tuple. -/
def refEntryProgramL {C : Type} (bits : BitEncoding C)
    (template : Program C (List (RefEntryL m R nA nC)) bits (listBitEncoding (refEntryLBits m R nA nC))) :
    Program (C × List (Fin D)) L.K (prodBitEncoding bits (listBitEncoding (finBitEncoding D)))
      L.toValueCodecPresentation.bitEncoding :=
  (refValueProgramL tabP L par T).comp
    (((projectSecond bits _).fanout (projectSecond bits _)).fanout
      (template.comp (projectFirst bits (listBitEncoding (finBitEncoding D)))))

set_option backward.isDefEq.respectTransparency false in
/-- The entry program reads the entries of the template. -/
theorem refEntryProgramL_run {C : Type} (bits : BitEncoding C)
    (template : Program C (List (RefEntryL m R nA nC)) bits (listBitEncoding (refEntryLBits m R nA nC)))
    (c : C) (z : List (Fin D)) :
    (refEntryProgramL tabP L par T bits template).run (c, z) =
      (strandValueProgram L par T).run ((template.run c).map (instantiateRefL (tabOfProgram tabP) (z, z))) := by
  rw [refEntryProgramL, Program.comp_run]
  exact refValueProgramL_run tabP L par T (z, z) (template.run c)

end Strand

open Strand

/-! ## Labelled atoms and their expressions -/

variable {n : ℕ}

/-- **A coupon of a signature with labelled references.** -/
abbrev RefAtomL (S : CouponSignature n) (nC : ℕ) : Type := Fin S.coupons × TagRefsL nC

/-- The coupon with its tag references, the label references forgotten. -/
def forgetL {S : CouponSignature n} {nC : ℕ} (a : RefAtomL S nC) : RefAtom S := (a.1, a.2.1)

/-- **Plane expressions over labelled atoms.** -/
abbrev RefExprL (S : CouponSignature n) (nC : ℕ) : List (Fin n) → List (Fin n) → Type :=
  PExpr (RefAtomL S nC) (fun a => S.input a.1) (fun a => S.output a.1)

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m R D nC : ℕ} [NeZero D]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)

section Values

variable {nA : ℕ} (tabL : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)

/-- The move with parity shift of a local entry of an atom of a given kind at a labelled configuration. -/
def localMoveL (k : Fin nA) (τ : ConfigL D nC) (e : LocalEntry m R) : Move K sd × ZMod 2 :=
  codeMove Tab (instLocalL tabL k τ e)

/-- The move of a template entry of a labelled atom at two tuples of tags. -/
def refMoveL (z : List (Fin D) × List (Fin D)) (e : RefEntryL m R nA nC) : Move K sd :=
  (codeMove Tab (instantiateRefL tabL z e)).1

/-- **The value of a template of labelled atoms at two tuples of tags.** -/
def refTemplateValueL (par : Fin sd → ZMod 2) (z : List (Fin D) × List (Fin D)) (P : List (RefEntryL m R nA nC)) :
    K :=
  Strand.value par (P.map (refMoveL Tab tabL z))

/-- The move of a placed labelled entry. -/
theorem refMoveL_place (z : List (Fin D) × List (Fin D)) (a : Fin nA × TagRefsL nC) (e : LocalEntry m R) :
    refMoveL Tab tabL z (placeEntryL a e) = (localMoveL Tab tabL a.1 (refConfigL z a.2) e).1 := by
  simp [refMoveL, localMoveL, instantiateRefL_place]

/-- The move of a shifted entry is the shifted move. -/
theorem refMoveL_shiftRefL (z : List (Fin D) × List (Fin D)) (k : ℕ) (e : RefEntryL m R nA nC) :
    refMoveL Tab tabL z (shiftRefL k e) = shiftMove k (refMoveL Tab tabL z e) := by
  obtain ⟨⟨kind, slot, a, sh⟩, b, rs, κ⟩ := e
  cases b <;>
  · simp only [refMoveL, shiftRefL, instantiateRefL, codeMove, MoveCode.decode]
    split_ifs <;> rfl

end Values

section Template

variable (s : Fin n → ℕ) {S : CouponSignature n} (couponL : Fin S.coupons → List (LocalEntry m R))
  (tabL : Fin R → Fin S.coupons → ConfigL D nC → Fin m × ZMod 2)

/-- **The template of a plane expression over labelled atoms**: the coupon programs with their labelled atoms placed,
the right factor of a tensor product shifted past the strands of the left. -/
def RefExprL.template : ∀ {u v : List (Fin n)}, RefExprL S nC u v → List (RefEntryL m R S.coupons nC)
  | _, _, .atom a => (couponL a.1).map (placeEntryL a)
  | _, _, .id _ => []
  | _, _, .comp f g => RefExprL.template f ++ RefExprL.template g
  | _, _, .tensor (v := v) f g => RefExprL.template f ++ (RefExprL.template g).map (shiftRefL (strandLen s v))

/-- **The strand program of a coupon at a labelled configuration.** -/
def progAtL (c : Fin S.coupons) (τ : ConfigL D nC) : List (Move K sd × ZMod 2) :=
  (couponL c).map (localMoveL Tab tabL c τ)

/-- The program of a labelled atom at two tuples of tags. -/
def atomProgL (z : List (Fin D) × List (Fin D)) (a : RefAtomL S nC) : List (Move K sd) :=
  (progAtL Tab couponL tabL a.1 (refConfigL z a.2)).map Prod.fst

/-- **At two tuples of tags the template prints the strand program of the expression with every labelled atom read at
its labelled configuration.** -/
theorem template_map_refMoveL (z : List (Fin D) × List (Fin D)) :
    ∀ {u v : List (Fin n)} (E : RefExprL S nC u v),
      (RefExprL.template s couponL E).map (refMoveL Tab tabL z) =
        PExpr.flatten s (atomProgL Tab couponL tabL z) E
  | _, _, .atom a => by
    simp only [RefExprL.template, PExpr.flatten, atomProgL, progAtL, List.map_map]
    exact List.map_congr_left fun e _ => refMoveL_place Tab tabL z a e
  | _, _, .id _ => rfl
  | _, _, .comp f g => by
    simp only [RefExprL.template, PExpr.flatten, List.map_append, template_map_refMoveL z f,
      template_map_refMoveL z g]
  | _, _, .tensor (v := v) f g => by
    simp only [RefExprL.template, PExpr.flatten, List.map_append, List.map_map, template_map_refMoveL z f,
      ← template_map_refMoveL z g]
    congr 1
    exact List.map_congr_left fun e _ => refMoveL_shiftRefL Tab tabL z _ e

variable (par : Fin sd → ZMod 2)
  (matAtL : ConfigL D nC → ∀ c, Matrix (WordIdx (strandDim (d := sd) s) (S.output c))
    (WordIdx (strandDim (d := sd) s) (S.input c)) K)

/-- **Ribbon form at every labelled configuration**: the padded array of every coupon at every labelled configuration
is the kernel of its program on the strands of its words. -/
def RibbonFormAtL : Prop :=
  ∀ τ, RibbonFormS par s (matAtL τ) fun c => (progAtL Tab couponL tabL c τ).map Prod.fst

/-- The matrix of a labelled atom at two tuples of tags: its padded array at its labelled configuration. -/
def atomMatL (z : List (Fin D) × List (Fin D)) (a : RefAtomL S nC) :
    Matrix (WordIdx (strandDim (d := sd) s) (S.output a.1)) (WordIdx (strandDim (d := sd) s) (S.input a.1)) K :=
  matAtL (refConfigL z a.2) a.1

/-- A ribbon form at every label gives the atom form at every configuration. -/
theorem atomFormL_of_ribbonFormAtL (h : RibbonFormAtL Tab s couponL tabL par matAtL)
    (z : List (Fin D) × List (Fin D)) :
    AtomForm par s (atomMatL s matAtL z) (atomProgL Tab couponL tabL z) where
  inRange a := (h (refConfigL z a.2)).inRange a.1
  widthOut a := (h (refConfigL z a.2)).widthOut a.1
  mat_eq a := (h (refConfigL z a.2)).mat_eq a.1

/-- **The template value of a closed plane expression over labelled atoms** at two tuples of tags is the value of the
expression with every labelled atom read at its labelled configuration. -/
theorem refTemplateValueL_eq_value (h : RibbonFormAtL Tab s couponL tabL par matAtL)
    (z : List (Fin D) × List (Fin D)) (E : RefExprL S nC [] []) :
    refTemplateValueL Tab tabL par z (RefExprL.template s couponL E) =
      PExpr.value (strandDim (d := sd) s) (atomMatL s matAtL z) E () () := by
  rw [PExpr.value_eq_strandValue par (atomFormL_of_ribbonFormAtL Tab s couponL tabL par matAtL h z) E,
    ← template_map_refMoveL]
  rfl

end Template

/-! ## Labels from label references -/

section Labels

variable {G : Type} [_root_.Group G] {J₀ : Type} [MulAction G J₀] (tagTr : Fin D → G) (codeTr : Fin nC → G)

/-- The transition of a resolved label reference: the transition of its tag, or that of its code. -/
def labTr (v : LabVal D nC) : G := if v.1 then codeTr v.2.2.1 else tagTr v.2.1

/-- **The step of the label over a wire**: the transition of its resolved label reference, inverted when the wire is
crossed from left to right. -/
def labStep (v : LabVal D nC) : G := if v.2.2.2 then (labTr tagTr codeTr v)⁻¹ else labTr tagTr codeTr v

/-- **The label to the right of a list of wires**: a label moved by their transitions, from left to right. -/
def wiresLabel (x : J₀) (vs : List (LabVal D nC)) : J₀ := vs.foldl (fun l v => labStep tagTr codeTr v • l) x

/-- Following no wires leaves the label unchanged. -/
@[simp] theorem wiresLabel_nil (x : J₀) : wiresLabel tagTr codeTr x ([] : List (LabVal D nC)) = x := rfl

/-- Following `v :: vs` follows `v` and then `vs`. -/
@[simp] theorem wiresLabel_cons (x : J₀) (v : LabVal D nC) (vs : List (LabVal D nC)) :
    wiresLabel tagTr codeTr x (v :: vs) = wiresLabel tagTr codeTr (labStep tagTr codeTr v • x) vs := rfl

/-- Following a concatenation of wires follows the parts in order. -/
theorem wiresLabel_append (x : J₀) (vs ws : List (LabVal D nC)) :
    wiresLabel tagTr codeTr x (vs ++ ws) = wiresLabel tagTr codeTr (wiresLabel tagTr codeTr x vs) ws := by
  simp [wiresLabel, List.foldl_append]

/-- The label reference of the same wire crossed in the other direction. -/
def revLab (r : LabRef nC) : LabRef nC := (r.1, r.2.1, r.2.2.1, !r.2.2.2)

/-- The resolved label reference of the same wire crossed in the other direction. -/
def revVal (v : LabVal D nC) : LabVal D nC := (v.1, v.2.1, v.2.2.1, !v.2.2.2)

/-- Resolving a reversed reference gives the reversed value. -/
theorem refLab_revLab (z : List (Fin D) × List (Fin D)) (r : LabRef nC) : refLab z (revLab r) = revVal (refLab z r) :=
  rfl

/-- **Crossing a wire in the other direction inverts the step of the label.** -/
@[simp] theorem labStep_revVal (v : LabVal D nC) : labStep tagTr codeTr (revVal v) = (labStep tagTr codeTr v)⁻¹ := by
  obtain ⟨b, t, c, o⟩ := v
  cases o <;> simp [labStep, labTr, revVal]

/-- **Crossing wires back in the other direction returns the label.** -/
theorem wiresLabel_reverse (x : J₀) (vs : List (LabVal D nC)) :
    wiresLabel tagTr codeTr (wiresLabel tagTr codeTr x vs) (vs.reverse.map revVal) = x := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [wiresLabel_cons, List.reverse_cons, List.map_append, wiresLabel_append, ih]
    simp

/-- **The label path of a list of wires from a label**: the label to the right of each initial segment. -/
def wiresPath (x : J₀) (vs : List (LabVal D nC)) {w : List (Fin n)} : Path J₀ w :=
  fun i => wiresLabel tagTr codeTr x (vs.take i)

end Labels

/-! ## Labelled frames along a map of atoms -/

section Comap

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary CodeLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} {C : CodeFibre Φ Dp}
  {σ' : Fin n → ι} {d : ℕ} [NeZero d] {P : SymPlGH.Statement.Presentation d} {κ : P.K →+* ℂ}
  {e : Fin d ≃ Fin Dp} {s : Fin n → ℕ} {σ : P.K →+* P.K}

/-- **Labelled frames with reflections along a map of atoms**: the atoms of the preimage of the set, with the strand
matrices, the maps with code legs and the positions of the legs of their images. -/
def AtomFramesL.comap {A B : Type} {inpB outB : B → List (Fin n)} (f : A → B) {S : Set B} {k : ℕ}
    {M : (Fin k → Fin d) → ∀ b, Path J₀ (inpB b) → Path J₀ (outB b) →
      Matrix (WordIdx (strandDim (d := sd) s) (outB b)) (WordIdx (strandDim (d := sd) s) (inpB b)) P.K}
    {W : ∀ x (_ _ : J₀), Matrix (Fin (strandDim (d := sd) s x)) (Fin (pdim Φ (someL σ') x)) ℂ}
    (Fr : AtomFramesL Φ C σ' P κ e s σ S k M W) :
    AtomFramesL Φ C σ' P κ e s σ (inp := fun a => inpB (f a)) (out := fun a => outB (f a)) (f ⁻¹' S) k
      (fun t a => M t (f a)) W where
  legs a := Fr.legs (f a)
  idx a := Fr.idx (f a)
  idx_lt a ha := Fr.idx_lt (f a) ha
  Ψ a := Fr.Ψ (f a)
  G a := Fr.G (f a)
  G_real a := Fr.G_real (f a)
  dec a := Fr.dec (f a)
  rel t a ha p q h := Fr.rel t (f a) ha p q h
  relR t a ha q p h := Fr.relR t (f a) ha q p h

end Comap

end SymPlGH.Evaluation.Ordinary.TypedRecord
