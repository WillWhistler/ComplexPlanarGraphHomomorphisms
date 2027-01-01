module

public import SymPlGH.Decision.Compile.Bal.Graded.Forms
public import SymPlGH.Decision.Compile.Bal.Graded.StringComp
public import SymPlGH.Decision.Compile.Bal.ProgTop
public import SymPlGH.Decision.Even.EvenSpec

/-!
# The grading part of a certificate of the odd cyclic branch

See Section 44. A certificate of the sorted odd branch is
a triple `(s, g, w)`: the shape `s` of the corner problem over its reference (with its row layout), the
grading part `g`, and the certificate `w` of Lemma 45.1. The grading part lists:

* `fac`: the orders of the cyclic factors (Section 44), `0` for an infinite factor;
* `outer`: the letters of the ambient category that are not letters of the concrete category `T` of the
  shape (the grading letters and their conjugates), each with its size and the slots of the left and right
  actions of the basis of the reference; their codes follow the codes of the shape's letters;
* `basis`: the slots of the literal unit columns `e_i` of the reference (for the unitors and the traces);
* `lets`: for every grading letter `(factor, sign)`: the codes of `s` and `s̄`, the slots of the cup
  `d_s : 1 → s̄ s`, of `λ_s` and of `λ_s⁻¹`, and the slot of the second cup `c_s : 1 → s s̄`;
* `wraps`: for a grading letter (index into `lets`) and an object (`0` the unit, `g + 1` the letter `g` of
  the shape), a presentation of `F_s(A) = s A s̄` by a sum of words (Sections 43 and 44): for every
  summand its word and the slot of its presenting map `j_i`, with `Σ_i j_i j_i^† = 1` (Section 44);
* `rules`: for a rule (code of `StringProg`), the object `B_r` (letter list and summands), and the slots of
  `R: u → B_r v`, `κ_r`, `κ_r⁻¹` (Section 44);
* `ans`: the input letters of the corner (Section 44): the letter list of the input object (a letter, or the
  letters of `L(X) = D'_i X D_k` of a cut letter with the code `0` of the unit, Section 44), label exponents,
  the letter list and summands of `A_Z`, the slots of `e_Z`, `c_Z`, `c_Z⁻¹`;
* `brg`: the bridges of Section 44: slot of `e_i`, component, codes of `D_i`, `D'_i`, slot of `a_i`;
* `mems`: the witnesses of memberships: generated expressions, programs of operations (`GOp`: kind, slot,
  letter list) building a typed form from the generators of the whole category of the shape, identities,
  unitors, composition, tensor products, adjoints, scalar slots and sums; a membership of a map is witnessed
  by an expression with the same letter lists whose identity with the map is among the further identities.

With no factors, no letters, rules, answers and bridges the grading part is empty (`GPart.empty`) and the
certificate is the ungraded test of Theorem 44.4 (Section 44: with no factors this is just `T`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Algorithm.Language SymPlGH.Decision.Compile.Bal

/-- An outer letter: size, left action slots, right action slots. -/
abbrev OuterC := ℕ × List ℕ × List ℕ
/-- A grading letter: (factor, sign), codes (`s`, `s̄`), slots (`d_s`, `λ_s`, `λ_s⁻¹`), slot of `c_s`. -/
abbrev GLetC := LetC × (ℕ × ℕ) × (ℕ × ℕ × ℕ) × ℕ
/-- A summand of a presentation: its word and the slot of its presenting map. -/
abbrev SumC := List ℕ × ℕ
/-- A wrap presentation: letter index, object code, summands. -/
abbrev WrapC := ℕ × ℕ × List SumC
/-- A presented object: letter list, summands. -/
abbrev PresC := List ℕ × List SumC
/-- A rule: rule code, `B_r`, slots (`R`, `κ`, `κ⁻¹`). -/
abbrev RulC := RuleC × PresC × ℕ × ℕ × ℕ
/-- An input letter: letter list of its object, label exponents, `A_Z`, slots (`e_Z`, `c_Z`, `c_Z⁻¹`). -/
abbrev AnsC := List ℕ × List ℤ × PresC × ℕ × ℕ × ℕ
/-- A bridge: slot of `e_i`, component, codes (`D_i`, `D'_i`), slot of `a_i`. -/
abbrev BrgC := ℕ × ℕ × (ℕ × ℕ) × ℕ
/-- An operation of a generated expression: kind, slot, letter list. -/
abbrev GOp := ℕ × ℕ × List ℕ
/-- A membership witness: a generated expression. -/
abbrev MemC := List GOp

/-- **The grading part of a certificate.** -/
abbrev GPart := List ℕ × List OuterC × List ℕ × List GLetC × List WrapC × List RulC × List AnsC ×
  List BrgC × List MemC

namespace GPart

variable (g : GPart)

/-- The factor list of a grading part. -/
def fac : List ℕ := g.1
/-- The outer entries of a grading part. -/
def outer : List OuterC := g.2.1
/-- The basis list of a grading part. -/
def basis : List ℕ := g.2.2.1
/-- The letter entries of a grading part. -/
def lets : List GLetC := g.2.2.2.1
/-- The wrap entries of a grading part. -/
def wraps : List WrapC := g.2.2.2.2.1
/-- The rule entries of a grading part. -/
def rules : List RulC := g.2.2.2.2.2.1
/-- The answer entries of a grading part. -/
def ans : List AnsC := g.2.2.2.2.2.2.1
/-- The bridge entries of a grading part. -/
def brg : List BrgC := g.2.2.2.2.2.2.2.1
/-- The membership entries of a grading part. -/
def mems : List MemC := g.2.2.2.2.2.2.2.2

/-- **The empty grading part** (the ungraded test). -/
def empty : GPart := ([], [], [], [], [], [], [], [], [])

end GPart

/-! ### Code types -/

/-- Letter codes as a type of the language. -/
abbrev letCT : Ty := .prod .nat .bool
/-- The language type of rule entries. -/
abbrev ruleCT : Ty := .prod .nat (.prod letCT letCT)
/-- The language type of sum entries: a number list and a number. -/
abbrev sumCT : Ty := .prod (.list .nat) .nat
/-- The language type of presentation entries. -/
abbrev presCT : Ty := .prod (.list .nat) (.list sumCT)

/-- **The grading part as a code type.** -/
abbrev gPartT : Ty :=
  .prod (.list .nat) (.prod (.list (.prod .nat (.prod (.list .nat) (.list .nat))))
    (.prod (.list .nat)
    (.prod (.list (.prod letCT (.prod (.prod .nat .nat) (.prod (.prod .nat (.prod .nat .nat)) .nat))))
    (.prod (.list (.prod .nat (.prod .nat (.list sumCT))))
    (.prod (.list (.prod ruleCT (.prod presCT (.prod .nat (.prod .nat .nat)))))
    (.prod (.list (.prod (.list .nat) (.prod (.list .int) (.prod presCT (.prod .nat (.prod .nat .nat))))))
    (.prod (.list (.prod .nat (.prod .nat (.prod (.prod .nat .nat) .nat))))
      (.list (.list (.prod .nat (.prod .nat (.list .nat))))))))))))

example : gPartT.denote = GPart := rfl

instance (priority := high) instPCgp8 : Primcodable (List BrgC × List MemC) := inferInstance
instance (priority := high) instPCgp7 : Primcodable (List AnsC × List BrgC × List MemC) := inferInstance
instance (priority := high) instPCgp6 : Primcodable (List RulC × List AnsC × List BrgC × List MemC) :=
  inferInstance
instance (priority := high) instPCgp5 :
    Primcodable (List WrapC × List RulC × List AnsC × List BrgC × List MemC) := inferInstance
instance (priority := high) instPCgp4 :
    Primcodable (List GLetC × List WrapC × List RulC × List AnsC × List BrgC × List MemC) := inferInstance
instance (priority := high) instPCgp3 :
    Primcodable (List ℕ × List GLetC × List WrapC × List RulC × List AnsC × List BrgC × List MemC) := inferInstance
instance (priority := high) instPCgp2 : Primcodable (List OuterC × List ℕ × List GLetC × List WrapC × List RulC ×
    List AnsC × List BrgC × List MemC) := inferInstance
/-- Grading parts are codes of the language. -/
instance (priority := high) GPart.instPrimcodable : Primcodable GPart := inferInstanceAs (Primcodable
  (List ℕ × (List OuterC × List ℕ × List GLetC × List WrapC × List RulC × List AnsC × List BrgC × List MemC)))

/-- **The certificates of the sorted odd branch**: shape, grading part, certificate of Lemma 45.1. -/
abbrev gCertT : Ty := .prod Prog.shapeT (.prod gPartT SymPlGH.Decision.Even.primCertT)

example : gCertT.denote = (Shape × GPart × SymPlGH.Decision.Branch.PrimCert) := rfl

/-! ### Accessors are primitive recursive -/

section Comp
open Primrec

/-- The function `GPart.fac` is primitive recursive. -/
theorem GPart.fac_primrec : Primrec GPart.fac := fst
/-- The function `GPart.outer` is primitive recursive. -/
theorem GPart.outer_primrec : Primrec GPart.outer := fst.comp snd
/-- The function `GPart.basis` is primitive recursive. -/
theorem GPart.basis_primrec : Primrec GPart.basis := fst.comp (snd.comp snd)
/-- The function `GPart.lets` is primitive recursive. -/
theorem GPart.lets_primrec : Primrec GPart.lets := fst.comp (snd.comp (snd.comp snd))
/-- The function `GPart.wraps` is primitive recursive. -/
theorem GPart.wraps_primrec : Primrec GPart.wraps := fst.comp (snd.comp (snd.comp (snd.comp snd)))
/-- The function `GPart.rules` is primitive recursive. -/
theorem GPart.rules_primrec : Primrec GPart.rules :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
/-- The function `GPart.ans` is primitive recursive. -/
theorem GPart.ans_primrec : Primrec GPart.ans :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
/-- The function `GPart.brg` is primitive recursive. -/
theorem GPart.brg_primrec : Primrec GPart.brg :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))
/-- The function `GPart.mems` is primitive recursive. -/
theorem GPart.mems_primrec : Primrec GPart.mems :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))))

end Comp

end SymPlGH.Decision.Compile.Bal.Graded
