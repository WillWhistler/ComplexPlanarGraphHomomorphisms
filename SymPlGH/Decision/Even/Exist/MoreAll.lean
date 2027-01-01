module

public import SymPlGH.Decision.Even.Exist.MoreRoles
public import SymPlGH.Decision.Even.Exist.MoreCpn
public import SymPlGH.Decision.Even.Exist.MoreBase
public import SymPlGH.Decision.Even.Exist.MoreBank
public import SymPlGH.Decision.Even.Exist.MorePieces
public import SymPlGH.Decision.Even.Exist.MoreCompl
public import SymPlGH.Decision.Even.CertComplComp

@[expose] public section

attribute [local simp] Function.swap

/-!
# The further identities of an even certificate from the laws of its roles

Theorem 42.1 (tests 1–4) and Section 42, read in the converse direction. At
matrices of the augmented shape with its literals, when the roles of the shape are well formed and their laws hold
(the laws of the table, of the entrance with the transposes of the class vectors, of the coupons, of the dual cubes
and the source-1 cubes, of the banks, of the decoders of the unit, of the pieces, of the old generators and of the
completions), every block
map is listed among the generators and the unmarked root readings vanish off `R₀`, every further identity required
by `moreQ` holds (`moreQ_ids_of_laws`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ}

/-- **The laws of the roles of an even certificate** at the cyclic datum `d` (Theorem 42.1 and
Section 42): the roles are
well formed with their laws (`RoleLaws`, `EntLaws` with the transposes of the class vectors, `CpnLaws`, the cubes of
the dual letters, the source-1 cubes of every letter in both orientations, `BankLaws`, `UDecLaws`, `PcLaws`, `OGLaws`,
`ComplLaws`), and every block map is a generator. -/
structure RolesLaws (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (d : CycCode) : Prop where
  rolesOK : rolesOK s lay (rolesOf s) = true
  roles : RoleLaws s lay A (rolesOf s)
  entOK : entOK s lay (rolesOf s) (entRolesOf s) = true
  ent : EntLaws s lay (rolesOf s) (entRolesOf s) A d.1 d.2.2.1 d.2.2.2.1
  trans : ∀ sh, ∀ S ∈ (entRolesOf s).strings sh, ∀ a < strDim (rolesOf s) S, ∀ i < lay.P,
    (evenAug s lay).mat A S.2.2 i a = (evenAug s lay).mat A S.2.1 a i
  cpnOK : cpnOK s lay (rolesOf s) (entRolesOf s) (cpnRolesOf s) d = true
  cpn : CpnLaws s lay (rolesOf s) (entRolesOf s) (cpnRolesOf s) A d
  baseOK : baseOK s lay (rolesOf s) = true
  dual : ∀ x < (rolesOf s).letters.length, LetterCube (rolesOf s).dim lay.P (passR s lay A (rolesOf s) false)
    (passR s lay A (rolesOf s) true) (x, true)
    (sigmaR s lay A (rolesOf s) (letterPathOf (rolePath (rolesOf s)) (x, true)).1)
    (sigmaR s lay A (rolesOf s) (letterPathOf (rolePath (rolesOf s)) (x, true)).2)
  one : ∀ a : Letter, a.1 < (rolesOf s).letters.length → LetterCube (rolesOf s).dim lay.P
    (passR s lay A (rolesOf s) false) (passR s lay A (rolesOf s) true) a (sigmaR s lay A (rolesOf s) 1)
    (sigmaR s lay A (rolesOf s) 1)
  blocksGen : blocksGenB s = true
  bankOK : (bankOK s lay (rolesOf s) (bankRolesOf s) && vacBankB (bankRolesOf s) (cpnRolesOf s)) = true
  bank : BankLaws s lay (rolesOf s) (bankRolesOf s) A
  udecOK : udecOK s lay (rolesOf s) (udecRolesOf s) = true
  udec : UDecLaws s lay (rolesOf s) (udecRolesOf s) A
  pcOK : pcOK s lay (rolesOf s) (pRolesOf s) = true
  pc : PcLaws s lay (rolesOf s) (pRolesOf s) A
  ogOK : ogOK s (rolesOf s) (pRolesOf s) (bankRolesOf s) (cpnRolesOf s) (gRolesOf s) = true
  og : OGLaws s lay (rolesOf s) (pRolesOf s) (bankRolesOf s) (cpnRolesOf s) (gRolesOf s) A
  complOK : complOK s (rolesOf s) (pRolesOf s) lay (bankRolesOf s) (nRolesOf s) = true
  compl : ComplLaws s (rolesOf s) (pRolesOf s) lay (bankRolesOf s) (nRolesOf s) A

/-- **The further identities of `moreQ` from the laws of the roles** and the vanishing of the unmarked root
readings off `R₀`. -/
theorem moreQ_ids_of_laws (hl : (evenAug s lay).Lits L A) (c : SheetCode) (d : CycCode) (h : RolesLaws s lay A d)
    (hz : ∀ e ∈ uzeroIds s lay, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    ∀ e ∈ moreQ c (some d) s lay, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  intro e he
  simp only [moreQ, moreG, moreP, moreV, moreU, moreT, moreC, moreE, List.mem_append] at he
  rcases he with ((((((((((he | he) | he) | he) | he) | he) | he) | he) | he) | he) | he)
  · simp only [moreOf, h.rolesOK, ↓reduceIte] at he
    exact roleIds_of_laws hl h.rolesOK h.roles e he
  · simp only [entOf, Option.elim, h.entOK, ↓reduceIte] at he
    exact entIds_of_laws hl h.entOK h.ent h.trans e he
  · simp only [blockGenOf, h.blocksGen, ↓reduceIte] at he
    exact absurd he List.not_mem_nil
  · simp only [cpnOf, Option.elim, h.cpnOK, ↓reduceIte] at he
    exact cpnIds_of_laws hl h.cpnOK h.cpn h.trans e he
  · simp only [baseOf, h.baseOK, ↓reduceIte, List.mem_append] at he
    rcases he with he | he
    · exact dualCubeIds_of_laws hl h.rolesOK h.dual e he
    · exact oneCubeIds_of_laws hl h.rolesOK h.one e he
  · simp only [bankOf, h.bankOK, ↓reduceIte] at he
    have hb := h.bankOK
    rw [Bool.and_eq_true] at hb
    exact bankIds_of_laws hl hb.1 h.bank e he
  · simp only [udecOf, h.udecOK, ↓reduceIte] at he
    exact udecIds_of_laws hl h.udecOK h.udec e he
  · exact hz e he
  · simp only [pcOf, h.pcOK, ↓reduceIte] at he
    exact pcIds_of_laws hl h.pcOK h.pc e he
  · simp only [ogOf, h.ogOK, ↓reduceIte] at he
    exact ogIds_of_laws hl h.ogOK h.og e he
  · simp only [complOf, h.complOK, ↓reduceIte] at he
    exact complIds_of_laws hl h.complOK h.compl e he

end SymPlGH.Decision.Even.Exist
