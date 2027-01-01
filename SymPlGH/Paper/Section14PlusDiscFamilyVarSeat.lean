module

public import SymPlGH.Paper.Section14PlusDiscNodeInvRoot

/-! # The root simulation with one reference seat per visited node

The witness stays outside the simulation invariant. Each recursive call may use the same
descent of the reference seat as the corresponding reader step. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

section RootAsm

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃
local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
variable {seat : ℕ → ℕ → Prop}

local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → seat a o' → 𝐈𝐧𝐯 a o'

theorem Record.letterStepSimOnS_of_seatedKinds (hshape : ExprsTgtShape r.exprs)
    (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hseat : seat r.rootNode 0)
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hcup : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hident : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hjuxt : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hmtensor : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (happly : ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hscalar : ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hmcomp : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) → (𝐏𝐫𝐞 i) → seat i o → 𝐈𝐧𝐯 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐏𝐫𝐞 i) → seat i o →
      𝐈𝐧𝐯 i o)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act inProgram outP X (𝐖) passes 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U := by
  suffices hi : ∀ i o, WrapNodeAt Cat K r i o → seat i o → 𝐈𝐧𝐯 i o from
    Record.letterStepSimOnS_of_nodeInv hΔ hx (hi r.rootNode 0 hw hseat).1 hent
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro o hw hs
    by_cases hi : i < r.exprs.length
    · have he : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
      cases h : r.exprs[i] with
      | fixed t s g => exact hfixed i o t s g hw (h ▸ he) ih hs
      | fixedMap t s g => exact hfixedMap i o t s g hw (h ▸ he) ih hs
      | cup p => exact hcup i o p hw (h ▸ he) ih hs
      | ident p => exact hident i o p hw (h ▸ he) ih hs
      | juxt a b => exact hjuxt i o a b hw (h ▸ he) ih hs
      | mtensor a b => exact hmtensor i o a b hw (h ▸ he) ih hs
      | placeCup p a n => exact hplaceCup i o p a n hw (h ▸ he) ih hs
      | rotate a k => exact hrotate i o a k hw (h ▸ he) ih hs
      | close a n p => exact hclose i o a n p hw (h ▸ he) ih hs
      | apply m a => exact happly i o m a hw (h ▸ he) ih hs
      | scalar c a => exact hscalar i o c a hw (h ▸ he) ih hs
      | detached t w => exact hdetached i o t w hw (h ▸ he) ih hs
      | mcomp a b => exact hmcomp i o a b hw (h ▸ he) ih hs
      | bend a k => exact absurd (List.mem_of_getElem? he) (by rw [h]; exact hshape.noBend a k)
      | rotMap tR tL j k => exact hrotMap i o tR tL j k hw (h ▸ he) ih hs
      | transport p w inv =>
          refine Record.nodeInv_of_none ?_
          rw [partsAt'_eq_env Cat leg cands K r i hi, h,
            nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
          rfl
    · exact Record.nodeInv_of_none (partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi))


end RootAsm

end SymPlGH.Paper.Section14Record
