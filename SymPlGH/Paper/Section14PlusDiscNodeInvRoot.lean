module

public import SymPlGH.Paper.Section14PlusDiscNodeInv
public import SymPlGH.Paper.Section14RecordExprsTgtShape

/-!
# The matching of the steps from the invariants of the nodes (Section 14.10, Lemma 14.47)

The invariant of a node (`Record.NodeInv`: its disc, its construction (C1) and its local tensor in its port, each
simulated at its places in the disc of the root) follows, node by node, from the invariants of the earlier nodes
(`Record.nodeInv_of_step`, a strong induction over the nodes standing in `D⁺`). At the root it gives the matching of
the steps of `D⁺` in the written-out disc of the root, at every pair of tuples (`Record.letterStepSimOnS_of_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  (ext : ExtLetterEs) (extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ))
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr P.R.signature → H)
  (X : CompressedExpansion P.R.signature) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (U : ℕ × ℕ → Prop)
  (yT yD : List (Fin d)) (Δr : Disc Letter (Section14Composite.Piece P))

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐜𝐃" => flatten Cat r.program (Δr.term (𝐊))
local notation "𝐌" => Record.letterMapD' Cat K r leg cands ext extMap 𝐜𝐃

/-- **The invariant of the node `i` standing at the leaf `o`**: its disc, its construction (C1) and its local tensor in
its port are simulated at their places in the disc of the root. -/
def Record.NodeInv (i o : ℕ) : Prop :=
  Record.NodeInvDisc Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o ∧
    Record.NodeInvBody Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o ∧
    Record.NodeInvPort Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o

variable {Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr}

/-- **The invariants of all nodes standing in `D⁺`**, from the step of one node given the invariants of the earlier
nodes standing in `D⁺`. -/
theorem Record.nodeInv_of_step
    (hstep : ∀ i o, WrapNodeAt Cat K r i o →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' →
        Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr a o') →
      Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o) :
    ∀ i o, WrapNodeAt Cat K r i o →
      Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun o hw => hstep i o hw fun a ha o' hw' => ih a ha o' hw'

/-- **The matching of the steps of `D⁺` in the written-out disc of the root** up to sorts, from the step of the nodes. -/
theorem Record.letterStepSimOnS_of_step (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hstep : ∀ i o, WrapNodeAt Cat K r i o →
      (∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' →
        Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr a o') →
      Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr i o)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act inProgram outP X (𝐖) passes 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U :=
  Record.letterStepSimOnS_of_nodeInv hΔ hx (Record.nodeInv_of_step hstep r.rootNode 0 hw).1 hent

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr P.R.signature → H}
  {X : CompressedExpansion P.R.signature} {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {U : ℕ × ℕ → Prop}
  {yT yD : List (Fin d)} {Δr : Disc Letter (Section14Composite.Piece P)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐈𝐧𝐯" => Record.NodeInv Cat K r leg cands ext extMap T code act inProgram outP X passes U yT yD Δr
/-- The invariants of the earlier nodes standing in `D⁺`. -/
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐈𝐧𝐯 a o'

/-- **A node without parts** has its invariant (there is no place of any part). -/
theorem Record.nodeInv_of_none {i o : ℕ} (h : Record.partsAt' Cat leg cands K r i = ⟨none, none, none⟩) : 𝐈𝐧𝐯 i o := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ hl; obtain ⟨Δ, hΔ, -⟩ := hl; rw [h] at hΔ; cases hΔ
  · intro _ _ _ _ _ _ _ _ _ hl; obtain ⟨b, hb, -⟩ := hl; rw [h] at hb; cases hb
  · intro _ _ _ _ _ _ hl; obtain ⟨ht, -⟩ := hl; rw [h] at ht; cases ht

/-- **The step of one node, from the steps of each kind of node**: a transport has no parts; every other kind gives
the invariant of the node from the invariants of the earlier nodes. -/
theorem Record.step_of_kinds
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hcup : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hident : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hjuxt : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hmtensor : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) →
      𝐈𝐧𝐯 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (happly : ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hscalar : ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hmcomp : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hbend : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.bend a k) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐏𝐫𝐞 i) →
      𝐈𝐧𝐯 i o) :
    ∀ i o, WrapNodeAt Cat K r i o → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o := by
  intro i o hw ih
  by_cases hi : i < r.exprs.length
  · have he : r.exprs[i]? = some r.exprs[i] := List.getElem?_eq_getElem hi
    cases h : r.exprs[i] with
    | fixed t s g => exact hfixed i o t s g hw (h ▸ he) ih
    | fixedMap t s g => exact hfixedMap i o t s g hw (h ▸ he) ih
    | cup p => exact hcup i o p hw (h ▸ he) ih
    | ident p => exact hident i o p hw (h ▸ he) ih
    | juxt a b => exact hjuxt i o a b hw (h ▸ he) ih
    | mtensor a b => exact hmtensor i o a b hw (h ▸ he) ih
    | placeCup p a n => exact hplaceCup i o p a n hw (h ▸ he) ih
    | rotate a k => exact hrotate i o a k hw (h ▸ he) ih
    | close a n p => exact hclose i o a n p hw (h ▸ he) ih
    | apply m a => exact happly i o m a hw (h ▸ he) ih
    | scalar c a => exact hscalar i o c a hw (h ▸ he) ih
    | detached t w => exact hdetached i o t w hw (h ▸ he) ih
    | mcomp a b => exact hmcomp i o a b hw (h ▸ he) ih
    | bend a k => exact hbend i o a k hw (h ▸ he) ih
    | rotMap tR tL j k => exact hrotMap i o tR tL j k hw (h ▸ he) ih
    | transport p w inv =>
        refine Record.nodeInv_of_none ?_
        rw [partsAt'_eq_env Cat leg cands K r i hi, h,
          nodePartsWith_of_ne _ _ _ _ _ _ _ _ _ _ (by intro _ _ _ _ h; cases h)]
        rfl
  · exact Record.nodeInv_of_none (partsAt'_of_ge Cat leg cands K r (Nat.le_of_not_lt hi))

end SymPlGH.Paper.Section14Record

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
local notation "𝐏𝐫𝐞" i => ∀ a, a < i → ∀ o', WrapNodeAt Cat K r a o' → 𝐈𝐧𝐯 a o'

/-- **The matching of the steps of `D⁺` in the written-out disc of the root from the steps of the kinds of nodes**,
at records whose expressions have no bend (`ExprsTgtShape`). -/
theorem Record.letterStepSimOnS_of_kinds (hshape : ExprsTgtShape r.exprs)
    (hΔ : (Record.partsAt' Cat leg cands K r r.rootNode).disc = some Δr)
    (hx : Record.xAt Cat K r r.rootNode = Record.plusD Cat K r) (hw : WrapNodeAt Cat K r r.rootNode 0)
    (hfixed : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixed t s g) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hfixedMap : ∀ i o t s g, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.fixedMap t s g) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hcup : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.cup p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hident : ∀ i o p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.ident p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hjuxt : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.juxt a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hmtensor : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mtensor a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hplaceCup : ∀ i o p a n, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.placeCup p a n) → (𝐏𝐫𝐞 i) →
      𝐈𝐧𝐯 i o)
    (hrotate : ∀ i o a k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotate a k) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hclose : ∀ i o a n p, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.close a n p) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (happly : ∀ i o m a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.apply m a) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hscalar : ∀ i o c a, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.scalar c a) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hdetached : ∀ i o t w, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.detached t w) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hmcomp : ∀ i o a b, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.mcomp a b) → (𝐏𝐫𝐞 i) → 𝐈𝐧𝐯 i o)
    (hrotMap : ∀ i o tR tL j k, WrapNodeAt Cat K r i o → r.exprs[i]? = some (.rotMap tR tL j k) → (𝐏𝐫𝐞 i) →
      𝐈𝐧𝐯 i o)
    (hent : ∀ x a, U x → LeafEntry T inProgram outP X (𝐖) 1 (Record.plusD Cat K r) 0 x a →
      ∃ a', LeafEntry T inProgram outP X (𝐖) 1 (𝐜𝐃) 0 (𝐌 x) a' ∧ RT.letterSort a' = RT.letterSort a) :
    LetterStepSimOnS T code act inProgram outP X (𝐖) passes 1 (Record.plusD Cat K r) (𝐜𝐃) yT yD (𝐌) U :=
  Record.letterStepSimOnS_of_step hΔ hx hw
    (Record.step_of_kinds hfixed hfixedMap hcup hident hjuxt hmtensor hplaceCup hrotate hclose happly hscalar
      hdetached hmcomp
      (fun _ _ a k _ he _ => absurd (List.mem_of_getElem? he) (hshape.noBend a k)) hrotMap) hent

end RootAsm

end SymPlGH.Paper.Section14Record
