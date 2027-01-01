module

public import SymPlGH.Paper.Section14PlusC1CodeKey
public import SymPlGH.Paper.Section14PlusC1PresRoot

/-!
# The codes of the variables of the local tensor of an entry of Rule 1 read off the label of its key (Lemma 14.36)

At an entry `(local u (some l) b, p)` of the family of the closed disc with seams of the root, the key with names
`c1KeyT` whose further variables begin with the variables of `T` with the keys of the local variables (`c1VarIdxT` at
the indices `entryVarIds` of the local variables, in their order) gives, read at the place `|ti|` of the name
component, the code of the tuple of the disc at every variable of the window of the local tensor
(`c1Hcode_root`): the clause of the codes of the facts of the programs of Rule 1 (Lemma 14.50).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.StepsDiscs

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X (routeTyping X) (concExtra X)) (le_refl _)
  (plusTD_laws X (routeTyping X) (concExtra X))
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)

/-- **The further variable at the place `i` of the key from the pair indices** stands at the place `|ti| + i` of its
name component, as its pair index. -/
theorem c1KeyT_getElem?_var (atoms : PlusLabKey X) (ti js rest : List ℕ) {i : ℕ} (hi : i < js.length) :
    (c1KeyT X atoms ti (js ++ rest)).2[ti.length + i]? = some (2 * js[i] + 1) := by
  have hl : (ti.filter fun i => i % 2 == 0).length + (ti.filter fun i => i % 2 == 1).length = ti.length := by
    induction ti with
    | nil => rfl
    | cons a l ih =>
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega
  simp only [c1KeyT, ← List.append_assoc]
  rw [List.getElem?_append_right (by simp only [List.length_append]; omega), List.length_append, hl,
    Nat.add_sub_cancel_left, List.map_append, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

variable {X}

/-- The keys of the expansion of the record. -/
local notation "𝐤𝐓" => Record.textKeys (concreteCat X) (recordKit X Cp.tagPeriod) rotT r
/-- The keys of the disc of the node `root`. -/
local notation "𝐤𝐃" => Record.discKeys' (concreteCat X) (recordKit X Cp.tagPeriod) (plusSeamCands X) r rotD root

set_option maxHeartbeats 8000000 in
/-- **The codes of the variables of the window of the local tensor of an entry of Rule 1 read off the label of its
key** (Lemma 14.50, the clause of the codes): at an entry `(local u (some l) b, p)` of the family of the closed disc
with seams of the root, for the key `c1KeyT atoms ti (js ++ rest)` with `js` the variables of `T` with the keys of the
local variables in their order, at every tuple `zT` of `Inv` of `T` the code read off the label of the key at the place
`|ti| + (place among the local variables)` is the code of the tuple of the disc at every variable of the window. -/
theorem c1Hcode_root {x : Input D} {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
    (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (t : PlusClosedText X Cp r) (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    (s₁ : Fin 𝐝) (ok : plusTextTupleOf t.hE → Prop)
    (hpair : ∀ v v', keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = some v' →
      (Expr.kindIdx tD.E)[tD.ps.get v]? = (Expr.kindIdx t.E)[t.ps.get v']? ∨ ReaderPairOK t.hE tD.hE 𝐤𝐓 𝐤𝐃 v v')
    (hβ : ∀ v : Fin tD.ps.length, keyVarMap (psT := t.ps) 𝐤𝐓 𝐤𝐃 v = none →
      ((𝐂𝐋).kindBlocks (textLabelCode 𝐓𝐃)
        ((𝐓𝐋𝐔).liftKindAt 1 tD.E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) tD.hE v)).kindIndex
        (textLabelCode 𝐓𝐃 1)).isSome)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) = some (⟨a, b', el⟩, qs))
    (words : List GroupWordNode) {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (atoms : PlusLabKey X) (ti rest : List ℕ)
    (hMl : (c1KeyT X atoms ti ((entryVarIds (entryVarCounts tD.Δ.family) p).map
      (c1VarIdxT 𝐤𝐓 𝐤𝐃 t.ps.length) ++ rest)).2.length ≤ M)
    {zT : plusTextTupleOf t.hE}
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words zT)
    (J : Fin tD.ps.length) (hlo : offAt tD.E p + 1 ≤ tD.ps.get J)
    (hhi : tD.ps.get J < offAt tD.E p + 1 + Expr.arity el) :
    c1CodeF X r₁ r₂ (c1KeyT X atoms ti ((entryVarIds (entryVarCounts tD.Δ.family) p).map
        (c1VarIdxT 𝐤𝐓 𝐤𝐃 t.ps.length) ++ rest)).2.length ti.length
        (entryVarIds (entryVarCounts tD.Δ.family) p)
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyT X atoms ti
          ((entryVarIds (entryVarCounts tD.Δ.family) p).map (c1VarIdxT 𝐤𝐓 𝐤𝐃 t.ps.length) ++ rest))
          zT) J =
      plusCodes (runWs X Cp r) tD.hE ((plusRunBridge' (plusSeamCands X) rotT rotD root t tD
        (fun _ => plusFillTuple tD.hE (fun _ => some (textLabelCode 𝐓𝐃 1)) s₁) ok).tuple zT) J := by
  obtain ⟨-, hwj, -⟩ := c1Win_root X H h tD hΔ hfam hl
  have hk : tD.ps.get J - 1 - offAt tD.E p < Expr.arity el := by omega
  have hidx := hwj J _ hk (by omega)
  -- the variable is among the local variables
  obtain ⟨hv, -, -⟩ := c1Win_root X H h tD hΔ hfam hl
  have hq : tD.ps.get J - 1 - offAt tD.E p ∈ qs := (hv _ hk).2 ⟨J, by omega⟩
  have hlen : (entryVarIds (entryVarCounts tD.Δ.family) p).idxOf (J : ℕ) <
      (entryVarIds (entryVarCounts tD.Δ.family) p).length := by
    rw [hidx]
    have h1 := List.idxOf_lt_length_iff.mpr hq
    have hcnt : (entryVarIds (entryVarCounts tD.Δ.family) p).length = qs.length := by
      obtain ⟨hv', -, hs'⟩ := c1HidTurns_root_facts X H h tD hΔ
      obtain ⟨h₁, hcnt⟩ := varPosition_local 𝐂 r.program hv' hs' hfam
      rw [entryVarIds, List.length_range', hcnt]
      exact CExpr.length_varKinds _ _ _ hl
    omega
  have hmem := List.idxOf_lt_length_iff.mp hlen
  have hpos := c1KeyT_getElem?_var X atoms ti ((entryVarIds (entryVarCounts tD.Δ.family) p).map
    (c1VarIdxT 𝐤𝐓 𝐤𝐃 t.ps.length)) rest (i := (entryVarIds (entryVarCounts tD.Δ.family) p).idxOf (J : ℕ))
    (by simpa using hlen)
  rw [List.getElem_map, List.getElem_idxOf] at hpos
  rw [c1CodeF_plusPairLab X r t words hK hM h12 hid _ hMl _ _ J _ hpos,
    plusCodes_runBridge'_fill (plusSeamCands X) rotT rotD root t tD s₁ ok hpair hβ words hz J]

end SymPlGH.Paper.Section14Record
