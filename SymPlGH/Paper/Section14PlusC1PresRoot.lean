module

public import SymPlGH.Paper.Section14PlusC1PresProg
public import SymPlGH.Paper.Section14PlusC1WinReaders
public import SymPlGH.Paper.Section14PlusDiscFamilyVarCand
public import SymPlGH.Paper.Section14PlusDiscFamilyLocalTurnOn
public import SymPlGH.Paper.Section14PlusExpReaders

/-!
# The prescription program at an entry of Rule 1 of the disc with seams of the root (proof of Lemma 14.36)

At an entry `(local u (some l) b, p)` of the family of the closed disc with seams of the root, whose local tensor
written out expands to `el` with the variables `qs`, the prescription program (`c1PresP`) printing the local variables
`qs` and the readers `readSlots el` of `el` prints, at every local coordinate of `el` and every local label, the
prescription read off the local label (`c1PresOf`) at the coordinate `k + 1 + offAt E p` of the text, with the codes
`c1CodeF` read at the places of the variables among the indices `entryVarIds` of the local variables and
the names `c1NameF` (`c1PresP_hpres_root`): the hypothesis `hpres` of `c1BankVecP_keyLam_win`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB)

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

local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐀" => Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐟𝐥" => flatten 𝐂 r.program
local notation "𝐊₀" => plusKinds 𝐂 r.program
local notation "𝐖" => 𝐂.plusProgram r.program

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- **The window of the local tensor of an entry of the disc with seams of the root**: with `o = offAt E p`, the
local coordinate `k` of the expansion `el` of the local tensor is the coordinate `k + 1 + o` of the text; it is a
variable of the text exactly when it is a local variable, the place of the variable among the indices `entryVarIds` of
the local variables is its place among the local variables, and off the local variables it is a reader exactly when it
is a reader slot of `el`. -/
theorem c1Win_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs)) :
    (∀ k < Expr.arity el, (k ∈ qs ↔ ∃ J : Fin tD.ps.length, tD.ps.get J = k + 1 + offAt tD.E p)) ∧
    (∀ (J : Fin tD.ps.length) (k : ℕ), k < Expr.arity el → tD.ps.get J = k + 1 + offAt tD.E p →
      (entryVarIds (entryVarCounts tD.Δ.family) p).idxOf (J : ℕ) = qs.idxOf k) ∧
    (∀ k < Expr.arity el, k ∉ qs →
      (k ∈ readSlots el ↔ ∃ x, (𝐓𝐋𝐔).kindAt 1 tD.E (k + 1 + offAt tD.E p) = .reader x)) := by
  obtain ⟨hv, _, hs⟩ := c1HidTurns_root_facts X H h tD hΔ
  have h₀ : VarsAt (.comp (𝐟𝐥 l) (𝐟𝐥 (b.term 𝐊₀))) (𝐟𝐥 (tD.Δ.term 𝐊₀)) p
      (entryVarBase (entryVarCounts tD.Δ.family) p) := (varPosition_disc 𝐂 r.program hv hs hfam).1
  obtain ⟨h₁, hcnt⟩ := varPosition_local 𝐂 r.program hv hs hfam
  have he : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 (tD.Δ.term 𝐊₀)) = some (⟨[], [], tD.E⟩, tD.ps) := tD.hE
  have hoff : offAt tD.E (p ++ [.compL]) = offAt tD.E p + 1 := h₀.leftOffset he
  have hlen : (CExpr.varKinds (𝐟𝐥 l)).length = qs.length := CExpr.length_varKinds _ _ _ hl
  have hids : entryVarIds (entryVarCounts tD.Δ.family) p =
      List.range' (entryVarBase (entryVarCounts tD.Δ.family) p) qs.length := by
    rw [entryVarIds, hcnt, hlen]
  have hshift : ∀ k : Fin qs.length, tD.ps[entryVarBase (entryVarCounts tD.Δ.family) p + k.val]? =
      some (qs.get k + (offAt tD.E p + 1)) := fun k => by rw [← hoff]; exact h₁.shift he hl k
  have har : subArity tD.E (p ++ [.compL]) = Expr.arity el := h₁.arity he hl
  have hwin : ∀ J : Fin tD.ps.length, (J : ℕ) ∈ List.range' (entryVarBase (entryVarCounts tD.Δ.family) p)
      qs.length ↔ offAt tD.E p + 1 ≤ tD.ps.get J ∧ tD.ps.get J < offAt tD.E p + 1 + Expr.arity el := by
    intro J
    rw [← hlen, ← (h₁.spec he J), har, hoff]
  have hqs : qs.Pairwise (· < ·) := (CExpr.expandVars_spec _ _ _ hl).1
  have hrd := (h₁.readSlots_win he hl).2
  refine ⟨fun k hk => ?_, fun J k hk hJ => ?_, fun k hk _ => ?_⟩
  · rw [c1WinVars_mem hshift hwin hk]
    exact exists_congr fun J => by constructor <;> intro e <;> omega
  · rw [hids]
    exact c1WinVars_idxOf hqs hshift hwin hk J (by omega)
  · rw [kindAt_reader_iff (𝐓𝐋𝐔) 1 tD.E, ← (hrd k hk)]
    simp only at hoff ⊢
    rw [hoff, show offAt tD.E p + 1 + k = k + 1 + offAt tD.E p by omega]

/-- **The prescription program at an entry of the disc with seams of the root prints the prescription read off the
local label** (the hypothesis `hpres` of `c1BankVecP_keyLam_win`): where the programs of the local variables and of the
readers print the variables `qs` and the reader slots of the expansion `el` of the local tensor written out, at every
local coordinate `k` of `el` and every local label `l'` below `rr`, the program prints `c1PresOf` at the coordinate
`k + 1 + offAt E p` of the text, with the codes `c1CodeF` at the places among `entryVarIds` and the names `c1NameF`. -/
theorem c1PresP_hpres_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    (tD : PlusDiscText X Cp r) (hΔ : tD.IsRoot' (plusSeamCands X) root)
    {u : Word} {l : Term Letter 𝐀} {b : Body Letter 𝐀} {p : List Step}
    (hfam : (Disc.local u (some l) b, p) ∈ tD.Δ.family)
    {a b' : List (Fin (𝐔).letters)} {el : Expr (𝐔).signature a b'} {qs : List ℕ}
    (hl : CExpr.expandVars 𝐗 𝐖 (𝐟𝐥 l) = some (⟨a, b', el⟩, qs))
    {I : Type} {eI : BitEncoding I} (vLP rLP hLP : Program I (List ℕ) eI (listBitEncoding NB))
    (sLP : Program I (List (𝐓𝐃).sorts) eI (listBitEncoding (finTypeBits (𝐓𝐃).sorts)))
    (nAP nNP P0P P1P : Program I ℕ eI NB) (r₁ r₂ rr B : ℕ) (hr : 0 < rr) (hB : 0 < B) (s₀ : (𝐓𝐃).sorts) (y : I)
    (hvL : vLP.run y = qs) (hrL : rLP.run y = readSlots el)
    (hA : nAP.run y < B) (hN : nNP.run y < B) (hv : ∀ a < (vLP.run y).length, P0P.run y + a < B)
    (hh : ∀ t < (hLP.run y).length, P1P.run y + t < B) :
    ∀ (l' : Fin rr) (k : ℕ), k < Expr.arity el →
      (c1PresP X vLP rLP hLP sLP nAP nNP P0P P1P r₁ r₂ rr B hr hB s₀).run (k, ((l' : ℕ), y)) =
        c1PresOf tD.E tD.ps (c1CodeF X r₁ r₂ (nNP.run y) (P0P.run y) (entryVarIds (entryVarCounts tD.Δ.family) p))
          (c1NameF X r₁ r₂ (nAP.run y) (nNP.run y) (P1P.run y) (hLP.run y) (sLP.run y) s₀ (offAt tD.E p)) l'
          (k + 1 + offAt tD.E p) := by
  intro l' k hk
  obtain ⟨hwv, hwj, hwr⟩ := c1Win_root X H h tD hΔ hfam hl
  rw [c1PresP_run X vLP rLP hLP sLP nAP nNP P0P P1P r₁ r₂ rr B hr hB s₀ y hA hN hv hh l' k, hvL, hrL]
  exact c1PresW_eq X r₁ r₂ _ _ _ _ qs (readSlots el) _ _ _ s₀ l' (offAt tD.E p) (Expr.arity el) hwv hwj hwr hk

end SymPlGH.Paper.Section14Record
