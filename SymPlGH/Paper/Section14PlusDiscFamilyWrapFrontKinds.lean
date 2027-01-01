module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsKeys

/-!
# The kinds at the front of a wrap by one letter (Lemma 14.51, proof of Lemma 14.36)

The two outside readers of a wrap by one letter read the prescribed letters (`plusWrap1_front_kinds`,
`plusWrap1_front_kinds_of_disc`), and the front kinds hold at every pruned position of a valid closed expansion
(`plusFrontKinds_pruned`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record LiftedLetters
open SymPlGH.Record.Direct
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured SymPlGH.Paper.StepsDirections
open PlanarCounting.Statement (ExactFieldPresentation)

/-- The first and last front coordinates of a word with a distinguished letter at each end. -/
theorem FrontKinds.wrap_ends {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ}
    {H : Type} [Group H] {TL : LiftedLetters RD n H} {S : CouponSignature n} {u v : List (Fin n)}
    {E : Expr S u v} {r₀ ρ : H} {a b : Fin n} {vd : List (Fin n)} {fr : List ℕ}
    (hfr : FrontKinds TL E r₀ ρ ([a] ++ (vd ++ [b])) fr) :
    (fr.getD 0 0 < Expr.arity E ∧ TL.kindAt r₀ E (fr.getD 0 0) =
      .reader (TL.lo (leftLift TL.σ [a] (leftLift TL.σ (vd ++ [b]) ρ)) a)) ∧
    (fr.getD (1 + vd.length) 0 < Expr.arity E ∧ TL.kindAt r₀ E (fr.getD (1 + vd.length) 0) =
      .reader (TL.lo (leftLift TL.σ [b] ρ) b)) := by
  refine ⟨⟨hfr.1, hfr.2.1⟩, ?_⟩
  rw [← List.append_assoc] at hfr
  have ht := ((frontKinds_append _ _ _).mp hfr).2
  rw [FrontKinds] at ht
  simpa only [leftLift_nil, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero,
    List.length_append, List.length_singleton] using And.intro ht.1 ht.2.1

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 4000000

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐀" => Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐊" => plusKinds (concreteCat X) ws
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

variable {E : Expr (𝐔).signature [] []} {ρ : Equiv.Perm 𝐕} {x : Letter}
  {vd : List (Fin (𝐔).letters)} {fr : List ℕ}

/-- The two external readers of a one-letter wrap have the prescribed letters,
with no restriction on the right lift of its front. -/
theorem plusWrap1_front_kinds
    (hfr : FrontKinds (𝐓𝐋𝐔) E 1 ρ ([𝐥 x] ++ (vd ++ [𝐥 (dualLetter x)])) fr) :
    (∃ l₃, (𝐓𝐋𝐔).kindAt 1 E (fr.getD 0 0) = .reader ((𝐓𝐋𝐔).lo l₃ (𝐥 x))) ∧
    (∃ l₄, (𝐓𝐋𝐔).kindAt 1 E (fr.getD (1 + vd.length) 0) =
      .reader ((𝐓𝐋𝐔).lo l₄ (𝐥 (dualLetter x)))) := by
  obtain ⟨h₁, h₂⟩ := FrontKinds.wrap_ends hfr
  exact ⟨⟨_, h₁.2⟩, ⟨_, h₂.2⟩⟩

/-- For a front stated using the disc, only the length of its inner word is needed. -/
theorem plusWrap1_front_kinds_of_disc {ws : WordProgram} {u : Word}
    {χ : Term Letter 𝐀} {d : Disc Letter 𝐀}
    (hfr : FrontKinds (𝐓𝐋𝐔) E 1 ρ (((Disc.wrap u [x] χ d).front (𝐊)).map (𝐗).letterOf) fr)
    (hlen : vd.length = (d.front (𝐊)).length) :
    (∃ l₃, (𝐓𝐋𝐔).kindAt 1 E (fr.getD 0 0) = .reader ((𝐓𝐋𝐔).lo l₃ (𝐥 x))) ∧
    (∃ l₄, (𝐓𝐋𝐔).kindAt 1 E (fr.getD (1 + vd.length) 0) =
      .reader ((𝐓𝐋𝐔).lo l₄ (𝐥 (dualLetter x)))) := by
  rw [Disc.front, List.map_append, List.map_append] at hfr
  have h := plusWrap1_front_kinds X (x := x) (vd := (d.front (𝐊)).map (𝐗).letterOf) hfr
  rw [List.length_map] at h
  rwa [hlen]

/-- Front kinds for a pruned position of a valid closed expansion, without
requiring a key or a chosen station. -/
theorem plusFrontKinds_pruned {ws : WordProgram} {dimE : ℕ → ℕ}
    (h : PieceHyps (concreteCat X) ws dimE)
    (leaf : Disc Letter 𝐀 → Bool) {Δ : Disc Letter 𝐀}
    (hv : Δ.Valid (𝐊)) (hfront : Δ.front (𝐊) = [])
    (hd : PartsDen (concreteCat X) ws (Δ.term (𝐊)))
    (hp : PlusPairings (concreteCat X) ws Δ) {ps : List ℕ}
    (hR : CExpr.expandVars (𝐗) ((concreteCat X).plusProgram ws)
      (flatten (concreteCat X) ws (Δ.term (𝐊))) = some (⟨[], [], E⟩, ps))
    {δ : Disc Letter 𝐀} {p : List Step} (hm : (δ,p) ∈ discPrunedFamily leaf Δ) :
    FrontKinds (𝐓𝐋𝐔) E 1 (plusRho (𝐊) (𝐓𝐋𝐔).σ (𝐗).letterOf (Δ.term (𝐊)) 1 p)
      ((δ.front (𝐊)).map (𝐗).letterOf)
      (frontVarsAt leaf (plusCapV (concreteCat X) ws (𝐡𝐝) E) Δ p) := by
  have hcap : ∀ w, (𝐗).cap w =
      some (readCap (𝐥) (letterCapOf (𝐥) (𝐡𝐝)) w) := fun w =>
    congrArg some (wordCapAt_noRail w)
  have hc := plusCapKinds (concreteCat X) ws (𝐡𝐝) hcap (𝐓𝐋𝐔)
    (fun a => routeLifted_σ_lo_dual (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
      (tablePerm_dual D DL DR C X.fixed X.finite) a) h hv hd hp hR 1
  exact frontVarsAt_kinds (𝐓𝐋𝐔) E 1 (𝐊) (𝐗).letterOf leaf _ Δ hv hfront hc hm

end SymPlGH.Paper.Section14Record
