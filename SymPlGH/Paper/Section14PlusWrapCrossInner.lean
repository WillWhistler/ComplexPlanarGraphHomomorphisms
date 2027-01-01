module

public import SymPlGH.Paper.Section14PlusWrapCrossNilChi
public import SymPlGH.Paper.Section14PlusWrapBandInnerFrontOn

/-!
# The parts of a crossing wrap: identities, forced crossings, the front of the disc inside (Lemma 14.51)

At a crossing wrap `.wrap p Y χ da` of the family of discs of `D⁺`: the identities of the port expand to identities
(`plusIdOnly_of_expand_idPorts`), the crossings and the cups are forced (`forced_flatten_of_shape`,
`forced_cupPorts`), the front of the expansion of `da` has the length of its front (`plusCross_inner_length_on`) and the
numbers of the front of the disc inside are those of the front of the wrap past the left letters of the string
(`plusCross_inner_front_on`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

attribute [local instance] Classical.propDecidable

section Generic

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Xe : CompressedExpansion P.R.signature)

/-- **The identities of a list of ports expand to identities.** -/
theorem plusIdOnly_of_expand_idPorts : ∀ (ps : List (ℕ × Bool)) {E : Σ u v, OExpr P.R.signature u v} {qs : List ℕ},
    CExpr.expandVars Xe (Cat.plusProgram ws) (Cat.idPorts ws ps) = some (E, qs) → Expr.IdOnly E.2.2
  | [], E, qs, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      trivial
  | [_], E, qs, h => by
      simp only [PlusCatalogue.idPorts, CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      trivial
  | _ :: p' :: ps, E, qs, h => by
      obtain ⟨_, _, _, _, _, _, _, _, h₁, h₂, rfl, -⟩ := expandVars_tensor_inv h
      refine ⟨?_, plusIdOnly_of_expand_idPorts (p' :: ps) h₂⟩
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at h₁
      obtain ⟨h₁, -⟩ := h₁
      cases h₁
      trivial

theorem forced_idPorts : ∀ ps : List (ℕ × Bool), (Cat.idPorts ws ps).Forced
  | [] => trivial
  | [_] => trivial
  | _ :: p' :: ps => ⟨trivial, forced_idPorts (p' :: ps)⟩

theorem forced_crossRight (s c : Bool) : ∀ ps : List (ℕ × Bool), (Cat.crossRight ws s c ps).Forced
  | [] => trivial
  | _ :: ps => ⟨⟨⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩,
      forced_idPorts Cat ws ps⟩, trivial, forced_crossRight s c ps⟩

theorem forced_crossLeftRev (s c : Bool) : ∀ ps : List (ℕ × Bool), (Cat.crossLeftRev ws s c ps).Forced
  | [] => trivial
  | _ :: ps => ⟨⟨forced_idPorts Cat ws _, trivial⟩, forced_crossLeftRev s c ps, trivial⟩

theorem forced_crossDualExpr (s : Bool) (ps : List (ℕ × Bool)) : (crossDualExpr Cat ws s ps).Forced :=
  ⟨⟨trivial, forced_idPorts Cat ws ps, trivial⟩, ⟨trivial, forced_crossLeftRev Cat ws s false _, trivial⟩,
    trivial, forced_idPorts Cat ws ps, trivial⟩

theorem forced_flatten_sideChi (q : ℕ × Bool) : ∀ o : Option (RotSide P),
    (flatten Cat ws (sideChi Cat ws q o)).Forced
  | none => forced_idPorts Cat ws _
  | some _ => ⟨⟨forced_idPorts Cat ws _, forced_crossRight Cat ws _ _ _⟩, forced_crossDualExpr Cat ws _ _,
      forced_idPorts Cat ws _⟩

/-- **The crossings of a crossing wrap are forced.** -/
theorem forced_flatten_of_shape {p : Word} {chi : Term Letter (Section14Composite.Piece P)} {Y : Word}
    (h : PlusCrossChiShape Cat ws p chi Y) : (flatten Cat ws chi).Forced := by
  rcases h with ⟨s, q, -, rfl, -⟩ | ⟨oR, oL, q, -, rfl, -⟩
  · exact ⟨⟨forced_idPorts Cat ws _, forced_crossRight Cat ws _ _ _⟩,
      ⟨forced_idPorts Cat ws _, forced_crossRight Cat ws _ _ _, forced_idPorts Cat ws _⟩,
      forced_crossDualExpr Cat ws _ _, forced_idPorts Cat ws _⟩
  · exact ⟨⟨forced_idPorts Cat ws _, forced_flatten_sideChi Cat ws q oL⟩,
      forced_flatten_sideChi Cat ws q oR, forced_idPorts Cat ws _⟩

theorem forced_cupPorts :
    ∀ ps : List (ℕ × Bool), (Cat.cupPorts ws ps).Forced
  | [] => trivial
  | [_] => trivial
  | _ :: p' :: ps => ⟨trivial, trivial, forced_cupPorts (p' :: ps), trivial⟩


end Generic

section Slots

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

local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)
local notation "𝐃𝐢" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

variable (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))

set_option maxHeartbeats 4000000 in
/-- **The front of the expansion of the disc inside a crossing wrap has the length of its front.** -/
theorem plusCross_inner_length_on (r₀ : Record) {ws : WordProgram}
    (hws : ws = (concreteCat X).plusProgram r₀.program) {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    {Δ : 𝐃𝐢} (hv : Δ.Valid (𝐊 r₀)) (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    {leaf : 𝐃𝐢 → Bool} {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐢}
    {pa : List Step} (hm : (Disc.wrap p Y chi da, pa) ∈ discPrunedFamily leaf Δ)
    {up vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature up vd} {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨up, vd, ed⟩, pd)) :
    vd.length = dFrontLen List.length da := by
  subst hws
  obtain ⟨hs, hv'⟩ := Disc.family_sub (𝐊 r₀) Δ hv _ (mem_family_of_mem_discPruned leaf Δ _ hm)
  change (Δ.term (𝐊 r₀)).sub pa = some ((Disc.wrap p Y chi da).term (𝐊 r₀)) at hs
  have hs' : (Δ.term (𝐊 r₀)).sub (pa ++ wrapSteps) = some (da.term (𝐊 r₀)) := by
    rw [sub_path hs]; simp [Disc.term, Term.sub, wrapSteps]
  have hda := partsDen_at_sub hd hs'
  have hva : da.Valid (𝐊 r₀) := hv'.1
  obtain ⟨e₀, ps₀, h₀⟩ := expandVars_at_disc h hda hva
  have hx := Option.some.inj (he.symm.trans h₀)
  have hvd : vd = (da.front (𝐊 r₀)).map (𝐥𝐨) := congrArg (fun y => y.1.2.1) hx
  rw [hvd, List.length_map, dFrontLen_length (𝐊 r₀)]

set_option maxHeartbeats 4000000 in
/-- **The numbers of the front of the disc inside a crossing wrap** are those of the front of the wrap past the left
letters of the string. -/
theorem plusCross_inner_front_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c)
    (hidt : t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃)) {Δ : 𝐃𝐢} {leaf : 𝐃𝐢 → Bool} {p Y : List Letter}
    {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))} {da : 𝐃𝐢}
    {pa : List Step} (hm : (Disc.wrap p Y chi da, pa) ∈ discPrunedFamily leaf Δ)
    (vd : List (Fin (𝐔).letters)) (hl : vd.length ≤ dFrontLen List.length da) (z : t.Tuple) :
    frontOfNums vd (plusFrontVarNumsOn X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ (pa ++ wrapSteps)) z) =
      frontOfNums vd (fun m => plusFrontVarNumsOn X r₀ t hidt (plusKeyFrontVars X r₀ t.E leaf Δ pa) z
        (m + Y.length)) := by
  refine (wrapInnerFront leaf (plusCapV (concreteCat X) r₀.program (𝐡𝐝) t.E) Δ hm vd hl
    (plusPresNum ws t.hE hidt z)).trans ?_
  exact congrArg (frontOfNums vd) (funext fun m => by rw [Nat.add_comm]; rfl)

/-- A regrouped cast of a composite keeps the consistency of its labels. -/
theorem plus_consistent_castComp (ρ : Equiv.Perm 𝐕) {P u u' v w : List (Fin (𝐔).letters)}
    (F : Expr (𝐔).withMirrors.signature P u') (h : u = u') (f : Expr (𝐔).withMirrors.signature u v)
    (g : Expr (𝐔).withMirrors.signature v w)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (Expr.comp F (SymPlGH.Record.Direct.castSource h (Expr.comp f g))))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      (Expr.comp F (SymPlGH.Record.Direct.castSource h (Expr.comp f g))) μ) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      (Expr.comp F (Expr.comp (SymPlGH.Record.Direct.castSource h f) g)) (μ.1, μ.2.1, castCompLab h f g μ.2.2) := by
  subst h
  exact hc

/-- A gate read on a regrouped output word keeps the consistency of its labels. -/
theorem plus_consistent_castGate (ρ : Equiv.Perm 𝐕) {P Qw Q' U w : List (Fin (𝐔).letters)} (hQ : Qw = Q')
    (h : U = Qw) (G : Expr (𝐔).withMirrors.signature P Qw) (W : Expr (𝐔).withMirrors.signature U w)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (Expr.comp G (SymPlGH.Record.Direct.castSource h W)))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      (Expr.comp G (SymPlGH.Record.Direct.castSource h W)) μ) :
    (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (𝐀) (𝐚𝐜𝐭) (𝐫𝐝) ρ
      (Expr.comp (bandCastOut hQ G) (SymPlGH.Record.Direct.castSource (h.trans hQ) W)) (castGateLab hQ h G W μ) := by
  subst hQ
  exact hc

end Slots

end SymPlGH.Paper.Section14Record
