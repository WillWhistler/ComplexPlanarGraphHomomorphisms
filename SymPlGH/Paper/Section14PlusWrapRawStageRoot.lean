module

public import SymPlGH.Paper.Section14PlusWrapRawGate
public import SymPlGH.Paper.Section14PlusWrapBandCupsTop
public import SymPlGH.Paper.Section14PlusWrapBandLetterSlots

/-!
# The labels of the cups and the identities of a band at a closed text have all lists `1` (proof of Lemma 14.36)

At the expansion of a wrap by a band standing with labels `lab` at a position of the closed expression whose compressed
expression is the flattened wrap, the labels of the cups beside the empty identity are the restriction of the
completion of the root at a subexpression without variables, and the labels of the identities of the band are a
completion of an expression without coupons; both have all lists `1` (`plusBand_stageOne_root`). So do the labels of the
band read down at `Q` and read with mirrors (`plusBand_stageOne_mirror`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record EvenProg
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

/-! ## Completions through casts and of identities -/

section Generic

variable {n d : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (code : R.Perms ↪ Fin d)
  {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → R.Perms → R.Perms)

theorem castSourceLabInv_fillL (pres : ℕ → Option (Fin d)) (ρ : H) {u u' v : List (Fin n)} (h : u = u')
    (e : Expr S u v) :
    castSourceLabInv h e (fillL σ code hpos act pres ρ (SymPlGH.Record.Direct.castSource h e)) =
      fillL σ code hpos act pres ρ e := by
  subst h
  rfl

theorem couponLifts_idsE (ρ : H) : ∀ w : List (Fin n), Expr.couponLifts σ ρ (idsE (S := S) w) = []
  | [] => rfl
  | [_] => rfl
  | a :: a' :: w => by
      show (Expr.couponLifts σ _ (Expr.id (S := S) [a])).map _ ++ (Expr.couponLifts σ ρ (idsE (a' :: w))).map _ = []
      rw [couponLifts_idsE ρ (a' :: w)]
      rfl

variable {ι : Type} {fa fb : ι → Fin n}

/-- **The labels of the identities of a band at a completion have all lists `1`**, when the twists fix the unit. -/
theorem bandStageOne_bin_fillL (hone : ∀ l, act l 1 = 1) (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι)
    {w : List (Fin n)} (Y : Expr S [] w) (pres : ℕ → Option (Fin d)) (ρ : H) :
    LabOne _ (castSourceLabInv (bandW_eq fa fb Xs) _ (fillL σ code hpos act pres ρ (bandX rc Xs Y)).2.2).2.1 := by
  have e := castSourceLabInv_fillL σ code hpos act
    (fun i => pres (i + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs))))) ρ
    (bandW_eq fa fb Xs) (Expr.comp (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (bandRightW fb Xs)))
      (Expr.tensor (idsE (bandLeftW fa Xs)) (Expr.tensor Y (idsE (bandRightW fb Xs))
        : Expr S ([] ++ bandRightW fb Xs) (w ++ bandRightW fb Xs))))
  refine (congrArg (fun m => LabOne _ m.2.1) e).mpr ?_
  have hc : ∀ t ∈ Expr.couponLifts σ ρ (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (bandRightW fb Xs))),
      (fun i => pres (i + 1 + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs))))) t.1 = none := by
    intro t ht
    simp only [Expr.couponLifts, couponLifts_idsE, List.map_nil, List.append_nil, List.not_mem_nil] at ht
  exact fillL_labOne σ code hpos act hone
    (fun i => pres (i + 1 + (1 + Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs))))) ρ
    (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (bandRightW fb Xs))) hc

end Generic

open SymPlGH.Core SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 8000000 in
/-- **The labels of the cups and the identities of a band standing in the closed expression have all lists `1`**: at
the expansion of a wrap by a band of listed letters standing with labels `lab` at the position `p` of the closed
expression, where the compressed expression is the flattened wrap. -/
theorem plusBand_stageOne_root {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻} (hne : Xs ≠ []) (hl : ∀ a ∈ Xs, a ∈ (𝐂).letters)
    (hp : compressedSub c p = some (flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term
      (plusKinds (𝐂) r.program))))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 E (plusRootLab ws hE hid) p W o ρ) :
    BandStageOne (𝐫𝐜) Xs ed (lab z) := by
  subst hws
  let K := concreteCat X
  let Rp := r.program
  let I := fun ys => K.idPorts Rp (Section14Composite.leafPorts K Rp ys)
  let b := flatten K Rp (da.term (plusKinds K Rp))
  let G := CExpr.tensor (CExpr.identity (S := (𝐔).signature) (K.emptyAddr Rp, false))
    (K.cupPorts Rp (Section14Composite.leafPorts K Rp Xs))
  rw [Disc.term, dualStr_eq] at hp
  change compressedSub c p = some (.comp G (.comp (.tensor (I Xs) (I (WordNode.dualWord Xs)))
    (.tensor (I Xs) (.tensor b (I (WordNode.dualWord Xs)))))) at hp
  have hsub : compressedSub c (p ++ [Step.compL]) = some G := by
    refine (compressedSub_append (P := plusDataKit X (routeBlocks X) (routeBanks X)) _ hp).trans ?_
    simp only [compressedSub]
    exact compressedSub_nil' _
  have hq : DiscAt (𝐓𝐋𝐔).σ (Expr.tensor (Expr.id []) (bandCupE (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs))
      (fun z => (lab z).2.1) ρ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab [Step.compL] _ _ _ :=
    DiscAt.compL (DiscAt.here _)
  have hd' := DiscAt.trans hq ha
  have hG : ∀ E' ps', CExpr.expandVars (𝐗) ((𝐂).plusProgram r.program) G = some (E', ps') → ps' = [] := by
    intro E' ps' h
    have i0 := expandVars_identity_of (Xe := 𝐗) (wp := (𝐂).plusProgram r.program) (K.emptyAddr Rp, false)
      (w := []) (by
        have e : ((𝐂).plusProgram r.program).word (K.emptyAddr Rp) = [] := PlusCatalogue.word_emptyAddr _ _
        simp [portWordAt, e])
    have hc := plus_cupPorts_expand X (routeTyping X) (concExtra X) (𝐂) r.program Xs hne hl
    rw [expandVars_tensor_of i0 hc] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    rfl
  refine ⟨?_, ?_⟩
  · exact fill_labOne_of_noVars (𝐓𝐋𝐔).σ (textLabelCode (𝐃)) (plusRD_readerCount_pos X (routeTyping X) (concExtra X))
      (plusAct X (routeTyping X) (concExtra X)) (𝐗) ((𝐂).plusProgram r.program)
      (plusAct_unit X (routeTyping X) (concExtra X)) z _ 0 (plusRootPres _ hE hid z) hE hsub rfl
      (plusRootLab_topData hid z) hG hd'.subAt_eq
  · have hl' := ha.fillL (plusRootPres _ hE hid) rfl
    have e := congrFun hl' z
    have key := bandStageOne_bin_fillL (𝐓𝐋𝐔).σ (textLabelCode (𝐃)) (plusRD_readerCount_pos X (routeTyping X) (concExtra X))
      (plusAct X (routeTyping X) (concExtra X)) (plusAct_unit X (routeTyping X) (concExtra X)) (𝐫𝐜) Xs ed
      (fun i => plusRootPres _ hE hid z (i + o)) ρ
    exact (congrArg (fun m : Expr.Labels (𝐃).Perms (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed) =>
      LabOne _ (castSourceLabInv (bandW_eq 𝐥𝐨 𝐝 Xs) _ m.2.2).2.1) e).mpr key

set_option maxHeartbeats 8000000 in
/-- **The labels of the cups and the identities of a band read down at `Q` and read with mirrors have all lists
`1`**, at the expansion of a wrap by a band standing in the closed expression (`plusBand_stageOne_root`). -/
theorem plusBand_stageOne_mirror {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))} (z : 𝒵)
    {p : List Step} {Xs : Word} {da : 𝔻} (hne : Xs ≠ []) (hl : ∀ a ∈ Xs, a ∈ (𝐂).letters)
    (hp : compressedSub c p = some (flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term
      (plusKinds (𝐂) r.program))))
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 E (plusRootLab ws hE hid) p W o ρ)
    (Q : ℕ → Bool) :
    BandStageOne (plusBandRC X (routeTyping X) (concExtra X)) Xs ((𝐔).toMirrors (dropReads Q ed))
      (plusBandLab Xs (dropReads Q ed) ((𝐔).labelsToMirrors _ (bandDropLab (𝐫𝐜) Xs ed Q (lab z)))) := by
  have h0 := plusBand_stageOne_root X hws z hne hl hp ha
  have h1 : BandStageOne (𝐫𝐜) Xs (dropReads Q ed) (bandDropLab (𝐫𝐜) Xs ed Q (lab z)) := by
    refine ⟨h0.1, ?_⟩
    unfold bandDropLab
    erw [castSourceLabInv_castSourceLab]
    exact h0.2
  exact bandStageOne_labelsMap (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx (𝐫𝐜) Xs (dropReads Q ed) _ h1

end SymPlGH.Paper.Section14Record
