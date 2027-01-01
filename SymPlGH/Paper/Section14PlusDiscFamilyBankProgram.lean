module

public import SymPlGH.Paper.Section14PlusShapeCodeProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyBankEval
public import SymPlGH.Paper.Section14PlusDiscFamilyBankPrefix

/-!
# The Rule 1 bank lookup after dropping readers

The coordinates of the mask refer to the original local expression. The
label code supplied to the bank is for the expression after replacement.
Only agreement of the mask with the selected coordinates inside this
local expression is needed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

/-- Only the coordinates inside the expression affect reader replacement. -/
theorem dropReads_eq_of_arity {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)}
    (e : Expr S u v) (Q R : ℕ → Bool) (h : ∀ j < e.arity, Q j = R j) :
    dropReads Q e = dropReads R e := by
  induction e generalizing Q R with
  | coupon => rfl
  | id => rfl
  | read a => rw [dropReads, dropReads, h 1 (by simp [Expr.arity])]
  | comp f g ihf ihg =>
    rw [dropReads_comp, dropReads_comp]
    rw [Expr.arity] at h
    exact congrArg₂ Expr.comp (ihf _ _ fun j hj => h _ (by omega)) (ihg _ _ fun j hj => h _ (by omega))
  | tensor f g ihf ihg =>
    rw [dropReads_tensor, dropReads_tensor]
    rw [Expr.arity] at h
    exact congrArg₂ Expr.tensor (ihf _ _ fun j hj => h _ (by omega)) (ihg _ _ fun j hj => h _ (by omega))

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
/-- The readers of the letters of the datum of the expansion. -/
local notation "𝐫𝐝" => fun a => (plusRD X 𝐑 𝐞𝐱).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X 𝐑 𝐞𝐱 (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The coupon matrices of the expansion with mirrors. -/
local notation "𝐦𝐌" => routeMatM (plusCore X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
/-- The number of the label codes. -/
local notation "𝐝𝐋" => textLabelCount (plusTDatum X 𝐑 𝐞𝐱)

set_option maxHeartbeats 8000000 in
/-- The bank index for a local tensor with the readers selected by a local mask replaced by identities.
The returned matrix spans the value for any labelling of the resulting expression. -/
theorem plusShapeCodeDropP {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
    (hcoupon : PlusTDCouponsMemT X 𝐑 𝐞𝐱) (N nb : ℕ) (brep : Fin nb → (plusML X 𝐑 𝐞𝐱).LMat)
    (hbank : ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)}
      (e : Expr (plusRD X 𝐑 𝐞𝐱).signature u v)
      (μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) ((plusRD X 𝐑 𝐞𝐱).toMirrors e)),
      u.length ≤ N → v.length ≤ N →
        ∃ (i : Fin nb) (c : (routeLetters X).K.K),
          (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
            (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors e) μ 1 1) = c • brep i) :
    ∃ P : Program ((Input D × ℕ) × (ℕ × List Bool × List (Fin 𝐝𝐋))) ℕ
        (prodBitEncoding (prodBitEncoding (InputBits D) NB)
          (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB) (listBitEncoding (finBitEncoding 𝐝𝐋))))) NB,
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ →
          ∀ (t : ℕ) (δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (pos : List Step), Δ.family[t]? = some (δ, pos) →
            ∀ (p : Word) (l : Term Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))) (b : Body Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))),
              δ = .local p (some l) b →
              ∀ {u w : List (Fin (plusRD X 𝐑 𝐞𝐱).letters)} (eΛ : OExpr (plusRD X 𝐑 𝐞𝐱).signature u w) (pΛ : List ℕ),
                CExpr.expandVars (plusX X 𝐑 𝐞𝐱) (𝐂.plusProgram r.program) (flatten 𝐂 r.program l) =
                  some (⟨u, w, eΛ⟩, pΛ) → u.length ≤ N → w.length ≤ N →
                ∀ (ρ : Equiv.Perm (ClassVariant D DL DR C)) (qs : List Bool) (Q : ℕ → Bool),
                  (∀ j < Expr.arity eΛ, qs.getD j false = Q j) →
                  ∀ μ : Expr.Labels (plusTDatum X 𝐑 𝐞𝐱).Perms (𝐫𝐝) (dropReads Q eΛ),
                    ∃ h : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs,
                        Expr.encode (textLabelCode (plusTDatum X 𝐑 𝐞𝐱))
                          (fun a => (𝐡𝐫 1 a) ▸ readerCount_le_textLabelCount (plusTDatum X 𝐑 𝐞𝐱) ((𝐓𝐋𝐔).lo 1 a))
                          (dropReads Q eΛ) μ)) < nb,
                      ∃ c : (routeLetters X).K.K,
                        (plusMLs X 𝐑 𝐞𝐱).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X 𝐑 𝐞𝐱) (𝐦𝐌) (plusTwist X 𝐑 𝐞𝐱) (𝐫𝐝) (𝐡𝐫)
                          (leftLift (𝐓𝐋𝐔).σ u ρ * 1) ρ ((plusRD X 𝐑 𝐞𝐱).toMirrors (dropReads Q eΛ))
                          ((plusRD X 𝐑 𝐞𝐱).labelsToMirrors (dropReads Q eΛ) μ) 1 1) = c • brep ⟨_, h⟩ := by
  classical
  obtain ⟨lamC, hlamC⟩ := discLamC_exists X H.concrete H.mapCosts
    (detTreeP (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod) (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run (concreteCataloguePrograms X) (datumKitPrograms X Cp.tagPeriod)
      (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm) N
  let N' := plusBndN X N
  let B := plusBndM X N
  let Ls := catLs 𝐂
  obtain ⟨V, hV⟩ := plusBankEvalP X Cp₀ finite hcoupon N nb brep hbank N'
  let keyP := (localKeyP Ls B (plusTrLabel X 𝐑) (S := (plusRD X 𝐑 𝐞𝐱).signature)).comp
    (((plusDiscWsP X H.concrete).comp (projectFirst (InputBits D) NB)).fanout lamC)
  let nodesP := (preKeyP Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱)).comp keyP
  let addrB := prodBitEncoding (InputBits D) NB
  let maskB := listBitEncoding BB
  let labB := listBitEncoding (finBitEncoding 𝐝𝐋)
  let argsB := prodBitEncoding NB (prodBitEncoding maskB labB)
  let args := projectSecond addrB argsB
  let codes := (projectSecond NB (prodBitEncoding maskB labB)).comp args
  let mask := (projectFirst maskB labB).comp codes
  let labs := (projectSecond maskB labB).comp codes
  let off := (projectFirst NB (prodBitEncoding maskB labB)).comp args
  let nodes := (dropPreP N' (plusRD X 𝐑 𝐞𝐱).signature).comp
    ((nodesP.comp (projectFirst addrB argsB)).fanout mask)
  let P := V.comp ((nodes.fanout labs).fanout off)
  refine ⟨P, ?_⟩
  intro x r root hout Δ hΔ t δ pos hfam p l b hδ u w eΛ pΛ hexp hu hw ρ qs Q hQ μ
  obtain ⟨hports, hn⟩ := plusEntry_narrow X H.concrete N x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hc := hlamC x r root hout Δ hΔ t δ pos hfam p l b hδ eΛ pΛ hexp hu hw
  have hws := plusDiscWsP_run X H.concrete hout
  have htab : ∀ l u v, l ≠ plusTrLabel X 𝐑 → (plusX X 𝐑 𝐞𝐱).table l u v = none := fun l u v hl => by
    show plusTableT X 𝐑 𝐞𝐱 l u v = none
    simp [plusTableT, hl]
  have hnodes : nodesP.run (x, t) = preN N' eΛ := by
    simp only [nodesP, keyP, Program.comp_run, Program.fanout_run, projectFirst_run, localKeyP_run, hc, hws]
    exact preKeyP_localKey Ls B (plusTrLabel X 𝐑) N' (plusX X 𝐑 𝐞𝐱) htab _ _ hexp hports
  have hrun (cs : List (Fin 𝐝𝐋)) : P.run ((x, t), ((Fintype.equivFin _ ρ : ℕ), qs, cs)) =
      V.run ((preN N' (dropReads Q eΛ), cs), (Fintype.equivFin _ ρ : ℕ)) := by
    simp only [P, nodes, labs, off, codes, mask, args, Program.comp_run, Program.fanout_run,
      projectFirst_run, projectSecond_run, hnodes, dropPreP_run, dropReads_eq_of_arity eΛ _ Q hQ]
  rw [hrun]
  exact hV (dropReads Q eΛ) (narrow_dropReads N' eΛ Q hn) hu hw ρ μ

end SymPlGH.Paper.Section14Record
