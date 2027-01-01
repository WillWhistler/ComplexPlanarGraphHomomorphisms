module

public import SymPlGH.Paper.Section14PlusRootLabFacts
public import SymPlGH.Paper.Section14PlusColourDrop
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain
public import SymPlGH.Even.Direct.TD.TDWalkPairs
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-! # Consistency at every disc of an admissible tuple -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.Section14Composite

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}

private theorem empty_wordCoords (ws : WordProgram) (X : CompressedExpansion S) (c : CExpr S) :
    wordCoords ws X (fun _ => []) c = [] := by
  induction c <;> simp_all [wordCoords]

/-- Consistency is inherited by any disc at its induced right lift. -/
theorem DiscAt.liftConsistent {Z : Type} {u' v' : List (Fin n)} {e' : Expr S u' v'}
    {lab' : Z → Expr.Labels R.Perms readers e'} {r r' : H} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels R.Perms readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (h : DiscAt T.σ e' lab' r e lab p W o r') {z : Z}
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers r e (lab z)) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers r' e' (lab' z) := by
  induction h with
  | here => exact hc
  | compL _ ih | tensL _ ih => exact ih hc.1
  | compR _ ih | tensR _ ih => exact ih hc.2.1

/-- Replacing readers by identities preserves the lists at every node and hence consistency. -/
theorem liftConsistent_dropLab : ∀ (P : ℕ → Bool) (r : H) {u v : List (Fin n)} (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers r e ℓ →
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers r (dropReads P e) (dropLab P e ℓ)
  | _, _, _, _, .coupon _, _, h => h
  | _, _, _, _, .id _, _, h => h
  | P, r, _, _, .read a, ℓ, h => by
      change R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers r
        (readOrId (S := S) (P 1) a) (readOrIdLab (P 1) a ℓ)
      generalize P 1 = b
      cases b <;> exact h
  | P, r, _, _, .comp f g, ℓ, h => by
      refine ⟨liftConsistent_dropLab _ _ f _ h.1, liftConsistent_dropLab _ _ g _ h.2.1, ?_⟩
      change ℓ.1 = Expr.top (dropReads _ g) (dropLab _ g ℓ.2.2) *
        act _ (Expr.top (dropReads _ f) (dropLab _ f ℓ.2.1))
      rw [top_dropLab, top_dropLab]
      exact h.2.2
  | P, r, _, _, .tensor f g, ℓ, h => by
      refine ⟨liftConsistent_dropLab _ _ f _ h.1, liftConsistent_dropLab _ _ g _ h.2.1, ?_⟩
      change ℓ.1 = Expr.top (dropReads _ f) (dropLab _ f ℓ.2.1) *
        act _ (Expr.top (dropReads _ g) (dropLab _ g ℓ.2.2))
      rw [top_dropLab, top_dropLab]
      exact h.2.2

end Generic

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)}

local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex 𝐟 𝐜 (routePerm X) l a
local notation "𝐔" => plusRD X R ex
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) 𝐟 𝐜

set_option maxHeartbeats 3000000 in
/-- Every tuple of the domain gives a consistent root labelling. The permitted lists at natural coupons
are the unit. No turn slots need be prescribed to get a witness of consistency for the variable labels. -/
theorem plusRootLab_consistent_of_inv (hid : 𝒵 → ℕ → Fin 𝐝) {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
      (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) 1 E (plusRootLab ws hE hid z) := by
  have hdom := routeDom_of_textDomain (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg) hE (plusML X R ex)
    (routeMat (plusCore X R ex) 𝐟 𝐜) (𝐫𝐝) (𝐡𝐫) (le_refl _) Finset.univ (plusTau X R ex) _ _ _ _ words
    (𝐜𝐨𝐝𝐞) (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) (readerCount_le_textLabelCount 𝐓𝐃)
    hz (plusCodes_names hz)
  obtain ⟨ℓ, hc, hy, _⟩ := exists_consistent_agrees (𝐓𝐃) (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
    ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex)
    (plusAct X R ex) (𝐫𝐝) (plusRD_readerCount_pos X R ex) (𝐜𝐨𝐝𝐞) (plusReaders_le X R ex)
    (plusX X R ex) ws (fun _ => []) (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws)
    (fun g _ _ hg => outPC_expandVars (𝐓𝐋𝐔) (plusX X R ex) ws g hg)
    (fun _ _ _ _ _ i hi => False.elim (List.not_mem_nil hi)) (fun _ _ => List.nodup_nil) hE hdom
    (τ := []) (by erw [empty_wordCoords ws (plusX X R ex) c]; exact .nil)
  exact plusRootLab_consistent_of (plusReaders_le X R ex) hid z ℓ hc hy

set_option maxHeartbeats 3000000 in
/-- The induced labelling at any disc is consistent on the domain, also after summing colour readers. -/
theorem plusDiscAt_drop_consistent (hid : 𝒵 → ℕ → Fin 𝐝) {words : List GroupWordNode} {z : 𝒵}
    (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
    {u v : List (Fin (𝐔).letters)} {e : Expr (𝐔).signature u v} {lab : 𝒵 → Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) e}
    {p : List Step} {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ e lab 1 E (plusRootLab ws hE hid) p W o ρ) (Q : ℕ → Bool) :
    (𝐓𝐃).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (plusTD_laws X R ex))
      (𝐦𝐌) (plusTwist X R ex) (plusAct X R ex) (𝐫𝐝) ρ
      ((𝐔).toMirrors (dropReads Q e)) ((𝐔).labelsToMirrors _ (dropLab Q e (lab z))) := by
  have hc := hD.liftConsistent (plusRootLab_consistent_of_inv hid hz)
  exact ((𝐓𝐋𝐔).cons_mapSig (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (mat := routeMat (plusCore X R ex) 𝐟 𝐜) (mat' := 𝐦𝐌) (𝐔).signatureMat_embedIdx (plusTwist X R ex)
    ρ _ _).mpr (liftConsistent_dropLab Q ρ e _ hc)


end SymPlGH.Paper.Section14Record
