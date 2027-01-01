module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapInnerKeyOn
public import SymPlGH.Paper.Section14PlusWrapBandDrop
public import SymPlGH.Paper.Section14PlusDiscWrapIdentityBand
public import SymPlGH.Paper.Section14WrapCrossBandLabels

/-!
# The value of the key of the disc inside a wrap by a band, at a closed text (proof of Lemma 14.36, Rule 2)

In the expansion `bandX rc Xs Y` of a wrap by a band the wrapped disc `Y` stands at the position `wrapSteps`, past the
right letters of the band, at the coordinate `bandOff`, with the labels `bandInner` (`bandInnerAt`). Read in another
signature, the labels of the wrapped disc are those read off the expansion read in that signature
(`bandInner_labelsMap`, `plusBandInner_labelsToMirrors`).

At a closed text `t : ClosedTextOn X ws c`, when the expansion `plusBandX Xs ed` of a wrap by a band stands at a
position `p`, the key of the wrapped disc `da` at the position `p ++ wrapSteps` has the value of `ed`, its readers at the
colour turns past `bandOff` replaced, at the labels of the wrapped disc read off the labels of the band
(`plusKeyDiscSum_band_inner_at_on`). At the lift past the right letters of the band and the station reached through
their matchings this is the factor of the value of the wrap that (14.wrap) along the band compares
(`plusKeyDiscSumOn_band_inner_val`; Lemma 14.51).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record SymPlGH.Paper.Section14Composite

section BandInner

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S S' : CouponSignature n}
  {readers : Fin n → ℕ}

/-- **The wrapped disc of a wrap by a band** stands in its expansion at the position `wrapSteps`, past the right
letters of the band, at the coordinate `bandOff`, with the labels read off the expansion (`bandInner`). -/
theorem bandInnerAt {H : Type} [Group H] (σ : Fin n → H) {ι : Type} {fa fb : ι → Fin n}
    (rc : ∀ x, Expr S [] [fa x, fb x]) (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) {Z : Type}
    (lab : Z → Expr.Labels R.Perms readers (bandX rc Xs Y)) (ρ : H) :
    DiscAt σ Y (fun z => bandInner rc Xs Y (lab z)) ρ (bandX rc Xs Y) lab wrapSteps ([] ++ bandRightW fb Xs)
      (bandOff rc Xs) (leftLift σ (bandRightW fb Xs) ρ) := by
  have he : bandOff rc Xs = 0 + 1 + (1 + Expr.arity (idsE (S := S) (bandLeftW fa Xs))) +
      (1 + Expr.arity (Expr.tensor (idsE (S := S) (bandLeftW fa Xs)) (idsE (S := S) (bandRightW fb Xs)))) +
      (1 + Expr.arity (Expr.tensor (Expr.id (S := S) []) (bandCupE rc Xs))) := by
    simp only [bandOff]
    omega
  rw [he]
  exact DiscAt.compR (SymPlGH.Paper.Section14Record.discAt_castSrc _ _ _
    (DiscAt.compR (DiscAt.tensR (DiscAt.tensL (DiscAt.here _)))))

/-- The labels of the disc inside a wrap, read along a map of coupon types, when the expression read along the map is
written again as a wrap with the disc read along the map. -/
theorem inner_labelsMap_cast (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {u₀ v₀ l r w : List (Fin n)} (F : Expr S u₀ v₀)
    (Bin : Expr S (l ++ r) (l ++ r)) (IL : Expr S l l) (IR : Expr S r r) (Y : Expr S [] w) (h' : l ++ r = v₀)
    (F' : Expr S' u₀ v₀) (Bin' : Expr S' (l ++ r) (l ++ r)) (IL' : Expr S' l l) (IR' : Expr S' r r)
    (h : Expr.mapSig f hin hout (Expr.comp F (SymPlGH.Record.Direct.castSource h'
        (Expr.comp Bin (Expr.tensor IL (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r)))))) =
      Expr.comp F' (SymPlGH.Record.Direct.castSource h'
        (Expr.comp Bin' (Expr.tensor IL' (Expr.tensor (Expr.mapSig f hin hout Y) IR' : Expr S' ([] ++ r) (w ++ r))))))
    (μ : Expr.Labels R.Perms readers (Expr.comp F (SymPlGH.Record.Direct.castSource h'
        (Expr.comp Bin (Expr.tensor IL (Expr.tensor Y IR : Expr S ([] ++ r) (w ++ r))))))) :
    (castSourceLabInv h' _ (h ▸ Expr.labelsMap R.Perms readers f hin hout _ μ :
        Expr.Labels R.Perms readers (Expr.comp F' (SymPlGH.Record.Direct.castSource h'
          (Expr.comp Bin' (Expr.tensor IL' (Expr.tensor (Expr.mapSig f hin hout Y) IR' :
            Expr S' ([] ++ r) (w ++ r))))))).2.2).2.2.2.2.2.1 =
      Expr.labelsMap R.Perms readers f hin hout Y (castSourceLabInv h' _ μ.2.2).2.2.2.2.2.1 := by
  subst h'
  cases h
  rfl

/-- **The labels of the wrapped disc of a wrap by a band, read along a map of coupon types**, are those read off the
labels of the expansion read along the map. -/
theorem bandInner_labelsMap (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])
    (Xs : List ι) {w : List (Fin n)} (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)) :
    bandInner (fun x => Expr.mapSig f hin hout (rc x)) Xs (Expr.mapSig f hin hout Y)
        (labEq (mapSig_bandX f hin hout rc Xs Y) (Expr.labelsMap R.Perms readers f hin hout _ μ)) =
      Expr.labelsMap R.Perms readers f hin hout Y (bandInner rc Xs Y μ) :=
  inner_labelsMap_cast f hin hout _ _ _ _ Y (bandW_eq fa fb Xs) _ _ _ _ (mapSig_bandX f hin hout rc Xs Y) μ

end BandInner

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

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

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The discs of the keys. -/
local notation "𝐃" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The read cups of the letters. -/
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
/-- The read cups of the letters with mirrors. -/
local notation "𝐑𝐂" => fun x => (𝐔).toMirrors (plusRC X (routeTyping X) (concExtra X) x)
/-- The offset of the wrapped disc of a band. -/
local notation "𝐨𝐟𝐟" Xs => bandOff (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (plusRC X (routeTyping X) (concExtra X)) Xs

/-- **The labels of the wrapped disc read off the labels of a wrap by a band read with mirrors** are the labels of the
wrapped disc read off the labels of the band, read with mirrors. -/
theorem plusBandInner_labelsToMirrors (Xs : List Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    (μ : Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)) :
    bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs ((𝐔).toMirrors ed)
        (plusBandLab Xs ed ((𝐔).labelsToMirrors _ μ)) =
      (𝐔).labelsToMirrors ed (bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐫𝐜) Xs ed μ) :=
  bandInner_labelsMap (R := 𝐓𝐃) _ _ _ (𝐫𝐜) Xs ed μ

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The value of the key of the disc inside a wrap by a band, at a closed text** (Lemma 14.51 along a band, in
Rule 2 of the proof of Lemma 14.36): when the expansion `plusBandX Xs ed` of a wrap by a band round the expansion `ed`
of `da` stands with labels `labP` at the position `p` at the coordinate `oP`, the value of the key of `da` at the
position `p ++ wrapSteps`, at any lift `ς` and station `c₂`, whose front has the numbers `tX`, is the station row of
`ed` with its readers at the colour turns past `bandOff + oP` replaced, at the labels of the wrapped disc read off
the labels of the band with the same readers replaced (`bandDropLab`), read with mirrors. -/
theorem plusKeyDiscSum_band_inner_at_on (r₀ : Record) {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} (t : ClosedTextOn X ws c) (p : List Step)
    (Xs : List Letter) (da : 𝐃) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd) {pd : List ℕ}
    (he : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (labP : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed))
    {WP : List (Fin (𝐔).letters)} {oP : ℕ} {rP : Equiv.Perm 𝐕}
    (hp : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) labP 1 t.E
      (plusRootLab ws t.hE (hid r₀ t)) p WP oP rP)
    (ς : Equiv.Perm 𝐕) (c₂ : Fin (𝐌).blocks)
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd)
    (hfront : frontOfNums vd (frZ r₀ t (da, p ++ wrapSteps, ς, c₂) z) = tX) :
    (plusKeyDiscSumOn X hid frZ dfl cq r₀ t (da, p ++ wrapSteps, ς, c₂) (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫) ς
        ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + (𝐨𝐟𝐟 Xs) + oP)) ed))
        (bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs
          ((𝐔).toMirrors (dropReads (fun i => cq r₀ t (i + (𝐨𝐟𝐟 Xs) + oP)) ed))
          (plusBandLab Xs (dropReads (fun i => cq r₀ t (i + (𝐨𝐟𝐟 Xs) + oP)) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (𝐫𝐜) Xs ed (fun i => cq r₀ t (i + (𝐨𝐟𝐟 Xs) + oP)) (labP z)))))
        tX htX c₂ := by
  let d : PlusDiscAtDataOn X r₀ t :=
    ⟨[], vd, ed, pd, ([] ++ bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs) ++ WP, (𝐨𝐟𝐟 Xs) + oP,
      fun z => bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐫𝐜) Xs ed (labP z)⟩
  have hd : d.Valid (hid r₀ t) (da, p ++ wrapSteps, ς, c₂) := by
    refine ⟨he, ?_⟩
    have h := (bandInnerAt (R := 𝐓𝐃) (𝐓𝐋𝐔).σ (𝐫𝐜) Xs ed labP rP).trans hp
    rw [h.lift] at h
    exact h
  rw [plusKeyDiscSum_val_at_on X hid frZ dfl cq d hd hz]
  erw [plusBandInner_labelsToMirrors X Xs, bandInner_bandDropLab]
  have hc : (fun i => cq r₀ t (i + (𝐨𝐟𝐟 Xs) + oP)) = fun i => cq r₀ t (i + d.o) := by
    funext i
    rw [Nat.add_assoc]
  rw [hc]
  exact stationRow_front_congr X _ _ hfront _ _ c₂

set_option maxHeartbeats 4000000 in
/-- **The value of the key of the wrapped disc of a band as the factor of (14.wrap) along the band, at a closed
text** (Lemma 14.51 along a band, in Rule 2 of the proof of Lemma 14.36): at a key `k` whose expansion `plusBandX Xs ed`
stands with labels `lab` at its position at the coordinate `o`, the key of `da` at the position followed by
`wrapSteps`, the lift past the right letters of the band (their numbers those of the front of `k` from the outside in)
and the station reached through their matchings, whose front has the numbers of the front of `k` between the left
and the right letters, has the value of `ed` at that lift and station, its readers at the colour turns past
`bandOff + o` replaced, at the labels of the wrapped disc read off the labels of the band read with mirrors. -/
theorem plusKeyDiscSumOn_band_inner_val {r₀ : Record} {ws : WordProgram}
    {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} {t : ClosedTextOn X ws c} {k : PlusDiscKey X}
    {da : 𝐃} {Xs : List Letter} {vd : List (Fin (𝐔).letters)} {ed : Expr (𝐔).signature [] vd} {pd : List ℕ}
    {lab : t.Tuple → Expr.Labels 𝐏 (𝐫𝐝) (plusBandX X (routeTyping X) (concExtra X) Xs ed)}
    {W : List (Fin (𝐔).letters)} {o : ℕ}
    (hD : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws
      (flatten (concreteCat X) r₀.program (da.term (𝐊 r₀))) = some (⟨[], vd, ed⟩, pd))
    (hdisc : DiscAt (𝐓𝐋𝐔).σ (plusBandX X (routeTyping X) (concExtra X) Xs ed) lab 1 t.E
      (plusRootLab ws t.hE (hid r₀ t)) k.2.1 W o (leftLift (𝐓𝐋𝐔).σ W 1))
    {z : t.Tuple} {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hfront : frontOfNums vd (frZ r₀ t (da, k.2.1 ++ wrapSteps,
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1,
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2) z) =
      frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))) :
    (plusKeyDiscSumOn X hid frZ dfl (fun r₀ {ws} {c} _ => plusColourCoords X (routeTyping X) (concExtra X)
        (concreteCat X) (Record.program r₀) ws c) r₀ t
      (da, k.2.1 ++ wrapSteps,
        bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1,
        bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2)
      (words := words)).val ℓ =
      stationRow (𝐌𝐋) (𝐓𝐋𝐔) (𝐦𝐌) (𝐀) (𝐫𝐝) (𝐡𝐫)
        (bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1)
        ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
          (Record.program r₀) ws c (i + (𝐨𝐟𝐟 Xs) + o)) ed))
        (bandInner (fa := 𝐥𝐨) (fb := fun x => 𝐥𝐨 (dualLetter x)) (𝐑𝐂) Xs
          ((𝐔).toMirrors (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
            (Record.program r₀) ws c (i + (𝐨𝐟𝐟 Xs) + o)) ed))
          (plusBandLab Xs (dropReads (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
              (Record.program r₀) ws c (i + (𝐨𝐟𝐟 Xs) + o)) ed) ((𝐔).labelsToMirrors _
            (bandDropLab (𝐫𝐜) Xs ed (fun i => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X)
              (Record.program r₀) ws c (i + (𝐨𝐟𝐟 Xs) + o)) (lab z)))))
        (frontOfNums vd (fun m => frZ r₀ t k z (m + Xs.length))) (frontOfNums_letters _ _)
        (bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums (Xs.map fun x => 𝐥𝐨 (dualLetter x))
          (fun m => frZ r₀ t k z (Xs.length + vd.length + (Xs.length - 1 - m)))) k.2.2.1 k.2.2.2) :=
  plusKeyDiscSum_band_inner_at_on X hid frZ dfl _ r₀ t k.2.1 Xs da ed hD lab hdisc _ _ hz _ _ hfront

end SymPlGH.Paper.Section14Record
