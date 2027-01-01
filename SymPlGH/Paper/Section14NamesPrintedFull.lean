module

public import SymPlGH.Paper.Section14NamesListsPrinted

/-!
# Lemma 14.45 (Step 7: names) as printed at the labelled diagram `D⁺`

The list `𝐠_Δ` of a disc is the renumbering of its edge in the renumbering tree of its term, read in names: the label
of a composite node is the product of the labels below it, read at the lifts (the labels of the tree). At every other
labelling the labelled term vanishes. So the lists of the constructions (C1)–(C3) are stated at the labels of the tree,
with no condition on the value. (NR1) has its clause at a crossing with a colour wire, and (NR4) is stated as printed:
a label leg taken at a gap and led to the exterior: the wire of the number `x` taken at the exterior is the wire of
the number `ς(x)` taken at the gap, `ς` the offset of the gap (the inverted shift of the way to the right end).

* `lemma_14_45_full`: **Lemma 14.45** as printed at `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstB

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14Record SymPlGH.Paper.Names SymPlGH.Paper.StepsDiscs
open scoped BigOperators Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The lifts of the expansion. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typed datum of the expansion. -/
local notation "𝐑𝐃" => plusTDatum X R ex
/-- The laws of the typed datum of the expansion. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The signature of the expansion. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) 𝐟 𝐜
/-- The matrices of the coupons of the expansion. -/
local notation "𝐦" => routeMatM (plusCore X R ex) 𝐟 𝐜
/-- The twists of the expansion. -/
local notation "𝐀" => plusTwist X R ex
/-- The copy permutations of the lifts on the numbers. -/
local notation "𝛕" => plusTau X R ex
/-- The lifted readers of the expansion. -/
local notation "𝚯" => (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫
/-- The labelled terms of the expansion at a right lift. -/
local notation "𝐙" => twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯
/-- The lists of the nodes of the expansion at a right lift. -/
local notation "𝐋" => slotListAt 𝛕 (𝐓𝐋𝐔).σ
/-- The expressions of the expansion that pass the lists. -/
local notation "𝐏" => PassesLists 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀

local notation "R₊" => plusRD X R ex
local notation "m₊" => routeMat (plusCore X R ex) 𝐟 𝐜
local notation "G₊" => fun k => 𝐏 (Expr.coupon (S := 𝐒) ((R₊).embedIdx k))
local notation "mate₊" => tablePerm_dual D DL DR C X.fixed X.finite

local notation "line₊" => routeLine X R
local notation "far₊" => farOf line₊ (plusGateL₀ X R)
local notation "dual₊" => dualOf (R₊) line₊ (plusGateL₀ X R)
local notation "gate₊" => fun a Q => (R₊).toMirrors (plusStripGate X R ex a Q)
local notation "K₊" => plusLoopCaps X R ex
local notation "next₊" => portNext (R₊) line₊ (plusGateL₀ X R)
  (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R))
local notation "𝐂" => (𝐑𝐃).LiftConsistentNode 𝐥𝐰 (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐀 (plusAct X R ex) 𝐫𝐝
/-- The global slots of the typed datum of the expansion, the numbers. -/
local notation "𝐆𝐒" => Σ s, Fin ((plusTDatum X R ex).slots s)

/-- **A labelled term of `D⁺` whose labels are not those of its renumbering tree vanishes.** -/
theorem plusTerm_zero_of_not_consistent (ρ : Equiv.Perm 𝐕) {u v : List (Fin (R₊).letters)} (e : Expr 𝐒 u v)
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e) (hc : ¬ 𝐂 ρ e μ) : 𝐙 ρ e μ = 0 :=
  twTerm_eq_zero_of_not_consistent 𝐓𝐋𝐔 𝐥𝐰 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) ρ e μ hc

/-- (C1) at the labels of the renumbering tree. -/
theorem plusListsC_c1 (ρ : Equiv.Perm 𝐕) {u w v : List (Fin (R₊).letters)} (Λ' : Expr 𝐒 u w)
    (μΛ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Λ') (F : C1Front 𝐒 w v) (lab : F.Local 𝐫𝐝 (𝐑𝐃).Perms)
    (x : F.Filling 𝐫𝐝 (𝐑𝐃).Perms) (g : (𝐑𝐃).Perms) (hr : C1FrontReads F)
    (hc : 𝐂 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x)) :
    𝐋 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) = (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).prod * 𝐋 ρ Λ' μΛ ∧
      (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).length = F.holes :=
  ⟨slotListAt_c1 𝐥𝐰 (plusSlotTwist X R ex) ρ Λ' μΛ F lab x g
    (c1LegsPass_of_reads 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 F hr) hc, length_c1Lists ρ F lab x⟩

/-- (C2) at the labels of the renumbering tree. -/
theorem plusListsC_c2 (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters))
    {F' : List (Fin (R₊).letters)} (Δ' : Expr 𝐒 (next₊ a Q) F')
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 ((gate₊) a Q)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (g₀ g₂ gX g₃ gXd : (𝐑𝐃).Perms)
    (hc : 𝐂 ρ (Expr.comp ((gate₊) a Q)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, μ, (g₂, gX, (g₃, μ', gXd)))) :
    𝐋 ρ (Expr.comp ((gate₊) a Q)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, μ, (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ' :=
  slotListAt_gate 𝐥𝐰 (plusSlotTwist X R ex) ρ (Xw := [far₊ a]) (Xd := [dual₊ a])
    ((gate₊) a Q) Δ' μ μ' g₀ g₂ gX g₃ gXd (plusPassesLists_stripGate X R ex a Q) hc

/-- (C2) the gate displayed as a composite, at the labels of the renumbering tree. -/
theorem plusListsC_c2_split (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters))
    {W F' : List (Fin (R₊).letters)} (c : Expr 𝐒 Q W)
    (χ : Expr 𝐒 W (List.append (α := Fin (R₊).letters) [far₊ a] (List.append (next₊ a Q) [dual₊ a])))
    (hgate : (gate₊) a Q = Expr.comp c χ) (Δ' : Expr 𝐒 (next₊ a Q) F')
    (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μχ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 χ)
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₁ g₂ gX g₃ gXd : (𝐑𝐃).Perms)
    (hc : 𝐂 ρ (Expr.comp (Expr.comp c χ)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd)))) :
    𝐋 ρ (Expr.comp (Expr.comp c χ)
      (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a]))))
      (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ' := by
  have hp : 𝐏 (Expr.comp c χ) := hgate ▸ plusPassesLists_stripGate X R ex a Q
  exact slotListAt_c2 𝐥𝐰 (plusSlotTwist X R ex) ρ (Xw := [far₊ a]) (Xd := [dual₊ a])
    c χ Δ' μc μχ μ' g₀ g₁ g₂ gX g₃ gXd hp.1 hp.2 hc

/-- (C3) the disc of a bend, at the labels of the renumbering tree. -/
theorem plusListsC_c3_cup (ρ : Equiv.Perm 𝐕) (U : List (Fin (R₊).letters))
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (stringCup K₊ U)) (hc : 𝐂 ρ (stringCup K₊ U) μ) :
    𝐋 ρ (stringCup K₊ U) μ = 1 :=
  slotListAt_eq_one_of_passes 𝐥𝐰 (plusSlotTwist X R ex) ρ (stringCup K₊ U) μ
    (passesLists_stringCup 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ U) hc

/-- (C3) the pairing of two adjacent parts of the front, at the labels of the renumbering tree. -/
theorem plusListsC_c3_pairing (ρ : Equiv.Perm 𝐕) {P : List (Fin (R₊).letters)}
    (L₀ R₀ U : List (Fin (R₊).letters)) (Δ' : Expr 𝐒 P (L₀ ++ (bendWord K₊ U ++ R₀)))
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (μp : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U)))
    (g : (𝐑𝐃).Perms)
    (hc : 𝐂 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp)) :
    𝐋 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) = 𝐋 ρ Δ' μ' :=
  slotListAt_c3_pairing 𝐥𝐰 (plusSlotTwist X R ex) ρ Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))
    μ' μp g ⟨passesLists_readLayer 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 _ (isReadLayer_readsOn _),
      passesLists_pairing 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ L₀ R₀ U⟩ hc

/-- (C3) the last auxiliary wire of the port bent into the front, at the labels of the renumbering tree. -/
theorem plusListsC_c3_front (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)}
    (a : Fin (R₊).letters) (Δ' : Expr 𝐒 (p ++ [(K₊).dual a]) F')
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
    (ℓR : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (readsOn (S := 𝐒) [(K₊).dual a, a]))
    (g g₁ : (𝐑𝐃).Perms)
    (hc : 𝐂 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁)) :
    𝐋 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [a] ρ) Δ' μ' :=
  slotListAt_front_cast 𝐥𝐰 (plusSlotTwist X R ex) ρ (List.append_assoc p [(K₊).dual a] [a])
    (Expr.tensor (Expr.id p) (readCupE K₊ a)) Δ' (1, 1, readCupEL K₊ a ℓR) μ' g g₁ 1
    ⟨trivial, passesLists_readCupE 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ a⟩ hc

/-- (C3) the mirror image, the bent wire before the front, at the labels of the renumbering tree. -/
theorem plusListsC_c3_mirror (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)}
    (a : Fin (R₊).letters) (Δ' : Expr 𝐒 ([a] ++ p) F')
    (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (plusMirrorCup X R ex a p))
    (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g g₁ gZ : (𝐑𝐃).Perms)
    (hc : 𝐂 ρ (Expr.comp (plusMirrorCup X R ex a p)
      (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ'))) :
    𝐋 ρ (Expr.comp (plusMirrorCup X R ex a p)
      (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) = 𝐋 ρ Δ' μ' :=
  slotListAt_c3_mirror 𝐥𝐰 (plusSlotTwist X R ex) ρ (Z := [(K₊).dual a]) (P' := [a] ++ p)
    (plusMirrorCup X R ex a p) Δ' μc μ' g g₁ gZ
    ⟨passesLists_readCupE 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 K₊ a, trivial⟩ hc

/-- **(NR4) at `D⁺` in the lifts of the library**: a label leg taken at a gap of lift `l` by the reader `i` of the letter `a` and led
to the exterior, of lift `1`: the twist `A_l` carries the reader at the gap to the reader at the exterior and passes
every word, and the number `x` read at the exterior is the number `τ(l⁻¹) x` read at the gap. -/
theorem plusNR4_lifts (l : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a))
    (x : 𝐆𝐒) :
    (𝚯 1 a i = (𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
        𝚯 l a i * (𝐀 l⁻¹ ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K))) ∧
    (∀ w : List (Fin (plusRD X R ex).letters), (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w 1).cinv *
        ((1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K) ⊗ₖ 𝐀 l) *
        (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w l).c =
      𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K)) ∧
    ((⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo 1 a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo 1 a) (Fin.cast ((𝐡𝐫) 1 a).symm i)⟩ : 𝐆𝐒) = x ↔
      (⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l a) (Fin.cast ((𝐡𝐫) l a).symm i)⟩ : 𝐆𝐒) =
        𝛕 l⁻¹ x) := by
  have hA := plusTwist_lawsAct X R ex
  obtain ⟨hR, hS, -⟩ := names_N4_diagram 𝐥𝐰 hA (plusTwistsLetters X R ex) (plusSlotTwist X R ex) 1 l a i
  obtain ⟨-, -, hW⟩ := names_N4_diagram 𝐥𝐰 hA (plusTwistsLetters X R ex) (plusSlotTwist X R ex) l 1 a i
  rw [mul_one] at hR hS
  simp only [inv_one, one_mul] at hW
  have hinv : (𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
      (𝐀 l⁻¹ ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) = 1 := by
    rw [← mul_kronecker_mul, ← hA.mul, mul_inv_cancel, hA.one, Matrix.mul_one, Matrix.one_kronecker_one]
  refine ⟨?_, hW, ?_⟩
  · rw [Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  · rw [← hS]
    exact ⟨fun h => h ▸ rfl, fun h => (𝛕 l⁻¹).injective h⟩


/-- **The reader slot of a label leg**: the number taken by the reader `i` of the letter `a` at a gap of lift `l`. -/
abbrev plusLegSlot (l : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a)) :
    𝐆𝐒 :=
  ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l a) (Fin.cast ((𝐡𝐫) l a).symm i)⟩

/-- **The shift of a string** `w` that ends at a gap of lift `ρ`, on the numbers: the bijection by which a label leg
led to the right across `w` moves its number. -/
def plusStringShift (ρ : Equiv.Perm 𝐕) (w : List (Fin (plusRD X R ex).letters)) : Equiv.Perm 𝐆𝐒 :=
  𝛕 (ρ⁻¹ * (wordPerm (𝐓𝐋𝐔).σ w)⁻¹ * ρ)

/-- **The offset of a gap** of lift `l`, as in the paper: the shift of the way from the gap to the right end of the
root, inverted. -/
def plusGapOffset (l : Equiv.Perm 𝐕) : Equiv.Perm 𝐆𝐒 := 𝛕 l⁻¹

/-- **A label leg led to the right across a string arrives with its number moved by the shift of the string.** -/
theorem plusLeg_across (ρ : Equiv.Perm 𝐕) (w : List (Fin (plusRD X R ex).letters)) (a : Fin (plusRD X R ex).letters)
    (i : Fin ((plusRD X R ex).readerCount a)) :
    plusStringShift X R ex ρ w (plusLegSlot X R ex (leftLift (𝐓𝐋𝐔).σ w ρ) a i) = plusLegSlot X R ex ρ a i := by
  obtain ⟨-, hS, -⟩ := names_N4_diagram 𝐥𝐰 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex)
    (plusSlotTwist X R ex) (leftLift (𝐓𝐋𝐔).σ w ρ) ρ a i
  have e : ρ⁻¹ * leftLift (𝐓𝐋𝐔).σ w ρ = ρ⁻¹ * (wordPerm (𝐓𝐋𝐔).σ w)⁻¹ * ρ := by
    unfold leftLift; group
  rw [e] at hS
  exact hS

/-- **The rule of the offsets**: the gap at the right end of the root (lift `1`) has the identity, and the offset of
the gap to the left of a string `w` is `w⁻¹ ·` the offset of the gap to its right; the way from a gap to the right end
of the root has the shift `ς⁻¹`. -/
theorem plusOffset_rule :
    plusGapOffset X R ex 1 = 1 ∧
      ∀ (ρ : Equiv.Perm 𝐕) (w : List (Fin (plusRD X R ex).letters)),
        plusGapOffset X R ex (leftLift (𝐓𝐋𝐔).σ w ρ) = (plusStringShift X R ex ρ w)⁻¹ * plusGapOffset X R ex ρ := by
  have hτ := plusSlotTwist X R ex
  refine ⟨by rw [plusGapOffset, inv_one, hτ.one], fun ρ w => ?_⟩
  unfold plusGapOffset plusStringShift
  rw [← hτ.inv, ← hτ.mul]
  congr 1
  unfold leftLift
  group

/-- **The offsets of the paper and the copy permutations of the lifts**: the offset of a gap of lift `l` is the
inverse of the copy permutation of `l`. -/
theorem plusOffset_eq_inv (l : Equiv.Perm 𝐕) : plusGapOffset X R ex l = (𝛕 l)⁻¹ :=
  (plusSlotTwist X R ex).inv l

/-- **(NR4) as printed at `D⁺`**: let a label leg be taken at a gap of lift `l` by the reader `i` of the letter `a`
and led to the exterior (lift `1`). The diagram with the wire of the number `x` taken at the exterior on this leg is
the diagram with the wire of the number `ς(x)` taken at that gap, `ς` being the offset of the gap; the number keeps its
name; and as an identity of diagrams the twist `A_l` carries the reader at the gap to the reader at the exterior and
passes every word on the way. -/
theorem plusNR4_printed (l : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a))
    (x : 𝐆𝐒) :
    (plusLegSlot X R ex 1 a i = x ↔ plusLegSlot X R ex l a i = plusGapOffset X R ex l x) ∧
    name (plusGapOffset X R ex l) (plusLegSlot X R ex l a i) = plusLegSlot X R ex 1 a i ∧
    (𝚯 1 a i = (𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
        𝚯 l a i * (𝐀 l⁻¹ ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K))) ∧
    (∀ w : List (Fin (plusRD X R ex).letters), (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w 1).cinv *
        ((1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K) ⊗ₖ 𝐀 l) *
        (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w l).c =
      𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K)) := by
  obtain ⟨hR, hW, hS⟩ := plusNR4_lifts X R ex l a i x
  have hS1 := (plusNR4_lifts X R ex l a i (plusLegSlot X R ex 1 a i)).2.2.mp rfl
  refine ⟨hS, ?_, hR, hW⟩
  change (plusGapOffset X R ex l)⁻¹ • plusLegSlot X R ex l a i = _
  rw [show plusLegSlot X R ex l a i = plusGapOffset X R ex l (plusLegSlot X R ex 1 a i) from hS1]
  exact (plusGapOffset X R ex l).symm_apply_apply _

/-- **Lemma 14.45 (Step 7: names)**, as printed, at the labelled diagram `D⁺`. (Preamble) At a leaf the wire of a
position is that of the number moved by the quotient of the offsets of its two gaps; the labels of a tuple of `Inv₀` at
the leaf, a bijection with values in the wires of their positions, are the list of exactly one renumbering, and the
edge of the leaf lies in the component of that renumbering. (NR1) The name of the number of a letter does not change
along a string, at a crossing with a colour wire, at a bend, where the letter passes a local tensor on its right, or
on its left at a tensor between strings of displacement wires whose renumbering fixes it. (NR2) Across the edge of a
disc the name `x` becomes `𝐠 x`, `𝐠 = (ς⁺)⁻¹ g ς⁻`, whatever the place, and the list stored at a node is its
renumbering in names. (NR3) The lists of consecutive discs multiply and the labelled diagram vanishes unless the list
of the root is the identity; the labels of a disc are those of its renumbering tree (at other labels its labelled term
vanishes), and at the discs of the constructions of `D⁺`: `𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ` in (C1), for every local tensor
`Λ'` in its port and every filling of the discs, the legs of `Λ` in the front being identities or reader layers;
`𝐠_Δ = 𝐠_{Δ'}` in (C2), for the gate of every strip of `D⁺` (its cup and its crossings), also when displayed as a
composite; the disc of a bend has the list `1`, and `𝐠_Δ = 𝐠_{Δ'}` in the three other forms of (C3), with the genuine
cups and caps of `D⁺` and the reader layers. (NR4) Label legs follow the tree: a label leg taken at a gap by the
decomposition of a letter and led to the exterior by passages reads there the number `x` exactly when it reads the
number `ς(x)` at that gap, `ς` the offset of the gap (`plusGapOffset`, with the rule of the offsets), so that a number
keeps its name; the twist of the lift carries the reader at the gap to the reader at the exterior and passes every
word. -/
theorem lemma_14_45_full :
    -- the preamble: at a leaf `u → v` of right lift `ρ`, the wire of the position `x` is that of the number
    -- `(ς⁺)⁻¹ ς⁻ x`; the labels `z` of a tuple of `Inv₀` (a bijection, with values in the wires of their positions)
    -- form the list of exactly one renumbering, and the edge of the leaf lies in the component of that renumbering
    (∀ (ρ : Equiv.Perm 𝐕) (u v : List (Fin (plusRD X R ex).letters)),
        𝛕 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) = (𝛕 (leftLift (𝐓𝐋𝐔).σ v ρ))⁻¹ * 𝛕 (leftLift (𝐓𝐋𝐔).σ u ρ) ∧
        ∀ z : 𝐆𝐒 → 𝐆𝐒,
          ((Function.Bijective z ∧ ∀ x, (z x).1 = (𝛕 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) x).1) ↔
            ∃! g : (𝐑𝐃).Perms, ⇑(twSlotList 𝛕 g (nodeTwist (𝐓𝐋𝐔).σ u v ρ)) = z) ∧
          ∀ (e : Expr 𝐒 u v) (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), ⇑(𝐋 ρ e μ) = z →
            ∃ M, 𝐙 ρ e μ = Expr.resolve (twistedResolution 𝐑𝐃 𝐀 (nodeTwist (𝐓𝐋𝐔).σ u v ρ) (Expr.top e μ)) M) ∧
    -- (NR1)
    ((∀ (w : List (Fin (plusRD X R ex).letters)) (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        name (leftLift (plusShift X R ex) w ς) ν = name ς (wordPerm (plusShift X R ex) w • ν)) ∧
      (∀ (u v : List (Fin (plusRD X R ex).letters)), (∀ a ∈ u, plusShift X R ex a = 1) →
        (∀ a ∈ v, plusShift X R ex a = 1) → ∀ (ς g : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        g • ν = ν → name (leftLift (plusShift X R ex) u ς) ν = name (leftLift (plusShift X R ex) v ς) (g • ν)) ∧
      (∀ s : Fin (plusRD X R ex).letters, plusSm X R ex s = true → ∀ (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        name (leftLift (plusShift X R ex) [s] ς) ν = name ς (plusShift X R ex s • ν)) ∧
      -- at a crossing of a letter `a` with a colour wire `s`: below it `a` stands in `a s`, at the gap of offset
      -- `leftLift [s] ς` on its right, above it in `s a`, at the gap of offset `ς`; its number `ν` below is the
      -- number `shift s • ν` above, and the two have one name
      (∀ (a s : Fin (plusRD X R ex).letters), plusSm X R ex s = true → ∀ (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        leftLift (plusShift X R ex) [a, s] ς = leftLift (plusShift X R ex) [a] (leftLift (plusShift X R ex) [s] ς) ∧
          leftLift (plusShift X R ex) [s, a] ς = leftLift (plusShift X R ex) [s] (leftLift (plusShift X R ex) [a] ς) ∧
          name (leftLift (plusShift X R ex) [s] ς) ν = name ς (plusShift X R ex s • ν)) ∧
      (∀ (a : Fin (plusRD X R ex).letters) (ς : Equiv.Perm 𝐆𝐒) (ν : 𝐆𝐒),
        wordPerm (plusShift X R ex) [(plusLoopCaps X R ex).dual a, a] = 1 ∧
          name (leftLift (plusShift X R ex) [(plusLoopCaps X R ex).dual a, a] ς) ν = name ς ν) ∧
      (∀ (u v w : List (Fin (plusRD X R ex).letters)) (a : Fin (plusRD X R ex).letters) (ρ : Equiv.Perm 𝐆𝐒)
        (ν : 𝐆𝐒),
        leftLift (plusShift X R ex) (u ++ a :: w) ρ = leftLift (plusShift X R ex) u (leftLift (plusShift X R ex) (a :: w) ρ) ∧
          leftLift (plusShift X R ex) (v ++ a :: w) ρ =
            leftLift (plusShift X R ex) v (leftLift (plusShift X R ex) (a :: w) ρ) ∧
          name (leftLift (plusShift X R ex) (a :: w) ρ) ν =
            name (leftLift (plusShift X R ex) w ρ) (plusShift X R ex a • ν))) ∧
    -- (NR2)
    ((∀ (ςp g ςm : Equiv.Perm 𝐆𝐒) (x : 𝐆𝐒), name ςp (g • ςm • x) = discList ςp g ςm • x) ∧
      (∀ (w : List (Fin (plusRD X R ex).letters)) (ςp g ςm : Equiv.Perm 𝐆𝐒),
        discList (leftLift (plusShift X R ex) w ςp)
            ((wordPerm (plusShift X R ex) w)⁻¹ * g * wordPerm (plusShift X R ex) w)
            (leftLift (plusShift X R ex) w ςm) =
          discList ςp g ςm) ∧
      (∀ (g : (𝐑𝐃).Perms) (u v : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕),
        twSlotList 𝛕 g (nodeTwist (𝐓𝐋𝐔).σ u v ρ) =
          discList (leftLift (plusShift X R ex) v (𝛕 ρ))
            ((𝐑𝐃).slotSigma (plusAct X R ex (leftLift (𝐓𝐋𝐔).σ v ρ) g))
            (leftLift (plusShift X R ex) u (𝛕 ρ)))) ∧
    -- (NR3)
    ((∀ (m : ℕ) (l : Fin (m + 1) → Equiv.Perm 𝐆𝐒) (g : Fin m → Equiv.Perm 𝐆𝐒),
        (List.ofFn fun j => discList (l j.castSucc) (g j) (l j.succ)).prod =
          discList (l 0) (List.ofFn g).prod (l (Fin.last m))) ∧
      (∀ ρ : Equiv.Perm 𝐆𝐒, discList ρ 1 ρ = 1) ∧
      (∀ (ρ : Equiv.Perm 𝐕) (e : Expr 𝐒 [] []) (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), Expr.top e ℓ ≠ 1 →
        Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ e ℓ) = 0) ∧
      (∀ (ρ : Equiv.Perm 𝐕) (e : Expr 𝐒 [] []) (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e), 𝐋 ρ e ℓ ≠ 1 →
        Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (𝐙 ρ e ℓ) = 0) ∧
      -- the labels of a disc are those of its renumbering tree: at other labels the labelled term vanishes
      (∀ (ρ : Equiv.Perm 𝐕) {u v : List (Fin (R₊).letters)} (e : Expr 𝐒 u v) (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e),
        ¬ 𝐂 ρ e μ → 𝐙 ρ e μ = 0) ∧
      -- (C1) `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ′`, the legs of `Λ` in the front identities or reader layers:
      -- `𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ`, one list for each disc
      (∀ (ρ : Equiv.Perm 𝐕) {u w v : List (Fin (R₊).letters)} (Λ' : Expr 𝐒 u w) (μΛ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Λ') (F : C1Front 𝐒 w v) (lab : F.Local 𝐫𝐝 (𝐑𝐃).Perms) (x : F.Filling 𝐫𝐝 (𝐑𝐃).Perms) (g : (𝐑𝐃).Perms) (_hr : C1FrontReads F) (_hc : 𝐂 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x)),
          𝐋 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) = (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).prod * 𝐋 ρ Λ' μΛ ∧ (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).length = F.holes) ∧
      -- (C2) the wrap by the gate of a strip of `D⁺`: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters)) {F' : List (Fin (R₊).letters)} (Δ' : Expr 𝐒 (next₊ a Q) F') (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 ((gate₊) a Q)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₂ gX g₃ gXd : (𝐑𝐃).Perms) (_hc : 𝐂 ρ (Expr.comp ((gate₊) a Q) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, μ, (g₂, gX, (g₃, μ', gXd)))),
          𝐋 ρ (Expr.comp ((gate₊) a Q) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, μ, (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ') ∧
      -- (C2) the gate displayed as a composite of two factors: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) (a : Fin (R₊).letters) (Q : List (Fin (R₊).letters)) {W F' : List (Fin (R₊).letters)} (c : Expr 𝐒 Q W) (χ : Expr 𝐒 W (List.append (α := Fin (R₊).letters) [far₊ a] (List.append (next₊ a Q) [dual₊ a]))) (_hgate : (gate₊) a Q = Expr.comp c χ) (Δ' : Expr 𝐒 (next₊ a Q) F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μχ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 χ) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₁ g₂ gX g₃ gXd : (𝐑𝐃).Perms) (_hc : 𝐂 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd)))),
          𝐋 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id [far₊ a]) (Expr.tensor Δ' (Expr.id [dual₊ a])))) (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [dual₊ a] ρ) Δ' μ') ∧
      -- (C3) the disc of a bend, the nested cups of a string: its list is `1`
      (∀ (ρ : Equiv.Perm 𝐕) (U : List (Fin (R₊).letters)) (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (stringCup K₊ U)) (_hc : 𝐂 ρ (stringCup K₊ U) μ),
          𝐋 ρ (stringCup K₊ U) μ = 1) ∧
      -- (C3) the pairing of two adjacent parts of the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P : List (Fin (R₊).letters)} (L₀ R₀ U : List (Fin (R₊).letters)) (Δ' : Expr 𝐒 P (L₀ ++ (bendWord K₊ U ++ R₀))) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (μp : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g : (𝐑𝐃).Perms) (_hc : 𝐂 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp)),
          𝐋 ρ (Expr.comp Δ' (Expr.comp (readsOn _) (pairingE K₊ L₀ R₀ U))) (g, μ', μp) = 𝐋 ρ Δ' μ') ∧
      -- (C3) the last auxiliary wire of the port bent into the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)} (a : Fin (R₊).letters) (Δ' : Expr 𝐒 (p ++ [(K₊).dual a]) F') (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (ℓR : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (readsOn (S := 𝐒) [(K₊).dual a, a])) (g g₁ : (𝐑𝐃).Perms) (_hc : 𝐂 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁)),
          𝐋 ρ (bendFrontE K₊ a Δ') (bendFrontEL K₊ a Δ' μ' ℓR g g₁) = 𝐋 (leftLift (𝐓𝐋𝐔).σ [a] ρ) Δ' μ') ∧
      -- (C3) the mirror image, the bent wire before the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {p F' : List (Fin (R₊).letters)} (a : Fin (R₊).letters) (Δ' : Expr 𝐒 ([a] ++ p) F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 (plusMirrorCup X R ex a p)) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g g₁ gZ : (𝐑𝐃).Perms) (_hc : 𝐂 ρ (Expr.comp (plusMirrorCup X R ex a p) (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ'))),
          𝐋 ρ (Expr.comp (plusMirrorCup X R ex a p) (Expr.tensor (Expr.id [(K₊).dual a]) Δ')) (g, μc, (g₁, gZ, μ')) = 𝐋 ρ Δ' μ')) ∧
    -- (NR4)
    -- the printed claim, at the offsets of the paper (`plusGapOffset`: the right end of the root has the identity, the
    -- gap to the left of a string `w` has `w⁻¹ ·` the offset on its right, and a label leg led to the right across
    -- `w` moves its number by the shift of `w`): a label leg taken at a gap of lift `l` by the reader `i` of the
    -- letter `a` and led to the exterior: the wire of the number `x` taken at the exterior is the wire of the number
    -- `ς(x)` taken at the gap, `ς` the offset of the gap, and the number keeps its name; the twist `A_l` carries the
    -- reader at the gap to the reader at the exterior and passes every word on the way
    ((plusGapOffset X R ex 1 = 1 ∧
      (∀ (ρ : Equiv.Perm 𝐕) (w : List (Fin (plusRD X R ex).letters)),
        plusGapOffset X R ex (leftLift (𝐓𝐋𝐔).σ w ρ) = (plusStringShift X R ex ρ w)⁻¹ * plusGapOffset X R ex ρ) ∧
      (∀ (ρ : Equiv.Perm 𝐕) (w : List (Fin (plusRD X R ex).letters)) (a : Fin (plusRD X R ex).letters)
        (i : Fin ((plusRD X R ex).readerCount a)),
        plusStringShift X R ex ρ w (plusLegSlot X R ex (leftLift (𝐓𝐋𝐔).σ w ρ) a i) = plusLegSlot X R ex ρ a i) ∧
      ∀ (l : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a)) (x : 𝐆𝐒),
        (plusLegSlot X R ex 1 a i = x ↔ plusLegSlot X R ex l a i = plusGapOffset X R ex l x) ∧
        name (plusGapOffset X R ex l) (plusLegSlot X R ex l a i) = plusLegSlot X R ex 1 a i ∧
        (𝚯 1 a i = (𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
            𝚯 l a i * (𝐀 l⁻¹ ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K))) ∧
        ∀ w : List (Fin (plusRD X R ex).letters), (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w 1).cinv *
            ((1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K) ⊗ₖ 𝐀 l) *
            (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w l).c =
          𝐀 l ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K)) ∧
    ((∀ (l l' : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((𝐑𝐃).readerCount ((𝐓𝐋𝐔).lo l a))),
        𝛕 (l'⁻¹ * l) ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l a) i⟩ =
          ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo l' a),
            (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo l' a) (Fin.cast (((𝐡𝐫) l a).trans ((𝐡𝐫) l' a).symm) i)⟩) ∧
      ∀ (b d : Equiv.Perm 𝐕) (a : Fin (plusRD X R ex).letters) (i : Fin ((plusRD X R ex).readerCount a)),
        (𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) *
            (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫 b a i =
          (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫 d a i *
            (𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim [a]) (WordIdx (𝐓𝐋𝐔).dim [a]) (routeLetters X).K.K)) ∧
        𝛕 (d⁻¹ * b) ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo b a),
            (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo b a) (Fin.cast ((𝐡𝐫) b a).symm i)⟩ =
          ⟨(𝐑𝐃).letterSort ((𝐓𝐋𝐔).lo d a), (𝐑𝐃).readerSlot ((𝐓𝐋𝐔).lo d a) (Fin.cast ((𝐡𝐫) d a).symm i)⟩ ∧
        ∀ w : List (Fin (plusRD X R ex).letters), (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w d).cinv *
            ((1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K) ⊗ₖ 𝐀 (d⁻¹ * b)) *
            (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) w b).c =
          𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K))) := by
  obtain ⟨hP, ⟨n1a, n1b, n1c, n1d, n1e⟩, hN2, ⟨h3a, h3b, h3c, h3d, -⟩, hN4⟩ := lemma_14_45_printed_full X R ex
  exact ⟨hP, ⟨n1a, n1b, n1c, fun a s hs ς ν => ⟨names_lift_append _ [a] [s] ς, names_lift_append _ [s] [a] ς,
    n1c s hs ς ν⟩, n1d, n1e⟩, hN2,
    ⟨h3a, h3b, h3c, h3d, plusTerm_zero_of_not_consistent X R ex, plusListsC_c1 X R ex, plusListsC_c2 X R ex,
      plusListsC_c2_split X R ex, plusListsC_c3_cup X R ex, plusListsC_c3_pairing X R ex,
      plusListsC_c3_front X R ex, plusListsC_c3_mirror X R ex⟩,
    ⟨(plusOffset_rule X R ex).1, (plusOffset_rule X R ex).2, plusLeg_across X R ex, plusNR4_printed X R ex⟩, hN4⟩

/-- **Lemma 14.45 (Step 7: names).** The printed statement: `lemma_14_45_full`. -/
alias lemma_14_45_printed := lemma_14_45_full

end SymPlGH.Paper.PrintedFirstB
