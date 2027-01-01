module

public import SymPlGH.Paper.PrintedFirstB
public import SymPlGH.Paper.Section14TableRoot
public import SymPlGH.Paper.Section14RingExpansion
public import SymPlGH.Paper.Section14RecordPlusEntryLive
public import SymPlGH.Paper.Section14NamesLists

/-!
# Lemma 14.45 at the labelled diagram `D⁺`

The numbers of the expansion `D⁺` of an instance are the global slots of its typed datum (`plusTDatum X R ex`); the
shifts, the offsets, the renumberings and the lists are bijections of the numbers. A letter `a` has the shift
`plusShift X R ex a`, the copy permutation of its lift (`plusTau`); the offset of a gap is the copy permutation of
its lift (`plusTau_leftLift`); a renumbering is a slot permutation `g`, the bijection `slotSigma g` of the numbers.
At these objects `lemma_14_45_printed_shapes` states Lemma 14.45 with no further hypothesis: the twists of `D⁺`, its
lifted letters, its slot twist and the laws of its typed datum are those of the expansion.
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
/-- The numbers of the expansion: the global slots of its typed datum. -/
local notation "𝐆𝐒" => Σ s, Fin ((plusTDatum X R ex).slots s)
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
/-- The consistency of the labels of a term of the expansion. -/
local notation "𝐂" => (𝐑𝐃).LiftConsistentNode 𝐥𝐰 (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐀 (plusAct X R ex) 𝐫𝐝

/-- **The shift of a letter of `D⁺`**: the bijection of the numbers by the copy permutation of its lift. -/
def plusShift (a : Fin (plusRD X R ex).letters) : Equiv.Perm 𝐆𝐒 := 𝛕 ((𝐓𝐋𝐔).σ a)

/-- The copy permutation of the lift of a word is the shift of the word. -/
theorem plusTau_wordPerm (w : List (Fin (plusRD X R ex).letters)) :
    𝛕 (wordPerm (𝐓𝐋𝐔).σ w) = wordPerm (plusShift X R ex) w := by
  induction w with
  | nil => exact (plusSlotTwist X R ex).one
  | cons a w ih =>
    rw [wordPerm_cons, wordPerm_cons, (plusSlotTwist X R ex).mul, ih]
    rfl

/-- **The offset of a gap of `D⁺` is the copy permutation of its lift**: the offset at the left of a word ending at
a gap of lift `ρ` is the left lift of the shifts. -/
theorem plusTau_leftLift (w : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕) :
    𝛕 (leftLift (𝐓𝐋𝐔).σ w ρ) = leftLift (plusShift X R ex) w (𝛕 ρ) := by
  rw [leftLift, leftLift, (plusSlotTwist X R ex).mul, (plusSlotTwist X R ex).inv, plusTau_wordPerm]

/-- **A labelled term of `D⁺` that does not vanish has consistent labels** (Lemma 13.27 at every node). -/
theorem plusConsistent_of_ne_zero (ρ : Equiv.Perm 𝐕) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr 𝐒 u v)
    (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 e) (h : 𝐙 ρ e μ ≠ 0) : 𝐂 ρ e μ := by
  by_contra hc
  exact h (twTerm_eq_zero_of_not_consistent 𝐓𝐋𝐔 𝐥𝐰 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) ρ e μ hc)

/-- **Lemma 14.45 (Step 7: names)** at the labelled diagram `D⁺`, with (NR3) at every disc of the shapes of the
constructions whose crossings, cups and pairings pass the lists (`lemma_14_45_printed_full` states it at the printed
discs): the numbers are the global slots of
its typed datum, a letter `a` shifts them by `plusShift a`, the offset of a gap is the copy permutation of its lift
(`plusTau_leftLift`), a renumbering is a slot permutation. (Preamble) At a leaf the wire of a position is that of the
number moved by the quotient of the offsets of its two gaps; the labels of a tuple of `Inv₀` at the leaf, a bijection
with values in the wires of their positions, are the list of exactly one renumbering (and a map is such a list only if
it is such a bijection), and the edge of the leaf lies in the component of that renumbering. (NR1) The name of the number of a letter does not change
along a string; at a crossing with a colour wire (the letter at the left gap of the colour letter `s`, its number
moved by the shift of `s`); at a bend (the pair word `a^∨ a` of the cup has the shift `1`, so the offsets at its two
ends agree); where the letter passes a local tensor `u → v` on the right of that tensor (below and above it the
letter stands in `u ++ a :: w` and `v ++ a :: w`, and the gap on its left is the one gap of lift read off `a :: w`);
and where its letter passes on its left a local tensor between strings of displacement wires (shift the identity)
whose renumbering fixes it. (NR2) Across the edge of a disc the name `x` on the side of the port
becomes `𝐠 x` on the side of the front, `𝐠 = (ς⁺)⁻¹ g ς⁻`, whatever the place at which the edge meets the letters,
and the list stored at a node of `D⁺` is its renumbering in names. (NR3) The lists of consecutive discs multiply,
the list of the root is the identity, and the labelled diagram vanishes, at every lift, unless the list of the root
is the identity; at the discs of the constructions, where the labelled term of the disc does not vanish:
`𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ` in (C1), one list for each disc of the arrangement, and `𝐠_Δ = 𝐠_{Δ'}` in (C2) and in
the three forms of (C3), the crossings, cups and pairings passing the lists; the disc of a bend has the list `1`.
(NR4) Label legs follow the tree: the slot read by a letter at a gap of lift `l'` is the slot read at a gap of lift
`l` moved by the copy permutation of the twist, and as an identity of diagrams the twist carries the reader at one lift
to the reader at the other and passes every word. -/
theorem lemma_14_45_printed_shapes :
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
      -- (C1) `T_Δ = (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ}) ∘ Λ'`: `𝐠_Δ = 𝐠_{Δ₁} ⋯ 𝐠_{Δₘ} 𝐠_Λ`, one list for each disc
      (∀ (ρ : Equiv.Perm 𝐕) {u w v : List (Fin (plusRD X R ex).letters)} (Λ' : Expr 𝐒 u w)
        (μΛ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Λ') (F : C1Front 𝐒 w v) (lab : F.Local 𝐫𝐝 (𝐑𝐃).Perms)
        (x : F.Filling 𝐫𝐝 (𝐑𝐃).Perms) (g : (𝐑𝐃).Perms), C1LegsPass 𝐓𝐋𝐔 𝐥𝐰 𝐦 𝐀 F →
        𝐙 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) ≠ 0 →
        𝐋 ρ (Expr.comp Λ' (F.expr x)) (g, μΛ, F.labels lab x) = (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).prod * 𝐋 ρ Λ' μΛ ∧
          (c1Lists 𝐓𝐋𝐔 𝛕 ρ F lab x).length = F.holes) ∧
      -- (C2) `T_Δ = (1_X ⊗ T_{Δ'} ⊗ 1_{X^∨}) ∘ (χ ⊗ 1_{X^∨}) ∘ (1 ⊗ cup of X)`: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P Q Xw P' F' Xd : List (Fin (plusRD X R ex).letters)} (c : Expr 𝐒 P Q)
        (χ : Expr 𝐒 Q (Xw ++ (P' ++ Xd))) (Δ' : Expr 𝐒 P' F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c)
        (μχ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 χ) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (g₀ g₁ g₂ gX g₃ gXd : (𝐑𝐃).Perms),
        𝐏 c → 𝐏 χ →
        𝐙 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
          (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) ≠ 0 →
        𝐋 ρ (Expr.comp (Expr.comp c χ) (Expr.tensor (Expr.id Xw) (Expr.tensor Δ' (Expr.id Xd))))
          (g₀, (g₁, μc, μχ), (g₂, gX, (g₃, μ', gXd))) = 𝐋 (leftLift (𝐓𝐋𝐔).σ Xd ρ) Δ' μ') ∧
      -- (C3) the disc of a bend: its term is the cup
      (∀ (ρ : Equiv.Perm 𝐕) {F : List (Fin (plusRD X R ex).letters)} (b : Expr 𝐒 [] F)
        (μ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 b), 𝐏 b → 𝐙 ρ b μ ≠ 0 → 𝐋 ρ b μ = 1) ∧
      -- (C3) `T_Δ` is `T_{Δ'}` followed by the pairing of two adjacent parts of its front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P F' F : List (Fin (plusRD X R ex).letters)} (Δ' : Expr 𝐒 P F') (p : Expr 𝐒 F' F)
        (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ') (μp : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 p) (g : (𝐑𝐃).Perms), 𝐏 p →
        𝐙 ρ (Expr.comp Δ' p) (g, μ', μp) ≠ 0 → 𝐋 ρ (Expr.comp Δ' p) (g, μ', μp) = 𝐋 ρ Δ' μ') ∧
      -- (C3) the last auxiliary wires of the port bent into the front, `T_Δ = (T_{Δ'} ⊗ 1) ∘ (1 ⊗ cup)`:
      -- `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P P' F' Z : List (Fin (plusRD X R ex).letters)} (c : Expr 𝐒 P (P' ++ Z))
        (Δ' : Expr 𝐒 P' F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
        (g g₁ gZ : (𝐑𝐃).Perms), 𝐏 c →
        𝐙 ρ (Expr.comp c (Expr.tensor Δ' (Expr.id Z))) (g, μc, (g₁, μ', gZ)) ≠ 0 →
        𝐋 ρ (Expr.comp c (Expr.tensor Δ' (Expr.id Z))) (g, μc, (g₁, μ', gZ)) = 𝐋 (leftLift (𝐓𝐋𝐔).σ Z ρ) Δ' μ') ∧
      -- (C3) the mirror image, the bent wires before the front: `𝐠_Δ = 𝐠_{Δ'}`
      (∀ (ρ : Equiv.Perm 𝐕) {P P' F' Z : List (Fin (plusRD X R ex).letters)} (c : Expr 𝐒 P (Z ++ P'))
        (Δ' : Expr 𝐒 P' F') (μc : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 c) (μ' : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Δ')
        (g g₁ gZ : (𝐑𝐃).Perms), 𝐏 c →
        𝐙 ρ (Expr.comp c (Expr.tensor (Expr.id Z) Δ')) (g, μc, (g₁, gZ, μ')) ≠ 0 →
        𝐋 ρ (Expr.comp c (Expr.tensor (Expr.id Z) Δ')) (g, μc, (g₁, gZ, μ')) = 𝐋 ρ Δ' μ')) ∧
    -- (NR4)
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
          𝐀 (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim w) (WordIdx (𝐓𝐋𝐔).dim w) (routeLetters X).K.K)) := by
  have hτ := plusSlotTwist X R ex
  refine ⟨fun ρ u v => ⟨?_, fun z => ⟨exists_unique_slotList 𝛕 _ z, fun e μ _ => ?_⟩⟩, ?_⟩
  · rw [nodeTwist, hτ.mul, hτ.inv]
  · obtain ⟨M, hM⟩ := (𝐑𝐃).liftTerm_eq_resolve 𝐥𝐰 (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐀 𝐫𝐝 𝚯 ρ e μ
    exact ⟨M, hM⟩
  refine ⟨⟨(names_N1_full (plusShift X R ex)).1, (names_N1_full (plusShift X R ex)).2,
      fun s _ ς ν => (names_N1_full (plusShift X R ex)).1 [s] ς ν, fun a ς ν => ?_,
      fun u v w a ρ ν => ⟨leftLift_append _ u (a :: w) ρ, leftLift_append _ v (a :: w) ρ, ?_⟩⟩, ⟨names_N2, names_N2_place (plusShift X R ex), fun g u v ρ => ?_⟩,
    ⟨names_N3, names_N3_root, fun ρ e ℓ h => ?_, fun ρ e ℓ h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨names_N4 (plusSlotTwist X R ex), fun b d a i => ?_⟩⟩
  · have hb : wordPerm (plusShift X R ex) [(plusLoopCaps X R ex).dual a, a] = 1 := by
      rw [wordPerm_cons, wordPerm_cons, wordPerm_nil, one_mul]
      change 𝛕 ((𝐓𝐋𝐔).σ a) * 𝛕 ((𝐓𝐋𝐔).σ ((plusLoopCaps X R ex).dual a)) = 1
      rw [← (plusSlotTwist X R ex).mul, (plusLoopCaps X R ex).sigma_dual a, (plusSlotTwist X R ex).one]
    refine ⟨hb, ?_⟩
    rw [(names_N1_full (plusShift X R ex)).1, hb, one_smul]
  · rw [show a :: w = [a] ++ w from rfl, leftLift_append]
    exact (names_N1_full (plusShift X R ex)).1 [a] _ ν
  · rw [twSlotList_nodeTwist (plusSlotTwist X R ex) g u v ρ, plusTau_leftLift, plusTau_leftLift]
    rfl
  · exact RecordDatum.readRoot_liftTerm_twisted_eq_zero 𝐑𝐃 𝐥𝐰 (plusTwist_lawsAct X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐫𝐝 𝚯 ρ e ℓ h
  · exact RecordDatum.readRoot_liftTerm_twisted_eq_zero 𝐑𝐃 𝐥𝐰 (plusTwist_lawsAct X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage 𝐥𝐰) 𝐦 𝐫𝐝 𝚯 ρ e ℓ fun ht => h (slotListAt_eq_one_of_top hτ ρ e ℓ ht)
  · exact fun ρ u w v Λ' μΛ F lab x g hF hne =>
      ⟨slotListAt_c1 𝐥𝐰 hτ ρ Λ' μΛ F lab x g hF (plusConsistent_of_ne_zero X R ex ρ _ _ hne),
        length_c1Lists ρ F lab x⟩
  · exact fun ρ P Q Xw P' F' Xd c χ Δ' μc μχ μ' g₀ g₁ g₂ gX g₃ gXd hpc hpχ hne =>
      slotListAt_c2 𝐥𝐰 hτ ρ c χ Δ' μc μχ μ' g₀ g₁ g₂ gX g₃ gXd hpc hpχ (plusConsistent_of_ne_zero X R ex ρ _ _ hne)
  · exact fun ρ F b μ hb hne =>
      slotListAt_eq_one_of_passes 𝐥𝐰 hτ ρ b μ hb (plusConsistent_of_ne_zero X R ex ρ _ _ hne)
  · exact fun ρ P F' F Δ' p μ' μp g hp hne =>
      slotListAt_c3_pairing 𝐥𝐰 hτ ρ Δ' p μ' μp g hp (plusConsistent_of_ne_zero X R ex ρ _ _ hne)
  · exact fun ρ P P' F' Z c Δ' μc μ' g g₁ gZ hp hne =>
      slotListAt_c3_front 𝐥𝐰 hτ ρ c Δ' μc μ' g g₁ gZ hp (plusConsistent_of_ne_zero X R ex ρ _ _ hne)
  · exact fun ρ P P' F' Z c Δ' μc μ' g g₁ gZ hp hne =>
      slotListAt_c3_mirror 𝐥𝐰 hτ ρ c Δ' μc μ' g g₁ gZ hp (plusConsistent_of_ne_zero X R ex ρ _ _ hne)
  · exact names_N4_diagram 𝐥𝐰 (plusTwist_lawsAct X R ex) (plusTwistsLetters X R ex) (plusSlotTwist X R ex) b d a i

end SymPlGH.Paper.PrintedFirstB
