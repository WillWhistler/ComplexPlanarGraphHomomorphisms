module

public import SymPlGH.Paper.Section14PlusTableInstanceList

/-!
# Lemma 14.36 at the table of `D⁺`: the root with its top label

The entry of the table at a tuple vanishes unless the list of the root is the identity (NR3): the support of the table
is the set of the tuples at which the value of the root disc at the base point does not vanish and its top label is
`1`. The top label is part of the code of the root, so this set is the union of the direction classes of the root at
the codes of top label `1`. We add one key after the keys of the list of the discs (`plusGateKeys`), whose value is the
value of the root where its top label is `1` and zero elsewhere (`plusGateVal`), with the entry of those direction
classes (`plusGateEntry`); its set is the support of the table (`plusTable_14_36_at_plus_gate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)
open SymPlGH.Paper.Section14Composite

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝛗" => plusDI_op X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon

variable (words : List GroupWordNode) (x₀ : 𝐒𝐥)
  (restP : Program (Input D) (List (LKey X)) (InputBits D) (listBitEncoding (lKeyB X)))
  {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (hK1 : 1 ≤ K) (hKS : (plusSlotsL X).length ≤ K)

variable {W A Ω' : Type} [DecidableEq Ω'] (Δ : Input D → Disc W A) (leaf : Disc W A → Bool)
  (stations : Input D → Disc W A → List Step → List Ω') (ω₀ : Ω')

/-- **The keys of the fold with the root gate**: the keys of the list of the discs, then the gate. -/
def plusGateKeys (x : Input D) : List (Option (Disc W A × List Step × Ω')) :=
  (plusDiscList (Δ x) leaf (stations x)).map some ++ [none]

theorem length_plusGateKeys (x : Input D) :
    (plusGateKeys Δ leaf stations x).length = (plusDiscList (Δ x) leaf (stations x)).length + 1 := by
  simp [plusGateKeys]

theorem plusGateKeys_lt (x : Input D) {t : ℕ} (ht : t < (plusDiscList (Δ x) leaf (stations x)).length) :
    (plusGateKeys Δ leaf stations x)[t]'(by rw [length_plusGateKeys]; omega) =
      some ((plusDiscList (Δ x) leaf (stations x))[t]) := by
  simp [plusGateKeys, List.getElem_append_left, ht]

theorem plusGateKeys_last (x : Input D) :
    (plusGateKeys Δ leaf stations x)[(plusDiscList (Δ x) leaf (stations x)).length]'(by
      rw [length_plusGateKeys]; omega) = none := by
  simp [plusGateKeys]

/-- The layout of the fold with the root gate. -/
local notation "𝐋𝐲" => plusFoldLy (X := X) (S := S) (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) x₀ restP
  (Option (Disc W A × List Step × Ω')) (plusGateKeys Δ leaf stations) r'
  (fun x => (plusDiscList (Δ x) leaf (stations x)).length)

/-- The maps of the label keys of the catalogue. -/
local notation "𝐋𝐌" => plusLabMap X hK S words fun x => (plusCatP X S x₀ restP).run x

/-- The data of the strings at every input. -/
local notation "𝐃𝐭" => plusDtLy X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (Disc W A × List Step × Ω'))
  (plusGateKeys Δ leaf stations) r' (fun x => (plusDiscList (Δ x) leaf (stations x)).length)

/-- The sets of the keys of the second part. -/
local notation "𝐂𝐒𝐃" => plusClsSet (InputBits D) 𝐋𝐲 𝛗 (plusFoldDom X S words) 𝐋𝐌
  (plusRefSR X Cp₀ finite hcoupon).cls (plusRefSR X Cp₀ finite hcoupon).station
  (plusRefSR X Cp₀ finite hcoupon).rep (plusCodeN X (plusCodeN_bound X hK hK1))
  (plusCodeG X 𝐡𝐦 𝐡𝐟 (plusCodeG_bound X hK hKS)) (plusNodesDP X S) plusPosNameP (plusPosBP X S)
  (plusOffRP X S) (plusOffDP X S) (plusLeafNamesDP X S Cp₀ finite hcoupon) 𝐃𝐭

section Vals

variable {Vf : Type} [Zero Vf]
  (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
  (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)

/-- **The values of the keys with the root gate**: at a key of the list the value of its disc; at the gate the value
of the root disc at the base point where its top label is `1`, zero elsewhere. -/
def plusGateDiscVal (x : Input D) : Option (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf
  | some k, ℓ => discVal x k ℓ
  | none, ℓ => if topOk x ℓ then discVal x (Δ x, [], ω₀) ℓ else 0

/-- **The value of the key at the position `t` at a tuple**, with the root gate. -/
def plusGateVal (x : Input D) (t : ℕ) (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Vf :=
  match plusFoldNames X S x z with
  | some ℓ => plusGateDiscVal X S Δ ω₀ discVal topOk x ((plusGateKeys Δ leaf stations x).getD t none) ℓ
  | none => 0

theorem plusGateSet_iff (x : Input D) (t : ℕ) (ht : t < (plusGateKeys Δ leaf stations x).length)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusDiscSet X S words (plusGateDiscVal X S Δ ω₀ discVal topOk) x (plusGateKeys Δ leaf stations x)[t] z ↔
      plusFoldDom X S words x z ∧ plusGateVal X S Δ leaf stations ω₀ discVal topOk x t z ≠ 0 := by
  unfold plusDiscSet plusGateVal
  rw [List.getD_eq_getElem _ _ ht]
  refine and_congr_right fun _ => ?_
  rcases plusFoldNames X S x z with _ | ℓ
  · simp
  · simp

end Vals

variable (dirMap : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (query : Program ((Input D × ℕ) × List (Fin 𝐝)) (Fin r')
    (prodBitEncoding (prodBitEncoding (InputBits D) natBitEncoding) (listBitEncoding (finBitEncoding 𝐝)))
    (finBitEncoding r'))
  {Kf Vf : Type} [Field Kf] [AddCommGroup Vf] [Module Kf Vf] (Sh : DiscShapes Kf Vf r') (dir : Fin r' → Vf)
  (entsP : Program (Input D) (List (FoldDiscEntry Sh.count)) (InputBits D)
    (listBitEncoding (foldDiscEntryBits Sh.count)))
  (discP : Program (Input D × ℕ) (FoldDefs r') (prodBitEncoding (InputBits D) natBitEncoding) (foldDefsBits r'))
  (choice : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (discVal : (x : Input D) → (Disc W A × List Step × Ω') → PlusTextLabels X (plusFoldText X S x) → Vf)
  (topOk : (x : Input D) → PlusTextLabels X (plusFoldText X S x) → Prop)
  (code : (x : Input D) → ℕ → (Fin (plusFoldArity X S x) → Fin 𝐝) → Fin r')
  (topC : Fin r' → Prop) (s₀ : Fin Sh.count) (st₀ : List Ω')

/-- **The entry of the root gate**: the union of the direction classes of the root at the codes `k` with `topC k`
(the codes of top label `1`), its row the root (for the code), at the shape `s₀`. -/
def plusGateEntry (x : Input D) : FoldDiscEntry Sh.count :=
  (s₀, (0, (List.replicate r' [plusRootPos (Δ x) leaf (stations x) ω₀],
    some (((List.finRange r').filter fun k => decide (topC k)).map fun k : Fin r' =>
      (([] : List ℕ), [(𝐋𝐲).dirIdx r' x (plusRootPos (Δ x) leaf (stations x) ω₀) (k : ℕ)])))))

/-- The entries with the root gate. -/
local notation "𝐄" => fun x => entsP.run x ++ [plusGateEntry X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ Sh topC s₀ x]

/-- The values of the keys with the root gate. -/
local notation "𝐕" => plusGateVal X S Δ leaf stations ω₀ discVal topOk

/-- The sets of the keys with the root gate. -/
local notation "𝐃𝐒" => plusDiscSet X S words (plusGateDiscVal X S Δ ω₀ discVal topOk)

/-- The family of the members of the list at the layout. -/
local notation "𝐑𝐃" => (𝐋𝐲).layoutRel r' (plusFoldDom X S words) 𝐋𝐌 𝐂𝐒𝐃 𝐃𝐒 dirMap

/-- The number of keys of the second part for every node. -/
local notation "𝐌𝐜" => Fintype.card (plusGL X 𝐡𝐦 𝐡𝐟 × Equiv.Perm (ClassVariant D DL DR C) ×
  (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks) ×
  Option (Fin (plusVisibleClasses X (routeTyping X) (concExtra X)).classes))

/-- At the gate the value is the value of the root where it does not vanish. -/
theorem plusGateVal_last (h₀ : ∀ x, ω₀ ∈ stations x (Δ x) []) (x : Input D) (z : Fin (plusFoldArity X S x) → Fin 𝐝)
    (hv : 𝐕 x (plusDiscList (Δ x) leaf (stations x)).length z ≠ 0) :
    𝐕 x (plusDiscList (Δ x) leaf (stations x)).length z = 𝐕 x (plusRootPos (Δ x) leaf (stations x) ω₀) z ∧
      ∃ ℓ, plusFoldNames X S x z = some ℓ ∧ topOk x ℓ ∧ discVal x (Δ x, [], ω₀) ℓ ≠ 0 := by
  have hl := plusRootPos_lt (Δ x) leaf (stations x) (h₀ x)
  have e1 : (plusGateKeys Δ leaf stations x).getD (plusDiscList (Δ x) leaf (stations x)).length none = none := by
    simp [plusGateKeys]
  have e2 : (plusGateKeys Δ leaf stations x).getD (plusRootPos (Δ x) leaf (stations x) ω₀) none =
      some (Δ x, [], ω₀) := by
    have hl' : plusRootPos (Δ x) leaf (stations x) ω₀ < ((plusDiscList (Δ x) leaf (stations x)).map some).length := by
      simpa using hl
    rw [plusGateKeys, List.getD_append _ _ _ _ hl', List.getD_eq_getElem _ _ hl', List.getElem_map,
      plusDiscList_rootPos (Δ x) leaf (stations x) (h₀ x)]
  revert hv
  unfold plusGateVal
  rw [e1, e2]
  rcases plusFoldNames X S x z with _ | ℓ
  · intro hv; exact absurd rfl hv
  · intro hv
    simp only [plusGateDiscVal] at hv ⊢
    by_cases ht : topOk x ℓ
    · simp only [ht, ite_true] at hv ⊢
      exact ⟨by simp, ℓ, rfl, ht, hv⟩
    · simp only [ht, ite_false] at hv
      exact absurd rfl hv

/-- **Lemma 14.36 (Support) at the table of `D⁺`, with the root gate**: the instance `plusTable_14_36_at_plus` at the
keys of the list of the discs followed by the gate (`plusGateKeys`), the entries printed by `entsP` followed by the entry
of the gate (`plusGateEntry`), the values `plusGateVal`, and the root at the gate. The support of the table is the set
of the gate when the entry of the table vanishes exactly where the value of the root disc at the base point does or its
top label is not `1` (`topOk`), and on the support of the root `topOk` is read off its code (`topC`). -/
theorem plusTable_14_36_at_plus_gate [NeZero r']
    (hst : ∀ x, stations x (Δ x) [] = st₀) (h₀ : ω₀ ∈ st₀)
    (hlenE : ∀ x, (entsP.run x).length = (plusDiscList (Δ x) leaf (stations x)).length)
    (hread : ∀ x i a, plusFoldDom X S words x a →
      query.run ((x, i), List.ofFn a) = PlusFoldLayout.layoutLab r' 𝐋𝐌 dirMap x i a)
    (hP : ∀ x B, discP.run (x, B) = discBlocks Sh dir (𝐄 x) B)
    (hrow : ∀ x t (ht : t < (entsP.run x).length) (v : ℕ), ∀ p ∈ (entsP.run x)[t].row v, p < t)
    (hloc : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v < r',
      (entsP.run x)[t].2.1 + v < (𝐋𝐲).discBase r' x)
    (hlen : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ v : Fin r',
      ((entsP.run x)[t].row v).length = Sh.holes (entsP.run x)[t].1 v)
    (hval : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ z, plusFoldDom X S words x z →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z =
        c • Sh.map (entsP.run x)[t].1 (choice x t z) (fun j => 𝐕 x (((entsP.run x)[t].row (choice x t z)).getD j 0) z))
    (hcodeD : ∀ x, ∀ t < (entsP.run x).length, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      ∃ c : Kf, c ≠ 0 ∧ 𝐕 x t z = c • dir (code x t z))
    (hchoice : ∀ x t (ht : t < (entsP.run x).length), (entsP.run x)[t].2.2.2 = none → ∀ (v : Fin r') z,
      𝐑𝐃 x ((entsP.run x)[t].2.1 + v) z ↔ plusFoldDom X S words x z ∧ choice x t z = v)
    (hgiven : ∀ x t (ht : t < (entsP.run x).length) pcs, (entsP.run x)[t].2.2.2 = some pcs →
      (∀ pc ∈ pcs, pc.1 = [] ∧ ∀ j ∈ pc.2, j < plusDiscIdx (r := r') ((𝐋𝐲).discBase r' x) t) ∧
        ∀ z, (plusFoldDom X S words x z ∧ 𝐕 x t z ≠ 0) ↔
          plusFoldDom X S words x z ∧ ∃ pc ∈ pcs, ∀ j ∈ pc.2, 𝐑𝐃 x j z)
    (hdirmap : ∀ x, ∀ t < (entsP.run x).length + 1, ∀ z, plusFoldDom X S words x z → 𝐕 x t z ≠ 0 →
      dirMap x t z = code x t z)
    (hcodeRoot : ∀ x z, code x (entsP.run x).length z = code x (plusRootPos (Δ x) leaf (stations x) ω₀) z)
    (htop : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldDom X S words x z →
      plusFoldNames X S x z = some ℓ → discVal x (Δ x, [], ω₀) ℓ ≠ 0 →
      (topOk x ℓ ↔ topC (dirMap x (plusRootPos (Δ x) leaf (stations x) ω₀) z)))
    (hpresD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      PreservesRelation 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]))
    (hcongD : ∀ x t (ht : t < (plusGateKeys Δ leaf stations x).length),
      LabelCongruence 𝛗 (𝐃𝐒 x (plusGateKeys Δ leaf stations x)[t]) (dirMap x t))
    (hrootv : ∀ x (z : Fin (plusFoldArity X S x) → Fin 𝐝) ℓ, plusFoldNames X S x z = some ℓ →
      (plusFoldTable X S x z ≠ 0 ↔ topOk x ℓ ∧ discVal x (Δ x, [], ω₀) ℓ ≠ 0)) :
    ∃ witness : Program (Input D) (List Unit × List (List (Fin 𝐝))) (InputBits D)
        (physicalTypeSearchSourceEncoding 𝐝),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
          (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
            some (⟨[], [], E⟩, ps)),
          IsSupportWitness (routeLetters X).K (plusLiftedTable (runWs X Cp r) hE) (witness.run x) := by
  have h₀' : ∀ x, ω₀ ∈ stations x (Δ x) [] := fun x => hst x ▸ h₀
  have hrp : ∀ x, plusRootPos (Δ x) leaf (stations x) ω₀ < (entsP.run x).length := fun x =>
    (hlenE x).symm ▸ plusRootPos_lt (Δ x) leaf (stations x) (h₀' x)
  have hlenG : ∀ x, (𝐄 x).length = (entsP.run x).length + 1 := fun x => by simp
  have hgetL : ∀ x t (ht : t < (entsP.run x).length), (𝐄 x)[t]'(by rw [hlenG]; omega) = (entsP.run x)[t] :=
    fun x t ht => List.getElem_append_left ht
  have hgetN : ∀ x, (𝐄 x)[(entsP.run x).length]'(by rw [hlenG]; omega) =
      plusGateEntry X S Cp₀ finite hcoupon x₀ restP Δ leaf stations ω₀ Sh topC s₀ x := fun x => by simp
  have hcase : ∀ x t, t < (𝐄 x).length → t < (entsP.run x).length ∨ t = (entsP.run x).length := fun x t ht => by
    rw [hlenG] at ht; omega
  refine plusTable_14_36_at_plus X S Cp₀ finite hcoupon words x₀ restP hK hK1 hKS (Option (Disc W A × List Step × Ω'))
    (plusGateKeys Δ leaf stations) (fun x => (plusDiscList (Δ x) leaf (stations x)).length) dirMap 𝐃𝐒 query
    (plusRootIdxP (InputBits D) (plusCatP X S x₀ restP) (plusNodesDP X S) entsP r' 𝐌𝐜 0 0)
    Sh dir 𝐄 discP choice 𝐕 code hread hP ?hlenK ?hrow ?hloc ?hlen ?hval ?hcodeD ?hchoice ?hgiven
    (fun x t ht z => plusGateSet_iff X S words Δ leaf stations ω₀ discVal topOk x t ht z)
    (fun x t ht z hz hv => hdirmap x t (by rw [hlenG] at ht; exact ht) z hz hv) hpresD hcongD ?hroot ?hpos ?hsupp
  case hlenK =>
    intro x
    dsimp only [plusFoldLy]
    rw [length_plusGateKeys, hlenG, hlenE]
  case hrow =>
    intro x t ht v p hp
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hp; exact hrow x t h v p hp
    · rw [hgetN x] at hp
      simp only [plusGateEntry, FoldDiscEntry.row] at hp
      rcases Nat.lt_or_ge v r' with hv | hv
      · rw [List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_replicate] at hp
        simp only [List.mem_singleton] at hp
        rw [hp]; exact hrp x
      · rw [List.getD_eq_default _ _ (by simpa using hv)] at hp
        simp at hp
  case hloc =>
    intro x t ht hn v hv
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hn ⊢; exact hloc x t h hn v hv
    · rw [hgetN x] at hn; simp [plusGateEntry] at hn
  case hlen =>
    intro x t ht hn v
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hn ⊢; exact hlen x t h hn v
    · rw [hgetN x] at hn; simp [plusGateEntry] at hn
  case hval =>
    intro x t ht hn z hz
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hn ⊢; exact hval x t h hn z hz
    · rw [hgetN x] at hn; simp [plusGateEntry] at hn
  case hcodeD =>
    intro x t ht z hz hv
    rcases hcase x t ht with h | rfl
    · exact hcodeD x t h z hz hv
    · obtain ⟨e, -⟩ := plusGateVal_last X S Δ leaf stations ω₀ discVal topOk h₀' x z (by rw [← hlenE]; exact hv)
      rw [← hlenE] at e
      rw [e, hcodeRoot x z]
      exact hcodeD x _ (hrp x) z hz (by rw [← e]; exact hv)
  case hchoice =>
    intro x t ht hn v z
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hn ⊢; exact hchoice x t h hn v z
    · rw [hgetN x] at hn; simp [plusGateEntry] at hn
  case hgiven =>
    intro x t ht pcs hs
    rcases hcase x t ht with h | rfl
    · rw [hgetL x t h] at hs; exact hgiven x t h pcs hs
    · rw [hgetN x] at hs
      simp only [plusGateEntry, Option.some.injEq] at hs
      subst hs
      set rp := plusRootPos (Δ x) leaf (stations x) ω₀ with hrpdef
      have hrpN : rp < (plusDiscList (Δ x) leaf (stations x)).length := plusRootPos_lt (Δ x) leaf (stations x) (h₀' x)
      have hkeyLen : rp < ((𝐋𝐲).discKeys x).length := by
        dsimp only [plusFoldLy]; rw [length_plusGateKeys]; omega
      have hl' : rp < ((plusDiscList (Δ x) leaf (stations x)).map some).length := by simpa using hrpN
      have hk0 : (((plusDiscList (Δ x) leaf (stations x)).map some ++ [none]) :
          List (Option (Disc W A × List Step × Ω')))[rp]'(by simp; omega) = some (Δ x, [], ω₀) := by
        rw [List.getElem_append_left hl', List.getElem_map, plusDiscList_rootPos (Δ x) leaf (stations x) (h₀' x)]
      have hkey : ((𝐋𝐲).discKeys x)[rp]'hkeyLen = some (Δ x, [], ω₀) := by
        dsimp only [plusFoldLy, plusGateKeys]
        exact hk0
      have hnDir : (𝐋𝐲).nDir = r' := by dsimp only [plusFoldLy]
      have hdirRel : ∀ (k : Fin r') z, 𝐑𝐃 x ((𝐋𝐲).dirIdx r' x rp k) z ↔
          (plusFoldDom X S words x z ∧ ∃ ℓ, plusFoldNames X S x z = some ℓ ∧ discVal x (Δ x, [], ω₀) ℓ ≠ 0) ∧
            dirMap x rp z = k := by
        intro k z
        rw [(𝐋𝐲).layoutRel_dir r' x hkeyLen (by rw [hnDir]; exact k.isLt)]
        show (𝐃𝐒 x ((𝐋𝐲).discKeys x)[rp] z ∧ _) ↔ _
        rw [hkey]
        simp only [plusDiscSet, plusGateDiscVal, Fin.val_inj]
      have hvalN : ∀ z ℓ, plusFoldNames X S x z = some ℓ →
          𝐕 x (entsP.run x).length z = if topOk x ℓ then discVal x (Δ x, [], ω₀) ℓ else 0 := by
        intro z ℓ hℓ
        have e1 : (plusGateKeys Δ leaf stations x).getD (entsP.run x).length none = none := by
          rw [hlenE]; simp [plusGateKeys]
        unfold plusGateVal
        rw [e1, hℓ]
        rfl
      refine ⟨fun pc hpc => ?_, fun z => ?_⟩
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hpc
        refine ⟨rfl, fun j hj => ?_⟩
        simp only [List.mem_singleton] at hj
        subst hj
        have hm : (rp + 1) * (r' + 1) ≤ (entsP.run x).length * (r' + 1) :=
          Nat.mul_le_mul_right _ (by rw [hlenE]; omega)
        have hk := k.isLt
        simp only [PlusFoldLayout.dirIdx, PlusFoldLayout.discIdx, plusDiscIdx, hnDir]
        rw [Nat.add_mul] at hm
        omega
      · constructor
        · rintro ⟨hz, hv⟩
          obtain ⟨-, ℓ, hℓ, ht, hd⟩ :=
            plusGateVal_last X S Δ leaf stations ω₀ discVal topOk h₀' x z (by rw [← hlenE]; exact hv)
          refine ⟨hz, ([], [(𝐋𝐲).dirIdx r' x rp (dirMap x rp z)]), ?_, fun j hj => ?_⟩
          · refine List.mem_map.mpr ⟨dirMap x rp z, ?_, rfl⟩
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            exact (htop x z ℓ hz hℓ hd).mp ht
          · simp only [List.mem_singleton] at hj
            subst hj
            exact (hdirRel _ z).mpr ⟨⟨hz, ℓ, hℓ, hd⟩, rfl⟩
        · rintro ⟨hz, pc, hpc, hall⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpc
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hk
          obtain ⟨⟨-, ℓ, hℓ, hd⟩, hdm⟩ := (hdirRel k z).mp (hall _ List.mem_cons_self)
          refine ⟨hz, ?_⟩
          rw [hvalN z ℓ hℓ]
          have ht : topOk x ℓ := (htop x z ℓ hz hℓ hd).mpr (by rw [hdm]; exact hk)
          simp only [ht, ite_true]
          exact hd
  case hroot =>
    intro x
    rw [plusRootIdxP_run]
    dsimp only [plusFoldLy, PlusFoldLayout.rootIdx, PlusFoldLayout.discIdx, PlusFoldLayout.discBase,
      PlusFoldLayout.clsBase]
    simp [plusClsKeys, hlenE]
  case hpos =>
    intro x
    dsimp only [plusFoldLy]
    rw [length_plusGateKeys]; omega
  case hsupp =>
    intro x z
    rw [plusDiscSet_root_supp X S words (plusGateDiscVal X S Δ ω₀ discVal topOk) (fun _ => none)
      (fun x z ℓ hℓ => by
        rw [hrootv x z ℓ hℓ]
        simp only [plusGateDiscVal]
        by_cases h : topOk x ℓ <;> simp [h]) x z]
    have hk : (plusGateKeys Δ leaf stations x)[(plusDiscList (Δ x) leaf (stations x)).length]'(by
        rw [length_plusGateKeys]; omega) = none := by
      simp [plusGateKeys]
    dsimp only [plusFoldLy]
    exact iff_of_eq (congrArg (fun k => 𝐃𝐒 x k z) hk.symm)

end SymPlGH.Paper.Section14Record

