module

public import SymPlGH.Paper.Section14PlusDiscWrapKey
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2

/-!
# The value identity of a wrap with a map depending on discrete data (Rule 2, proof of Lemma 14.36)

At a wrap of `D⁺` the map `Ω` of Rule 2 depends on the labels of the text only through discrete data: the slots read by
the cup of the letter and the list of the disc inside it. The value identity of a wrap then holds with a map read off a
finite family at the datum of the labels (`PlusWrapIdentityV`), and the value of the wrap is a nonzero multiple of a
shape of one hole at the choice of the entry, the member of the family being read off the choice (`wrapShapesV`,
`plusWrap_hvalV`).

* `wrapShapesV`, `wrap_hvalV`: the shapes of one hole whose member is read off the choice, and the value of a wrap in
  that form;
* `PlusWrapIdentityV`, `plusWrap_hvalV`: **the value identity of a wrap with a map depending on discrete data**, and the
  value of the wrap key in the form of a shape;
* `plusWrap1Dat`, `plusWrap1Map`: the discrete datum of a wrap by one letter (the labels of the gate and the list of
  the wrapped disc) and its map `Ω`;
* `plusWrap1_identity`: **the value identity of a wrap by one letter with the empty port** (Lemma 14.51), with the
  scalar `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

/-! ## Shapes of one hole whose member is read off the choice -/

section Shapes

attribute [local instance] Classical.propDecidable

variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]

/-- **The shapes of the wraps whose member is read off the choice**: one shape, one hole at every choice, the member
`ω (sel v)` of the family where the choice `v` is live and zero elsewhere. -/
def wrapShapesV {r m : ℕ} (ω : Fin m → V →ₗ[K] V) (liveC : Fin r → Prop) (sel : Fin r → Fin m) :
    DiscShapes K V r where
  count := 1
  holes _ _ := 1
  map _ v := if liveC v then oneHole (ω (sel v)) else 0

variable {K}

/-- **The value of a wrap in the form of a shape whose member is read off the choice**: let the value `w` of the wrap
be, at a live choice `v`, a nonzero multiple of `Ω` of the value `w'` of the disc inside it, with `Ω` a nonzero multiple
of the member `ω (sel v)`, and zero at a choice that is not live. Then `w` is a nonzero multiple of the shape at the
choice `v` at the value `w'`. -/
theorem wrap_hvalV {r m : ℕ} (ω : Fin m → V →ₗ[K] V) (liveC : Fin r → Prop) (sel : Fin r → Fin m) (v : Fin r)
    (Ω : V →ₗ[K] V) (w w' : V) (hΩ : liveC v → ∃ a : K, a ≠ 0 ∧ Ω = a • ω (sel v))
    (hlive : liveC v → ∃ c : K, c ≠ 0 ∧ w = c • Ω w') (hdead : ¬ liveC v → w = 0) :
    ∃ c : K, c ≠ 0 ∧ w = c • (wrapShapesV K ω liveC sel).map ⟨0, Nat.one_pos⟩ v (fun _ => w') := by
  by_cases hv : liveC v
  · obtain ⟨c, hc, hw⟩ := hlive hv
    obtain ⟨a, ha, hΩ'⟩ := hΩ hv
    refine ⟨c * a, mul_ne_zero hc ha, ?_⟩
    simp only [wrapShapesV, hv, ite_true, hw, hΩ', LinearMap.smul_apply, smul_smul]
    rfl
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [wrapShapesV, hv, ite_false, hdead hv]
    rw [one_smul]
    rfl

end Shapes

/-! ## The value identity of a wrap with a map depending on discrete data -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K

variable {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode}

/-- **The value identity of a wrap with a map depending on discrete data** (Lemma 14.51): at every family `ℓ` of labels
of the text at which the reading of the gate is live, the value of the wrap key `Kw` is a nonzero multiple of the map
`ω (d ℓ)` at the datum `d ℓ` of the labels of the value of the key `Ki` of the disc inside it; where the reading is not
live, the value of the wrap is zero. -/
def PlusWrapIdentityV {Dd : Type} (Kw Ki : PlusKeyDisc X r₀ t words) (live : PlusTextLab X r₀ t → Prop)
    (d : PlusTextLab X r₀ t → Dd) (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) : Prop :=
  ∀ ℓ, (live ℓ → ∃ c : 𝐊𝐤, c ≠ 0 ∧ Kw.val ℓ = c • ω (d ℓ) (Ki.val ℓ)) ∧ (¬ live ℓ → Kw.val ℓ = 0)

/-- **The value of a wrap key in the form of a shape of one hole** (the hypothesis `hval` of the recursion of the values
at a wrap entry): when the value identity holds with the map `ω (d ℓ)`, the choice `v ℓ` of the entry is live exactly
where the reading is, and at a live choice `ω (d ℓ)` is a nonzero multiple of the member `ωF (sel (v ℓ))` of a finite
family read off the choice, the value of the wrap key at `ℓ` is a nonzero multiple of the shape of `wrapShapesV` at the
choice `v ℓ` at the value of the inner key. -/
theorem plusWrap_hvalV {r m : ℕ} {Dd : Type} (ωF : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) (liveC : Fin r → Prop)
    (sel : Fin r → Fin m) (Kw Ki : PlusKeyDisc X r₀ t words) (live : PlusTextLab X r₀ t → Prop)
    (d : PlusTextLab X r₀ t → Dd) (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) (hid : PlusWrapIdentityV Kw Ki live d ω)
    (v : PlusTextLab X r₀ t → Fin r) (hv : ∀ ℓ, liveC (v ℓ) ↔ live ℓ)
    (hsel : ∀ ℓ, live ℓ → ∃ a : 𝐊𝐤, a ≠ 0 ∧ ω (d ℓ) = a • ωF (sel (v ℓ))) (ℓ : PlusTextLab X r₀ t) :
    ∃ c : 𝐊𝐤, c ≠ 0 ∧ Kw.val ℓ = c • (wrapShapesV 𝐊𝐤 ωF liveC sel).map ⟨0, Nat.one_pos⟩ (v ℓ) (fun _ => Ki.val ℓ) :=
  wrap_hvalV ωF liveC sel (v ℓ) (ω (d ℓ)) (Kw.val ℓ) (Ki.val ℓ) (fun h => hsel ℓ ((hv ℓ).mp h))
    (fun h => (hid ℓ).1 ((hv ℓ).mp h)) (fun h => (hid ℓ).2 (fun h' => h ((hv ℓ).mpr h')))


local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)

/-- **The map `Ω` of a wrap by one letter with the empty port at its discrete datum**: the labels `gl` of its gate
and the list `g` of the wrapped disc (the right offset, the numbers of the two ends and the stations fixed). -/
abbrev plusWrap1Map (x : Letter) (vd : List (Fin (𝐔).letters)) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (i : Fin ((𝐫𝐝) (𝐥𝐨 x))) (j : Fin ((𝐫𝐝) (𝐥𝐨 (dualLetter x)))) (c c₂ : Fin (𝐌).blocks)
    (p : Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
        (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x) (plusWrap1G₂ X (routeTyping X) (concExtra X) x)) ×
      (plusTDatum X (routeTyping X) (concExtra X)).Perms) : (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow :=
  wrapMap (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫)
    ((plusMLs X (routeTyping X) (concExtra X)).lmatM ((𝐓𝐋𝐔).typedVal (plusTD_laws X (routeTyping X) (concExtra X))
      (𝐦) (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [] ρ * 1) ρ
      (Expr.comp (plusWrap1G₁ X (routeTyping X) (concExtra X) x) (plusWrap1G₂ X (routeTyping X) (concExtra X) x))
      p.1 1 1))
    ρ (leftLift (𝐓𝐋𝐔).σ (vd ++ [𝐥𝐨 (dualLetter x)]) ρ) p.2 (𝐥𝐨 x) (𝐥𝐨 (dualLetter x)) [] i j c c₂

/-- **The value identity of a wrap by one letter with the empty port** (Lemma 14.51), in the form
`PlusWrapIdentityV` with the scalar `1`: let the value of the wrap key `Kw` at `ℓ` be the value of the expansion
`plusWrap1E x ed` at the labels `μ ℓ` (consistent), its right offset, its station `c` and the numbers
`[i] ++ tX ++ [j]` of its front, and the value of the inner key `Ki` the value of `ed` at the part of `μ ℓ` at its
position, the right offset after the dual letter, the image `c₂` of `c` under the matching of the dual letter and the
numbers `tX`. The datum of `ℓ` is the pair of the labels of the gate and the list of the wrapped disc, and the reading
is live where the map of the datum does not vanish on the space `𝓜` of the station. -/
theorem plusWrap1_identity (Kw Ki : PlusKeyDisc X r₀ t words) (x : Letter) {vd : List (Fin (𝐔).letters)}
    (ed : OExpr (𝐔).signature [] vd)
    (μ : PlusTextLab X r₀ t → Expr.Labels (plusTDatum X (routeTyping X) (concExtra X)).Perms (𝐫𝐝)
      (plusWrap1EM X (routeTyping X) (concExtra X) x ed))
    (i : Fin ((𝐫𝐝) (𝐥𝐨 x))) (j : Fin ((𝐫𝐝) (𝐥𝐨 (dualLetter x)))) (tX : TSel (𝐫𝐝)) (htX : tX.letters = vd)
    (c₂ : Fin (𝐌).blocks)
    (hval : ∀ ℓ, Kw.val ℓ = stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
      (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) Kw.lift (plusWrap1EM X (routeTyping X) (concExtra X) x ed)
      (μ ℓ) ([⟨𝐥𝐨 x, i⟩] ++ (tX ++ [⟨𝐥𝐨 (dualLetter x), j⟩])) (wrapFront_letters (𝐫𝐝) _ _ i j tX htX) Kw.station)
    (hinner : ∀ ℓ, Ki.val ℓ = stationRow (plusMLs X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔) (𝐦)
      (plusTwist X (routeTyping X) (concExtra X)) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] Kw.lift)
      ((𝐔).toMirrors ed) (μ ℓ).2.2.2.2.2.2.2.1 tX htX c₂)
    (hc : ∀ ℓ, (plusTDatum X (routeTyping X) (concExtra X)).LiftConsistentNode
      (plusTD_laws X (routeTyping X) (concExtra X)) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
      ((𝐓𝐋𝐔).passage (plusTD_laws X (routeTyping X) (concExtra X))) (𝐦) (plusTwist X (routeTyping X) (concExtra X))
      (plusAct X (routeTyping X) (concExtra X)) (𝐫𝐝) Kw.lift (plusWrap1EM X (routeTyping X) (concExtra X) x ed) (μ ℓ))
    (hl : ∀ y ∈ (𝐓𝐋𝐔).selWord (𝐫𝐝) (𝐡𝐫) ([⟨𝐥𝐨 x, i⟩] ++ (tX ++ [⟨𝐥𝐨 (dualLetter x), j⟩]))
      (leftLift (𝐓𝐋𝐔).σ ([𝐥𝐨 x] ++ (vd ++ [𝐥𝐨 (dualLetter x)])) Kw.lift), (𝐌).isLine y.1)
    (hc₂ : (𝐌).leftOf [wrapSlot (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫)
      (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] Kw.lift) (𝐥𝐨 (dualLetter x)) j] Kw.station = some c₂) :
    PlusWrapIdentityV Kw Ki
      (fun ℓ => ∃ y ∈ plusWrap1Sp X (routeTyping X) (concExtra X) x Kw.lift tX htX
        (Expr.top ((𝐔).toMirrors ed) (μ ℓ).2.2.2.2.2.2.2.1) c₂,
        plusWrap1Map x vd Kw.lift i j Kw.station c₂ (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝)
          (plusAct X (routeTyping X) (concExtra X)) Kw.lift _ _ _ (μ ℓ),
          Expr.top ((𝐔).toMirrors ed) (μ ℓ).2.2.2.2.2.2.2.1) y ≠ 0)
      (fun ℓ => (assocGateLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X (routeTyping X) (concExtra X)) Kw.lift _ _ _ (μ ℓ),
        Expr.top ((𝐔).toMirrors ed) (μ ℓ).2.2.2.2.2.2.2.1))
      (plusWrap1Map x vd Kw.lift i j Kw.station c₂) := by
  intro ℓ
  have hv := plusWrap1_rule2 X (routeTyping X) (concExtra X) x ed Kw.lift (μ ℓ) (hc ℓ) i j tX htX hl Kw.station c₂ hc₂
  refine ⟨fun _ => ⟨1, one_ne_zero, ?_⟩, fun hn => ?_⟩
  · rw [hval, hinner, one_smul]
    exact hv
  · rw [hval, hv]
    by_contra h0
    exact hn ⟨_, stationRow_mem_stationSpace (plusTwist_lawsAct X (routeTyping X) (concExtra X)) _ _ _ tX htX c₂, h0⟩
end SymPlGH.Paper.Section14Record
