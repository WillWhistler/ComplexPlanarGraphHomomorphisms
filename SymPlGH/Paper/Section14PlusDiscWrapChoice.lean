module

public import SymPlGH.Paper.Section14PlusDiscWrapIdentityV
public import SymPlGH.Paper.Section14PlusWrapQuery
public import SymPlGH.Paper.Section14PlusFoldLayout
public import SymPlGH.Paper.Section14PlusDiscTopGraded

/-!
# The choice of a wrap entry of the fold of Lemma 14.36 as the label of a key

In the list of the fold, the choice of an entry of a disc is read at the members of the first part placed at one label
key: the set `{choice = v}` is the member `v` of the key (`layoutRel_choice_of_labKey`, the fact `hchoice` of the
recursion of the values). For a disc obtained by (C2), Rule 2 (Lemma 14.51) gives the value of the wrap as `Ω` of the
value of the disc inside it, with `Ω` determined by the factor, the two numbers, the pattern of the port and the
station; the set `R` of the wrap is read at the values of `a_o` (the list of the fold, Rule 2). So the choice of a wrap
entry is the label of the key `wrapChoiceKey`: the bijection `a_o` at the occurrence at the right end of the wrap, the
labels at the reader variables of the gate, and the atoms at which the two numbers are read.

* `layoutRel_choice_of_labKey`: **the members of a label key are the fibres of a choice equal to its map**;
* `wrap_choice_hval`: **the value of a wrap in the form of a shape of one hole at the choice of a label**, when the map
  `Ω` and the liveness of the reading factor through the label;
* `wrapChoiceKey`, `plusKeyLab_wrapChoiceKey_iff`: the key of the choice of a wrap and its label;
* `PlusWrapFactors`: the map `Ω` and the liveness of a wrap are determined by the atoms of its key;
* `plusWrap_choice_hval`: **the value of a wrap key in the form of a shape at the label of its key** (the fact `hval`
  at a wrap entry).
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

/-! ## The choice read at a label key -/

section Layout

variable {Context : Type} (Ly : PlusFoldLayout Context) {d r : ℕ} {arity : Context → ℕ}
  {dom : (x : Context) → (Fin (arity x) → Fin d) → Prop}
  {labMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}
  {clsSet : (x : Context) → Ly.ClsKey → (Fin (arity x) → Fin d) → Prop}
  {discSet : (x : Context) → Ly.DiscKey → (Fin (arity x) → Fin d) → Prop}
  {dirMap : (x : Context) → ℕ → (Fin (arity x) → Fin d) → Fin r}

/-- **The members of a label key are the fibres of a choice equal to its map** (the fact `hchoice` of the recursion of
the values): when the choice agrees on the domain with the map of the label key number `i`, the member at the index
`labIdx i v` is the set of the tuples of the domain at which the choice is `v`. -/
theorem layoutRel_choice_of_labKey (hr : 0 < r) (x : Context) {i : ℕ} (hi : i < (Ly.labKeys x).length)
    (choice : (Fin (arity x) → Fin d) → Fin r)
    (hch : ∀ z, dom x z → choice z = labMap x (Ly.labCode (Ly.labKeys x)[i]) z) (v : Fin r)
    (z : Fin (arity x) → Fin d) :
    Ly.layoutRel r dom labMap clsSet discSet dirMap x (Ly.labIdx r x i v) z ↔ dom x z ∧ choice z = v := by
  rw [Ly.layoutRel_lab r hr x hi v.isLt]
  constructor
  · rintro ⟨hz, hv⟩
    exact ⟨hz, by rw [hch z hz]; exact Fin.ext hv⟩
  · rintro ⟨hz, hv⟩
    exact ⟨hz, by rw [← hch z hz, hv]⟩

/-- The first index of the members of the label key number `i`. -/
theorem labIdx_eq_add (x : Context) (i v : ℕ) : Ly.labIdx r x i v = Ly.labIdx r x i 0 + v := by
  simp only [PlusFoldLayout.labIdx]
  omega

end Layout

/-! ## The value of a wrap at the choice of a label -/

section Generic

attribute [local instance] Classical.propDecidable

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {Z : Type} {r : ℕ} {Dd : Type}

/-- **The value of a wrap in the form of a shape of one hole at the choice of a label**: let the value `val` of a wrap
be, on the domain, a nonzero multiple of `ω (d z)` at the value `valIn` of the disc inside it where the reading is live
and zero elsewhere (Lemma 14.51); let the liveness and the map `ω (d z)`, up to a nonzero scalar, depend on the tuple
only through the label `lab z` (the label of the key of the choice); and let the maps at the live tuples be nonzero
multiples of the members of a finite family. Then there are a finite family `ωF`, a liveness `liveC` of the choices
and a member `sel v` at every choice such that the value of the wrap is a nonzero multiple of the shape of
`wrapShapesV` at the choice `lab z` at the value of the disc inside it. -/
theorem wrap_choice_hval (dom : Z → Prop) (val valIn : Z → V) (live : Z → Prop) (d : Z → Dd)
    (ω : Dd → V →ₗ[K] V) (lab : Z → Fin r)
    (hid : ∀ z, dom z → (live z → ∃ c : K, c ≠ 0 ∧ val z = c • ω (d z) (valIn z)) ∧ (¬ live z → val z = 0))
    (hfac : ∀ z z', dom z → dom z' → lab z = lab z' →
      (live z ↔ live z') ∧ (live z → ∃ c : K, c ≠ 0 ∧ ω (d z) = c • ω (d z')))
    (hfin : ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V), ∀ z, dom z → live z → ∃ (i : Fin m) (a : K), a ≠ 0 ∧
      ω (d z) = a • ωF i) :
    ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V) (liveC : Fin r → Prop) (sel : Fin r → Fin m),
      ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
        val z = c • (wrapShapesV K ωF liveC sel).map ⟨0, Nat.one_pos⟩ (lab z) (fun _ => valIn z) := by
  obtain ⟨m, ωF, hF⟩ := hfin
  let liveC : Fin r → Prop := fun v => ∃ z, dom z ∧ lab z = v ∧ live z
  let ωF' : Fin (m + 1) → V →ₗ[K] V := Fin.cons 0 ωF
  let sel : Fin r → Fin (m + 1) := fun v =>
    if h : liveC v then
      (Classical.choose (hF _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.2)).succ
    else 0
  refine ⟨m + 1, ωF', liveC, sel, fun z hz => ?_⟩
  have hlz : liveC (lab z) → live z := by
    rintro ⟨z', hz', he, hl'⟩
    exact ((hfac z z' hz hz' he.symm).1).mpr hl'
  refine wrap_hvalV ωF' liveC sel (lab z) (ω (d z)) (val z) (valIn z) (fun h => ?_)
    (fun h => (hid z hz).1 (hlz h)) (fun h => (hid z hz).2 (fun hl => h ⟨z, hz, rfl, hl⟩))
  obtain ⟨a, ha, hΩ⟩ := Classical.choose_spec (hF _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.2)
  obtain ⟨c, hc, hΩz⟩ := (hfac z (Classical.choose h) hz (Classical.choose_spec h).1
    (Classical.choose_spec h).2.1.symm).2 (hlz h)
  refine ⟨c * a, mul_ne_zero hc ha, ?_⟩
  simp only [sel, dite_eq_left_of_eq_true (eq_true h), ωF', Fin.cons_succ]
  exact hΩz.trans ((congrArg (fun f => c • f) hΩ).trans (smul_smul c a _))

/-- **The map and the liveness of a wrap read off a datum** (the core of `wrap_choice_hval`): when the liveness and the
map `ω (d z)`, up to a nonzero scalar, depend on the tuple only through a datum `lab z` of any type, and the maps at
the live tuples are nonzero multiples of the members of a finite family, there are a finite family `ωF`, a liveness
`liveC` and a member `sel` of the data such that at every tuple of the domain the reading is live exactly where
`liveC (lab z)` holds, the value of the wrap is there a nonzero multiple of `ωF (sel (lab z))` at the value of the disc
inside it, and it is zero elsewhere. -/
theorem wrap_choice_data {Λ : Type} (dom : Z → Prop) (val valIn : Z → V) (live : Z → Prop) (d : Z → Dd)
    (ω : Dd → V →ₗ[K] V) (lab : Z → Λ)
    (hid : ∀ z, dom z → (live z → ∃ c : K, c ≠ 0 ∧ val z = c • ω (d z) (valIn z)) ∧ (¬ live z → val z = 0))
    (hfac : ∀ z z', dom z → dom z' → lab z = lab z' →
      (live z ↔ live z') ∧ (live z → ∃ c : K, c ≠ 0 ∧ ω (d z) = c • ω (d z')))
    (hfin : ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V), ∀ z, dom z → live z → ∃ (i : Fin m) (a : K), a ≠ 0 ∧
      ω (d z) = a • ωF i) :
    ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V) (liveC : Λ → Prop) (sel : Λ → Fin m),
      ∀ z, dom z → (liveC (lab z) ↔ live z) ∧
        (liveC (lab z) → ∃ c : K, c ≠ 0 ∧ val z = c • ωF (sel (lab z)) (valIn z)) ∧
        (¬ liveC (lab z) → val z = 0) := by
  obtain ⟨m, ωF, hF⟩ := hfin
  let liveC : Λ → Prop := fun v => ∃ z, dom z ∧ lab z = v ∧ live z
  let ωF' : Fin (m + 1) → V →ₗ[K] V := Fin.cons 0 ωF
  let sel : Λ → Fin (m + 1) := fun v =>
    if h : liveC v then
      (Classical.choose (hF _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.2)).succ
    else 0
  refine ⟨m + 1, ωF', liveC, sel, fun z hz => ?_⟩
  have hlz : liveC (lab z) → live z := by
    rintro ⟨z', hz', he, hl'⟩
    exact ((hfac z z' hz hz' he.symm).1).mpr hl'
  refine ⟨⟨hlz, fun hl => ⟨z, hz, rfl, hl⟩⟩, fun h => ?_, fun h => (hid z hz).2 (fun hl => h ⟨z, hz, rfl, hl⟩)⟩
  obtain ⟨c₁, hc₁, hv⟩ := (hid z hz).1 (hlz h)
  obtain ⟨a, ha, hΩ⟩ := Classical.choose_spec (hF _ (Classical.choose_spec h).1 (Classical.choose_spec h).2.2)
  obtain ⟨c, hc, hΩz⟩ := (hfac z (Classical.choose h) hz (Classical.choose_spec h).1
    (Classical.choose_spec h).2.1.symm).2 (hlz h)
  have e1 := hΩz.trans ((congrArg (fun f => c • f) hΩ).trans (smul_smul c a _))
  refine ⟨c₁ * (c * a), mul_ne_zero hc₁ (mul_ne_zero hc ha), ?_⟩
  simp only [sel, dite_eq_left_of_eq_true (eq_true h), ωF', Fin.cons_succ]
  rw [hv, e1, LinearMap.smul_apply, smul_smul]

/-- **The shapes of the wraps on the graded values**: one shape of one hole; at the choice `v` and the grade `γ` of the
disc inside, the member `ωF (sel v γ)` where `liveC v γ` holds and zero elsewhere, with the grade `topW v γ`. -/
def wrapShapesT {G m : ℕ} (ωF : Fin m → V →ₗ[K] V) (liveC : Fin r → Fin G → Prop) (sel : Fin r → Fin G → Fin m)
    (topW : Fin r → Fin G → Fin G) : DiscShapesT K V r G where
  count := 1
  holes _ _ := 1
  map _ v γs := if liveC v (γs 0) then oneHole (ωF (sel v (γs 0))) else 0
  topOf _ v γs := topW v (γs 0)

/-- **The value of a wrap in the form of a graded shape at the choice of a label**: as `wrap_choice_hval`, with the
liveness and the map read off the label `lab z` of the key of the choice and the grade `gin z` of the disc inside it
(its top label, read from its code). -/
theorem wrap_choice_hvalT {G : ℕ} (dom : Z → Prop) (val valIn : Z → V) (live : Z → Prop) (d : Z → Dd)
    (ω : Dd → V →ₗ[K] V) (lab : Z → Fin r) (gin : Z → Fin G) (topW : Fin r → Fin G → Fin G)
    (hid : ∀ z, dom z → (live z → ∃ c : K, c ≠ 0 ∧ val z = c • ω (d z) (valIn z)) ∧ (¬ live z → val z = 0))
    (hfac : ∀ z z', dom z → dom z' → lab z = lab z' → gin z = gin z' →
      (live z ↔ live z') ∧ (live z → ∃ c : K, c ≠ 0 ∧ ω (d z) = c • ω (d z')))
    (hfin : ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V), ∀ z, dom z → live z → ∃ (i : Fin m) (a : K), a ≠ 0 ∧
      ω (d z) = a • ωF i) :
    ∃ (m : ℕ) (ωF : Fin m → V →ₗ[K] V) (liveC : Fin r → Fin G → Prop) (sel : Fin r → Fin G → Fin m),
      ∀ z, dom z → ∃ c : K, c ≠ 0 ∧
        val z = c • (wrapShapesT ωF liveC sel topW).map ⟨0, Nat.one_pos⟩ (lab z) (fun _ => gin z)
          (fun _ => valIn z) := by
  obtain ⟨m, ωF, liveC, sel, h⟩ := wrap_choice_data dom val valIn live d ω (fun z => (lab z, gin z)) hid
    (fun z z' hz hz' he => hfac z z' hz hz' (congrArg Prod.fst he) (congrArg Prod.snd he)) hfin
  refine ⟨m, ωF, fun v γ => liveC (v, γ), fun v γ => sel (v, γ), fun z hz => ?_⟩
  obtain ⟨-, hl, hd⟩ := h z hz
  by_cases hv : liveC (lab z, gin z)
  · obtain ⟨c, hc, e⟩ := hl hv
    refine ⟨c, hc, ?_⟩
    simp only [wrapShapesT, hv, ite_true]
    exact e
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [wrapShapesT, hv, ite_false, hd hv, one_smul]
    rfl

/-- **A map constant on the fibres of a label factors through the label**: when a map of the tuples takes the same value
at two tuples of the domain with the same label, it is, on the domain, a map of the label. -/
theorem factor_of_label {α : Type} [Nonempty α] (dom : Z → Prop) (lab : Z → Fin r) (f : Z → α)
    (hf : ∀ z z', dom z → dom z' → lab z = lab z' → f z = f z') :
    ∃ F : Fin r → α, ∀ z, dom z → f z = F (lab z) := by
  refine ⟨fun v => if h : ∃ z, dom z ∧ lab z = v then f (Classical.choose h) else Classical.arbitrary α,
    fun z hz => ?_⟩
  have h : ∃ z', dom z' ∧ lab z' = lab z := ⟨z, hz, rfl⟩
  simp only [dite_eq_left_of_eq_true (eq_true h)]
  exact hf z _ hz (Classical.choose_spec h).1 (Classical.choose_spec h).2.symm

end Generic

/-! ## The key of the choice of a wrap -/

section Key

variable {Sl : Type} [Fintype Sl]

/-- **The key of the choice of a wrap**: the bijection `a_o` at the occurrence `a` at the right end of the wrap, read
at every fixed slot; the labels at the reader variables `js` of the gate; and the atoms `ends` at which the two numbers
of the ends of the letter are read. -/
def wrapChoiceKey (x₀ : Sl) (a : ℕ × List (ℕ × ℕ) × ℕ) (js : List ℕ)
    (ends : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) :
    List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)) :=
  aoKey a ++ localLabKey x₀ js ++ ends

theorem length_wrapChoiceKey (x₀ : Sl) (a : ℕ × List (ℕ × ℕ) × ℕ) (js : List ℕ)
    (ends : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) :
    (wrapChoiceKey x₀ a js ends).length = Fintype.card Sl + js.length + ends.length := by
  simp [wrapChoiceKey, aoKey, localLabKey, discSlotsL]
  omega

/-- **The key of the choice of a local tensor**: the labels at the reader variables `js` of the local tensor, and any
further atoms `extra` (the pairs at which the labels of its other variables are read). -/
def localChoiceKey (x₀ : Sl) (js : List ℕ) (extra : List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl))) :
    List ((ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ) × (Bool × ℕ × Sl)) :=
  localLabKey x₀ js ++ extra

end Key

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

local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐈𝐧𝐯" => fun (r₀ : Record) (t : PlusClosedText X Cp r₀) (words : List GroupWordNode) =>
  plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words

/-- **The map `Ω` and the liveness of a wrap are determined by the atoms of its key** (Lemma 14.51: `Ω` is determined
by the factor, the two numbers, the pattern of the port and the station; the list of the fold, Rule 2): at two tuples
of `Inv` with the same images at every pair of the key `kw`, the reading is live at the labels of both or at neither,
and where it is live the maps agree up to a nonzero scalar. -/
def PlusWrapFactors {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode} {Dd : Type}
    (kw : PlusLabKey X) (live : PlusTextLab X r₀ t → Prop) (d : PlusTextLab X r₀ t → Dd)
    (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) : Prop :=
  ∀ (z z' : PlusTextTuple X r₀ t) (ℓ ℓ' : PlusTextLab X r₀ t), (𝐈𝐧𝐯) r₀ t words z → (𝐈𝐧𝐯) r₀ t words z' →
    plusLab (runWs X Cp r₀) t.hE z = some ℓ → plusLab (runWs X Cp r₀) t.hE z' = some ℓ' →
    (∀ b ∈ kw, plusAtom X r₀ t.hE words b z = plusAtom X r₀ t.hE words b z') →
    (live ℓ ↔ live ℓ') ∧ (live ℓ → ∃ c : 𝐊𝐤, c ≠ 0 ∧ ω (d ℓ) = c • ω (d ℓ'))

/-- **The value of a wrap key in the form of a shape at the label of its key** (the fact `hval` at a wrap entry): let
the value identity of the wrap hold (`PlusWrapIdentityV`, Lemma 14.51), let its map and liveness be determined by the
atoms of a key `kw` of at most `K` pairs (`PlusWrapFactors`), and let its maps at the live labels be nonzero multiples
of the members of a finite family. Then at every tuple of `Inv` the value of the wrap key at the labels of the tuple is
a nonzero multiple of the shape of `wrapShapesV` at the choice `plusKeyLab kw z` at the value of the inner key. -/
theorem plusWrap_choice_hval {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode} {Dd : Type}
    {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (Kw Ki : PlusKeyDisc X r₀ t words)
    (live : PlusTextLab X r₀ t → Prop) (d : PlusTextLab X r₀ t → Dd) (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow)
    (hid : PlusWrapIdentityV Kw Ki live d ω) (kw : PlusLabKey X) (hk : kw.length ≤ K)
    (hfac : PlusWrapFactors X (words := words) kw live d ω)
    (hfin : ∃ (m : ℕ) (ωF : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow), ∀ ℓ, live ℓ → ∃ (i : Fin m) (a : 𝐊𝐤), a ≠ 0 ∧
      ω (d ℓ) = a • ωF i)
    (ℓOf : PlusTextTuple X r₀ t → PlusTextLab X r₀ t)
    (hℓ : ∀ z, (𝐈𝐧𝐯) r₀ t words z → plusLab (runWs X Cp r₀) t.hE z = some (ℓOf z)) :
    ∃ (m : ℕ) (ωF : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) (liveC : Fin r' → Prop) (sel : Fin r' → Fin m),
      ∀ z, (𝐈𝐧𝐯) r₀ t words z → ∃ c : 𝐊𝐤, c ≠ 0 ∧
        Kw.val (ℓOf z) = c • (wrapShapesV 𝐊𝐤 ωF liveC sel).map ⟨0, Nat.one_pos⟩
          (plusKeyLab X r₀ t.hE words hK kw z) (fun _ => Ki.val (ℓOf z)) := by
  refine wrap_choice_hval ((𝐈𝐧𝐯) r₀ t words) (fun z => Kw.val (ℓOf z)) (fun z => Ki.val (ℓOf z))
    (fun z => live (ℓOf z)) (fun z => d (ℓOf z)) ω (plusKeyLab X r₀ t.hE words hK kw)
    (fun z _ => hid (ℓOf z)) (fun z z' hz hz' he => ?_) ?_
  · exact hfac z z' (ℓOf z) (ℓOf z') hz hz' (hℓ z hz) (hℓ z' hz')
      ((plusKeyLab_eq_iff_atoms X r₀ t.hE words hK kw hk z z').mp he)
  · obtain ⟨m, ωF, hF⟩ := hfin
    exact ⟨m, ωF, fun z _ hl => hF _ hl⟩

/-- **The map and the liveness of a wrap are determined by the atoms of its key and the grade of the disc inside**
(Lemma 14.51, at the graded values): as `PlusWrapFactors`, at two tuples that moreover give the disc inside the same
grade `gin` (its top label, read from its code). -/
def PlusWrapFactorsT {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode} {Dd : Type} {G : ℕ}
    (kw : PlusLabKey X) (gin : PlusTextTuple X r₀ t → Fin G) (live : PlusTextLab X r₀ t → Prop)
    (d : PlusTextLab X r₀ t → Dd) (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) : Prop :=
  ∀ (z z' : PlusTextTuple X r₀ t) (ℓ ℓ' : PlusTextLab X r₀ t), (𝐈𝐧𝐯) r₀ t words z → (𝐈𝐧𝐯) r₀ t words z' →
    plusLab (runWs X Cp r₀) t.hE z = some ℓ → plusLab (runWs X Cp r₀) t.hE z' = some ℓ' →
    (∀ b ∈ kw, plusAtom X r₀ t.hE words b z = plusAtom X r₀ t.hE words b z') → gin z = gin z' →
    (live ℓ ↔ live ℓ') ∧ (live ℓ → ∃ c : 𝐊𝐤, c ≠ 0 ∧ ω (d ℓ) = c • ω (d ℓ'))

/-- **The value of a wrap key in the form of a graded shape at the label of its key** (the fact `hval` at a wrap entry,
at the graded values): as `plusWrap_choice_hval`, with the map and the liveness determined by the atoms of the key and
the grade of the disc inside (`PlusWrapFactorsT`); the shape of `wrapShapesT` is taken at the choice
`plusKeyLab kw z` and the grade `gin z`. -/
theorem plusWrap_choice_hvalT {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode} {Dd : Type}
    {r' K G : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (Kw Ki : PlusKeyDisc X r₀ t words)
    (live : PlusTextLab X r₀ t → Prop) (d : PlusTextLab X r₀ t → Dd) (ω : Dd → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow)
    (hid : PlusWrapIdentityV Kw Ki live d ω) (kw : PlusLabKey X) (hk : kw.length ≤ K)
    (gin : PlusTextTuple X r₀ t → Fin G) (topW : Fin r' → Fin G → Fin G)
    (hfac : PlusWrapFactorsT X (words := words) kw gin live d ω)
    (hfin : ∃ (m : ℕ) (ωF : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow), ∀ ℓ, live ℓ → ∃ (i : Fin m) (a : 𝐊𝐤), a ≠ 0 ∧
      ω (d ℓ) = a • ωF i)
    (ℓOf : PlusTextTuple X r₀ t → PlusTextLab X r₀ t)
    (hℓ : ∀ z, (𝐈𝐧𝐯) r₀ t words z → plusLab (runWs X Cp r₀) t.hE z = some (ℓOf z)) :
    ∃ (m : ℕ) (ωF : Fin m → (𝐌).PRow →ₗ[𝐊𝐤] (𝐌).PRow) (liveC : Fin r' → Fin G → Prop)
      (sel : Fin r' → Fin G → Fin m),
      ∀ z, (𝐈𝐧𝐯) r₀ t words z → ∃ c : 𝐊𝐤, c ≠ 0 ∧
        Kw.val (ℓOf z) = c • (wrapShapesT ωF liveC sel topW).map ⟨0, Nat.one_pos⟩
          (plusKeyLab X r₀ t.hE words hK kw z) (fun _ => gin z) (fun _ => Ki.val (ℓOf z)) := by
  refine wrap_choice_hvalT ((𝐈𝐧𝐯) r₀ t words) (fun z => Kw.val (ℓOf z)) (fun z => Ki.val (ℓOf z))
    (fun z => live (ℓOf z)) (fun z => d (ℓOf z)) ω (plusKeyLab X r₀ t.hE words hK kw) gin topW
    (fun z _ => hid (ℓOf z)) (fun z z' hz hz' he hg => ?_) ?_
  · exact hfac z z' (ℓOf z) (ℓOf z') hz hz' (hℓ z hz) (hℓ z' hz')
      ((plusKeyLab_eq_iff_atoms X r₀ t.hE words hK kw hk z z').mp he) hg
  · obtain ⟨m, ωF, hF⟩ := hfin
    exact ⟨m, ωF, fun z _ hl => hF _ hl⟩

/-- **The data read at the atoms of a key are maps of its label** (the decoding of a choice): a map of the tuples that
takes the same value at two tuples of `Inv` with the same images at every pair of a key of at most `K` pairs is, on
`Inv`, a map of the label of the key. -/
theorem plusKeyLab_factor {r₀ : Record} {t : PlusClosedText X Cp r₀} {words : List GroupWordNode} {α : Type}
    [Nonempty α] {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r') (k : PlusLabKey X) (hk : k.length ≤ K)
    (f : PlusTextTuple X r₀ t → α)
    (hf : ∀ z z', (𝐈𝐧𝐯) r₀ t words z → (𝐈𝐧𝐯) r₀ t words z' →
      (∀ b ∈ k, plusAtom X r₀ t.hE words b z = plusAtom X r₀ t.hE words b z') → f z = f z') :
    ∃ F : Fin r' → α, ∀ z, (𝐈𝐧𝐯) r₀ t words z → f z = F (plusKeyLab X r₀ t.hE words hK k z) :=
  factor_of_label ((𝐈𝐧𝐯) r₀ t words) (plusKeyLab X r₀ t.hE words hK k) f fun z z' hz hz' he =>
    hf z z' hz hz' ((plusKeyLab_eq_iff_atoms X r₀ t.hE words hK k hk z z').mp he)

end SymPlGH.Paper.Section14Record
