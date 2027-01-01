module

public import SymPlGH.Paper.Section14PlusDiscRotateWraps
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapBandAt
public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapOut
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords

/-!
# Positions, outputs and top labels through the wraps of a rotation (Section 14.10, Lemma 14.47)

A part of a written-out term at a path stands at the leaf, the first variable and the right lift along the path
(`PosAtL.subAt`). Through the wraps of a rotation by the items `c`, whose dual letters, the outermost wrap first, are
`V`: the variables do not move, the right lift at the wrap number `k` is moved by the inverse of the letters of the
first `k` wraps (`wrapItems_lift`), the output is conjugated by the letters `V` (`wrapItems_out`), and the top label is
that of the disc inside at the right lift moved by the inverse of `V` (`wrapItems_top`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite
open PlanarCounting.Statement (ExactFieldPresentation)

section Pos

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H] {outP : CExpr R₀.signature → H}
  {ρ : H} {c : CExpr R₀.signature}

/-- **A part at a path** of a part standing in `c` stands in `c` at the leaf, first variable and right lift along the
path. -/
theorem PosAtL.subAt : ∀ (p : List Step) {f g : CExpr R₀.signature} {o i vb : ℕ} {l : H},
    PosAtL outP ρ c f o i vb l → compressedSub f p = some g →
    ∃ i', PosAtL outP ρ c g (compressedBase f p o) i' (wireBaseV f p vb) (wireLift outP f p l)
  | [], f, g, o, i, vb, l, h, hp => by
      simp only [compressedSub, Option.some.injEq] at hp
      subst hp
      exact ⟨i, by simpa only [compressedBase, wireBaseV, wireLift] using h⟩
  | s :: p, f, g, o, i, vb, l, h, hp => by
      cases f with
      | comp f₁ f₂ =>
        cases s with
        | compL => exact PosAtL.subAt p h.compL hp
        | compR => exact PosAtL.subAt p h.compR hp
        | _ => simp [compressedSub] at hp
      | tensor f₁ f₂ =>
        cases s with
        | tens_l => exact PosAtL.subAt p h.tens_l hp
        | tens_r => exact PosAtL.subAt p h.tens_r hp
        | _ => simp [compressedSub] at hp
      | _ => simp [compressedSub] at hp

end Pos

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) {Cat : PlusCatalogue P} {ws : WordProgram}
  (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝔻" => Disc Letter (Section14Composite.Piece P)
local notation "𝐅" δ:arg => flatten Cat ws (Disc.term 𝐊 δ)
local notation "𝐗" it:arg => WordNode.dualWord (discLetters Cat ws [it])
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐰" w:arg => wordPerm T.σ (List.map P.X.letterOf w)

/-- **The dual letters of the wraps** of a rotation by the items `c`, the outermost wrap first. -/
def wrapWord (Cat : PlusCatalogue P) (ws : WordProgram) (c : List Item) : Word :=
  c.reverse.flatMap fun it => WordNode.dualWord (discLetters Cat ws [it])

theorem wrapWord_snoc (l : List Item) (it : Item) : wrapWord Cat ws (l ++ [it]) = 𝐗 it ++ wrapWord Cat ws l := by
  simp [wrapWord]

theorem wordPerm_map_append (u v : Word) : 𝐰 (u ++ v) = 𝐰 v * 𝐰 u := by
  rw [List.map_append, wordPerm_append]

variable (Cat ws) in
/-- The right lift into the disc inside a plain wrap: moved by the output of the right identity. -/
theorem wireLift_plainWrap (outP : CExpr P.R.signature → H) (X : Word) (δ : 𝔻) (q : List Step) (l : H) :
    wireLift outP (𝐅 (Disc.wrap [] X (.ident X) δ)) ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ q) l =
      wireLift outP (𝐅 δ) q (permLift (outP (𝐈 (dualStr 𝐊 X))) l) := by
  simp only [flatten, Disc.term, List.cons_append, List.nil_append, wireLift]

variable (Cat ws) in
/-- The first variable of the disc inside a plain wrap: that of the wrap. -/
theorem wireBaseV_plainWrap (X : Word) (δ : 𝔻) (q : List Step) (v : ℕ) :
    wireBaseV (𝐅 (Disc.wrap [] X (.ident X) δ)) ([Step.compR, Step.compR, Step.tens_r, Step.tens_l] ++ q) v =
      wireBaseV (𝐅 δ) q v := by
  have h0 : CExpr.varKinds ((𝐊).cup X).expr = [] := varKinds_cupPorts Cat ws _
  simp only [flatten, Disc.term, List.cons_append, List.nil_append, wireBaseV]
  simp [nVars, CExpr.varKinds, h0]

variable {T} in
include hσ in
/-- **The right lift at the wrap number `k`** of a rotation: moved by the inverse of the letters of the first `k`
wraps. -/
theorem wrapItems_lift (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ (c : List Item) (k : ℕ), k ≤ c.length → ∀ l : H,
    wireLift 𝐎 (𝐅 (wrapItems Cat ws Δ c)) (p36WrapSteps k) l =
      permLift (𝐰 ((c.reverse.take k).flatMap fun it => 𝐗 it))⁻¹ l := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro k hk l; simp at hk; subst hk; simp [p36WrapSteps, wireLift, permLift]
  | append_singleton c it ih =>
    intro k hk l
    cases k with
    | zero => simp [p36WrapSteps, wireLift, permLift]
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hk
      rw [wrapItems_snoc, p36WrapSteps, wireLift_plainWrap, ih k (by omega),
        rotOut_D T P.X hσ (itemX_listed Cat ws hW it), permLift_mul]
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.take_succ_cons,
        List.flatMap_cons, List.map_append, wordPerm_append, mul_inv_rev]

/-- **The first variable at the wrap number `k`** of a rotation: that of the wraps. -/
theorem wrapItems_base (Δ : 𝔻) : ∀ (c : List Item) (k : ℕ), k ≤ c.length → ∀ v : ℕ,
    wireBaseV (𝐅 (wrapItems Cat ws Δ c)) (p36WrapSteps k) v = v := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro k hk v; simp at hk; subst hk; simp [p36WrapSteps, wireBaseV]
  | append_singleton c it ih =>
    intro k hk v
    cases k with
    | zero => simp [p36WrapSteps, wireBaseV]
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hk
      rw [wrapItems_snoc, p36WrapSteps, wireBaseV_plainWrap, ih k (by omega)]

variable {T} in
include hσ in
/-- **The output of the wraps** of a rotation: the output of the disc inside, conjugated by the letters of the wraps. -/
theorem wrapItems_out (hW : Cat.WordsListed ws) (Δ : 𝔻) : ∀ c : List Item,
    𝐎 (𝐅 (wrapItems Cat ws Δ c)) = (𝐰 (wrapWord Cat ws c))⁻¹ * 𝐎 (𝐅 Δ) * 𝐰 (wrapWord Cat ws c) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => simp [wrapItems, wrapWord]
  | append_singleton c it ih =>
    rw [wrapItems_snoc, rotOut_wrap T P.X hσ _ (itemX_listed Cat ws hW it), ih, wrapWord_snoc, wordPerm_map_append]
    group

section Top

variable {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)

local notation "𝐫" => rotTop code act (inPC T P.X 𝐖) 𝐎

variable {T} in
include hσ hact hone in
/-- **The top label of a plain wrap**: that of the disc inside, at the right lift moved by the inverse of the letters
of the wrap. -/
theorem plainWrap_top (X : Word) (hX : Cat.Listed X) (δ : 𝔻) (y : List (Fin d)) (v : ℕ) (l : H) :
    𝐫 (𝐅 (Disc.wrap [] X (.ident X) δ)) y v l = 𝐫 (𝐅 δ) y v (permLift (𝐰 X)⁻¹ l) := by
  have hcup : (𝐊.cup X).expr = Cat.cupPorts ws (Section14Composite.leafPorts Cat ws X) := rfl
  have h0 : CExpr.varKinds ((𝐊).cup X).expr = [] := varKinds_cupPorts Cat ws _
  have hC : OccFree (CExpr.tensor (𝐈 []) ((𝐊).cup X).expr) = true :=
    Occless.occFree ⟨occless_idPorts Cat ws _, by rw [hcup]; exact occless_cupPorts Cat ws _⟩
  have hI : OccFree (CExpr.tensor (𝐈 X) (𝐈 (dualStr 𝐊 X))) = true :=
    Occless.occFree ⟨occless_idPorts Cat ws _, occless_idPorts Cat ws _⟩
  simp only [flatten, Disc.term]
  rw [rotTop_free hact hC, rotTop_free hact hI,
    rotTop_tensR hact hone (Occless.occFree (occless_idPorts Cat ws _)) (rotArm_idPorts_eq Cat ws T _),
    rotTop_tensL hact (Occless.occFree (occless_idPorts Cat ws _)), rotOut_D T P.X hσ hX]
  congr 1
  simp [nVars, CExpr.varKinds, h0]

variable {T} in
include hσ hact hone in
/-- **The top label of the wraps** of a rotation: that of the disc inside, at the right lift moved by the inverse of
the letters of the wraps. -/
theorem wrapItems_top (hW : Cat.WordsListed ws) (Δ : 𝔻) (y : List (Fin d)) (v : ℕ) : ∀ (c : List Item) (l : H),
    𝐫 (𝐅 (wrapItems Cat ws Δ c)) y v l = 𝐫 (𝐅 Δ) y v (permLift (𝐰 (wrapWord Cat ws c))⁻¹ l) := by
  intro c
  induction c using List.reverseRecOn with
  | nil => intro l; simp [wrapItems, wrapWord, permLift]
  | append_singleton c it ih =>
    intro l
    rw [wrapItems_snoc, plainWrap_top hσ code act hact hone _ (itemX_listed Cat ws hW it), ih, permLift_mul,
      wrapWord_snoc, wordPerm_map_append, mul_inv_rev]

end Top

end SymPlGH.Paper.Section14Record
