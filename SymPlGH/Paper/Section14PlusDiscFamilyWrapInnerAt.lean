module

public import SymPlGH.Paper.Section14PlusKeyInnerVals
public import SymPlGH.Paper.Section14PlusWrapFrontVars
public import SymPlGH.Paper.Section14PlusWrapColourFree

/-!
# The disc inside a wrap by one letter at the position of a key (Lemma 14.51, proof of Lemma 14.36)

The inner disc of a wrap by one letter at its position (`plusWrap1_inner_at`), and the uniqueness of the data of a
valid disc at the position of a key (`plusDiscAt_valid_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit


theorem wrapInnerAt {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)
    {G : Type} {readers : Fin n → ℕ} {Z : Type} {u v a b c d p q : List (Fin n)}
    (g₁ : Expr S u v) (g₂ : Expr S v (a ++ (c ++ p))) (L : Expr S a b) (ed : Expr S c d) (R : Expr S p q)
    (lab : Z → Expr.Labels G readers (Expr.comp g₁ (Expr.comp g₂ (Expr.tensor L (Expr.tensor ed R))))) (ρ : H) :
    DiscAt σ ed (fun z => (lab z).2.2.2.2.2.2.2.1) ρ (Expr.comp g₁ (Expr.comp g₂ (Expr.tensor L (Expr.tensor ed R))))
      lab wrapSteps q (1 + (1 + Expr.arity L) + (1 + Expr.arity g₂) + (1 + Expr.arity g₁)) (leftLift σ q ρ) := by
  exact DiscAt.compR (DiscAt.compR (DiscAt.tensR (DiscAt.tensL (DiscAt.here _))))

theorem wrapInnerFront {n : ℕ} {readers : Fin n → ℕ} {W A : Type}
    (leaf : Disc W A → Bool) (capV : List Step → Disc W A → List ℕ)
    (Δ : Disc W A) {q : List W} {X : List W} {chi : Term W A} {d : Disc W A} {p : List Step}
    (hm : (Disc.wrap q X chi d, p) ∈ discPrunedFamily leaf Δ)
    (vd : List (Fin n)) (hd : vd.length ≤ dFrontLen List.length d) (N : ℕ → ∀ a, Fin (readers a)) :
    frontOfNums vd (numsAt N (((frontVarsOf List.length leaf capV [] [] Δ).lookup (p ++ wrapSteps)).getD [])) =
      frontOfNums vd (fun m => numsAt N (((frontVarsOf List.length leaf capV [] [] Δ).lookup p).getD [])
        (X.length + m)) := by
  exact frontOfNums_congr_of_lt vd _ _ fun m h => congrArg N (frontVarsAt_wrap_getD leaf capV Δ hm (h.trans_le hd))

theorem wrapInnerSplit {n : ℕ} {readers : Fin n → ℕ} (a b : Fin n)
    (vd : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) :
    frontOfNums ([a] ++ (vd ++ [b])) f =
      [⟨a, f 0 a⟩] ++ (frontOfNums vd (fun m => f (1 + m)) ++ [⟨b, f (1 + vd.length) b⟩]) := by
  rw [frontOfNums_append [a], frontOfNums_append vd]
  simp only [List.length_singleton, Nat.add_comm 1, frontOfNums, Nat.zero_add]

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
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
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
local notation "𝐖" => plusWrap1E X (routeTyping X) (concExtra X)
local notation "𝐃𝐰" => plusWrap1EM X (routeTyping X) (concExtra X)


set_option maxHeartbeats 4000000 in
theorem plusWrap1_inner_at (x : Letter) {vd : List (Fin (𝐔).letters)} (ed : Expr (𝐔).signature [] vd)
    {Z : Type} (lab : Z → Expr.Labels 𝐏 (𝐫𝐝) (𝐖 x ed)) (ρ : Equiv.Perm 𝐕) :
    DiscAt (𝐓𝐋𝐔).σ ed (fun z => (lab z).2.2.2.2.2.2.2.1) ρ (𝐖 x ed) lab wrapSteps
      [𝐥𝐨 (dualLetter x)] (wrap1Off X x) (leftLift (𝐓𝐋𝐔).σ [𝐥𝐨 (dualLetter x)] ρ) := by
  let g₁ := Expr.tensor (Expr.id (S := (𝐔).signature) []) (plusRC X (routeTyping X) (concExtra X) x)
  let g₂ := Expr.tensor (Expr.id (S := (𝐔).signature) [𝐥𝐨 x]) (Expr.id [𝐥𝐨 (dualLetter x)])
  have he : wrap1Off X x = 1 + (1 + 1) + (1 + 3) + (1 + Expr.arity g₁) := by
    change 8 + Expr.arity g₁ = _
    omega
  rw [he]
  exact wrapInnerAt (𝐓𝐋𝐔).σ (a := [𝐥𝐨 x]) (c := []) (p := [𝐥𝐨 (dualLetter x)])
    g₁ g₂ (Expr.id [𝐥𝐨 x]) ed (Expr.id [𝐥𝐨 (dualLetter x)]) lab ρ


set_option maxHeartbeats 4000000 in
theorem plusDiscAt_valid_unique {r₀ : Record} {t : PlusClosedText X Cp r₀} {k : PlusDiscKey X}
    {hidt : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)} {a b : PlusDiscAtData X r₀ t}
    (h₁ : a.Valid hidt k) (h₂ : b.Valid hidt k) : a = b := by
  obtain ⟨u, v, e, ps, W, o, lab⟩ := a
  obtain ⟨u', v', e', ps', W', o', lab'⟩ := b
  have hps : ps = ps' := (Prod.mk.inj (Option.some.inj (h₁.1.symm.trans h₂.1))).2
  obtain ⟨hsig, hW, ho, -⟩ := h₁.2.unique h₂.2
  change W = W' at hW
  change o = o' at ho
  change (⟨u,v,e,lab⟩ : Σ a b, Σ d : Expr (𝐔).signature a b,
    PlusTextTuple X r₀ t → Expr.Labels 𝐏 (𝐫𝐝) d) = ⟨u',v',e',lab'⟩ at hsig
  cases hsig
  cases hW
  cases ho
  cases hps
  rfl


end SymPlGH.Paper.Section14Record
